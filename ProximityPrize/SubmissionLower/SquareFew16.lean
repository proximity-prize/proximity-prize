import ProximityPrize.SubmissionLower.SquarePairFew15G8
import ProximityPrize.SubmissionLower.SquareMode
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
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
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
namespace Aster71.Swell
open Bevel Step14
section
private def wZZBA:SquareCard:=⟨9051,3038,3038,23838,65,125950182695282104,10,10,0,0,175000000000000000,⟨772482,[⟨1,772990⟩,⟨1029,1469927⟩,⟨2812,3125376⟩,⟨5063,5467761⟩]⟩⟩
private theorem wZZBB:wZZBA.good 4 10=true:=Kq
private theorem wZZBG:wZZBA.Runs 4 10 0 528208 1694351:=
 bareRuns 5 0xf9b01d74e0022e0ec319da8e000f6394c80b1ca2f0eb698941f000f1edc39f2a682f0e9b970837000ec73c98c7cbc300e8095072c000e4f834ef5be2328e5f122cee Kq
private theorem wZZBH:wZZBA.Runs 4 10 0 1694351 1956431:=
 bareRuns 5 0x104b143bd1d5c2c8ef69dda4e001030a1b89b24e2d0ef21d3f74001012d6e5a10d22d8eec1c9141000ff0cb122cbda2d8edf1bcc6b000fc9af80754722e0ed51ae82b Kq
private theorem wZZBI:wZZBA.Runs 4 10 0 1956431 2105019:=
 bareRuns 5 0x10af347baaff02c8f1c201eba0010a06f58ea5b02c8f169fc99900108f0321ba2d82c8f101f64fe00107af4109d1002c8f089ef0e80010644823ff7da2c8f001e6d58 Kq
private theorem wZZBJ:wZZBA.Runs 4 10 0 2105019 2189293:=
 bareRuns 5 0x10e7d534cbaa82c0f2b2167ec0010de5e8a564422c0f27a131240010d390faaab922c0f23a0f2890010c8c6d62d5d22c0f1fa0b3ed0010bca785140482c0f1b206d7e Kq
private theorem wZZBK:wZZBA.Runs 4 10 0 2189293 2241037:=
 bareRuns 5 0x110a8c23ca4302b8f31a2320c00110519d1b5bcc2b8f2fa212640010fe4c20ffc5a2b8f2d21ead10010f77fc8f04722b8f2aa1c33e0010eff3da89f402c0f2e2196e1 Kq
private theorem wZZBL:wZZBA.Runs 4 10 0 2241037 2275483:=
 bareRuns 5 0x1121bb96acf882b8f3a22b89a00111da307b343c2b8f38a2a0db0011198af4350b22b8f3722891d001115735c466aa2b8f35a2715e00110fff520a1622b8f33a251b5 Kq
private theorem wZZBM:wZZBA.Runs 4 10 0 2275483 2287823:=
 bareRuns 2 0x1129ee26c22a22b0f36a2e8ce001125d4a10e0962b0f3522d0c9 Kq
private theorem wZZBN:SquareCover 4 10 175000000000000000 0 13 0 2 528208 2287823:=
 SquareCard.cover wZZBB Kq ((((((wZZBG.join wZZBH).join wZZBI).join wZZBJ).join wZZBK).join wZZBL).join wZZBM) Dp Kq Kq
private def wZZBC:SquareCard:=⟨15676,6327,6327,42773,111,1861689593551904420,10,10,0,0,175000000000000000,⟨1414302,[⟨1,1414810⟩,⟨2144,2980449⟩,⟨5858,6486461⟩,⟨10545,11364570⟩]⟩⟩
private theorem wZZBD:wZZBC.good 4 10=true:=Kq
private theorem wZZBE:wZZBC.Runs 4 10 0 2287823 2496271:=
 bareRuns 3 0xe38727097c04c37999f26170e00e2933a2035f0c579b5325799200df43c8907bd88579b29242d26 Kq
private theorem wZZBF:SquareCover 4 10 175000000000000000 0 13 0 2 2287823 2496271:=
 SquareCard.cover wZZBD Kq wZZBE Dp Kq Kq
theorem n4W5:SquareCover 4 10 175000000000000000 0 13 0 2 528208 2496271:=
 (wZZBN.join wZZBF)
end
section
private def wZZBFQ:SquareCard:=⟨12821,4329,4329,34882,94,527648184165907114,10,10,0,0,175000000000000000,⟨1125444,[⟨1,1125951⟩,⟨1467,2115130⟩,⟨4008,4463027⟩,⟨7215,7799925⟩]⟩⟩
private theorem wZZBFR:wZZBFQ.good 5 10=true:=Kq
private theorem wZZBFW:wZZBFQ.Runs 5 10 0 660260 1783116:=
 bareRuns 5 0x4076c605c5a0441950b9b354b003fa0282be4d3a4214f39a0432003e99d2fa365504314d9188d68003d3edaccd165e4414b1969d61003b71b0083d12a47948793e4df Kq
private theorem wZZBFX:wZZBFQ.Runs 5 10 0 1783116 2042270:=
 bareRuns 5 0x433c6226c106a3f95541f299d0042c982e5e57f03f95451e865f00424f7cecb5ad04095401dd5cb0041ca869e9d15e40952e9d1a4600412baa51f8d544095199c3940 Kq
private theorem wZZBFY:wZZBFQ.Runs 5 10 0 2042270 2185801:=
 bareRuns 5 0x44c6a1afd7c5e3e957b215a480044849db4c2c683e9572a0fc4f00443ed9d318bd63e9569a098cf0043f55c0169a363f956c202ece0043a074d4c0dcc3f95611fb717 Kq
private theorem wZZBFZ:wZZBFQ.Runs 5 10 0 2185801 2276368:=
 bareRuns 5 0x45c0529100d883e959b22bc0f004599234e1bdfa3e95962284c800456e2849f523a3e9590a247fa00453b6d851e7d43e958a22001d004504e02824b4a3e958321b2ba Kq
private theorem wZZBGA:wZZBFQ.Runs 5 10 0 2276368 2333961:=
 bareRuns 5 0x465db114e37f83d95a2239d080046421a6908c183d959ea375b700462299499d0503d959aa348c70046031f1b9a9f83d9596a31bd70045e3abe11d9103d9592a2eee8 Kq
private theorem wZZBGB:wZZBFQ.Runs 5 10 0 2333961 2375662:=
 bareRuns 5 0x46d03528742b63d95b0a43fed0046bc702f6bb883d95ae2423d70046a8ade8930443d95aba407c1004690fb89c29a63d95a8a3e60d0046794d0e827a03d95a5a3c45a Kq
private theorem wZZBGC:wZZBFQ.Runs 5 10 0 2375662 2388603:=
 bareRuns 2 0x46f3d1b2427da3d95b524727a0046e3fcd3224763d95b3245c02 Kq
private theorem wZZBGD:SquareCover 5 10 175000000000000000 0 13 0 2 660260 2388603:=
 SquareCard.cover wZZBFR Kq ((((((wZZBFW.join wZZBFX).join wZZBFY).join wZZBFZ).join wZZBGA).join wZZBGB).join wZZBGC) Dp Kq Kq
private def wZZBFS:SquareCard:=⟨12546,5086,5086,34967,89,795117795175697508,10,10,0,0,175000000000000000,⟨1158693,[⟨1,1159200⟩,⟨1723,2419963⟩,⟨4708,5226055⟩,⟨8476,9147287⟩]⟩⟩
private theorem wZZBFT:wZZBFS.good 5 10=true:=Kq
private theorem wZZBFU:wZZBFS.Runs 5 10 0 2388603 2674576:=
 bareRuns 4 0x610584c30cdc82c94b028cf8f0060a4d13a49be844960f283658005f4e574fae3e84495ef26f353005e000e2ebe0284615e4a5b397 Kq
private theorem wZZBFV:SquareCover 5 10 175000000000000000 0 13 0 2 2388603 2674576:=
 SquareCard.cover wZZBFT Kq wZZBFU Dp Kq Kq
theorem n4W6:SquareCover 5 10 175000000000000000 0 13 0 2 660260 2674576:=
 (wZZBGD.join wZZBFV)
end
section
private def wZZBGJ:SquareCard:=⟨8213,2798,2798,23218,59,93439903682338346,10,10,0,0,175000000000000000,⟨744063,[⟨1,744570⟩,⟨948,1380496⟩,⟨2590,2898792⟩,⟨4663,5055262⟩]⟩⟩
private theorem wZZBGK:wZZBGJ.good 6 10=true:=Kq
private theorem wZZBGQ:wZZBGJ.Runs 6 10 0 792312 1834005:=
 bareRuns 5 0xb210062da5f62a0d889bfc14000aff276cd2e1c2a8d7c9ae44d000ad47c310b3dc2a8d6719880d000a9f13714f6e82b8d5497ca8c000a56be9c8c37e2d8d3d155610 Kq
private theorem wZZBGR:wZZBGJ.Runs 6 10 0 1834005 2066211:=
 bareRuns 5 0xb8f01102ea74290db41f8722000b7e9b392a0e0290dac1f00de000b6b315def01c290da29e616d000b55cf7ccb712298d9d9dafc5000b3d784fdcc50298d919ce8c4 Kq
private theorem wZZBGS:wZZBGJ.Runs 6 10 0 2066211 2191013:=
 bareRuns 5 0xbca2f388ab56280dc4a16ea4000bc07099f5028288dc6211d8c000bb6126e097d8288dc120c89b000baab01606ccc288dbba06b2c000b9d63a9e08e4290dbb1ffc9d Kq
private theorem wZZBGT:wZZBGJ.Runs 6 10 0 2191013 2268058:=
 bareRuns 5 0xbeec7d2c749c280dd6229b99000be87dcf1ee62280dd3226802000be2356f2157c280dd022346a000bdae3124589a280dcca1f839000bd287aeb754c280dc8a1b36e Kq
private theorem wZZBGU:wZZBGJ.Runs 6 10 0 2268058 2321504:=
 bareRuns 5 0xc08003b23a8e278ddba36c5f000c03ca598ddd4278dd9a3498c000bfe880463b52278dd7231e04000bf946d153056278dd4a2f27c000bf406c0ae414280dd8a2c698 Kq
private theorem wZZBGV:wZZBGJ.Runs 6 10 0 2321504 2361623:=
 bareRuns 5 0xc1b04b5232fe278de4a40916000c17d725f71ce278de323eef7000c14aa0019c74278de1a3d4d9000c106e718af36278ddfa3b206000c0c36d603486278ddda38f32 Kq
private theorem wZZBGW:wZZBGJ.Runs 6 10 0 2361623 2374996:=
 bareRuns 2 0xc21610f221d6278de7a43d53000c1e32ad8ca9e278de6242334 Kq
private theorem wZZBGX:SquareCover 6 10 175000000000000000 0 13 0 2 792312 2374996:=
 SquareCard.cover wZZBGK Kq ((((((wZZBGQ.join wZZBGR).join wZZBGS).join wZZBGT).join wZZBGU).join wZZBGV).join wZZBGW) Dp Kq Kq
private def wZZBGL:SquareCard:=⟨9260,3706,3706,26817,65,235291476489524596,10,10,0,0,175000000000000000,⟨879375,[⟨1,879882⟩,⟨1256,1801215⟩,⟨3431,3828200⟩,⟨6176,6684196⟩]⟩⟩
private theorem wZZBGM:wZZBGL.good 6 10=true:=Kq
private theorem wZZBGN:wZZBGL.Runs 6 10 0 2374996 2761054:=
 bareRuns 5 0x1c8c2ef5b31b8311054aa215d001c327d38fd4d432104ea8f576001bd7c090aa2a232103927ccee001b7b7a9d2c0b4321023269d80001b2039d8f246433101b256dd9 Kq
private theorem wZZBGO:wZZBGL.Runs 6 10 0 2761054 2852881:=
 bareRuns 2 0x1ce8799648648208f622b8810001ce879964864831106a2b4fe2 Kq
private theorem wZZBGP:SquareCover 6 10 175000000000000000 0 13 0 2 2374996 2852881:=
 SquareCard.cover wZZBGM Kq (wZZBGN.join wZZBGO) Dp Kq Kq
theorem n4W7:SquareCover 6 10 175000000000000000 0 13 0 2 792312 2852881:=
 (wZZBGX.join wZZBGP)
end
section
private def wZZBGY:SquareCard:=⟨12995,4469,4469,37977,93,616438536746745022,10,10,0,0,175000000000000000,⟨1211939,[⟨1,1212446⟩,⟨1514,2232166⟩,⟨4137,4647798⟩,⟨7448,8091477⟩]⟩⟩
private theorem wZZBGZ:wZZBGY.good 7 10=true:=Kq
private theorem wZZBHF:wZZBGY.Runs 7 10 0 924364 1929545:=
 bareRuns 5 0x481b91309127c42958c1d714800473b313586b144295709c53670046319a6eb071444155e9af9a20044d9c9c124b2445153c993ef00042fadac39619048151616ba29 Kq
private theorem wZZBHG:wZZBGY.Runs 7 10 0 1929545 2167272:=
 bareRuns 5 0x4aeedbf43f4384095cca111e7004a823f651dc8e4115c5a08577004a09e4d4ff5b44195bd1feb520049790aaba6e8e4195ab9f32a40048d42c9da0d0e4195979e5f95 Kq
private theorem wZZBHH:wZZBGY.Runs 7 10 0 2167272 2300762:=
 bareRuns 5 0x4c85ad5d74c3c3f95f0231b59004c462122837044015ef22c97b004bfe3b584f9bc4015e6a26db1004bae07e937b7c4015dd22071b004b5363259ed464095d8a1927d Kq
private theorem wZZBHI:wZZBGY.Runs 7 10 0 2300762 2388037:=
 bareRuns 5 0x4d8f1285da2503f1608a47044004d5fff0ed62463f16032433f1004d2cb411c36363f15fd23f221004cf851bf8855c3f95fda3ae44004cc11489221743f95f7236787 Kq
private theorem wZZBHJ:wZZBGY.Runs 7 10 0 2388037 2447004:=
 bareRuns 5 0x4e435263de9823f161da5569b004e25398e9e9ce3f161a253038004e02daf9773303f1616250458004de083cda28ea3f161224d878004db9ea9ad336a3f160da4a71c Kq
private theorem wZZBHK:wZZBGY.Runs 7 10 0 2447004 2485470:=
 bareRuns 5 0x4eb811f8832b83e161d25ecdd004ea26f0557cac3e161aa5d101004e8c81b0d81383e961f25b47c004e76f7d89d2fa3e961ca598d9004e5d230a2fccc3f1620a57783 Kq
private theorem wZZBHL:wZZBGY.Runs 7 10 0 2485470 2499734:=
 bareRuns 2 0x4ee3609e66e523e1622262495004ecdb7d65d8ec3e161fa608b9 Kq
private theorem wZZBHM:SquareCover 7 10 175000000000000000 0 13 0 2 924364 2499734:=
 SquareCard.cover wZZBGZ Kq ((((((wZZBHF.join wZZBHG).join wZZBHH).join wZZBHI).join wZZBHJ).join wZZBHK).join wZZBHL) Dp Kq Kq
private def wZZBHA:SquareCard:=⟨12114,4953,4953,35247,85,749167377575643229,10,10,0,0,175000000000000000,⟨1171952,[⟨1,1172458⟩,⟨1678,2416996⟩,⟨4585,5121297⟩,⟨8255,8939502⟩]⟩⟩
private theorem wZZBHB:wZZBHA.good 7 10=true:=Kq
private theorem wZZBHC:wZZBHA.Runs 7 10 0 2499734 2918373:=
 bareRuns 5 0x597560f4677e440959aac87e400583d68488f41a41958bab3a2100570399f955c2c41956c29edb50055d14ca491e0042955c28a47a0054a0e30a28eb242953d276237 Kq
private theorem wZZBHD:wZZBHA.Runs 7 10 0 2918373 3031186:=
 bareRuns 2 0x5adb698c3f7442a94482e4091005ab28584863984015b1adda07 Kq
private theorem wZZBHE:SquareCover 7 10 175000000000000000 0 13 0 2 2499734 3031186:=
 SquareCard.cover wZZBHB Kq (wZZBHC.join wZZBHD) Dp Kq Kq
theorem n4W8:SquareCover 7 10 175000000000000000 0 13 0 2 924364 3031186:=
 (wZZBHM.join wZZBHE)
end
section
private def wZZBHN:SquareCard:=⟨10760,3750,3750,32759,76,309423429510874346,10,10,0,0,175000000000000000,⟨1037880,[⟨1,1038386⟩,⟨1271,1911523⟩,⟨3472,3920852⟩,⟨6250,6809411⟩]⟩⟩
private theorem wZZBHO:wZZBHN.good 8 10=true:=Kq
private theorem wZZBHU:wZZBHN.Runs 8 10 0 1056416 1997869:=
 bareRuns 5 0x2323ca5ef260c3711ec1e7c2c0022bd2000ef88e3791dc1d6de1002240dfe11a5583811c71c26bb0021a4c3479b06e3911af9a89990020ce29d4e55ae3b919598392f Kq
private theorem wZZBHV:wZZBHN.Runs 8 10 0 1997869 2228404:=
 bareRuns 5 0x247a78d5d97f83612272200b3002444b9d089eb236121c21741f002407d647dc40c36120fa0d45f0023c64cf990636369208202759002378ee09bfc663691f81f5cba Kq
private theorem wZZBHW:wZZBHN.Runs 8 10 0 2228404 2364239:=
 bareRuns 5 0x2543bc58e0df435124324134e0025210b70a36d235123c23b82d0024fbf1ce4ba86351234a356890024d47323bc5e235923322edc00024aa9365cdd9e35922aa2801d Kq
private theorem wZZBHX:wZZBHN.Runs 8 10 0 2364239 2452582:=
 bareRuns 5 0x25c73be35591c349256a56c650025b0b2f10fe8034925225314200259a30941306a34924da4f61f002581d67e8738e35124fa4b60a002564011774fe6351249a467ed Kq
private theorem wZZBHY:wZZBHN.Runs 8 10 0 2452582 2517136:=
 bareRuns 5 0x2626aa0373dd2341262a6688f0026150cf4cbcb834125f263a2000260373dacab0434125ba60bb10025ef5c045508c341257a5d6a00025db495beaa94341253a5a18f Kq
private theorem wZZBHZ:wZZBHN.Runs 8 10 0 2517136 2568081:=
 bareRuns 5 0x2672533becb88341271a72f90002665b201ed01834126f270e650026568cc8ed5ee34126c26e6980026476a748885434126926becb0026384b058888a3412662696fe Kq
private theorem wZZBIA:wZZBHN.Runs 8 10 0 2568081 2585062:=
 bareRuns 2 0x268b9bb357b8a341276a771e500267ef67737f1e3412742750ba Kq
private theorem wZZBIB:SquareCover 8 10 175000000000000000 0 13 0 2 1056416 2585062:=
 SquareCard.cover wZZBHO Kq ((((((wZZBHU.join wZZBHV).join wZZBHW).join wZZBHX).join wZZBHY).join wZZBHZ).join wZZBIA) Dp Kq Kq
private def wZZBHP:SquareCard:=⟨14365,6056,6056,42379,103,1650910658977768094,10,10,0,0,175000000000000000,⟨1425578,[⟨1,1426084⟩,⟨2052,2954100⟩,⟨5606,6260873⟩,⟨10093,10929072⟩]⟩⟩
private theorem wZZBHQ:wZZBHP.good 8 10=true:=Kq
private theorem wZZBHR:wZZBHP.Runs 8 10 0 2585062 3036618:=
 bareRuns 5 0xbfa624796f50c4e19ea2e55c900bca979ad8c50e4e19bfacdcb200b9cf776788d824f99aeab6df700b705137b033724f99862a0d5c00b45c284ce1f64511975a8b6e3 Kq
private theorem wZZBHS:wZZBHP.Runs 8 10 0 3036618 3209491:=
 bareRuns 2 0xc4f61abb5dd0c4c9a1b30f91200c2b348a6c29404c99fbafdead Kq
private theorem wZZBHT:SquareCover 8 10 175000000000000000 0 13 0 2 2585062 3209491:=
 SquareCard.cover wZZBHQ Kq (wZZBHR.join wZZBHS) Dp Kq Kq
theorem n4W9:SquareCover 8 10 175000000000000000 0 13 0 2 1056416 3209491:=
 (wZZBIB.join wZZBHT)
end
section
private def wZZBIC:SquareCard:=⟨11582,4060,4060,36681,83,432890971817638539,10,10,0,0,175000000000000000,⟨1152606,[⟨1,1153112⟩,⟨1376,2096670⟩,⟨3758,4258388⟩,⟨6766,7385492⟩]⟩⟩
private theorem wZZBID:wZZBIC.good 9 10=true:=Kq
private theorem wZZBIJ:wZZBIC.Runs 9 10 0 1188468 2069452:=
 bareRuns 5 0x303fe54a34c963b135f9f93cb002fbf3eba36edc3b93501e9afe002f26a8d587a323c93419d7207002e61e4409225a3d932a9bf327002d5206167f9b63f930d99d24d Kq
private theorem wZZBIK:wZZBIC.Runs 9 10 0 2069452 2283923:=
 bareRuns 5 0x31f2962e9b7ae3a139a22d9920031ae4bc7218b63a138f22569b003160e9d215f3e3a1382a1c1c700310ccb1854dfe3a937b211e790030adc7d140cf43b1371a06680 Kq
private theorem wZZBIL:wZZBIC.Runs 9 10 0 2283923 2409724:=
 bareRuns 5 0x32f0d750e03d03913b5a4c4fb0032c4ca0e869f63913aea47031003295ac239e0ec3913a724155700326381ed9b92839139f23b47000322db5e932b4839939d234c11 Kq
private theorem wZZBIM:wZZBIC.Runs 9 10 0 2409724 2490703:=
 bareRuns 5 0x33951a3aa7df23893c8a6014e00337899bff35fa3893c425ca5100335c20f9aec9a3913c6a592e800333c8762d17fa3913c1a55657003319cfdb041963913bc2513b7 Kq
private theorem wZZBIN:wZZBIC.Runs 9 10 0 2490703 2549446:=
 bareRuns 5 0x340bda02390b23813d426e6c50033f580deffb823813d0a6bba00033df2c6c64a003813cd26907a0033c7d8bd6defe3893d0a6630f0033ae7672cade43893cca6322f Kq
private theorem wZZBIO:wZZBIC.Runs 9 10 0 2549446 2593628:=
 bareRuns 5 0x34656d5c862863813e227935b00345568fe3a9283813dfa774890034456701c47603813dd2755b800343234920ae563813da2730bc00341f0591eeadc3813d7270bc1 Kq
private theorem wZZBIP:wZZBIC.Runs 9 10 0 2593628 2606251:=
 bareRuns 2 0x347f12e6b1e9e3813e627c4aa0034723f5ebad123813e427ac02 Kq
private theorem wZZBIQ:SquareCover 9 10 175000000000000000 0 13 0 2 1188468 2606251:=
 SquareCard.cover wZZBID Kq ((((((wZZBIJ.join wZZBIK).join wZZBIL).join wZZBIM).join wZZBIN).join wZZBIO).join wZZBIP) Dp Kq Kq
private def wZZBIE:SquareCard:=⟨13896,5685,5685,41505,97,1369904982284863711,10,10,0,0,175000000000000000,⟨1392603,[⟨1,1393109⟩,⟨1926,2833496⟩,⟨5263,5909952⟩,⟨9475,10290916⟩]⟩⟩
private theorem wZZBIF:wZZBIE.good 9 10=true:=Kq
private theorem wZZBIG:wZZBIE.Runs 9 10 0 2606251 3034333:=
 bareRuns 5 0x9ded9f6efa6dc4998eeae4cdc009bb9e83160a364998ca2cf550009993338031c944b18be2b9e5c009771654d04f624b189a2a5240009555ec8f456a64c988ca9018f Kq
private theorem wZZBIH:wZZBIE.Runs 9 10 0 3034333 3387796:=
 bareRuns 4 0xa6b063cb61edc469947b3b19300a4a88c40d266c471930b2748a00a2672ab519b70489927310cc700a024c7e0c5a484899022fabc1 Kq
private theorem wZZBII:SquareCover 9 10 175000000000000000 0 13 0 2 2606251 3387796:=
 SquareCard.cover wZZBIF Kq (wZZBIG.join wZZBIH) Dp Kq Kq
theorem n4Xa:SquareCover 9 10 175000000000000000 0 13 0 2 1188468 3387796:=
 (wZZBIQ.join wZZBII)
end
section
private def wZZBIR:SquareCard:=⟨11669,4143,4143,37961,83,474396481721225134,10,10,0,0,175000000000000000,⟨1192287,[⟨1,1192793⟩,⟨1404,2171923⟩,⟨3836,4364127⟩,⟨6905,7553919⟩]⟩⟩
private theorem wZZBIS:wZZBIR.good 10 10=true:=Kq
private theorem wZZBIY:wZZBIR.Runs 10 10 0 1320520 2140259:=
 bareRuns 5 0x33863a0f2ff923c13a320a862003303ff65e17603c93949fbcd00032622597e1fea3c937b1e99a700319f106baace83d93671d37b6003089ac24e95ce4013521b2c07 Kq
private theorem wZZBIZ:wZZBIR.Runs 10 10 0 2140259 2349977:=
 bareRuns 5 0x354a7bbb0275e3a93d623db9800350290970a0ce3a93cb2359bc0034b4529359e183b13c5a2cbc900345c9175c6a683b13b8222dc20033f9fdf5fc9703b93af217adc Kq
private theorem wZZBJA:wZZBIR.Runs 10 10 0 2349977 2480443:=
 bareRuns 5 0x36642df3e8c143993f325d93a003635c4dde2ebe3a13f32584df00360420b3acdb03a13eba52b930035cbf925b22de3a13e324c66000358d586b244003a13d9a45544 Kq
private theorem wZZBJB:wZZBIR.Runs 10 10 0 2480443 2570636:=
 bareRuns 5 0x3726c0b2539e039140927398b0037053effd026239140426fcfa0036e06f038c95c3913fea6ba5b0036b8540ac59e03913f8a671ad00368f57c2b035c3993f9a62749 Kq
private theorem wZZBJC:wZZBIR.Runs 10 10 0 2570636 2635756:=
 bareRuns 5 0x37b3e74090d4a39141e2837eb00379c54b644b2239141aa80d860037816a052ea60391416a7dd1200376685a808ec6391412a7ac9e0037484c51f2de239140e27761c Kq
private theorem wZZBJD:wZZBIR.Runs 10 10 0 2635756 2684308:=
 bareRuns 5 0x381c85ae4dac638942628f5930038083e9b622ba38942328d0ea0037f3fb123288438942028ac420037dfbb1394a1238941d2887990037cb7ea05d25838941a2862f1 Kq
private theorem wZZBJE:wZZBIR.Runs 10 10 0 2684308 2699948:=
 bareRuns 2 0x383e5952f61f638942b2932ab00382d6e46ad690389428a9141f Kq
private theorem wZZBJF:SquareCover 10 10 175000000000000000 0 13 0 2 1320520 2699948:=
 SquareCard.cover wZZBIS Kq ((((((wZZBIY.join wZZBIZ).join wZZBJA).join wZZBJB).join wZZBJC).join wZZBJD).join wZZBJE) Dp Kq Kq
private def wZZBIT:SquareCard:=⟨11109,4672,4672,33881,78,620492221787940726,10,10,0,0,175000000000000000,⟨1145066,[⟨1,1145573⟩,⟨1583,2344105⟩,⟨4325,4864809⟩,⟨7786,8464340⟩]⟩⟩
private theorem wZZBIU:wZZBIT.good 10 10=true:=Kq
private theorem wZZBIV:wZZBIT.Runs 10 10 0 2699948 3147425:=
 bareRuns 5 0x456828b3a30803b14193006a000445be95e0b8703c140a2e8bbd004359c102fffc23c13eb2d26da00425ae4e1f10a03c93d42bc00200416dffa28c0ea3d13bf2a75a7 Kq
private theorem wZZBIW:wZZBIT.Runs 10 10 0 3147425 3566101:=
 bareRuns 5 0x49d51edbe1fdc271310366a140049daa43940ba4391478b63d5a0048b220a7aa86c391456b4a18200479573e97ead03a1448b3116b00467b4de1d4fd83b1439b18312 Kq
private theorem wZZBIX:SquareCover 10 10 175000000000000000 0 13 0 2 2699948 3566101:=
 SquareCard.cover wZZBIU Kq (wZZBIV.join wZZBIW) Dp Kq Kq
theorem n4WL:SquareCover 10 10 175000000000000000 0 13 0 2 1320520 3566101:=
 (wZZBJF.join wZZBIX)
end
section
private def wZZBJG:SquareCard:=⟨8706,3128,3128,29263,61,156341578680295209,10,10,0,0,175000000000000000,⟨915802,[⟨1,916307⟩,⟨1060,1673325⟩,⟨2896,3312847⟩,⟨5213,5720257⟩]⟩⟩
private theorem wZZBJH:wZZBJG.good 11 10=true:=Kq
private theorem wZZBJN:wZZBJG.Runs 11 10 0 1452572 2193682:=
 bareRuns 5 0x10774dce22c2a2c8eb121791100104fbc9e47bd82d8eaea095000010230cd7e60102d8e9e1f9b2b000fe7d83d2fb942e0e8d9e4b14000f9bff9c1a0e62f8e801c8f32 Kq
private theorem wZZBJO:wZZBJG.Runs 11 10 0 2193682 2389141:=
 bareRuns 5 0x10fee4203ad1c2c0edba474940010ea0005db04a2c0ed423ff310010d26234e5ffc2c0ecba37a270010b97299dd5fa2c8ec922ec8900109b116c81cb42c8ebe224247 Kq
private theorem wZZBJP:wZZBJG.Runs 11 10 0 2389141 2510711:=
 bareRuns 5 0x11529fb1d0a342b0eeba64f7600114319b3576ac2b0ee625f7650011339a87bbdc42b8ee7a59ea4001124223271dd82b8ee2254794001111e2a2ea2422b8edba4e0af Kq
private theorem wZZBJQ:wZZBJG.Runs 11 10 0 2510711 2609086:=
 bareRuns 5 0x1196daaad2aba2b0f03a7cfbd00118b6f486d3da2b0effa78fb100117e9acb3a03c2b0efb2747a40011705ebbafb542b0ef626f7950011622c7fa7e7c2b0ef126a786 Kq
private theorem wZZBJR:wZZBJG.Runs 11 10 0 2609086 2666915:=
 bareRuns 5 0x11beeee1e3e462a8f0a28b1a20011b7c3788b1a82a8f07a889230011b0997651e0c2a8f052860a50011a970db9174c2b0f0a2837d00011a0db9674f402b0f072807c7 Kq
private theorem wZZBJS:wZZBJG.Runs 11 10 0 2666915 2712528:=
 bareRuns 5 0x11de8b52de48c2a8f152963cf0011d8c9f53d1002a8f1329436a0011d3097c677bc2a8f112923040011cd49e88c8602a8f0f29029f0011c61bb20277e2a8f0ca8da21 Kq
private theorem wZZBJT:wZZBJG.Runs 11 10 0 2712528 2727041:=
 bareRuns 2 0x11e89fdcb45be2a8f18a99c800011e44d951bf402a8f17298434 Kq
private theorem wZZBJU:SquareCover 11 10 175000000000000000 0 13 0 2 1452572 2727041:=
 SquareCard.cover wZZBJH Kq ((((((wZZBJN.join wZZBJO).join wZZBJP).join wZZBJQ).join wZZBJR).join wZZBJS).join wZZBJT) Dp Kq Kq
private def wZZBJI:SquareCard:=⟨17938,7578,7578,55525,126,4384697303377113281,10,10,0,0,175000000000000000,⟨1884794,[⟨1,1885300⟩,⟨2568,3840465⟩,⟨7016,7911784⟩,⟨12630,13749713⟩]⟩⟩
private theorem wZZBJJ:wZZBJI.good 11 10=true:=Kq
private theorem wZZBJK:wZZBJI.Runs 11 10 0 2727041 3199663:=
 bareRuns 5 0x1e00bcfbb127ae5fa090b0d2ae01d84610fde727a5fa0592f400301d10153ba990e061a046adc1fc01c9d1ed9f8df3861a0122c4cdb01c328a95208db2631ff92af02a Kq
private theorem wZZBJL:wZZBJI.Runs 11 10 0 3199663 3744406:=
 bareRuns 5 0x208d457573a2ea5aa14bb92295020137e16dc95925aa11837987301f891f864362a25c20fb35d45c01f01a1b7f2fb5e5da0dd34174a01e7ebd8448dd885da0a43270f0 Kq
private theorem wZZBJM:SquareCover 11 10 175000000000000000 0 13 0 2 2727041 3744406:=
 SquareCard.cover wZZBJJ Kq (wZZBJK.join wZZBJL) Dp Kq Kq
theorem n4WM:SquareCover 11 10 175000000000000000 0 13 0 2 1452572 3744406:=
 (wZZBJU.join wZZBJM)
end
section
private def wZZBJV:SquareCard:=⟨11516,4149,4149,39842,80,495532705243746217,10,10,0,0,175000000000000000,⟨1241919,[⟨1,1242424⟩,⟨1406,2262313⟩,⟨3841,4417085⟩,⟨6915,7609961⟩]⟩⟩
private theorem wZZBJW:wZZBJV.good 12 10=true:=Kq
private theorem wZZBKD:wZZBJV.Runs 12 10 0 1584624 2239848:=
 bareRuns 5 0x3310b66583ab63b137f222d670032a31de66e03a3b937421634b0032241c260738a3c13662079fd003184b1f203bfc3c93529f55b50030a43da46b2dc3e133e9db1f8 Kq
private theorem wZZBKE:wZZBJV.Runs 12 10 0 2239848 2419132:=
 bareRuns 5 0x348ec3becae423a13ad24e9bb00344d8f733f57e3a13a32472ac003406045f004103a139823efb50033b82feb9f8d83a138c2360d500336ddec6567603b138da2d724 Kq
private theorem wZZBKF:wZZBJV.Runs 12 10 0 2419132 2531780:=
 bareRuns 5 0x357e84e30cdaa3913c3a6a1c300355396def876a3913bd2653070035256e73d0a7e3913b625fe3c0034f76ad0483a23a13bd25a83b0034c64fbd47a143a13b5a54eef Kq
private theorem wZZBKG:wZZBJV.Runs 12 10 0 2531780 2617057:=
 bareRuns 5 0x3634e049522703913df27eee0003616f484683f63913daa7b85d0035f5bf220029a3913d5a77bcc0035d143238f3be3913d027392d0035a983d95eac83913ca26f07f Kq
private theorem wZZBKH:wZZBJV.Runs 12 10 0 2617057 2673662:=
 bareRuns 5 0x36ad35432db5e3813e228cbfd003695be583c8ac3813dea8a0d800367e4c559a6903813db2875b2003666d07c30da03893df284a2200364f7fbda406e3913e3281f53 Kq
private theorem wZZBKI:wZZBJV.Runs 12 10 0 2673662 2722578:=
 bareRuns 5 0x37155a32ea3e23813f1a98b110037012a882b69c3813eea966150036ecfe747b3f03813eba9411a0036d8d5f89982c3813e8a91c1e0036c4b11544de23813e5a8f723 Kq
private theorem wZZBKJ:wZZBJV.Runs 12 10 0 2722578 2739935:=
 bareRuns 2 0x373a6591c63603813f729cede0037298d73f6dc03813f4a9b00c Kq
private theorem wZZBKK:SquareCover 12 10 175000000000000000 0 13 0 2 1584624 2739935:=
 SquareCard.cover wZZBJW Kq ((((((wZZBKD.join wZZBKE).join wZZBKF).join wZZBKG).join wZZBKH).join wZZBKI).join wZZBKJ) Dp Kq Kq
private def wZZBJX:SquareCard:=⟨11924,4866,4866,38175,81,802165055697370486,10,10,0,0,175000000000000000,⟨1276038,[⟨1,1276543⟩,⟨1649,2548416⟩,⟨4505,5124358⟩,⟨8110,8871390⟩]⟩⟩
private theorem wZZBJY:wZZBJX.good 12 10=true:=Kq
private theorem wZZBJZ:wZZBJX.Runs 12 10 0 2739935 3150136:=
 bareRuns 5 0x56b667972a31e3e157ab0113700559511efd1e4e3e155d2ec87700547add1e135bc3f15512d8564005359bb7bf233e3f15332c3c56005248b3fc45506401526ab02fb Kq
private theorem wZZBKA:wZZBJX.Runs 12 10 0 3150136 3589409:=
 bareRuns 5 0x5c95b3e2f2c8c3b95e1b6c520005b6145eb92f483b95c3b568e0005a2ab6a1574503c15aeb4049f005900c21f21d263c959ab2b1a00057d8de97df1723d958f315c34 Kq
private theorem wZZBKB:wZZBJX.Runs 12 10 0 3589409 3922711:=
 bareRuns 4 0x60dc99433f56e2994c13bdb160060525aa779e4a3996143b0d48005f0b7429784743995f5399903005dd187a945dbe3a95ec3831ca Kq
private theorem wZZBKC:SquareCover 12 10 175000000000000000 0 13 0 2 2739935 3922711:=
 SquareCard.cover wZZBJY Kq ((wZZBJZ.join wZZBKA).join wZZBKB) Dp Kq Kq
theorem n4WN:SquareCover 12 10 175000000000000000 0 13 0 2 1584624 3922711:=
 (wZZBKK.join wZZBKC)
end
section
private def wZZBKL:SquareCard:=⟨12338,4515,4515,44044,87,698832020737570269,10,10,0,0,175000000000000000,⟨1369991,[⟨1,1370496⟩,⟨1530,2486022⟩,⟨4180,4819971⟩,⟨7525,8293668⟩]⟩⟩
private theorem wZZBKM:wZZBKL.good 13 10=true:=Kq
private theorem wZZBKT:wZZBKL.Runs 13 10 0 1716676 2323970:=
 bareRuns 5 0x464719058f9983f14fe2376010045bc52953ba704014fa22bb44004513fb58715544094eba1da1c00444679d3d51ce4194de20c59900431b3f6b422ae4294c39f3234 Kq
private theorem wZZBKU:wZZBKL.Runs 13 10 0 2323970 2511670:=
 bareRuns 5 0x486cd42a9bf163e1532a653350048114c47874203e1527a5d8a00047ba22db38bce3f152b25639700474e8121288143f151e24d5000046d2b4328c6483f150f243079 Kq
private theorem wZZBKV:wZZBKL.Runs 13 10 0 2511670 2644329:=
 bareRuns 5 0x49f2ae12a197a3e15612859680049b7964331c2a3e155a280b6600496ffa22876223e1551a7acad0049205f8b8e6703e15482742ce0048c89522e81c83e153da6cdcb Kq
private theorem wZZBKW:wZZBKL.Runs 13 10 0 2644329 2743165:=
 bareRuns 5 0x4b12fb3221f823d157429db7c004adbb38e7b6a03d156da991de004aa47fa8fa99a3d1567294841004a6922cf867423d156028f8fa004a2ddcef63f2a3d155928a9b3 Kq
private theorem wZZBKX:wZZBKL.Runs 13 10 0 2743165 2815720:=
 bareRuns 5 0x4be82f424e85e3c95852af6e7004bc61a6a857ea3d15892ac950004b9fa708a16863d1584aa9659004b74f8f9ae6f23d157faa5db9004b4613be1897a3d157a2a1f6f Kq
private theorem wZZBKY:wZZBKL.Runs 13 10 0 2815720 2874739:=
 bareRuns 5 0x4c945ba23134c3c15912bdd72004c71dd6ff29663c158d2baf65004c4f66b19b3683c15892b8159004c2cf769348123c15852b534c004c0a8f98c4a243c15812b253f Kq
private theorem wZZBKZ:wZZBKL.Runs 13 10 0 2874739 2898317:=
 bareRuns 2 0x4cd96e5a2e3d03c15992c398c004cb6e1464a65a3c15952c0b7f Kq
private theorem wZZBLA:SquareCover 13 10 175000000000000000 0 13 0 2 1716676 2898317:=
 SquareCard.cover wZZBKM Kq ((((((wZZBKT.join wZZBKU).join wZZBKV).join wZZBKW).join wZZBKX).join wZZBKY).join wZZBKZ) Dp Kq Kq
private def wZZBKN:SquareCard:=⟨12250,5111,5111,43568,83,992200716218841491,10,10,0,0,175000000000000000,⟨1404538,[⟨1,1405043⟩,⟨1732,2785616⟩,⟨4732,5441563⟩,⟨8518,9374139⟩]⟩⟩
private theorem wZZBKO:wZZBKN.good 13 10=true:=Kq
private theorem wZZBKP:wZZBKN.Runs 13 10 0 2898317 3352561:=
 bareRuns 5 0x68338d1cf1faa3f9655b327f00066acf018a0cea40163c31ada80065346ea7a2b7c409623b043e90063bab723fc2a0409601aed79500625efdf77e9be4195f32d8623 Kq
private theorem wZZBKQ:wZZBKN.Runs 13 10 0 3352561 3876324:=
 bareRuns 5 0x7073699bc27de3c16c4bb25e3006eba2f4d311c03d16b4b97789006d0a0e176ad2c3d169037da2a006b65106fd305e3e16803640330069c2d19598a3c3e165c34af03 Kq
private theorem wZZBKR:wZZBKN.Runs 13 10 0 3876324 4101016:=
 bareRuns 2 0x7401adafb4c243b16f9be9397007232864bc41c03b16d3bcd700 Kq
private theorem wZZBKS:SquareCover 13 10 175000000000000000 0 13 0 2 2898317 4101016:=
 SquareCard.cover wZZBKO Kq ((wZZBKP.join wZZBKQ).join wZZBKR) Dp Kq Kq
theorem n4WO:SquareCover 13 10 175000000000000000 0 13 0 2 1716676 4101016:=
 (wZZBLA.join wZZBKS)
end
section
private def wZZBO:SquareCard:=⟨11066,4107,4107,39917,93,458600643540493014,10,10,0,0,175000000000000000,⟨1266485,[⟨1,1266989⟩,⟨664,1650356⟩,⟨1813,2279816⟩,⟨3264,3773140⟩,⟨4953,5525363⟩,⟨6845,7492779⟩]⟩⟩
private theorem wZZBP:wZZBO.good 14 10=true:=Kq
private theorem wZZBV:wZZBO.Runs 14 10 0 1848728 2498077:=
 bareRuns 5 0x30105179023e2391312a61e1c002f9e7669f42cc391300253e04002f19ee0d2cd903992f1243624002e8073e4ec7623a92e4a30264002db1b5e23608a3b92ce2164d1 Kq
private theorem wZZBW:wZZBO.Runs 14 10 0 2498077 2723092:=
 bareRuns 5 0x31c9f1991641637133c298d1300317d9450a4ff8379337a8f48400312f2d4ab236c381332a8587f0030d7a60b9ae66381324a7abe900307717700bfbe38131526ecd6 Kq
private theorem wZZBX:wZZBO.Runs 14 10 0 2723092 2890912:=
 bareRuns 5 0x3314f0a464d563693682c1c9f0032d82a13dbf3236935eaba45000329b8655553ba37135d2b2b3600325bd744c8e5a3713532aadb7003215f6b42eb963713482a23ab Kq
private theorem wZZBY:wZZBO.Runs 14 10 0 2890912 3029503:=
 bareRuns 5 0x34259746d8f10359381ae39fe0033f4e9f109740361382add88c0033c115ad65e8c36137aad724f00338a1f28f21043613722d05ad0033500b605f1e83613692c92a9 Kq
private theorem wZZBZ:wZZBO.Runs 14 10 0 3029503 3146568:=
 bareRuns 5 0x350c47ad35b4035139c3003470034e18d3f74b8c351395afaea70034b4dcc24870a359397af55c1003487329929070359390aefb770034565a2dc8e123593892e9abb Kq
private theorem wZZBBA:wZZBO.Runs 14 10 0 3146568 3247338:=
 bareRuns 5 0x35d24de039c183493b1318ce90035aa979f8f1503493ab313e0f003582ef0cc61503493a530ef3600355b542edadf834939f30a05c003533c70cb7da83513a2305164 Kq
private theorem wZZBBB:wZZBO.Runs 14 10 0 3247338 3287709:=
 bareRuns 2 0x3621e34eeb1003493bd322a9c0035fa11c7b84483493b731dbc2 Kq
private theorem wZZBBC:SquareCover 14 10 175000000000000000 0 13 0 2 1848728 3287709:=
 SquareCard.cover wZZBP Kq ((((((wZZBV.join wZZBW).join wZZBX).join wZZBY).join wZZBZ).join wZZBBA).join wZZBBB) Dp Kq Kq
private def wZZBQ:SquareCard:=⟨14310,6547,6547,40542,100,2374312410942658346,10,10,0,0,175000000000000000,⟨1535691,[⟨1,1536197⟩,⟨2218,3283783⟩,⟨6061,6817031⟩,⟨10911,11861135⟩]⟩⟩
private theorem wZZBR:wZZBQ.good 14 10=true:=Kq
private theorem wZZBS:wZZBQ.Runs 14 10 0 3287709 4026077:=
 bareRuns 5 0x1034ad6e101d9c491b153d6edc00fcf133a267e524a9aefbad47400f6f906473a0724c1acbb861d800f17e15eb55d824d9aaab6221f00ec6235749827e4e9a82340b58 Kq
private theorem wZZBT:wZZBQ.Runs 14 10 0 4026077 4279321:=
 bareRuns 2 0x10cc250c73b87a471b4d414c18010a00255865a24479b3bc02eb3 Kq
private theorem wZZBU:SquareCover 14 10 175000000000000000 0 13 0 2 3287709 4279321:=
 SquareCard.cover wZZBR Kq (wZZBS.join wZZBT) Dp Kq Kq
theorem n4WP:SquareCover 14 10 175000000000000000 0 13 0 2 1848728 4279321:=
 (wZZBBC.join wZZBU)
end
section
private def wZZBBD:SquareCard:=⟨9644,3647,3647,34844,80,287074701766953550,10,10,0,0,175000000000000000,⟨1146802,[⟨1,1147306⟩,⟨589,1486282⟩,⟨1610,2052165⟩,⟨2898,3375365⟩,⟨4398,4930501⟩,⟨6078,6676932⟩]⟩⟩
private theorem wZZBBE:wZZBBD.good 15 10=true:=Kq
private theorem wZZBBJ:wZZBBD.Runs 15 10 0 1980780 2555281:=
 bareRuns 5 0x1d0342cb44b9c3190aca6fd90001cbf026be09a63290aaa61afd001c70f0be528f4329098251e56001c108963495e433908e23de2f001b9a47448207c341077a25a83 Kq
private theorem wZZBBK:wZZBBD.Runs 15 10 0 2555281 2793957:=
 bareRuns 5 0x1e20bcbc9f3c83090dfaaa1e4001ded9b5b3805e3110dba9f98a001db9b3c1dcc4a3110cfa950b1001d81aa9387b4a3190ca289880001d458bf391d043190bc27d57b Kq
private theorem wZZBBL:wZZBBD.Runs 15 10 0 2793957 2990513:=
 bareRuns 5 0x1f0bf3546a2fa30110d2da1b0001edfba65bcab83011032d1214001eb16be669fba3010f8ac7b4a001e810cb5a084a3010edabdd52001e50d247eecfe3090eaab3e3f Kq
private theorem wZZBBM:wZZBBD.Runs 15 10 0 2990513 3167058:=
 bareRuns 5 0x1fdeb875bd0362f112b305351001fb84ec7cbeda2f1122afd6ae001f8d7a00b84422f11192f4b61001f62c08cc33ee2f110faec014001f36111588af42f1105ae2d72 Kq
private theorem wZZBBN:wZZBBD.Runs 15 10 0 3167058 3316687:=
 bareRuns 5 0x209177a1097a82e1140329bce00206f0e9ef51362e1138b22b7700204ba3458b1aa2e913a31b72400202741d61a0ce2e9132314096002002f38c166522e912a30ca08 Kq
private theorem wZZBBO:wZZBBD.Runs 15 10 0 3316687 3463712:=
 bareRuns 5 0x2140d4f5570b42d915cb4da1f00211bc3a0c03c42d9154b460fd0020f91787d21a02d914d33ef6e0020d67c21d686a2d9145b37ddf0020b3f17b6cee22e1147b30c25 Kq
private theorem wZZBBP:wZZBBD.Runs 15 10 0 3463712 3519917:=
 bareRuns 2 0x218486e4a9f942d916b35b5ac002163d0e9ae5da2d9164354baf Kq
private theorem wZZBBQ:SquareCover 15 10 175000000000000000 0 13 0 2 1980780 3519917:=
 SquareCard.cover wZZBBE Kq ((((((wZZBBJ.join wZZBBK).join wZZBBL).join wZZBBM).join wZZBBN).join wZZBBO).join wZZBBP) Dp Kq Kq
private def wZZBBF:SquareCard:=⟨19580,9506,9506,51061,140,10064771487325730697,10,10,0,0,175000000000000000,⟨2125213,[⟨1,2125718⟩,⟨3221,4685999⟩,⟨8800,9853840⟩,⟨15843,17180271⟩]⟩⟩
private theorem wZZBBG:wZZBBF.good 15 10=true:=Kq
private theorem wZZBBH:wZZBBF.Runs 15 10 0 3519917 4457626:=
 bareRuns 5 0x446a7eaa32b35e63a5f5440499042bd8e3147c5a465a5c2c153ac0409cd2ccdc9aa467a570bde96c03eb3cea4cfdf8e69a5273ad80303d012222aa67fe6ba4e6b81dbc Kq
private theorem wZZBBI:SquareCover 15 10 175000000000000000 0 13 0 2 3519917 4457626:=
 SquareCard.cover wZZBBG Kq wZZBBH Dp Kq Kq
theorem n4WQ:SquareCover 15 10 175000000000000000 0 13 0 2 1980780 4457626:=
 (wZZBBQ.join wZZBBI)
end
section
private def wZZBBR:SquareCard:=⟨11598,4393,4393,41945,95,620437899925968810,10,10,0,0,175000000000000000,⟨1424896,[⟨1,1425400⟩,⟨710,1832414⟩,⟨1939,2510798⟩,⟨3491,4101624⟩,⟨5297,5972479⟩,⟨7321,8075701⟩]⟩⟩
private theorem wZZBBS:wZZBBR.good 16 10=true:=Kq
private theorem wZZBBY:wZZBBR.Runs 16 10 0 2112832 2587646:=
 bareRuns 5 0x3d34869ae17b23c141ea77bfd003cbdb9cfb11923c140ea6c3ca003c3c6e6788a303d140b25f7da003bad5a6c0b41e3d13f7a51b02003ae1154540ecc3e13e8a3d8f9 Kq
private theorem wZZBBZ:wZZBBR.Runs 16 10 0 2587646 2784561:=
 bareRuns 5 0x3f21bd2b8905a3a9449aa7d30003ec2b5f9af7623a943d29e99f003e62cfb8476843b1438295369003e00f6b2c0ffe3b142b28bb3b003d9f6975d513c3b9425a822fd Kq
private theorem wZZBCA:wZZBBR.Runs 16 10 0 2784561 2953263:=
 bareRuns 5 0x40c8c82cb5bb6399470ad102e004073b7d692730399465ac8c1500401edd63d5a1c39945aac07fd003fcd7a08140123a14582b8856003f7967e43bcd23a94552b04f2 Kq
private theorem wZZBCB:wZZBBR.Runs 16 10 0 2953263 3101295:=
 bareRuns 5 0x423bf79df44a638948f2f526e0041f15dcf33ee4389485aede580041a6ebffd061e38947c2e6a4300416017ae7e2fc3994842dfa590041164b7cfc84c39947aad8844 Kq
private theorem wZZBCC:wZZBBR.Runs 16 10 0 3101295 3239603:=
 bareRuns 5 0x439783654d2463814b2316eb20043541d6ed22ca3814a9b105ea004310d71c0645e3894aa309c5a0042cdb07fd6ab03894a1b0347c004286b9530ec78389498afc683 Kq
private theorem wZZBCD:wZZBBR.Runs 16 10 0 3239603 3371094:=
 bareRuns 5 0x44e14aaab64263714c8b370550044a0fbf0ce4a23794ca330bcd004460c923fe67e3794c232a84d00441cb1d66292c3794b9b23e940043d8ba36274b03794b131d4dc Kq
private theorem wZZBCE:wZZBBR.Runs 16 10 0 3371094 3422497:=
 bareRuns 2 0x45623ba1d5f4e3714d8b43920004521b540c530a3714d0b3d4ba Kq
private theorem wZZBCF:SquareCover 16 10 175000000000000000 0 13 0 2 2112832 3422497:=
 SquareCard.cover wZZBBS Kq ((((((wZZBBY.join wZZBBZ).join wZZBCA).join wZZBCB).join wZZBCC).join wZZBCD).join wZZBCE) Dp Kq Kq
private def wZZBBT:SquareCard:=⟨10516,4844,4844,28974,72,750212614598028000,10,10,0,0,175000000000000000,⟨1194679,[⟨1,1195184⟩,⟨1641,2526729⟩,⟨4484,5095416⟩,⟨8073,8826012⟩]⟩⟩
private theorem wZZBBU:wZZBBT.good 16 10=true:=Kq
private theorem wZZBBV:wZZBBT.Runs 16 10 0 3422497 4206019:=
 bareRuns 5 0x4eb315155ad8235140f402dc2004cacf04c844763613ef3d6406004ac7c569e543e3693c63acc4c00490dea7c9ba3c3813b53866500047759b0c305d839139bb63330 Kq
private theorem wZZBBW:wZZBBT.Runs 16 10 0 4206019 4635931:=
 bareRuns 3 0x5353b482495922412d246bd1a0053232a3174ce2331453464a7b0050db84cecc23e341430c32696 Kq
private theorem wZZBBX:SquareCover 16 10 175000000000000000 0 13 0 2 3422497 4635931:=
 SquareCard.cover wZZBBU Kq (wZZBBV.join wZZBBW) Dp Kq Kq
theorem n4WR:SquareCover 16 10 175000000000000000 0 13 0 2 2112832 4635931:=
 (wZZBCF.join wZZBBX)
end
section
private def wZZBCG:SquareCard:=⟨11242,4328,4328,40738,93,588769688991471157,10,10,0,0,175000000000000000,⟨1429622,[⟨1,1430126⟩,⟨699,1829744⟩,⟨1910,2496463⟩,⟨3439,4061452⟩,⟨5219,5904406⟩,⟨7213,7975942⟩]⟩⟩
private theorem wZZBCH:wZZBCG.good 17 10=true:=Kq
private theorem wZZBCN:wZZBCG.Runs 17 10 0 2244884 2496205:=
 bareRuns 5 0x36f1dd80fe2ba3b136e2616cc00369b45b02190a3b9368a58430003631f353d4a223c136024d1770035b6a37e665ea3c134e24023e00357c9a4b1ba583c934c22b5cb Kq
private theorem wZZBCO:wZZBCG.Runs 17 10 0 2496205 2707984:=
 bareRuns 5 0x38da89de96bf039939da9520f0038775c7d63e643a139728a8b7003822c26a968943a9392a819d90037c05e54fb2d43a9384a77494003757528af95223a9375a6c380 Kq
private theorem wZZBCP:wZZBCG.Runs 17 10 0 2707984 2912711:=
 bareRuns 5 0x3ab408afef4f83893cfac71c6003a525bdf4a5a63893c22bccd00039f874239589c3993c5ab32680039a264c3097863993b9aaa24d003941de478e63a3993ac2a002f Kq
private theorem wZZBCQ:wZZBCG.Runs 17 10 0 2912711 3108831:=
 bareRuns 5 0x3c79d972cd2a83793fcaf6fde003c1d85f9efcea3793f02ed466003bc1ba9e120323793e3ae38ed003b6da86fd16b63893e92da95f003b12875aadf123893dcad10a1 Kq
private theorem wZZBCR:wZZBCG.Runs 17 10 0 3108831 3300735:=
 bareRuns 5 0x3e36081ed1d82369426325d7e003ddbc283be37a36941a31c587003d81ba60e0c3236940e312d90003d2bd96349de4379414b09a5e003cd66ffe13b92379409300b56 Kq
private theorem wZZBCS:wZZBCG.Runs 17 10 0 3300735 3481587:=
 bareRuns 5 0x3fd8a382a099635944a351ff2003f84729b474e635943f349210003f3074efcb8d835943434042f003edfef99ab13836943cb37a6d003e8cc451a3c18369431b2ef20 Kq
private theorem wZZBCT:wZZBCG.Runs 17 10 0 3481587 3552578:=
 bareRuns 2 0x407dc4ec337d235945fb6354100402d077a4b54e35945535add3 Kq
private theorem wZZBCU:SquareCover 17 10 175000000000000000 0 13 0 2 2244884 3552578:=
 SquareCard.cover wZZBCH Kq ((((((wZZBCN.join wZZBCO).join wZZBCP).join wZZBCQ).join wZZBCR).join wZZBCS).join wZZBCT) Dp Kq Kq
private def wZZBCI:SquareCard:=⟨17241,8135,8135,45438,117,5961727327414725869,10,10,0,0,175000000000000000,⟨1990167,[⟨1,1990672⟩,⟨2757,4267002⟩,⟨7531,8570033⟩,⟨13558,14834332⟩]⟩⟩
private theorem wZZBCJ:wZZBCI.good 17 10=true:=Kq
private theorem wZZBCK:wZZBCI.Runs 17 10 0 3552578 4496420:=
 bareRuns 5 0x26effd5a76a5f856a163449c23025bcce33e738fe582119c12ced024a2fd51dd212459a0d5be05960239fd5103f17285b2096bb1ec6022b65b96636c285ca05e38809b Kq
private theorem wZZBCL:wZZBCI.Runs 17 10 0 4496420 4814236:=
 bareRuns 2 0x289effa27c2b7253219f49759b0283863306ea20c5521b04846b6 Kq
private theorem wZZBCM:SquareCover 17 10 175000000000000000 0 13 0 2 3552578 4814236:=
 SquareCard.cover wZZBCJ Kq (wZZBCK.join wZZBCL) Dp Kq Kq
theorem n4WS:SquareCover 17 10 175000000000000000 0 13 0 2 2244884 4814236:=
 (wZZBCU.join wZZBCM)
end
section
private def wZZBCV:SquareCard:=⟨10598,4141,4141,38091,95,490526778077352631,10,10,0,0,175000000000000000,⟨1385627,[⟨1,1386130⟩,⟨514,1671340⟩,⟨1403,2006876⟩,⟨2526,3080005⟩,⟨3833,4427928⟩,⟨5298,5947120⟩,⟨6901,7613042⟩]⟩⟩
private theorem wZZBCW:wZZBCV.good 18 10=true:=Kq
private theorem wZZBDH:wZZBCV.Runs 18 10 0 2376936 2388251:=
 bareRuns 5 0x2c62e8dedc690391258a4711a002c62e8dedc690391258a47119002c62e8dedc690391258a47118002c62e8dedc690391258a47117002c62e8dedc690391258a47116 Kq
private theorem wZZBDM:wZZBCV.Runs 18 10 0 2388251 2388256:=
 bareRuns 5 0x2c62e8dedc690391258a4711f002c62e8dedc690391258a4711e002c62e8dedc690391258a4711d002c62e8dedc690391258a4711c002c62e8dedc690391258a4711b Kq
private theorem wZZBDN:wZZBCV.Runs 18 10 0 2388256 2388261:=
 bareRuns 5 0x2c62e8dedc690391258a47124002c62e8dedc690391258a47123002c62e8dedc690391258a47122002c62e8dedc690391258a47121002c62e8dedc690391258a47120 Kq
private theorem wZZBDO:wZZBCV.Runs 18 10 0 2388261 2388266:=
 bareRuns 5 0x2c62e8dedc690391258a47129002c62e8dedc690391258a47128002c62e8dedc690391258a47127002c62e8dedc690391258a47126002c62e8dedc690391258a47125 Kq
private theorem wZZBDP:wZZBCV.Runs 18 10 0 2388266 2388271:=
 bareRuns 5 0x2c62e8dedc690391258a4712e002c62e8dedc690391258a4712d002c62e8dedc690391258a4712c002c62e8dedc690391258a4712b002c62e8dedc690391258a4712a Kq
private theorem wZZBDQ:wZZBCV.Runs 18 10 0 2388271 2388276:=
 bareRuns 5 0x2c62e8dedc690391258a47133002c62e8dedc690391258a47132002c62e8dedc690391258a47131002c62e8dedc690391258a47130002c62e8dedc690391258a4712f Kq
private theorem wZZBDR:wZZBCV.Runs 18 10 0 2388276 2388278:=
 bareRuns 2 0x2c62e8dedc690391258a47135002c62e8dedc690391258a47134 Kq
private theorem wZZBDS:SquareCover 18 10 175000000000000000 0 13 0 2 2376936 2388278:=
 SquareCard.cover wZZBCW Kq ((((((wZZBDH.join wZZBDM).join wZZBDN).join wZZBDO).join wZZBDP).join wZZBDQ).join wZZBDR) Dp Kq Kq
private def wZZBCX:SquareCard:=⟨16701,6527,6527,59917,158,3000530673815596706,10,10,0,0,175000000000000000,⟨2181680,[⟨1,2182183⟩,⟨647,2534574⟩,⟨1769,2848063⟩,⟨3184,3997710⟩,⟨4832,5689669⟩,⟨6678,7599968⟩,⟨8699,9697923⟩,⟨10878,11963252⟩]⟩⟩
private theorem wZZBCY:wZZBCX.good 18 10=true:=Kq
private theorem wZZBCZ:wZZBCX.Runs 18 10 0 2388278 2757112:=
 bareRuns 5 0x11fa261d8734da569d4baa11f7011cacf870ee0c0569d2c2915c8011a1d53d27d162581d2728391a011709969634d72589d0d2732c40113812a2ed2540599cf4a603a8 Kq
private theorem wZZBDA:wZZBCX.Runs 18 10 0 2757112 3055703:=
 bareRuns 5 0x12d4a9ebbc8ba2539da92ea056012aaefe3909612551da7adbf890127f14f8e7defa551d8b2cd75e01251395b769cc2551d6d2be2fb012277ac80d5296569d69ab0224 Kq
private theorem wZZBDB:wZZBCX.Runs 18 10 0 3055703 3349842:=
 bareRuns 5 0x13ac62f31753ac521e17331d51013815e5672942c521dfc32395f01355c0dc84980a521de0b151340132c14d48ad35a539de13070ac013010370a92a0e539dc5af8ca6 Kq
private theorem wZZBDC:wZZBCX.Runs 18 10 0 3349842 3636504:=
 bareRuns 5 0x147e17506e8e104f9e68377d1701452d74357751e4f9e4db6965f014296087d432ac509e4835b853013ffb83f7408ce511e3834da1c013d52c2ac987ac511e1db3f7a4 Kq
private theorem wZZBDD:wZZBCX.Runs 18 10 0 3636504 3903013:=
 bareRuns 5 0x15431d83931d5e4f1ed4bb8e2401520e65fd4f8504f1ec03ada8a014fb74f61baa044f1ea9ba156a014d3a54e3f1cb04f9e9c3941d1014aa531358cde84f9e83386829 Kq
private theorem wZZBDE:wZZBCX.Runs 18 10 0 3903013 4061132:=
 bareRuns 5 0x15b9823a6726ac4f1f1b3df7cb015a8a5b65e323e4f1f113da02f0159471756b39204f1f053d370d0157ce9a00b70a64f1ef73cbc65015621316c5fb3e4f1ee73c3038 Kq
private theorem wZZBDF:wZZBCX.Runs 18 10 0 4061132 4095896:=
 bareRuns 2 0x15d3b01e1f140a4f1f2abe7f97015c7dbc2d0d5284f1f23be4243 Kq
private theorem wZZBDG:SquareCover 18 10 175000000000000000 0 13 0 2 2388278 4095896:=
 SquareCard.cover wZZBCY Kq ((((((wZZBCZ.join wZZBDA).join wZZBDB).join wZZBDC).join wZZBDD).join wZZBDE).join wZZBDF) Dp Kq Kq
private def wZZBDI:SquareCard:=⟨10814,5407,5407,26062,71,1118971988597568890,10,10,0,0,175000000000000000,⟨1252767,[⟨1,1253272⟩,⟨1832,2818680⟩,⟨5005,5686716⟩,⟨9011,9850884⟩]⟩⟩
private theorem wZZBDJ:wZZBDI.good 18 10=true:=Kq
private theorem wZZBDK:wZZBDI.Runs 18 10 0 4095896 4992541:=
 bareRuns 4 0x749534fede67234955a4c2e1c00732c8d4d3bc823615674abae3006eb3637680b54381541463ad9006a8f48fcd8f943894f8c225a6 Kq
private theorem wZZBDL:SquareCover 18 10 175000000000000000 0 13 0 2 4095896 4992541:=
 SquareCard.cover wZZBDJ Kq wZZBDK Dp Kq Kq
theorem n4WT:SquareCover 18 10 175000000000000000 0 13 0 2 2376936 4992541:=
 ((wZZBDS.join wZZBDG).join wZZBDL)
end
section
private def wZZBDT:SquareCard:=⟨12955,5080,5080,45939,132,1108639662795062848,10,10,0,0,175000000000000000,⟨1736954,[⟨1,1737457⟩,⟨139,1808449⟩,⟨380,1808449⟩,⟨684,1882494⟩,⟨1039,2044994⟩,⟨1436,2285701⟩,⟨1870,2600260⟩,⟨2338,2980388⟩,⟨2838,3464979⟩,⟨3367,4008540⟩,⟨3922,4581091⟩,⟨4503,5182023⟩,⟨5109,5809924⟩,⟨5738,6462468⟩,⟨6389,7138446⟩,⟨7061,7836697⟩,⟨7754,8557134⟩,⟨8466,9297614⟩]⟩⟩
private theorem wZZBDU:wZZBDT.good 19 10=true:=Kq
private theorem wZZBEA:wZZBDT.Runs 19 10 0 2508988 2708401:=
 bareRuns 5 0x67fafba4cfe3e4396ad2953b000674d047920c0a43969da8b4ed0066e2ad06f56b443969428539e0066b060e9d3e3e44969ea8255f006640c7911c60a449694a7c06e Kq
private theorem wZZBEB:wZZBDT.Runs 19 10 0 2708401 2960907:=
 bareRuns 5 0x6c337c8f7b1c24216f42d2e0a006b3b737dcd1f24216deac4cda006a4b48bd592644316d9ab6e9200698f4f9b89d744316c92ac4500068c5b9275e1324396bf2a0c0e Kq
private theorem wZZBEC:wZZBDT.Runs 19 10 0 2960907 3136530:=
 bareRuns 5 0x6f2dd38be9566421735afdc11006edbe0af6aa6442172eaf92c0006e6cd8025d8544217252f2f40006dd53e41bd2da4217182ea718006d15651cb2036421707adfa47 Kq
private theorem wZZBED:wZZBDT.Runs 19 10 0 3136530 3172728:=
 bareRuns 5 0x6fcc30f8cdf28421743306977006fc07231fa496421742305efd006faed5245597c421740b04f47006f917d04bf5be42173e303518006f686e46a8a4442173ab01070 Kq
private theorem wZZBEE:wZZBDT.Runs 19 10 0 3172728 3178090:=
 bareRuns 3 0x6fe3b04db0b14421745307e69006fddd03f92c3c421744b0792c006fd7f057626a24217443073f0 Kq
private theorem wZZBEF:SquareCover 19 10 175000000000000000 0 13 0 2 2508988 3178090:=
 SquareCard.cover wZZBDU Kq ((((wZZBEA.join wZZBEB).join wZZBEC).join wZZBED).join wZZBEE) Dp Kq Kq
private def wZZBEG:SquareCard:=⟨11839,5121,5121,36759,79,1123074960121894254,10,10,0,0,175000000000000000,⟨1532790,[⟨1,1533294⟩,⟨1735,3031803⟩,⟨4741,5584446⟩,⟨8535,9518421⟩]⟩⟩
private theorem wZZBEH:wZZBEG.good 19 10=true:=Kq
private theorem wZZBDV:wZZBEG.Runs 19 10 0 3178090 3594423:=
 bareRuns 5 0x65778fe53fcbc3d15e036d8b60063df7fbb218463d15bc354100006272f6e73fbd43e95b833cbe100612ce1380d7043e959ab285bd00600f1c44cf5663e9580b1664b Kq
private theorem wZZBDW:wZZBEG.Runs 19 10 0 3594423 4239958:=
 bareRuns 5 0x6f3675d0aa08039165ec0b255006d0d6e66ad9ea3a1647be824a006afd7de9a34de3b16313c6aec00690553a133d3c3b16063a73910067306754ddf9c3c15f2b898c1 Kq
private theorem wZZBDX:wZZBEG.Runs 19 10 0 4239958 5021314:=
 bareRuns 5 0x7b0c58c88e10e3596f74c9e810078899a1fec7ea3696e04a1354007615e7ae4ce363716bbc79ccc0073b3f0922d39037168b453c2400716de7ffc764a38167542f009 Kq
private theorem wZZBDY:wZZBEG.Runs 19 10 0 5021314 5170846:=
 bareRuns 1 0x7d5342c2fd4c8349707cee69d Kq
private theorem wZZBDZ:SquareCover 19 10 175000000000000000 0 13 0 2 3178090 5170846:=
 SquareCard.cover wZZBEH Kq (((wZZBDV.join wZZBDW).join wZZBDX).join wZZBDY) Dp Kq Kq
theorem n4WU:SquareCover 19 10 175000000000000000 0 13 0 2 2508988 5170846:=
 (wZZBEF.join wZZBDZ)
end
section
private def wZZBEI:SquareCard:=⟨10203,4438,4438,31633,105,669257350099408323,10,10,0,0,175000000000000000,⟨1551327,[⟨1,1551829⟩,⟨56,1579721⟩,⟨153,1579721⟩,⟨276,1590091⟩,⟨418,1620072⟩,⟨578,1669105⟩,⟨753,1739696⟩,⟨942,1833575⟩,⟨1143,1950658⟩,⟨1356,2090882⟩,⟨1580,2252918⟩,⟨1814,2434925⟩,⟨2057,2668360⟩,⟨2311,2925704⟩,⟨2573,3192683⟩,⟨2843,3468992⟩,⟨3122,3755440⟩,⟨3409,4050844⟩,⟨3704,4355084⟩,⟨4006,4667034⟩,⟨4315,4986618⟩,⟨4632,5314816⟩,⟨4955,5649509⟩,⟨5285,5991697⟩,⟨5621,6340313⟩,⟨5964,6696369⟩,⟨6313,7058806⟩,⟨6668,7427608⟩,⟨7029,7802760⟩,⟨7396,8184250⟩]⟩⟩
private theorem wZZBEJ:wZZBEI.good 26 10=true:=Kq
private theorem wZZBEL:wZZBEI.Runs 26 10 0 3433352 3812880:=
 bareRuns 5 0x3a77f47aa0790349317ba2e0f003a4e9d5db4a7434931239e5c80039f0dcd15f86a349305b941830039327bf577b2c3492ec37f26600380a3a3424bec3492c435e4bd Kq
private theorem wZZBEM:wZZBEI.Runs 26 10 0 3812880 3826337:=
 bareRuns 3 0x3a960e0f4313434931bba62a0003a924a75503c434931b3a5c0e003a8ac39a025f434931a3a4eea Kq
private theorem wZZBEN:SquareCover 26 10 175000000000000000 0 13 0 2 3433352 3826337:=
 SquareCard.cover wZZBEJ Kq (wZZBEL.join wZZBEM) Dp Kq Kq
private def wZZBEO:SquareCard:=⟨7530,3476,3476,21736,49,267691800356607858,10,10,0,0,175000000000000000,⟨1129293,[⟨1,1129795⟩,⟨1178,2295215⟩,⟨3218,3924745⟩,⟨5793,6586391⟩]⟩⟩
private theorem wZZBEP:wZZBEO.good 26 10=true:=Kq
private theorem wZZBEQ:wZZBEO.Runs 26 10 0 3826337 4736501:=
 bareRuns 5 0x16516e3d09b78240e994845f40015a14e0972d3c248e7644b6a2001501f6371daba258e62417463001473de760070e260e45be94d40013fb41bead42a268e2e3c216e Kq
private theorem wZZBER:wZZBEO.Runs 26 10 0 4736501 6085002:=
 bareRuns 5 0x1a46dadae90cc200f23dcd98900196e761a60f24210f0fd86ec700189a6be87146e218eead4293d0017cfae74488ee228ed4d006b200170ac1b11b3bc230eafcc0dac Kq
private theorem wZZBES:wZZBEO.Runs 26 10 0 6085002 6418981:=
 bareRuns 2 0x1b38d61cf711e188e50e1f224001b26cf1f3fa781f0f36616aeb Kq
private theorem wZZBEK:SquareCover 26 10 175000000000000000 0 13 0 2 3826337 6418981:=
 SquareCard.cover wZZBEP Kq ((wZZBEQ.join wZZBER).join wZZBES) Dp Kq Kq
theorem n4WV:SquareCover 26 10 175000000000000000 0 13 0 2 3433352 6418981:=
 (wZZBEN.join wZZBEK)
end
section
private def wZZBET:SquareCard:=⟨35048,15526,15526,104756,301,103422156752414730614,10,10,0,0,175000000000000000,⟨5368227,[⟨1,5368729⟩,⟨1926,6433206⟩,⟨5261,7825632⟩,⟨9471,12024458⟩,⟨14374,17052554⟩,⟨19865,22731381⟩,⟨25876,28969036⟩]⟩⟩
private theorem wZZBEU:wZZBET.good 27 10=true:=Kq
private theorem wZZBEV:wZZBET.Runs 27 10 0 3565404 4579900:=
 bareRuns 5 0x24c576047ead5e4a8435bc5e23b23a5f4f53f70ad4ab42ca425735228b0f89cb455d8ae42343ed96a217f76d56b598acb0c1983b8dbe208ec921981634cb3c115b893ab Kq
private theorem wZZBEW:wZZBET.Runs 27 10 0 4579900 5827492:=
 bareRuns 5 0x2ac745d0d63f73096c5b658eba329833d02971307498c51854f072284b3628506719c9dc4d3510a7127164cc389a00c8a0443e4d3de025e61c7ac6827c2a2c3a5497e0d Kq
private theorem wZZBEX:wZZBET.Runs 27 10 0 5827492 6597286:=
 bareRuns 4 0x2ea5fb2ef19d22496c84264aaa52e20fae64ec33a496c7ec631e5f2d2759eaa7ef22696c749e030d32c049187e52360696c689dcbb34 Kq
private theorem wZZBEY:SquareCover 27 10 175000000000000000 0 13 0 2 3565404 6597286:=
 SquareCard.cover wZZBEU Kq ((wZZBEV.join wZZBEW).join wZZBEX) Dp Kq Kq
theorem n4WW:SquareCover 27 10 175000000000000000 0 13 0 2 3565404 6597286:=
 wZZBEY
end
section
private def wZZBEZ:SquareCard:=⟨32018,14363,14363,93740,291,75517407513356428491,10,10,0,0,175000000000000000,⟨4966901,[⟨1,4967403⟩,⟨1425,5740307⟩,⟨3892,6392848⟩,⟨7007,9253811⟩,⟨10634,12946184⟩,⟨14696,17132657⟩,⟨19143,21738628⟩,⟨23938,26716755⟩]⟩⟩
private theorem wZZBFA:wZZBEZ.good 28 10=true:=Kq
private theorem wZZBFD:wZZBEZ.Runs 28 10 0 3697456 5054836:=
 bareRuns 5 0x1bf333e828e5af2933e69cd21731b025538733aa9e983e0ec8f4841a110f1c427c3529abd67c4d5f119288c1c45ccf1ea03d0640ccc61837e2180941f70a33c573caf95 Kq
private theorem wZZBFE:wZZBEZ.Runs 28 10 0 5054836 6061055:=
 bareRuns 5 0x1f94a1bda0e0bba91c176dc7bfe1f25cd0a29458ee91c1175ab4671e8f6d26412334a91c0945843751dcf98f6a0801ae91bfebd51f9d1ceae994848ba2491bf205154cd Kq
private theorem wZZBFF:wZZBEZ.Runs 28 10 0 6061055 6279661:=
 bareRuns 5 0x20664895f1bb44091c229dfd1ec2055d1358c741ea91c21bdf8f23203d23b81f3189c91c206df2af420182c12856435291c1e75e94ae1fe24b6c4e8523a91c1b95db93c Kq
private theorem wZZBFG:wZZBEZ.Runs 28 10 0 6279661 6309582:=
 bareRuns 5 0x208320a05ff9a9491c2426046cd20802ebce4d3f5291c23fe03ae0207d3cf1894b77491c23d602ef32078871190a912091c239601bde2070e0097ae999a91c232dffcdc Kq
private theorem wZZBFH:wZZBEZ.Runs 28 10 0 6309582 6314467:=
 bareRuns 5 0x2087d70b4c26e2091c2466059e22087403a8ebb67e91c245e057802086a96ac819d1691c24560551d2086129bf84725e91c244e052bb2084e5013d22afa91c243e04df5 Kq
private theorem wZZBFI:SquareCover 28 10 175000000000000000 0 13 0 2 3697456 6314467:=
 SquareCard.cover wZZBFA Kq ((((wZZBFD.join wZZBFE).join wZZBFF).join wZZBFG).join wZZBFH) Dp Kq Kq
private def wZZBFJ:SquareCard:=⟨38245,19118,19118,64644,204,222345830699515396235,10,10,0,0,175000000000000000,⟨4686017,[⟨1,4686521⟩,⟨6478,11167140⟩,⟨17699,20768963⟩,⟨31863,35461910⟩]⟩⟩
private theorem wZZBFK:wZZBFJ.good 28 10=true:=Kq
private theorem wZZBFB:wZZBFJ.Runs 28 10 0 6314467 6775591:=
 bareRuns 1 0x57ebd8dd165d820a04edbe76326 Kq
private theorem wZZBFC:SquareCover 28 10 175000000000000000 0 13 0 2 6314467 6775591:=
 SquareCard.cover wZZBFK Kq wZZBFB Dp Kq Kq
theorem n4WX:SquareCover 28 10 175000000000000000 0 13 0 2 3697456 6775591:=
 (wZZBFI.join wZZBFC)
end
section
private def wZZBFL:SquareCard:=⟨27030,12384,12384,76027,213,42956904261219206211,10,10,0,0,175000000000000000,⟨4221534,[⟨1,4222036⟩,⟨2001,5567785⟩,⟨5466,7677798⟩,⟨9841,12101312⟩,⟨14934,17350456⟩,⟨20640,23265475⟩]⟩⟩
private theorem wZZBFM:wZZBFL.good 29 10=true:=Kq
private theorem wZZBFN:wZZBFL.Runs 29 10 0 3829508 5340267:=
 bareRuns 5 0xf65510c6f21bf07bb566517c6a0ed14cf758679407fb4feccb7b10e40142c6de1eae81b45bc81d740db346d5cb427188633f3c3932e0d280ae818a78708b338a3f11ea Kq
private theorem wZZBFO:wZZBFL.Runs 29 10 0 5340267 6953896:=
 bareRuns 5 0x12644aa877df3e46b3740ea1ba711d87ba39ba546a6d36dbe5a66d113642bcf95614870b686e06ee81097da96e83b570743629db57ce0ffce162707880477b5c4d65e48 Kq
private theorem wZZBFP:SquareCover 29 10 175000000000000000 0 13 0 2 3829508 6953896:=
 SquareCard.cover wZZBFM Kq (wZZBFN.join wZZBFO) Dp Kq Kq
theorem n4WY:SquareCover 29 10 175000000000000000 0 13 0 2 3829508 6953896:=
 wZZBFP
end
section
private def wZZBGE:SquareCard:=⟨30650,14286,14286,82091,238,76199841213309369797,10,10,0,0,175000000000000000,⟨4788839,[⟨1,4789341⟩,⟨2308,6413115⟩,⟨6306,8852194⟩,⟨11352,13955342⟩,⟨17228,20011967⟩,⟨23810,26835317⟩]⟩⟩
private theorem wZZBGF:wZZBGE.good 30 10=true:=Kq
private theorem wZZBGG:wZZBGE.Runs 30 10 0 3961560 5758207:=
 bareRuns 5 0x1bc687768bb9cea88bd6257dcfe1a9f9ae35eb72d08d3cd7d2622f197fa4a667a3600923c4fcd05a118646fdd13f7890973bb947c104174a8aaf4dd18249cbb1cc280e6 Kq
private theorem wZZBGH:wZZBGE.Runs 30 10 0 5758207 7132201:=
 bareRuns 4 0x202b184d57568d0773ec1ecd4281f64f5ac2ace9107b3eb9e91cba1e276a006f0f7907f3e40e335de1cf48e189481fb084bdf1dd7665 Kq
private theorem wZZBGI:SquareCover 30 10 175000000000000000 0 13 0 2 3961560 7132201:=
 SquareCard.cover wZZBGF Kq (wZZBGG.join wZZBGH) Dp Kq Kq
theorem n4WZ:SquareCover 30 10 175000000000000000 0 13 0 2 3961560 7132201:=
 wZZBGI
end
end Aster71.Swell
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
namespace Aster71.Swell
open Bevel Step14
section
private def wZZCA:SquareCard:=⟨30808,14417,14417,79800,234,80400137428478073708,10,10,0,0,175000000000000000,⟨4826040,[⟨1,4826542⟩,⟨2329,6563886⟩,⟨6364,8994039⟩,⟨11456,14137359⟩,⟨17386,20246787⟩,⟨24028,27130795⟩]⟩⟩
private theorem wZZCB:wZZCA.good 31 10=true:=Kq
private theorem wZZCC:wZZCA.Runs 31 10 0 4093612 6038329:=
 bareRuns 5 0x1d85c3aab46108c853dfbdc23381c4041c853c217e893d5cd64a611b05527c2599be08ebce0d095d619d205154d3fdec95bc7ccafa58189451cb69383129abbc2c5458a Kq
private theorem wZZCD:wZZCA.Runs 31 10 0 6038329 7310506:=
 bareRuns 4 0x21b83df1a101faa75bf34ef8ca9217f150cda78f08783f6c6e795d20263d6d7c03fc67dbf2ae834e71ed2256d0c3671c81bea0e21726 Kq
private theorem wZZCE:SquareCover 31 10 175000000000000000 0 13 0 2 4093612 7310506:=
 SquareCard.cover wZZCB Kq (wZZCC.join wZZCD) Dp Kq Kq
theorem n4W0:SquareCover 31 10 175000000000000000 0 13 0 2 4093612 7310506:=
 wZZCE
end
section
private def wZZCDD:SquareCard:=⟨35413,16923,16923,88484,227,164481420172486145398,10,10,0,0,175000000000000000,⟨5812266,[⟨1,5813239⟩,⟨5735,11615033⟩,⟨15667,19363482⟩,⟨28205,32305458⟩]⟩⟩
private theorem wZZCDE:wZZCDD.good 32 10=true:=Kq
private theorem wZZCDF:wZZCDD.Runs 32 10 0 4225664 6192596:=
 bareRuns 5 0x36ecdbf5be83e8497c792de7dd334704c1d7d14f169fc737d82f2a31f723b24dbff38a4c6655205052f9249da2b2679eaa4595cc0a382d3d96207faa0fcafc4b8c639aa Kq
private theorem wZZCDG:wZZCDD.Runs 32 10 0 6192596 7488811:=
 bareRuns 3 0x3ed5b19bad760c289497f72452a3c453f2feb7d84c8fc93a6bc824398f3a91f98951e93c86b650b5c Kq
private theorem wZZCDH:SquareCover 32 10 175000000000000000 0 13 0 2 4225664 7488811:=
 SquareCard.cover wZZCDE Kq (wZZCDF.join wZZCDG) Dp Kq Kq
theorem n4W1:SquareCover 32 10 175000000000000000 0 13 0 2 4225664 7488811:=
 wZZCDH
end
section
private def wZZCDI:SquareCard:=⟨29667,14194,14194,72384,186,83292490779312826810,10,10,0,0,175000000000000000,⟨5024085,[⟨1,5025060⟩,⟨4810,9893301⟩,⟨13140,16329294⟩,⟨23656,27177778⟩]⟩⟩
private theorem wZZCDJ:wZZCDI.good 33 10=true:=Kq
private theorem wZZCDK:wZZCDI.Runs 33 10 0 4357716 6486979:=
 bareRuns 5 0x1c066332356d67c7dbc94e2fbc21ab5e0715affd0a813bda5c5ef21974b14f2aff27287bb7755f11c18350493e1efbfc8c3ac14fa46e16fc221ce3f17d693ba48c95afd Kq
private theorem wZZCDL:wZZCDI.Runs 33 10 0 6486979 7667116:=
 bareRuns 3 0x1f8e8ca9fa96eda6f3d63f4fdab1ec0d27cb0f841e74bd9df0d06c1d5c2ea02c6e5a0783cf8e9ca9b Kq
private theorem wZZCDM:SquareCover 33 10 175000000000000000 0 13 0 2 4357716 7667116:=
 SquareCard.cover wZZCDJ Kq (wZZCDK.join wZZCDL) Dp Kq Kq
theorem n4W2:SquareCover 33 10 175000000000000000 0 13 0 2 4357716 7667116:=
 wZZCDM
end
section
private def wZZCDN:SquareCard:=⟨27070,13385,13385,61716,168,64721339865241653263,10,10,0,0,175000000000000000,⟨4590444,[⟨1,4591420⟩,⟨4536,9187565⟩,⟨12392,15317469⟩,⟨22308,25553438⟩]⟩⟩
private theorem wZZCDO:wZZCDN.good 34 10=true:=Kq
private theorem wZZCDP:wZZCDN.Runs 34 10 0 4489768 7110933:=
 bareRuns 5 0x1653e7584a778746f384cec8114151f02b3c19b9a47437b9e4625313f3d859ae5ab7a79b724dc810012d089575176dd47fb688d4d19e11b1c72cdf70c3e86b5ebcd385a Kq
private theorem wZZCDQ:wZZCDN.Runs 34 10 0 7110933 7845421:=
 bareRuns 2 0x17f7368cc6dfd7a64b847f7b62c179265b6304e76a6a38cc74e37e Kq
private theorem wZZCDR:SquareCover 34 10 175000000000000000 0 13 0 2 4489768 7845421:=
 SquareCard.cover wZZCDO Kq (wZZCDP.join wZZCDQ) Dp Kq Kq
theorem n4W3:SquareCover 34 10 175000000000000000 0 13 0 2 4489768 7845421:=
 wZZCDR
end
section
private def wZZCDS:SquareCard:=⟨29366,14617,14617,64307,179,93219326952292331477,10,10,0,0,175000000000000000,⟨5051045,[⟨1,5052022⟩,⟨4953,10073610⟩,⟨13532,16751087⟩,⟨24361,27927976⟩]⟩⟩
private theorem wZZCDT:wZZCDS.good 35 10=true:=Kq
private theorem wZZCDU:wZZCDS.Runs 35 10 0 4621820 7451819:=
 bareRuns 5 0x20797c72e61077a753d69f1b4aa1ea5e30cbb717447a3cb46901381ce16bfda34e3a67fbbfd60929f1b317cdc873e97688bba0d8585f197c2c1802575ec8fbad5502be2 Kq
private theorem wZZCDV:wZZCDS.Runs 35 10 0 7451819 8023726:=
 bareRuns 1 0x224f75a167a49e070be177a6ead Kq
private theorem wZZCDW:SquareCover 35 10 175000000000000000 0 13 0 2 4621820 8023726:=
 SquareCard.cover wZZCDT Kq (wZZCDU.join wZZCDV) Dp Kq Kq
theorem n4W4:SquareCover 35 10 175000000000000000 0 13 0 2 4621820 8023726:=
 wZZCDW
end
section
private def wZZCDX:SquareCard:=⟨25023,8390,8390,55148,167,8953263652074717315,11,11,0,0,175000000000000000,⟨2338890,[⟨1,2339396⟩,⟨3127,4614885⟩,⟨8544,9602251⟩,⟨15381,16713332⟩]⟩⟩
private theorem wZZCDY:wZZCDX.good 4 11=true:=Kq
private theorem wZZCDZ:wZZCDX.Runs 4 11 0 528208 1918878:=
 bareRuns 5 0x3f05ef265ba61e7428ef9d479d03e0e9947b2153e7628c19bb7af03ce6302154e69078288399d88c03b6f531e4e37127a282d177dc10397005a44bbb4a80a7c59416cf Kq
private theorem wZZCEA:wZZCDX.Runs 4 11 0 1918878 2253514:=
 bareRuns 5 0x4235ab5da73e6670a99d2262c9041b44e36c6102070a97ba1944d04126150bd84700722968a0adbe04087477214441a72293f1fb14c03fd3b85f26115e72a9159e91e3 Kq
private theorem wZZCEB:wZZCDX.Runs 4 11 0 2253514 2446751:=
 bareRuns 5 0x440d50b2904e426ea9fba5559e043be9b3cda5cdc6ea9e7a4d81f043694568c0300a6f29d8a44f5104309952c156f106f29c023b646042a644988dee0470a9ba231589 Kq
private theorem wZZCEC:wZZCDX.Runs 4 11 0 2446751 2574533:=
 bareRuns 5 0x454461d9bc2a2a6d2a352748c40450e9e0a02697a6d2a27a6f2e5044d2f91096e8f86d2a18a6937c0449386078731f06d2a08a62db60445254695162346eaa0d25c36e Kq
private theorem wZZCED:wZZCDX.Runs 4 11 0 2574533 2674576:=
 bareRuns 5 0x4620408c53bb0253a8eda8cf8f045e828d513c68261a9b1a85381045c8252247beb26d2a56281aab045a22a10c55b846d2a4ca7de3e045763c70fad86c6d2a41a79846 Kq
private theorem wZZCEE:SquareCover 4 11 175000000000000000 0 13 0 2 528208 2674576:=
 SquareCard.cover wZZCDY Kq ((((wZZCDZ.join wZZCEA).join wZZCEB).join wZZCEC).join wZZCED) Dp Kq Kq
theorem n4Xp:SquareCover 4 11 175000000000000000 0 13 0 2 528208 2674576:=
 wZZCEE
end
section
private def wZZCEF:SquareCard:=⟨30232,10186,10186,69330,202,19831629546550222906,11,11,0,0,175000000000000000,⟨2913710,[⟨1,2914216⟩,⟨3797,5696232⟩,⟨10373,11707200⟩,⟨18674,20339082⟩]⟩⟩
private theorem wZZCEG:wZZCEF.good 5 11=true:=Kq
private theorem wZZCEL:wZZCEF.Runs 5 11 0 660260 1987913:=
 bareRuns 5 0x88eb9e5cc8963c8d31b41e5548086ee73b65e26ee8d31681cdf3008489d3bb31ed568fb1249b153f08175e59e09607e9230c298c9ed07d5ff015c872be9a305695911a Kq
private theorem wZZCEM:wZZCEF.Runs 5 11 0 1987913 2307219:=
 bareRuns 5 0x8f7994a2f157e488b27623349208e7d391cdc049a88b251a27b0108d553eaec9039288b226a1a06508c0cdad0e40c128ab20ea0a9ac08a966aa083d0bc8ab1d79f9614 Kq
private theorem wZZCEN:wZZCEF.Runs 5 11 0 2307219 2492624:=
 bareRuns 5 0x9346d3640f453a84b2cba608cf092afba8ddb21dc86b2d225976c09200786c6c4a2486b2b92516700913d1f187e91b686b29d2485fa09061f4fbec991e86b27da3e376 Kq
private theorem wZZCEO:wZZCEF.Runs 5 11 0 2492624 2613952:=
 bareRuns 5 0x95c61a476305cc84b32627e2bf095583d8ff256d884b316a79193094e37593b3d2ac84b306273b2b0946442bb8bb7fe84b2f426dce7093dab2775012b484b2e0a676c9 Kq
private theorem wZZCEP:wZZCEF.Runs 5 11 0 2613952 2695399:=
 bareRuns 5 0x97720360587eb682b3442920e609723614472618682b33928e66a096d4d313f3225e82b32e28abee0967f3771238f3482b322286c2109629b3959025f284b334282c10 Kq
private theorem wZZCEQ:wZZCEF.Runs 5 11 0 2695399 2757330:=
 bareRuns 5 0x98b817c8dd516282b371aa12d10987eaa0cf7231e82b369a9e84809841b0ed18291a82b36129bb16098012e82f5650082b358298b3c097b990bc7335ae82b34e295611 Kq
private theorem wZZCER:wZZCEF.Runs 5 11 0 2757330 2776385:=
 bareRuns 2 0x991cbd85bf2cc882b37faa5d40098ea6060bfb44a82b378aa3808 Kq
private theorem wZZCES:SquareCover 5 11 175000000000000000 0 13 0 2 660260 2776385:=
 SquareCard.cover wZZCEG Kq ((((((wZZCEL.join wZZCEM).join wZZCEN).join wZZCEO).join wZZCEP).join wZZCEQ).join wZZCER) Dp Kq Kq
private def wZZCEH:SquareCard:=⟨32745,13798,13798,73076,217,49511460477081793961,11,11,0,0,175000000000000000,⟨3266704,[⟨1,3267210⟩,⟨5143,7390815⟩,⟨14051,15686550⟩,⟨25296,27386159⟩]⟩⟩
private theorem wZZCEI:wZZCEH.good 5 11=true:=Kq
private theorem wZZCEJ:wZZCEH.Runs 5 11 0 2776385 2852881:=
 bareRuns 1 0x149ec1c2bf10896a9b9cdab8810 Kq
private theorem wZZCEK:SquareCover 5 11 175000000000000000 0 13 0 2 2776385 2852881:=
 SquareCard.cover wZZCEI Kq wZZCEJ Dp Kq Kq
theorem n4Xq:SquareCover 5 11 175000000000000000 0 13 0 2 660260 2852881:=
 (wZZCES.join wZZCEK)
end
section
private def wZZCET:SquareCard:=⟨33737,11506,11506,79488,225,32557476449701000929,11,11,0,0,175000000000000000,⟨3336032,[⟨1,3336538⟩,⟨4289,6515570⟩,⟨11717,13267491⟩,⟨21094,23016523⟩]⟩⟩
private theorem wZZCEU:wZZCET.good 6 11=true:=Kq
private theorem wZZCEZ:wZZCET.Runs 6 11 0 792312 2073982:=
 bareRuns 5 0xdbfa699d26426c9cb7b89fa57d0d8cf816dda61b69f377f9e2ac40d509dd84c9e7d4a1b7331c67e50d0632e5f078ac8a4b6cf9a3c620ca0b8d637540aeac36559723e9 Kq
private theorem wZZCFA:wZZCET.Runs 6 11 0 2073982 2394761:=
 bareRuns 5 0xe68b959d1e454297b88ea48a880e4d78813df60cc97b862a3c0ea0e3087e277164429a385422e8840e0fbcb0f50fd989a381ea1f7550dea00ed1b5ec2e9cb7fea0dc08 Kq
private theorem wZZCFB:wZZCET.Runs 6 11 0 2394761 2586000:=
 bareRuns 5 0xecdace286073d295b91427758f0ebc6415cc20ac895b8f8a6f5dd0ea9e47aeeed28c95b8db266ce30e96306d9359a3897b8d7a5d90a0e80aafca81b0ee97b8b5253af3 Kq
private theorem wZZCFC:wZZCET.Runs 6 11 0 2586000 2712211:=
 bareRuns 5 0xf101ca6bdc3f96933957a962920f0407449a483a4933944a908da0ef7f69b8aa5a90933931a8af220eeb4880085f12495393ba84ff90edd6bfcc5d434c95b92d27e9a4 Kq
private theorem wZZCFD:wZZCET.Runs 6 11 0 2712211 2803479:=
 bareRuns 5 0xf406fe79872cb89339a32ac7160f38bba345e08029339972a8e6c0f3013193103b28933989aa4ead0f262523c0c1b4493397a2a057c0f1b96a9b4b6078933969a9b792 Kq
private theorem wZZCFE:wZZCET.Runs 6 11 0 2803479 2866547:=
 bareRuns 5 0xf6195a0c98d1709139b6abbd720f5bc82ff3aef129139adab925d0f5556efe9a1d389139a3ab627f0f4e94a16a0970a9139992b303b0f478179a3f51d692399e2afb4d Kq
private theorem wZZCFF:wZZCET.Runs 6 11 0 2866547 2889219:=
 bareRuns 2 0xf6d86591a42a229139c92c16020f67b6bd13c23409139c02beaec Kq
private theorem wZZCFG:SquareCover 6 11 175000000000000000 0 13 0 2 792312 2889219:=
 SquareCard.cover wZZCEU Kq ((((((wZZCEZ.join wZZCFA).join wZZCFB).join wZZCFC).join wZZCFD).join wZZCFE).join wZZCFF) Dp Kq Kq
private def wZZCEV:SquareCard:=⟨36102,15635,15635,80501,240,80640872760353985808,11,11,0,0,175000000000000000,⟨3662415,[⟨1,3662921⟩,⟨5828,8380516⟩,⟨15922,17778114⟩,⟨28664,31035106⟩]⟩⟩
private theorem wZZCEW:wZZCEV.good 6 11=true:=Kq
private theorem wZZCEX:wZZCEV.Runs 6 11 0 2889219 3031186:=
 bareRuns 2 0x20f95e525c017ce783bf32e409120e18aa398ad776bc40642dba9e Kq
private theorem wZZCEY:SquareCover 6 11 175000000000000000 0 13 0 2 2889219 3031186:=
 SquareCard.cover wZZCEW Kq wZZCEX Dp Kq Kq
theorem n4Xr:SquareCover 6 11 175000000000000000 0 13 0 2 792312 3031186:=
 (wZZCFG.join wZZCEY)
end
section
private def wZZCFH:SquareCard:=⟨10243,3507,3507,26120,67,289908333808709908,11,11,0,0,175000000000000000,⟨1064914,[⟨1,1065419⟩,⟨1307,2061759⟩,⟨3571,4084622⟩,⟨6429,7054301⟩]⟩⟩
private theorem wZZCFI:wZZCFH.good 7 11=true:=Kq
private theorem wZZCFO:wZZCFH.Runs 7 11 0 924364 2093098:=
 bareRuns 5 0x1e34629217e282f90f21ff029001dd0b056462643010e09e9eb1001d5d8885cec303090cb1d1b41001cc66d58e8d403110ac9b2101001bf9c8f95fcc6339090184cb0 Kq
private theorem wZZCFP:wZZCFH.Runs 7 11 0 2093098 2363422:=
 bareRuns 5 0x1f6e4ca7381c22e1126a4101d001f3b1e164d29c2e111b2363dc001f05e229683ea2e9115a2b00d001ec8005a2cdf22e9107a1e094001e8532f5a01602f9104a0fc9b Kq
private theorem wZZCFQ:wZZCFH.Runs 7 11 0 2363422 2517528:=
 bareRuns 5 0x2021eaf8059c02d9147a66a17002006d38b28b142d9141a60f3e001fe746767c13a2e1141a5a489001fc58984211682e113a253432001f9d2c07d0afa2e113124ad63 Kq
private theorem wZZCFR:wZZCFH.Runs 7 11 0 2517528 2608402:=
 bareRuns 5 0x208b984ef13082d1157a7cd110020795cade26e22d1153a78fd6002065d6b0e065a2d9156a74d3600205068e7223002d114aa7061100203aca52f4a842d914d26bd5e Kq
private theorem wZZCFS:wZZCFH.Runs 7 11 0 2608402 2671578:=
 bareRuns 5 0x20d4eacaf422c2c916028c3d90020c723b1a29682c915d28956a0020b943536b0862d1161a866250020ab8cbbb4fae2d115ea8383900209b909a06c522d115b2802a5 Kq
private theorem wZZCFT:wZZCFH.Runs 7 11 0 2671578 2719126:=
 bareRuns 5 0x210c2394fe7b82c916c297d95002102ec4ce69722c916a295ea10020f768f7ff0e62c9167a937ef0020ebe79b138002c916529113d0020e06836951102c9162a8ea8b Kq
private theorem wZZCFU:wZZCFH.Runs 7 11 0 2719126 2734976:=
 bareRuns 2 0x211e95eb0ef7c2c917029bb7f0021155c1f1f9a62c916e299c8a Kq
private theorem wZZCFV:SquareCover 7 11 175000000000000000 0 13 0 2 924364 2734976:=
 SquareCard.cover wZZCFI Kq ((((((wZZCFO.join wZZCFP).join wZZCFQ).join wZZCFR).join wZZCFS).join wZZCFT).join wZZCFU) Dp Kq Kq
private def wZZCFJ:SquareCard:=⟨9756,4028,4028,36874,63,429490836206494579,11,11,0,0,175000000000000000,⟨1290190,[⟨1,1290695⟩,⟨1501,2653825⟩,⟨4102,4850110⟩,⟨7384,8252663⟩]⟩⟩
private theorem wZZCFK:wZZCFJ.good 7 11=true:=Kq
private theorem wZZCFL:wZZCFJ.Runs 7 11 0 2734976 3177620:=
 bareRuns 5 0x29fbe02651ed430116c307c930029699aa4c9f1e3011532f158e0028db18f8ee7c83091432db54900284d6f7aaba3830912aac59080027c679a1803da3191232b09e2 Kq
private theorem wZZCFM:wZZCFJ.Runs 7 11 0 3177620 3209491:=
 bareRuns 1 0x2a15f2e3da13a1f9047b0f912 Kq
private theorem wZZCFN:SquareCover 7 11 175000000000000000 0 13 0 2 2734976 3209491:=
 SquareCard.cover wZZCFK Kq (wZZCFL.join wZZCFM) Dp Kq Kq
theorem n4Xs:SquareCover 7 11 175000000000000000 0 13 0 2 924364 3209491:=
 (wZZCFV.join wZZCFN)
end
section
private def wZZCFW:SquareCard:=⟨10447,3604,3604,30728,67,336886502641854261,11,11,0,0,175000000000000000,⟨1180054,[⟨1,1180559⟩,⟨1343,2258093⟩,⟨3670,4274076⟩,⟨6607,7322233⟩]⟩⟩
private theorem wZZCFX:wZZCFW.good 8 11=true:=Kq
private theorem wZZCGD:wZZCFW.Runs 8 11 0 1056416 2145461:=
 bareRuns 5 0x216848c1907b830915720bcb4002104890c2b8cc3111479f8c2000208b8ebfce1443191331e1bfe001feedf8a10a9832911b1c398b001f14db2355d863490fb99841b Kq
private theorem wZZCGE:wZZCFW.Runs 8 11 0 2145461 2402362:=
 bareRuns 5 0x22b1ad01130722f118924a8390022809e00c4e042f9185a411cd00224988ea4a38a2f917a236aee00220b802c9d6e2301173a2ae400021bf9d436170a301163a1c879 Kq
private theorem wZZCGF:wZZCFW.Runs 8 11 0 2402362 2553604:=
 bareRuns 5 0x2373a942e226e2e91aa26f703002351907f642862e91a3268f4700232d1a31624722e919ba62022002308b67e959962f119b25b0290022df8f40ed47a2f1192a53386 Kq
private theorem wZZCGG:wZZCFW.Runs 8 11 0 2553604 2646746:=
 bareRuns 5 0x23ebaf3e922d22e11bb2862d90023da778a936242e91bf282e370023c45a72809022e91baa7eb870023abd05e9f5b02e91b5a7a16f002390efe5c5a502e91b0274fed Kq
private theorem wZZCGH:wZZCFW.Runs 8 11 0 2646746 2704264:=
 bareRuns 5 0x2435a72a5dfae2e11ca2943870024294e08d95d42e11c7a91e1500241cf6f576eb22e11c528f8a200240e2ac88eabe2e11c228cbb30023fceafe510582e11bea89746 Kq
private theorem wZZCGI:wZZCFW.Runs 8 11 0 2704264 2740692:=
 bareRuns 5 0x2464a62c8ca502e11d3a9d1d300245c0cd992f702d91ca29b85000245352410405e2e11d0299d6600244aacfe85ff02d91c6a9835100244202598c6562e11cca968f9 Kq
private theorem wZZCGJ:wZZCFW.Runs 8 11 0 2740692 2753542:=
 bareRuns 2 0x2474e5f9cfd0e2d91cf2a040500246d70c4afd962d91cda9ed4e Kq
private theorem wZZCGK:SquareCover 8 11 175000000000000000 0 13 0 2 1056416 2753542:=
 SquareCard.cover wZZCFX Kq ((((((wZZCGD.join wZZCGE).join wZZCGF).join wZZCGG).join wZZCGH).join wZZCGI).join wZZCGJ) Dp Kq Kq
private def wZZCFY:SquareCard:=⟨12906,5272,5272,47902,83,1304411565203210825,11,11,0,0,175000000000000000,⟨1704310,[⟨1,1704815⟩,⟨1965,3490343⟩,⟨5369,6357203⟩,⟨9665,10810413⟩]⟩⟩
private theorem wZZCFZ:wZZCFY.good 8 11=true:=Kq
private theorem wZZCGA:wZZCFY.Runs 8 11 0 2753542 3208182:=
 bareRuns 5 0x7e68e6639da883f170bb0f3f5007cb18eae082643f16eaaf89ff007b036fcc5644c4016db2e232200795326b2fa9584016ba2cbec90077ac8b266773c4116a9ab5db0 Kq
private theorem wZZCGB:wZZCFY.Runs 8 11 0 3208182 3387796:=
 bareRuns 2 0x81b2f2e47cf243d172533b19300801e0ad196aaa3e171a3260f3 Kq
private theorem wZZCGC:SquareCover 8 11 175000000000000000 0 13 0 2 2753542 3387796:=
 SquareCard.cover wZZCFZ Kq (wZZCGA.join wZZCGB) Dp Kq Kq
theorem n4Xt:SquareCover 8 11 175000000000000000 0 13 0 2 1056416 3387796:=
 (wZZCGK.join wZZCGC)
end
section
private def wZZCF:SquareCard:=⟨10355,3603,3603,27011,67,330719369103057542,11,11,0,0,175000000000000000,⟨1113216,[⟨1,1113721⟩,⟨1343,2163376⟩,⟨3669,4221029⟩,⟨6605,7270620⟩]⟩⟩
private theorem wZZCG:wZZCF.good 9 11=true:=Kq
private theorem wZZCM:wZZCF.Runs 9 11 0 1188468 2222032:=
 bareRuns 5 0x2123f5aeea386301143a1e7cf0020c42de26fb3230913520bf49002051a4b9324d43111221f5d70001fbe9a602fc643191079d9a30001eefb576598543390ec9b0620 Kq
private theorem wZZCN:wZZCF.Runs 9 11 0 2222032 2466859:=
 bareRuns 5 0x225abc47f35a02f117825a42a00222ad7676bdfc2f116e2511880021f3ec86edfc42f1162a468e80021b806dfbb7fa2f915ca3aede002173ccebca9c4301154a2dbf2 Kq
private theorem wZZCO:wZZCF.Runs 9 11 0 2466859 2611200:=
 bareRuns 5 0x2311e929dc2dc2e919727d7ff0022f4dd6d2d4e02e9191277f140022d309559b66a2e918a2717580022aedc8d8c65e2e9182a6a833002285f36da72ca2e917a262a3d Kq
private theorem wZZCP:wZZCF.Runs 9 11 0 2611200 2699980:=
 bareRuns 5 0x23825b0a59afa2d919f2932cb00236ebf620be4a2d919b28f63a00235a9491d66ec2e119ea8b7f4002344a3b6647f62e119a28748d00232c4a9944e022e11952829a9 Kq
private theorem wZZCQ:wZZCF.Runs 9 11 0 2699980 2763937:=
 bareRuns 5 0x23d37542a50262d91afaa2ca00023c4af9a6e1fc2d91aca9ff340023b5ecec8b0722d91a9a9d1c70023a4b83b88a382d91a6299cc8002393879a66b682d91a2a967ca Kq
private theorem wZZCR:wZZCF.Runs 9 11 0 2763937 2808514:=
 bareRuns 5 0x240c3124da00a2d91bb2adac1002402501e5f62c2d91b92abc780023f870694044a2d91b72a9e300023ec1aa19debc2d91b4aa78550023dfc6e9edfe42d91b22a527b Kq
private theorem wZZCS:wZZCF.Runs 9 11 0 2808514 2820291:=
 bareRuns 2 0x241b052698d402d11b62b08c20024139ac6f58fc2d11b4aaf1cb Kq
private theorem wZZCT:SquareCover 9 11 175000000000000000 0 13 0 2 1188468 2820291:=
 SquareCard.cover wZZCG Kq ((((((wZZCM.join wZZCN).join wZZCO).join wZZCP).join wZZCQ).join wZZCR).join wZZCS) Dp Kq Kq
private def wZZCH:SquareCard:=⟨13664,5650,5650,41583,87,1663796805277598032,11,11,0,0,175000000000000000,⟨1653743,[⟨1,1654248⟩,⟨2106,3490338⟩,⟨5754,6674024⟩,⟨10358,11453809⟩]⟩⟩
private theorem wZZCI:wZZCH.good 9 11=true:=Kq
private theorem wZZCJ:wZZCH.Runs 9 11 0 2820291 3302055:=
 bareRuns 5 0xa4ee471b290e842187bb262a600a288c9d797bb643186830d7ab00a02737123ba02431842af54b9009dde84df603cc449837adda5a009b9b44ad92b484498132c69e9 Kq
private theorem wZZCK:wZZCH.Runs 9 11 0 3302055 3566101:=
 bareRuns 3 0xab113382c958c3697f5366a1400a9dba21c584c04118b4b5887400a762568e3197e4218a1b3f0a7 Kq
private theorem wZZCL:SquareCover 9 11 175000000000000000 0 13 0 2 2820291 3566101:=
 SquareCard.cover wZZCI Kq (wZZCJ.join wZZCK) Dp Kq Kq
theorem n4Xu:SquareCover 9 11 175000000000000000 0 13 0 2 1188468 3566101:=
 (wZZCT.join wZZCL)
end
section
private def wZZCU:SquareCard:=⟨11512,4048,4048,30810,74,533268550676955778,11,11,0,0,175000000000000000,⟨1268225,[⟨1,1268730⟩,⟨1509,2469587⟩,⟨4122,4763397⟩,⟨7421,8189013⟩]⟩⟩
private theorem wZZCV:wZZCU.good 10 11=true:=Kq
private theorem wZZCBB:wZZCU.Runs 10 11 0 1320520 2298465:=
 bareRuns 5 0x343b70c04cff2359349a312600033af1d9813d7436133aa1fea6003304deda6fe28369326a0b09e00322a6254f1cd83793101f001b00310238dbcbad03992f51ca3fb Kq
private theorem wZZCBC:wZZCU.Runs 10 11 0 2298465 2543762:=
 bareRuns 5 0x362368497647a34137e26d0910035d594a474598341372a63800003581d7ca9502e3513742591450035242f8ec4eb235136624db020034b636aad7e24351355a40433 Kq
private theorem wZZCBD:wZZCU.Runs 10 11 0 2543762 2690393:=
 bareRuns 5 0x374872bf3ef3e3393a1a90d5800371889dffd45a33939aa8af960036e54b90167bc34139aa84aab0036ab547f10fda34139227d9e700366aaf650ba34341388a75bde Kq
private theorem wZZCBE:wZZCU.Runs 10 11 0 2690393 2784476:=
 bareRuns 5 0x3803f25d4a9843313b52a7cdb0037e4d6ec174c23313b0aa3fff0037c2508da8c643313aba9fc6000379c6266e92f43313a629b1fe00377501c5e35003393a8296468 Kq
private theorem wZZCBF:wZZCU.Runs 10 11 0 2784476 2854183:=
 bareRuns 5 0x388e994453cd23293c12b8d2600387649af0a7ca3293bdab5d5900385a873aec5103293b9ab26b800383ecb695b45e3313bdaaefd0003823163c6fa743313b9aab9b7 Kq
private theorem wZZCBG:wZZCU.Runs 10 11 0 2854183 2911870:=
 bareRuns 5 0x3901792f6a5a43293d1ac6e7d0038ec8df09d68a3293ceac45840038d7a666e8f683293cbac1c8b0038bf47a1b391c3293c82becbf0038a6edeb069c83293c4abbcf2 Kq
private theorem wZZCBH:wZZCU.Runs 10 11 0 2911870 2929350:=
 bareRuns 2 0x39245ed2aa4fe3293d6acb2c5003912eab8159d63293d42c90a1 Kq
private theorem wZZCBI:SquareCover 10 11 175000000000000000 0 13 0 2 1320520 2929350:=
 SquareCard.cover wZZCV Kq ((((((wZZCBB.join wZZCBC).join wZZCBD).join wZZCBE).join wZZCBF).join wZZCBG).join wZZCBH) Dp Kq Kq
private def wZZCW:SquareCard:=⟨8817,3657,3657,23833,56,290881544981610496,11,11,0,0,175000000000000000,⟨1015903,[⟨1,1016408⟩,⟨1363,2179829⟩,⟨3724,4276095⟩,⟨6704,7371877⟩]⟩⟩
private theorem wZZCX:wZZCW.good 10 11=true:=Kq
private theorem wZZCY:wZZCW.Runs 10 11 0 2929350 3396036:=
 bareRuns 5 0x1d2a0abf839062a8fe333d1c3001cc0dd3e808242a8fcbb2551d001c5b18d51a0182b0fbdb0dec5001bf95283800e42b8fb02f78da001b97904ca77142c0fa22e1325 Kq
private theorem wZZCZ:wZZCW.Runs 10 11 0 3396036 3744406:=
 bareRuns 4 0x1e8fa7f9ac4ec1c8f0db92295001e6a9ba8d44e429100c3867e4001dfe24a4c9012298ffeb6d9f6001d93dc2f041922a0ff1355564 Kq
private theorem wZZCBA:SquareCover 10 11 175000000000000000 0 13 0 2 2929350 3744406:=
 SquareCard.cover wZZCX Kq (wZZCY.join wZZCZ) Dp Kq Kq
theorem n4Xb:SquareCover 10 11 175000000000000000 0 13 0 2 1320520 3744406:=
 (wZZCBI.join wZZCBA)
end
section
private def wZZCBJ:SquareCard:=⟨10516,3737,3737,29394,67,393658860861161685,11,11,0,0,175000000000000000,⟨1197837,[⟨1,1198342⟩,⟨1393,2334913⟩,⟨3806,4428380⟩,⟨6851,7588739⟩]⟩⟩
private theorem wZZCBK:wZZCBJ.good 11 11=true:=Kq
private theorem wZZCBQ:wZZCBJ.Runs 11 11 0 1452572 2352928:=
 bareRuns 5 0x25663ffe061203111af23e71f002506e0715fea83191a322e23e00248be250a8b9a31918b2193ec0023f95cdcdc58a32917a1fffaa002325a0ccf42b234115f9db0e2 Kq
private theorem wZZCBR:wZZCBJ.Runs 11 11 0 2352928 2588053:=
 bareRuns 5 0x26b5c370152023011e1a77d9400267e7ac8124643011d726e6ca0026421b1f309603011cba641a4002600b0dfe49343091c6258daf0025b7af550df9c3091b824c6ae Kq
private theorem wZZCBS:wZZCBJ.Runs 11 11 0 2588053 2729850:=
 bareRuns 5 0x278068be76c022f11f8a9a77900275d9af9c015a2f11f229482900273a291e647502f91f328e6b4002712466c952763011f32878e50026e7e9cfe7d3c3011eb280602 Kq
private theorem wZZCBT:wZZCBJ.Runs 11 11 0 2729850 2825773:=
 bareRuns 5 0x280983850b9da2e920a2b1e2c0027f140ddb442e2f120daadb660027d905611862e2f12092a996a0027be2108d00e22f12042a50190027a096818bba22f11fea9ff73 Kq
private theorem wZZCBU:wZZCBJ.Runs 11 11 0 2825773 2901647:=
 bareRuns 5 0x2875acdcdf22a2e921e2c468e002862b51064d422e921aac12b000284d0cda2caa22e9216abd7690028376a458d5822e9212ab9c22002821cd54735e22e920eab60dc Kq
private theorem wZZCBV:wZZCBJ.Runs 11 11 0 2901647 2960450:=
 bareRuns 5 0x28c9e0bcb3eae2e922dad2c410028bc464c0fad62e922b2d07350028abf640a5e922e92282cdac000289ba95b4bbbe2e92252cae4a002888a8f64742e2e9221ac7a6c Kq
private theorem wZZCBW:wZZCBJ.Runs 11 11 0 2960450 2977522:=
 bareRuns 2 0x28e273724eb922e92322d6ef10028d78471ff02c2e92302d514d Kq
private theorem wZZCBX:SquareCover 11 11 175000000000000000 0 13 0 2 1452572 2977522:=
 SquareCard.cover wZZCBK Kq ((((((wZZCBQ.join wZZCBR).join wZZCBS).join wZZCBT).join wZZCBU).join wZZCBV).join wZZCBW) Dp Kq Kq
private def wZZCBL:SquareCard:=⟨8965,3742,3742,23532,57,321693054819097833,11,11,0,0,175000000000000000,⟨1029329,[⟨1,1029834⟩,⟨1395,2219397⟩,⟨3811,4369670⟩,⟨6860,7537389⟩]⟩⟩
private theorem wZZCBM:wZZCBL.good 11 11=true:=Kq
private theorem wZZCBN:wZZCBL.Runs 11 11 0 2977522 3450625:=
 bareRuns 5 0x1fd06a8e607842b103034a700001f5dc7ea81f5a2b9021b3263f001eea0f2bfa8c82c1012319e7d001e7bc136e493a2c0ffab02eac001e125ed6337a82d0ff52ec76b Kq
private theorem wZZCBO:wZZCBL.Runs 11 11 0 3450625 3922711:=
 bareRuns 5 0x21e4985ed953a1c8f60bbdb160021baddffbc7942990763b17b000213c62d3b6c882a1067396dc30020bee52e667202a104db7cbdc0020452ccdb90262a903eb630b4 Kq
private theorem wZZCBP:SquareCover 11 11 175000000000000000 0 13 0 2 2977522 3922711:=
 SquareCard.cover wZZCBM Kq (wZZCBN.join wZZCBO) Dp Kq Kq
theorem n4Xc:SquareCover 11 11 175000000000000000 0 13 0 2 1452572 3922711:=
 (wZZCBX.join wZZCBP)
end
section
private def wZZCBY:SquareCard:=⟨10805,3880,3880,30285,69,460388568730587696,11,11,0,0,175000000000000000,⟨1246583,[⟨1,1247088⟩,⟨1446,2435308⟩,⟨3951,4603363⟩,⟨7113,7884803⟩]⟩⟩
private theorem wZZCBZ:wZZCBY.good 12 11=true:=Kq
private theorem wZZCCF:wZZCBY.Runs 12 11 0 1584624 2429715:=
 bareRuns 5 0x2b00c5ef7ab24329243251312002a90d321e39de32922fa408c3002a1408e93b7a0339226a2db57002975ca72d687a341210a160c40028a43daf86a083591fb9f5f87 Kq
private theorem wZZCCG:wZZCBY.Runs 12 11 0 2429715 2652190:=
 bareRuns 5 0x2c6d95ab36a12319273a8781d002c32df8f883ba319269a7ecd0002bf276ceae76631925ea75395002bab89dc2d378321259a6a928002b5d3ab6a40cc32925325ed95 Kq
private theorem wZZCCH:wZZCBY.Runs 12 11 0 2652190 2796516:=
 bareRuns 5 0x2d59ec04ce8023112942aabe3002d335afb2128a31128daa506e002d06eeedd3d9231128629e6e6002cd7a44f7548231127e297655002ca28d845dc7631127528f7b2 Kq
private theorem wZZCCI:wZZCBY.Runs 12 11 0 2796516 2895570:=
 bareRuns 5 0x2dfba3f4cf65630129f2c2ed1002ddd90352258230129a2be703002dbf860a5760e3012952b9f35002d9e85f0b486030128fab5039002d7d5a01925383092922b00c5 Kq
private theorem wZZCCJ:wZZCBY.Runs 12 11 0 2895570 2974613:=
 bareRuns 5 0x2e7d65b5cbbac3012b4ad6394002e683a29b7f7e3012b12d3150002e500e1a7ef6e3012ad2cf7df002e34e3d30b9cc3012a8acb73f002e19c145ae32a3012a42c769f Kq
private theorem wZZCCK:wZZCBY.Runs 12 11 0 2974613 3032083:=
 bareRuns 5 0x2edb5e773edaa2f92bbae4412002ec927369adbe2f92b8ae188a002eb6f35e47d522f92b5aded02002ea4c2ef208462f92b2adc17a002e9295e9fe63a3012b82d95d7 Kq
private theorem wZZCCL:wZZCBY.Runs 12 11 0 3032083 3052514:=
 bareRuns 2 0x2efccc99d49302f92c12e93e1002eed991f57cf62f92beae6f9a Kq
private theorem wZZCCM:SquareCover 12 11 175000000000000000 0 13 0 2 1584624 3052514:=
 SquareCard.cover wZZCBZ Kq ((((((wZZCCF.join wZZCCG).join wZZCCH).join wZZCCI).join wZZCCJ).join wZZCCK).join wZZCCL) Dp Kq Kq
private def wZZCCA:SquareCard:=⟨14024,5906,5906,36033,88,2014868850073600615,11,11,0,0,175000000000000000,⟨1611894,[⟨1,1612399⟩,⟨2201,3509239⟩,⟨6014,6899587⟩,⟨10827,11899806⟩]⟩⟩
private theorem wZZCCB:wZZCCA.good 12 11=true:=Kq
private theorem wZZCCC:wZZCCA.Runs 12 11 0 3052514 3571133:=
 bareRuns 5 0xc54e5c3882bf8439981b67dbc00c23103fe44e8043995734ca6b00bf35020def2d84499413325dd00bc4abae2d1c92451921b18aaf00b98af708c7f14459904300947 Kq
private theorem wZZCCD:wZZCCA.Runs 12 11 0 3571133 4101016:=
 bareRuns 5 0xd39a5b555fcbe2c18293e939700d27a786c32e404019e6bdbf2600cf0f38b692b384119d03bdbce00cbb57c4e729704199aeba04d100c875ae59aaa8e429998383a89 Kq
private theorem wZZCCE:SquareCover 12 11 175000000000000000 0 13 0 2 3052514 4101016:=
 SquareCard.cover wZZCCB Kq (wZZCCC.join wZZCCD) Dp Kq Kq
theorem n4Xd:SquareCover 12 11 175000000000000000 0 13 0 2 1584624 4101016:=
 (wZZCCM.join wZZCCE)
end
section
private def wZZCCN:SquareCard:=⟨12520,4521,4521,37140,80,869347459997843674,11,11,0,0,175000000000000000,⟨1501617,[⟨1,1502121⟩,⟨1685,2917170⟩,⟨4604,5407995⟩,⟨8288,9228779⟩]⟩⟩
private theorem wZZCCO:wZZCCN.good 13 11=true:=Kq
private theorem wZZCCV:wZZCCN.Runs 13 11 0 1716676 2467295:=
 bareRuns 5 0x4ecb4dcf4afca3a9534a5a5de004e207e83a82983b1528a4c6e3004d4863373c4c43b951723abc7004c4678661d1183c1500a25bc9004ad82a39e15183d94e8a07500 Kq
private theorem wZZCCW:wZZCCN.Runs 13 11 0 2467295 2675510:=
 bareRuns 5 0x513a0ffae4ea0391562a8d3350050d4527cb328a39955f284d8600506b2b79476fe3a155b27c42c004fef57374712a3a154da72370004f619fc81e51c3a153e266ae5 Kq
private theorem wZZCCX:wZZCCN.Runs 13 11 0 2675510 2816691:=
 bareRuns 5 0x52e1aaeb7aa883895882afab20052a01675cbdc23915892aa590005250c9004a3b0391580aa3e9a0051f8535ba1cb239157729cb8700519b6861b167c39156d295265 Kq
private theorem wZZCCY:wZZCCN.Runs 13 11 0 2816691 2919345:=
 bareRuns 5 0x541429b8576363815a0ac8bb00053db4e2719d0a38159aac41b900539dcac6b417c3815942bf198005360874e0dea638158daba17700531eb3e5eab54381586ab4b2c Kq
private theorem wZZCCZ:wZZCCN.Runs 13 11 0 2919345 2990351:=
 bareRuns 5 0x54ea0791bb8ea3815b72da10e0054c8b1b2f02983815b3ad75e90054a2a07749d1a3815afad449a005477d6fc324ec3815ab2d0d2000544858c45dd183815a62ccf7d Kq
private theorem wZZCDA:wZZCCN.Runs 13 11 0 2990351 3041344:=
 bareRuns 5 0x5582bc1a538a23795beae683f005567266adb7ca3715b32e449500554968ee087e03795b8ae1d9f00552cc64d433543795b5adf84f00550b63c5ab9fa3795b22dccc7 Kq
private theorem wZZCDB:wZZCCN.Runs 13 11 0 3041344 3059522:=
 bareRuns 2 0x55b8bc44412763715bbaeaf4100559bec8139bdc3715b8ae899b Kq
private theorem wZZCDC:SquareCover 13 11 175000000000000000 0 13 0 2 1716676 3059522:=
 SquareCard.cover wZZCCO Kq ((((((wZZCCV.join wZZCCW).join wZZCCX).join wZZCCY).join wZZCCZ).join wZZCDA).join wZZCDB) Dp Kq Kq
private def wZZCCP:SquareCard:=⟨13182,5520,5520,40009,83,1632977674389054553,11,11,0,0,175000000000000000,⟨1661212,[⟨1,1661717⟩,⟨2058,3512379⟩,⟨5621,6575689⟩,⟨10120,11243461⟩]⟩⟩
private theorem wZZCCQ:wZZCCP.good 13 11=true:=Kq
private theorem wZZCCR:wZZCCP.Runs 13 11 0 3059522 3547649:=
 bareRuns 5 0x97bb6812675543f17e8362200009571364b61ca83f17c234813200934a4d1fbeb7e4017b132f66d00913051970c37c409796b174b8008f38f6071ad5841177e300e2c Kq
private theorem wZZCCS:wZZCCP.Runs 13 11 0 3547649 4119309:=
 bareRuns 5 0xa3f2b3dd9104a3c186dbedb0c00a160e6ad5475a3c18453d08ca009ee5baa7c4d3a3d1833bb4199009c71cc35d56a03e1821397dd4009a0c09a5f55863e17fa37cb36 Kq
private theorem wZZCCT:wZZCCP.Runs 13 11 0 4119309 4279321:=
 bareRuns 2 0xa71075886298a2996e3414c1800a68bc93eddc8a3b187f40b960 Kq
private theorem wZZCCU:SquareCover 13 11 175000000000000000 0 13 0 2 3059522 4279321:=
 SquareCard.cover wZZCCQ Kq ((wZZCCR.join wZZCCS).join wZZCCT) Dp Kq Kq
theorem n4Xe:SquareCover 13 11 175000000000000000 0 13 0 2 1716676 4279321:=
 (wZZCDC.join wZZCCU)
end
end Aster71.Swell
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w z b t y g l c:ℕ}{xs:Nodes}
set_option maxHeartbeats 1600000
set_option maxRecDepth 21000
def modeShort(a w z b t y g c:ℕ)(xs:Nodes):Bool:=
 decide (w≤a∧y≤a-w∧2*y≤w∧y≤2*z∧w-8≤a-b∧y+g-8≤a-b-(w-8) ∧
  2*(y+g-8)≤w-8∧y+g-8≤2*(z-t)∧8≤w∧b≤a) &&
 (List.range 5).all (fun i=>
  Fast.test xs (Fast.book a w z b 8 t (i+3) y g) w z 8 t (i+3) c)

theorem modeShort_ready[CharP E 2130706433]
  (hcheck:modeShort a w z b t y g c xs=true)
  (hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=8)
  (hP:Bevel.topPair H≤8)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(hli:3≤Banner.width H)(hhi:Banner.width H≤7)
  (hm:modeHyp 0 8 t w z H):
  SquareReady φ H ⟨a,w,z,w,a+w-y⟩ l c xs:=by
 rw[modeShort,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨ha,hy,hY,hz,ha',hy',hY',hz',hw,hd⟩,hc⟩:=hcheck
 rw[modeHyp,if_pos rfl] at hm
 have he:=List.all_eq_true.mp hc (Banner.width H-3) (List.mem_range.mpr (by omega))
 simp only[Nat.sub_add_cancel hli] at he
 exact squareOrdinary ha hy hY hz ha' hy' hY' hz' hw hd hp hh hf hdg hind hm.1 hP hS rfl
  hm.2 he (by omega) (by omega)
end Aster71.Swell
end
section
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
def SquareCard.short(s:SquareCard)(b χ G:ℕ):=
 decide (floorCash 8≤cash b 8∧floorCash 8≤Affine.squareFuel (Affine.squareLane s.money) b 8 ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e∧s.money≤χ∧s.g=G∧s.t=2) &&
 SquareAffine.lineChain s.money b 8 s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 modeShort s.a s.w s.z b 2 s.y s.g s.c s.xs

def ShortRange(b χ paid G i j:ℕ):=
 ∀L,i≤L→ L<j→ ∃(s:SquareCard) (x:Bevel.Window),
   s.short b χ G=true∧s.valid b 8 paid x=true∧x.lower≤L∧L≤x.upper

theorem ShortRange.of_runs(s:SquareCard)(hs:s.short b χ G=true)
  (hr:s.Runs b 8 paid i j):ShortRange b χ paid G i j:=by
 intro L hl hu
 obtain⟨x,hx⟩:=hr L hl hu
 exact⟨s,x,hs,hx⟩

theorem ShortRange.join{j':ℕ}(h:ShortRange b χ paid G i j)(h':ShortRange b χ paid G j j'):
  ShortRange b χ paid G i j':=by
 intro L hl hu
 rcases lt_or_ge L j with hh|hh
 · exact h L hl hh
 exact h' L hh hu

def ShortBlock(b χ paid:ℕ):=
 ∀G,G≤8→ ShortRange b χ paid G (132052*b) (132113*b+65000)

theorem JetTrace.square_short(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hu:Raw.index H=8)(he:Clipped.endWeight H=2)(hq:Banner.width (toE H)≤7)
  (hj:altitude (131071+D.natDegree) H<132113*H.totalDegree+65000)
  (hfee:mid_cost χ<(hits fam jets H).card)
  (hout:paid=1→ SufficientOutside ρ fam E H)(hc:ShortBlock H.totalDegree χ paid):
  False:=by
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 obtain⟨hl,hr⟩:=Bevel.slope_range H
 have hG:Bevel.topSlope H-H.totalDegree≤8:=by omega
 obtain⟨s,x,hp,hs,hi,hj⟩:=hc _ hG _ hi hj
 rw[SquareCard.short,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp
 rw[SquareCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hs
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl',he',hcash,hg,hz⟩,hchain⟩,hcheck⟩:=hp
 obtain⟨⟨hy,hpaid⟩,hwin⟩:=hs
 have hbudget:mid_cost s.money<(hits fam jets H).card:=
  lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left _ hcash)) hfee
 have hslope:topSlope H=H.totalDegree+s.g:=by omega
 rw[hz] at hwin
 rw[←hu] at hgate hfuel hchain hwin
 refine τ.square_finish (x:=x) (xs:=s.xs) g hh hn ht (by decide) (by omega)
  hslope.le (.inl hslope) he.le (.inl he) hgate hbudget hfuel hsmall hl' he' hchain hwin hi hj
  (hpaid.imp_right hout) ?_
 intro F _ _ ψ hψ hA
 rw[←hy] at hA ⊢
 refine modeShort_ready hcheck hψ (base_ne hh.prime.ne_zero) hA (base_degree H)
  ((base_index H).trans hu)
  ((SlopeTrim.base_pair H).le.trans ((Bevel.index_caps H).2.trans hu.le))
  ((SlopeTrim.base_slope H).trans hslope) hh.full.derivative
  (Plane.partial_width hh.full.derivative) hq ?_
 rw[modeHyp,if_pos rfl,Clipped.base_top]
 exact⟨.inr he,fun h=>by omega⟩
end Aster71.Swell
end
end
end
set_option maxRecDepth 42000
set_option maxHeartbeats 30000000
namespace Aster71.Swell
open Bevel Step14
private def c0_0:SquareCard:=⟨221664,89026,22167,1314365,2784,58878941901072071811830,2,0,27313,0,264147557326021934,⟨21466343,[⟨1,21466849⟩,⟨5821,24635279⟩,⟨15903,27074864⟩,⟨28629,36640134⟩,⟨43447,49989060⟩,⟨60045,66063695⟩,⟨78216,84968848⟩,⟨97806,105362866⟩,⟨118701,127122492⟩]⟩⟩
private theorem paid0_0:(c0_0).short 16 264147557326021934 0=true:=Kq
private theorem run0_0_0:c0_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2178807,27313,199521,2931,64906248830404445922,0,0,0,0⟩]) Kq
private theorem use0:ShortRange 16 264147557326021934 0 0 2112832 2178808:=
 (ShortRange.of_runs c0_0 paid0_0 run0_0_0)
private def c1_0:SquareCard:=⟨167440,67168,16724,997690,2100,19130382208589289765434,2,1,20820,0,264147557326021934,⟨16248361,[⟨1,16248867⟩,⟨4392,18638775⟩,⟨11998,20468922⟩,⟨21600,27674664⟩,⟨32780,37737905⟩,⟨45303,49862180⟩,⟨59012,64124768⟩,⟨73792,79511185⟩,⟨89557,95928404⟩]⟩⟩
private theorem paid1_0:(c1_0).short 16 264147557326021934 1=true:=Kq
private theorem run1_0_0:c1_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2170174,20820,150569,2211,21046679094424536592,0,0,0,0⟩,⟨2170175,2178807,20820,150676,2211,21083497731110167926,0,0,0,0⟩]) Kq
private theorem use1:ShortRange 16 264147557326021934 0 1 2112832 2178808:=
 (ShortRange.of_runs c1_0 paid1_0 run1_0_0)
private def c2_0:SquareCard:=⟨769767,308760,80277,4609043,9668,8622373084740216694002935,2,2,99214,0,264147557326021934,⟨74879105,[⟨1,74879611⟩,⟨20187,85864010⟩,⟨55153,94242405⟩,⟨99290,127323795⟩,⟨150684,173553972⟩,⟨208250,229251910⟩,⟨271268,294813912⟩,⟨339212,365545145⟩,⟨411680,441010910⟩]⟩⟩
private theorem paid2_0:(c2_0).short 16 264147557326021934 2=true:=Kq
private theorem run2_0_0:c2_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2166111,99214,692746,10227,9438915671550336070214,0,0,0,0⟩,⟨2166112,2178807,99214,693088,10196,9462768017089606539169,0,0,0,0⟩]) Kq
private theorem use2:ShortRange 16 264147557326021934 0 2 2112832 2178808:=
 (ShortRange.of_runs c2_0 paid2_0 run2_0_0)
private def c3_0:SquareCard:=⟨636030,254679,64688,3812650,7967,3984386535742424864335035,2,3,84842,0,264147557326021934,⟨61869029,[⟨1,61869535⟩,⟨16651,70928644⟩,⟨45493,77819745⟩,⟨81899,105083897⟩,⟨124291,143199730⟩,⟨171774,189142759⟩,⟨223754,243220453⟩,⟨279797,301562017⟩,⟨339572,363809394⟩]⟩⟩
private theorem paid3_0:(c3_0).short 16 264147557326021934 3=true:=Kq
private theorem run3_0_0:c3_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2145799,84842,571155,8428,4355478116630608311954,0,0,0,0⟩,⟨2145800,2178807,84842,572716,8428,4384704456252341961542,0,0,0,0⟩]) Kq
private theorem use3:ShortRange 16 264147557326021934 0 3 2112832 2178808:=
 (ShortRange.of_runs c3_0 paid3_0 run3_0_0)
private def c4_0:SquareCard:=⟨232787,93242,23217,1398669,2913,71340183897500116120282,2,4,32907,0,264147557326021934,⟨22672997,[⟨1,22673503⟩,⟨6096,25989507⟩,⟨16656,28508605⟩,⟨29984,38485114⟩,⟨45505,52436975⟩,⟨62889,69260354⟩,⟨81919,89058133⟩,⟨102438,110418580⟩,⟨124322,133207647⟩]⟩⟩
private theorem paid4_0:(c4_0).short 16 264147557326021934 4=true:=Kq
private theorem run4_0_0:c4_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2140720,32907,208739,3067,77935960678074965368,0,0,0,0⟩,⟨2140721,2178807,32907,209394,3067,78539312634192444606,0,0,0,0⟩]) Kq
private theorem use4:ShortRange 16 264147557326021934 0 4 2112832 2178808:=
 (ShortRange.of_runs c4_0 paid4_0 run4_0_0)
private def c5_0:SquareCard:=⟨302439,121242,30795,1819692,3787,204680794235623445848060,2,5,47435,0,264147557326021934,⟨29486058,[⟨1,29486564⟩,⟨7927,33798677⟩,⟨21657,37072718⟩,⟨38989,50045399⟩,⟨59170,68185487⟩,⟨81774,90061128⟩,⟨106520,115805483⟩,⟨133200,143579557⟩,⟨161656,173212406⟩]⟩⟩
private theorem paid5_0:(c5_0).short 16 264147557326021934 5=true:=Kq
private theorem run5_0_0:c5_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2153924,47435,271754,4006,223523476602798664532,0,0,0,0⟩,⟨2153925,2178807,47435,272101,3989,224645054590314555436,0,0,0,0⟩]) Kq
private theorem use5:ShortRange 16 264147557326021934 0 5 2112832 2178808:=
 (ShortRange.of_runs c5_0 paid5_0 run5_0_0)
private def c6_0:SquareCard:=⟨156606,63190,15734,923256,1966,14921896823093523581212,2,6,29634,0,264147557326021934,⟨15146182,[⟨1,15146688⟩,⟨4131,17396064⟩,⟨11288,19145657⟩,⟨20320,25953997⟩,⟨30838,35443591⟩,⟨42620,46874740⟩,⟨55517,60293108⟩,⟨69422,74768992⟩,⟨84253,90213824⟩]⟩⟩
private theorem paid6_0:(c6_0).short 16 264147557326021934 6=true:=Kq
private theorem run6_0_0:c6_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2178807,29634,140953,2070,16313732029959862809,0,0,0,0⟩]) Kq
private theorem use6:ShortRange 16 264147557326021934 0 6 2112832 2178808:=
 (ShortRange.of_runs c6_0 paid6_0 run6_0_0)
private def c7_0:SquareCard:=⟨101067,40935,10397,574018,1273,2631995859210964034196,2,7,20463,0,264147557326021934,⟨9605349,[⟨1,9605856⟩,⟨2676,11065173⟩,⟨7312,12239054⟩,⟨13164,16695376⟩,⟨19977,22875013⟩,⟨27610,30298835⟩,⟨35964,38991600⟩,⟨44972,48370112⟩,⟨54580,58376242⟩]⟩⟩
private theorem paid7_0:(c7_0).short 16 264147557326021934 7=true:=Kq
private theorem run7_0_0:c7_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2178807,20463,91017,1340,2857715342285002117,0,0,0,0⟩]) Kq
private theorem use7:ShortRange 16 264147557326021934 0 7 2112832 2178808:=
 (ShortRange.of_runs c7_0 paid7_0 run7_0_0)
private def c8_0:SquareCard:=⟨135274,54603,13869,734565,1698,8376387982998906433088,2,8,27297,0,264147557326021934,⟨12554127,[⟨1,12554633⟩,⟨3570,14504798⟩,⟨9754,16123250⟩,⟨17559,22123676⟩,⟨26648,30408466⟩,⟨36828,40331278⟩,⟨47973,51929473⟩,⟨59988,64439479⟩,⟨72804,77787100⟩]⟩⟩
private theorem paid8_0:(c8_0).short 16 264147557326021934 8=true:=Kq
private theorem run8_0_0:c8_0.Runs 16 8 0 2112832 2178808:=
 SquareCard.runs (xs:=[⟨2112832,2178807,27297,121752,1788,9112898680993532995,0,0,0,0⟩]) Kq
private theorem use8:ShortRange 16 264147557326021934 0 8 2112832 2178808:=
 (ShortRange.of_runs c8_0 paid8_0 run8_0_0)
theorem n4Ti:ShortBlock 16 264147557326021934 0:=by
 intro G hG
 interval_cases G
 · exact use0
 · exact use1
 · exact use2
 · exact use3
 · exact use4
 · exact use5
 · exact use6
 · exact use7
 · exact use8
end Aster71.Swell
end

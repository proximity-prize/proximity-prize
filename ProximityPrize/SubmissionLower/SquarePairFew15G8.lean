import ProximityPrize.SubmissionLower.SquarePairBridge
import ProximityPrize.SubmissionLower.SquarePairCut
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
noncomputable section
namespace Aster71.Swell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Bevel Step14
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def squarePairFewMoney:ℕ:=264939999998000000*1000/1003

structure SquarePairFewCard where
 a:ℕ
 w:ℕ
 z:ℕ
 p:ℕ
 l:ℕ
 e:ℕ
 c:ℕ
 y:ℕ
 xs:Nodes

def SquarePairFewCard.good(s:SquarePairFewCard)(b G:ℕ):Bool:=
 decide (floorCash 8≤cash b 8 ∧
  floorCash 8≤Affine.squareFuel (Affine.squareLane squarePairFewMoney) b 8 ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e) &&
 SquareAffine.lineChain squarePairFewMoney b 8 s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 pairCheck s.a s.w s.z s.p b 8 2 4 s.y G s.c s.xs

def SquarePairFewCard.valid(s:SquarePairFewCard)(b G:ℕ)(x:Bevel.Window):Bool:=
 decide (x.trim=s.y∧x.rebate=0) &&
 x.squarePair 981 1042 b 8 G s.a s.w s.z s.p 2 4 s.l s.e s.c

def SquarePairFewCard.lines(s:SquarePairFewCard)(b G j:ℕ):ℕ→ List Bevel.Window→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>decide (x.lower≤ i) && s.valid b G x && s.lines b G j (x.upper+1) xs

def SquarePairFewCover(b G i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃(s:SquarePairFewCard) (x:Bevel.Window),
  s.good b G=true∧s.valid b G x=true∧x.lower≤L∧L≤x.upper

theorem SquarePairFewCard.cover{s:SquarePairFewCard}{b G i j:ℕ}
  {xs:List Bevel.Window}(hs:s.good b G=true)(hx:s.lines b G j i xs=true):
  SquarePairFewCover b G i j:=by
 induction xs generalizing i with
 | nil=>
  rw[lines,decide_eq_true_eq] at hx
  intro L hl hr
  omega
 | cons x xs ih=>
  rw[lines,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  intro L hl hr
  by_cases ht:L≤x.upper
  · exact⟨s,x,hs,hx.1.2,hx.1.1.trans hl,ht⟩
  exact ih hx.2 L (by omega) hr

theorem SquarePairFewCover.join{b G i j k:ℕ}(h₁:SquarePairFewCover b G i j)
  (h₂:SquarePairFewCover b G j k):SquarePairFewCover b G i k:=by
 intro L hi hk
 rcases lt_or_ge L j with hl | hl
 · exact h₁ L hi hl
 · exact h₂ L hl hk

variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}
 {R H:Form k}{D:Polynomial k}{S:Axis k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]

local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

private theorem halfPair(F:Form k):Bevel.topPair F≤Raw.index F/2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[DoubleCut.tag_eq]
 have hx':Contact.ord x≤Raw.index F:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 rw[Contact.ord_eq] at hx'
 omega

theorem JetTrace.square_pair_few(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<132113*H.totalDegree+65000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H)
  (cards:∀G≤8,SquarePairFewCover H.totalDegree G (132052*H.totalDegree)
   (132113*H.totalDegree+65000)):False:=by
 have hpair:Bevel.topPair H=4:=by
  have hh:=halfPair H
  omega
 let G:=Bevel.topSlope H-H.totalDegree
 have hS:=Bevel.slope_range H
 have hG:G≤8:=by dsimp[G];omega
 have hs:Bevel.topSlope H=H.totalDegree+G:=by dsimp[G];omega
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 obtain⟨s,x,hgood,hvalid,hlo,hhi⟩:=cards G hG _ hi hj
 rw[SquarePairFewCard.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hgood
 rw[SquarePairFewCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hvalid
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl,he⟩,hchain⟩,hready⟩:=hgood
 obtain⟨⟨htrim,hrefund⟩,hwin⟩:=hvalid
 have hfee:=square_few_money hgrand hfew
 rw[←hu] at hgate hfuel hchain hwin
 refine τ.square_pair_finish g hh hn₀ hn₁ le_rfl (by omega) hs.le (Or.inl hs) ht.le (Or.inl ht)
  hpair hgate hfee hfuel hsmall hl he hchain hwin hlo hhi (Or.inl hrefund) ?_
 intro F _ _ ψ hψ hframe
 rw[htrim] at hframe ⊢
 exact pairReady hready hψ (base_ne hh.prime.ne_zero) hframe (base_degree H)
  ((base_index H).trans hu) ((SlopeTrim.base_pair H).trans hpair).le
  ((SlopeTrim.base_slope H).trans hs) hh.full.derivative (Plane.partial_width hh.full.derivative)
  ((Banner.width_bound _).trans ((base_index H).trans hu).le) ((Clipped.base_top H).trans ht)

theorem JetTrace.square_pair_eight_of(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=16∨H.totalDegree=17)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<132113*H.totalDegree+65000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H)
  (h16:∀G≤8,SquarePairFewCover 16 G 2112832 2178808)
  (h17:∀G≤8,SquarePairFewCover 17 G 2244884 2310921):False:=by
 refine τ.square_pair_few g hh hn₀ hn₁ hu ht hr hj hgrand hfew ?_
 rcases hb with hb | hb
 · rw[hb]
   exact h16
 · rw[hb]
   exact h17

end Aster71.Swell
end
namespace Aster71.Swell
open Step14 Bevel
set_option maxHeartbeats 36000000
set_option maxRecDepth 50000
section
private def K1a0:SquarePairFewCard:=⟨310687,123735,31923,49494,1861306,4120,226330599031878971917694,33153,⟨29182728,[⟨1,29183234⟩,⟨15993,38501710⟩,⟨43694,53923596⟩,⟨78659,86867121⟩,⟨119375,128702436⟩,⟨164980,176196359⟩]⟩⟩
private theorem K1a1:SquarePairFewCover 15 1 1980780 2110000:=
 SquarePairFewCard.cover (s:=K1a0) (xs:=[⟨1980780,2109999,33153,278209,4120,242083355540388780617,0,0,0,0⟩])
  Kq Kq

theorem n4ZD:SquarePairFewCover 15 1 1980780 2110000:=
 K1a1

end
section
private def K2a0:SquarePairFewCard:=⟨291723,117565,28803,47026,1753443,3895,179936870511600284315353,34006,⟨27555469,[⟨1,27555975⟩,⟨15195,36416519⟩,⟨41515,51142732⟩,⟨74737,82479595⟩,⟨113422,122253377⟩,⟨156753,167379498⟩]⟩⟩
private theorem K2a1:SquarePairFewCover 15 2 1980780 2110000:=
 SquarePairFewCard.cover (s:=K2a0) (xs:=[⟨1980780,2109999,34006,261548,3895,191396621172701909743,0,0,0,0⟩])
  Kq Kq

theorem n4ZE:SquarePairFewCover 15 2 1980780 2110000:=
 K2a1

end
section
private def K3a0:SquarePairFewCard:=⟨276773,110655,26114,44262,1661253,3663,141165719791734639521982,32739,⟨26055404,[⟨1,26055910⟩,⟨14302,34390757⟩,⟨39075,48200560⟩,⟨70344,77670540⟩,⟨106756,115107602⟩,⟨147540,157580749⟩]⟩⟩
private theorem K3a1:SquarePairFewCover 15 3 1980780 2110000:=
 SquarePairFewCard.cover (s:=K3a0) (xs:=[⟨1980780,2109999,32739,247752,3663,151901341024114090989,0,0,0,0⟩])
  Kq Kq

theorem n4ZF:SquarePairFewCover 15 3 1980780 2110000:=
 K3a1

end
section
private def K4a0:SquarePairFewCard:=⟨355226,141355,35621,56542,2141817,4700,384319564317065885224425,45073,⟨33464773,[⟨1,33465280⟩,⟨18270,44105236⟩,⟨49916,61669865⟩,⟨89860,99278348⟩,⟨136373,147073807⟩,⟨188473,201331214⟩]⟩⟩
private theorem K4a1:SquarePairFewCover 15 4 1980780 2110000:=
 SquarePairFewCard.cover (s:=K4a0) (xs:=[⟨1980780,2109999,45073,317963,4700,411910390602450175384,0,0,0,0⟩])
  Kq Kq

theorem n4ZG:SquarePairFewCover 15 4 1980780 2110000:=
 K4a1

end
section
private def K5a0:SquarePairFewCard:=⟨312109,125200,31550,50080,1878217,4152,234441423544956062881959,45508,⟨29453206,[⟨1,29453712⟩,⟨16182,38885335⟩,⟨44211,54521628⟩,⟨79591,87871696⟩,⟨120788,130221119⟩,⟨166933,178277481⟩]⟩⟩
private theorem K5a1:SquarePairFewCover 15 5 1980780 2110000:=
 SquarePairFewCard.cover (s:=K5a0) (xs:=[⟨1980780,2109999,45508,279641,4152,249334099159720609888,0,0,0,0⟩])
  Kq Kq

theorem n4ZH:SquarePairFewCover 15 5 1980780 2110000:=
 K5a1

end
section
private def K6a0:SquarePairFewCard:=⟨332816,134625,34733,53850,1988760,4444,312578090843749582821562,53693,⟨31383505,[⟨1,31384011⟩,⟨17400,41537636⟩,⟨47539,58473373⟩,⟨85582,94392797⟩,⟨129881,139960021⟩,⟨179500,191635062⟩]⟩⟩
private theorem K6a1:SquarePairFewCover 15 6 1980780 2110000:=
 SquarePairFewCard.cover (s:=K6a0) (xs:=[⟨1980780,2109999,53693,298394,4444,328549072258445232772,0,0,0,0⟩])
  Kq Kq

theorem n4ZI:SquarePairFewCover 15 6 1980780 2110000:=
 K6a1

end
section
private def K7a0:SquarePairFewCard:=⟨293200,117385,28759,46954,1737643,3863,180946181742582683731321,46949,⟨27438575,[⟨1,27439081⟩,⟨15172,36289511⟩,⟨41451,51024506⟩,⟨74622,82328599⟩,⟨113248,122071290⟩,⟨156513,167128656⟩]⟩⟩
private theorem K7a1:SquarePairFewCover 15 7 1980780 2110000:=
 SquarePairFewCard.cover (s:=K7a0) (xs:=[⟨1980780,2109999,46949,262246,3863,192781715298764357911,0,0,0,0⟩])
  Kq Kq

theorem n4ZJ:SquarePairFewCover 15 7 1980780 2110000:=
 K7a1

end
end Aster71.Swell
set_option maxHeartbeats 36000000
set_option maxRecDepth 50000

namespace Aster71.Swell
open Step14 Bevel
private def K8a0:SquarePairFewCard:=⟨345769,137795,33759,55806,2040065,4536,346747794019591632053252,55798,⟨32235888,[⟨1,32236394⟩,⟨17810,42624713⟩,⟨48658,59910235⟩,⟨87597,96652227⟩,⟨132939,143303053⟩,⟨183726,196193963⟩]⟩⟩
private theorem K8a1:SquarePairFewCover 15 8 1980780 2110000:=
 SquarePairFewCard.cover (s:=K8a0) (xs:=[⟨1980780,2109999,55798,309028,4536,369998519374180286760,0,0,0,0⟩])
  Kq Kq

theorem n4ZK:SquarePairFewCover 15 8 1980780 2110000:=
 K8a1

end Aster71.Swell

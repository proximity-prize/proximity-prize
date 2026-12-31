import ProximityPrize.SubmissionLower.SquareMode
import ProximityPrize.SubmissionLower.SquareConsume
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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

import ProximityPrize.SubmissionLower.Ceiling67
import ProximityPrize.SubmissionLower.SquareWindow
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Bevel
open Swell Biv Contact Banner
variable{a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M:ℕ}
def Ticket.ceiling618(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ)(x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i≤(131071+981)*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+981)*b)) 981 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 981 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.n0uE (x:Ticket) (hM₀:M≤1091) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.ceiling618 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hn:981≤h) (hh:h≤M) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L) :
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only [ceiling618,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain ⟨hM,hF⟩:=ready_sound hA
 obtain ⟨hN,hG⟩:=ready_sound hB
 obtain ⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed (131071+981) j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+981) by omega)
  unfold limitAt
  omega
 exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h => congrArg (b+·) (by omega:g=g₁)),he,Tilt.squareDown ha hn hr (hh.trans hM₀),
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  Tilt.square_from hM₀ hn ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def n0au(M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤1091→981≤h→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h

def n2rL(M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.ceiling618 M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   n2rL M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem n2rJ{xs:List Ticket}
  (hx:n2rL M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  n0au M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[n2rL,decide_eq_true_eq] at hx
  intro h L g hM hn hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[n2rL,Bool.and_eq_true] at hx
  intro h L g hM hn hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.n0uE hM hg hk hx.1 hn hh hl he hd
  exact ih hx.2 h L g hM hn hh hd (by omega) hr hg hk

theorem n0au.join(h₀:n0au M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:n0au M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  n0au M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hM hn hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hM hn hh hd hl he hg hk
 exact h₁ h L g hM hn hh hd he hr hg hk

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
section
def n0aj(b u i j:ℕ):=
 ∃a w l d c,n0ai b u a w l d c ∧
  Bevel.n0au 1042 b u a w w w u u l d c i j 0 u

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
open Clipped Bevel Aster71.Step14 Deck
section
theorem JetTrace.ceiling618(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hp:n0aj H.totalDegree (Raw.index H) i j)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):Widespread ρ fam E H:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,⟨N,hpage,parts⟩,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) (by decide) hn₀ hn₁
   (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have charge:=parts _ (Plane.partial_width hh.full.derivative) hq
 obtain⟨page,hchain,ha₀,h18,hw₀⟩:=QuotaAffine.page_basic hpage
 obtain⟨table⟩:=g.table
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 intro L hL hAL φ hφ hff
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=N.cost 5 (Banner.width (toE H))) (π:=S.swap l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF charge
 have small:Banner.width (toE H)*n/12≤Raw.index H*w/(6*Affine.stride (Affine.lane 31)):=by
  rw[Affine.laneStride]
  have hx:=Nat.mul_le_mul hq hn
  clear * - hx
  omega
 obtain⟨s,t,hs',hl',ht',he'⟩:=QuotaAffine.checked_march page.positive small hchain
 have hs'₀:Banner.width (toE H)*n<12*(s+1):=by
  rw[Nat.mul_comm 12]
  exact(Nat.div_lt_iff_lt_mul (by decide:0<12)).mp (Nat.lt_succ_of_le hs')
 have hcash:mid_cost (Affine.budget (Affine.lane 31) H.totalDegree (Raw.index H)) <
   (hits fam jets H).card:=by
  simpa[Affine.lane,Affine.budget] using hh.raised
 obtain⟨k,hk,hk',hb⟩:=rejectAffected (χ:=31) hh.full table hh.raised hgate hcash hh.band
  hh.short hh.mixed hφ hff ρ h₀ hroof page
  (r:=N.cost 5 (Banner.width (toE H)) n) ⟨s,t,hs'₀,hl',ht',he'⟩ τ.tight he
  (fun z hz i j h₁ h₂=>τ.upperSevenFurther hh hu hμ hφ hallow hy hz h₁ h₂)
 exact⟨table,y,a,w,l,n,k,h₀,hroof,page.large,page.labels,page.bound,page.small,
  hn,hk,hk',ha₀,h18,hw₀,hb⟩

private def n0l2:Nodes:=⟨4777517,[⟨1182,4777517⟩,⟨1455,4777517⟩,⟨1927,4777517⟩,⟨2524,4934147⟩,⟨3219,5386066⟩,⟨3997,5967740⟩,⟨4848,6671385⟩,⟨5767,7487670⟩,⟨6746,8402610⟩,⟨7783,9407641⟩,⟨8872,10491220⟩,⟨17744,20149359⟩]⟩
private theorem n0l3:n0ai 18 6 38062 17744 212780 445 42518031956957508698:=by
 refine page67 (N:=n0l2) Kq (by decide) (by decide) (by decide) ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0l0:n0au 1042 18 6 38062 17744 17744 17744 6 6 212780 445 42518031956957508698 2376936 3254493 0 6:=
 n2rJ (xs:=[⟨37226,645,2509726,73349356963124596,0⟩,⟨37563,627,2678670,76251585804009199,0⟩,⟨37915,609,2861968,79401078604597920,0⟩,⟨38295,593,3054371,82717231963284596,0⟩,⟨38684,578,3254492,86170798315314605,0⟩]) Kq
private theorem n0l1:n0au 1042 18 6 38062 17744 17744 17744 6 6 212780 445 42518031956957508698 3254493 4279321 0 6:=
 n2rJ (xs:=[⟨39080,564,3461252,89744684112647201,0⟩,⟨39480,551,3673063,93413164937814710,0⟩,⟨39449,519,3891314,97074637353821814,0⟩,⟨39856,508,4118983,101009274781962960,0⟩,⟨38786,445,4279320,103677337519191965,0⟩]) Kq
theorem n0lZ:n0aj 18 6 2376936 4279321:=
 ⟨_,_,_,_,_,n0l3,(n0l0.join n0l1)⟩

theorem JetTrace.n40D(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=18)(hu:Raw.index H=6)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 exact τ.ceiling618 (i:=2376936) (j:=4279321) g hh (by omega) hn₀ hn₁
  (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact n0lZ)
  (by omega) hj

end
section
private def n4Zf:Nodes:=⟨28022289,[⟨4737,28022289⟩,⟨7828,28022289⟩,⟨13181,29178573⟩,⟨19938,33338572⟩,⟨27807,40698748⟩,⟨36620,49935084⟩,⟨46268,60211194⟩,⟨92536,110220076⟩]⟩
private theorem n4Zg:n0ai 15 8 175278 69402 852742 1481 19334714352801556280310:=by
 refine page67 (N:=n4Zf) Kq (by decide) (by decide) (by decide) ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n4Y9:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 1980780 2400288 0 8:=
 n2rJ (xs:=[⟨157956,2354,2158627,25042927915692092014,0⟩,⟨158375,2303,2239859,25446951294444786050,0⟩,⟨159272,2303,2309278,25801073515608026101,0⟩,⟨159846,2303,2353699,26029572517507622410,0⟩,⟨160159,2303,2377922,26154891671164604358,0⟩,⟨160323,2303,2390614,26220671042680960925,0⟩,⟨160406,2303,2397037,26253992433233206170,0⟩,⟨160448,2303,2400287,26270861694164306601,0⟩]) Kq
private theorem n4Ze:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2400288 2457553 0 8:=
 n2rJ (xs:=[⟨160469,2303,2401913,26279298298301401352,0⟩,⟨158552,2162,2403476,26286751619448341693,0⟩,⟨158582,2162,2405949,26298953313276308848,0⟩,⟨158628,2162,2409741,26317667830583987253,0⟩,⟨158699,2162,2415593,26346565760004245190,0⟩,⟨158808,2162,2424579,26390959645011212733,0⟩,⟨158971,2162,2438015,26457413346579229838,0⟩,⟨159208,2162,2457552,26554178272575725133,0⟩]) Kq
private theorem n4Za:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2457553 2872221 0 8:=
 n2rJ (xs:=[⟨159542,2162,2485085,26690832710868465008,0⟩,⟨159990,2162,2522016,26874652516847277424,0⟩,⟨160557,2162,2568756,27108155547449144745,0⟩,⟨161229,2162,2624152,27386133265040182265,0⟩,⟨161972,2162,2685400,27695030204315047013,0⟩,⟨162738,2162,2748545,28015183076522667788,0⟩,⟨163479,2162,2809628,28326513418507404140,0⟩,⟨163469,2115,2872220,28637688924621275825,0⟩]) Kq
private theorem n4Zb:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 2872221 3288856 0 8:=
 n2rJ (xs:=[⟨164231,2115,2936430,28963210420253465946,0⟩,⟨164975,2115,2999123,29282652059469143703,0⟩,⟨165669,2115,3057603,29582049268232181200,0⟩,⟨166275,2115,3108668,29845396897328386341,0⟩,⟨166773,2115,3150632,30063407313985697960,0⟩,⟨164672,1974,3189185,30249320923946756414,0⟩,⟨165182,1974,3235228,30477223636174458134,0⟩,⟨165776,1974,3288855,30743598979150512578,0⟩]) Kq
private theorem n4Zc:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 3288856 3781339 0 8:=
 n2rJ (xs:=[⟨166448,1974,3349524,31046158462296758666,0⟩,⟨167187,1974,3416241,31380349549833414302,0⟩,⟨167940,1974,3484223,31724811618485158410,0⟩,⟨168683,1974,3551302,32066521141475234185,0⟩,⟨169397,1974,3615763,32396333890684191543,0⟩,⟨170066,1974,3676161,32706628655847736875,0⟩,⟨170679,1974,3731503,32992016688754395264,0⟩,⟨171231,1974,3781338,33249870837722817595,0⟩]) Kq
private theorem n4Zd:n0au 1042 15 8 175278 69402 69402 69402 8 8 852742 1481 19334714352801556280310 3781339 4101016 0 8:=
 n2rJ (xs:=[⟨171719,1974,3825395,33478505903178524674,0⟩,⟨172145,1974,3863855,33678608463952515936,0⟩,⟨172512,1974,3896988,33851379841468464726,0⟩,⟨168149,1763,3927645,33995189755138282001,0⟩,⟨168543,1763,3967471,34185965070104036118,0⟩,⟨169048,1763,4018516,34431104251674950507,0⟩,⟨169686,1763,4083005,34741788362791516276,0⟩,⟨169865,1763,4101015,34829150987266520787,0⟩]) Kq
theorem n4Y8:n0aj 15 8 1980780 4101016:=
 ⟨_,_,_,_,_,n4Zg,(((((n4Y9.join n4Ze).join n4Za).join n4Zb).join n4Zc).join n4Zd)⟩

theorem JetTrace.n40G(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=15)(hu:Raw.index H=8)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 exact τ.ceiling618 (i:=1980780) (j:=4101016) g hh (by omega) hn₀ hn₁
  (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact n4Y8)
  (by omega) hj

end
end
end Aster71.Swell
end

import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.FrontEight
import ProximityPrize.SubmissionLower.PeakLow7114
import ProximityPrize.SubmissionLower.PeakExtended7114
import ProximityPrize.SubmissionLower.FrontEight
import ProximityPrize.SubmissionLower.PeakVariableSeven18
import ProximityPrize.SubmissionLower.PeakLimited6x13
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Swell Aster71.Bevel
/-- Heights up to this bound are excluded by a separate interpolation
calculation for the given total degree and index. -/
def cutoff(_b _u:ℕ):ℕ:=600
def Pending(b u h:ℕ):Prop:=
 600<h∧cutoff b u<h ∧
  ((u=5∧b=15)∨(u=6∧2≤b∧b≤17)∨(u=7∧9≤b∧b≤17))
def Discharged(b u h:ℕ):Prop:=
 AtHeight b u h∨ ∃U,0<U∧U≤952∧h≤U∧LocalAt U b u h
theorem isolate{b u h:ℕ}(hm:h≤952)(hc:Outstanding b u):
  Discharged b u h∨Pending b u h:=by
 rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
 · by_cases hh:h≤600
   · exact Or.inl (.inl (nB0G.apply Dp hh))
   · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
 · interval_cases b
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0P.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0Q.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0R.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0S.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0T.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0U.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0V.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0W.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0H.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0I.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0J.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0K.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0L.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0M.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0N.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0O.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
 · interval_cases b
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB05.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0X.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0Y.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB0Z.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB00.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB01.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB02.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inr ⟨600,by decide,by decide,hh,nB03.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · by_cases hh:h≤600
     · exact Or.inl (.inl (nB04.apply Dp hh))
     · exact Or.inr ⟨by omega,by change 600<h;omega,by decide+kernel⟩
   · exact Or.inl (.inl (fun L g hd hL hg=>nu2F h L g hm hd hL hg))
def Remaining:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   Pending H.totalDegree (Raw.index H) D.natDegree→False
theorem pending_of_trace{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):
  Pending H.totalDegree (Raw.index H) D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(Swell.bounds hh.band).2.2.2.1
 by_cases hex:H.totalDegree=8∧Raw.index H=7
 · exact(τ.haltEight g hh hex.1 hex.2).elim
 rcases ordinary_split hh.band hex with hp | hp
 · exact(τ.haltAtHeight g hh hu (fun L g hd hL hg=>hp _ L g τ.short hd hL hg)).elim
 rcases isolate τ.short hp with hr | hr
 · rcases hr with hr | ⟨U,hU,hlim,ht,hp⟩
   · exact(τ.haltAtHeight g hh hu hr).elim
   let _:NeZero U:=⟨hU.ne'⟩
   exact(τ.haltLocal hlim ht g hh hu hp).elim
 exact hr
theorem finish(close:Remaining):PrimeExclusion:=by
 intro f D S R H τ g hh
 exact close τ g hh (pending_of_trace τ g hh)
theorem short_closed:PrimeBelow 600:=by
 intro f D S R H hd τ g hh
 exact(pending_of_trace τ g hh).1.not_ge hd
end Peak7114Low
end
end
section
set_option backward.isDefEq.respectTransparency false
/- Finish the short-height certificates before opening the two region
branches, limiting the number of simultaneous interpolation checks. -/
noncomputable section
namespace Aster71.Swell
open Finset Banner Bevel
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z Q:ℕ}{xs:List Node}
/-- The sample bound needs the actual width of the selected form only. -/
structure RegionCard(b u Q a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤Q→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem regionCard(h:pageMix b u a w l e i x xs=true)
  (hQ:Q≤u)(hs:∀q,start u≤q→ q≤Q→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  RegionCard b u Q a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>bdr_mix ha.positive (hk.trans hQ) ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv
theorem plainRegion(hp:pageMix b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→ quickCheck a w b u q i x c xs=true):
  RegionCard b u Q a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine regionCard hp hQ ?_
 intro q hq hk
 refine quickBound ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
theorem rapidRegion18(hp:pageMix b u a w l e 0 x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→ Prefix71.rapid a w b u q 0 x c xs=true):
  RegionCard b u Q a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine regionCard hp hQ ?_
 intro q hq hk
 refine rapidBound18 ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
/-- Cover the half-open altitude interval from i through j - 1, for widths at most Q. -/
def RegionPlan(b u Q i j:ℕ):=
 ∃a w l d c,RegionCard b u Q a w l d c ∧
  Bevel.Coverage b u a w w w u u l d c i j 0 u
end Aster71.Swell
end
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
open Clipped Bevel
theorem Trace.haltRegion{Q:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:RegionPlan H.totalDegree (Raw.index H) Q i j)
  (hw:Banner.width (toE H)≤Q)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
   (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hw
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
end
namespace Aster71.Bevel
set_option autoImplicit false
open Swell
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
private def nrg6:List Node:=unpackNodes 51 0 8 18 64 1 8909578 0x297d5cca38433283e1cc3fa6ccd7aaa669b8df31e982991e4c80256b7cc928ef3073b40072626662fbacc5248598d88c3384c4f3203e7cc7d0ab31e3d5cc2f350cd1615667058f315a7c9915318019c85cc624bf304c44004a3ea6560b5cc32615988210334d797311fa6cc1b2d8cc6908331954ccc6195331773ccc5a0233158b0cc525133139b4cc4a833311a4ccc429b330fa78cc3a9c330da4ccc3286330b9d0cc2a5c3309904cc1dea3300000cc00003300000cc00003300000cc00003300000ccbc2c332ec68ccb83432 (unpackNodes 50 35256 10 19 40 9690 12801267 0x7f9bb8cff920c65fb87232fd371197e5108cbf00ec65f6b6e32faa87197cf4d8cbe478c65f089e32f75cb197b31f8cbd564c65e875a32f3071197913d8cfc156465dda7232ed3211975b6d8cba60b465cedaa32e528919715798cb7fedc65ba0ce32d9c8f196b1d48cb4947c659c09232c9471192d39c4051cab99a000000034f5a4da291d33488548ce2186834 ([]))
private theorem niB3:RegionCard 15 5 5 153000 73448 1192527 2398 6220673469360512166463:=by
 have hp:pageMix 15 5 153000 73448 1192527 2398 0 8909112 nrg6=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmy6:Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6220673469360512166463 2104000 2753225 0 5:=
 agreeS (xs:=ticketRows 152985 2398 65 0 0 10 0x231f48c0d519982207015016444c7632d2fe6ceb60e028b6c086ced83516a6500e2214ed56f0877cf29dcf8d3754429920c206755685fe84ca0c7f9292d43eb18acf9e78138993823339b7b3844bf1445dabba7044752af21418bcae6c19e24a6850639df38a5634314518a94d058253b4c26386147c98f56c201f06) Kq
private theorem nmy7:Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6220673469360512166463 2753225 3565901 0 5:=
 agreeS (xs:=ticketRows 152985 2398 65 0 0 6 0x29e6ced2eda7b5c0406db34a652b1c11105c1c51c407b56d829f0b5a363c392f5a8c764e1ff3136df8075fb3d01226be17b25542896e3b6322c644d70831c915dd7a24c137f88b22c9ad9) Kq
theorem nw9m:RegionPlan 15 5 5 2104000 3565901:=
 ⟨_,_,_,_,_,niB3,(nmy6.join nmy7)⟩
private def nrh5:List Node:=unpackNodes 1 0 9 19 64 1 8547516 0x6ac00d1fcbf8d0bebf853216c97c4872ecdfbbf8a3af7932929e65cac99f8c900df827f98649f1a993c4ffbf87521b2e4e006cac04eff8bdaaff8bacd3f8b7b03f8488b2c96c1cf2fb09cff88a6b993222ee64a83c9f8a37b1f82016c647e8559498a73f858ae52e39d6ec98bdbff884a31f833264ca319b0c93046cc92ee88c92d7fac92c0c6c92a8ecc92906ac92773ec925d6ec9242f4c9227dac920c1ec91efc2c91d2cec91b75aca19700c91785cc915934c91398cc911974c90f8f0c9095e2c900000c900000c900000c900000c900000c92ec78c92e00ac8 (unpackNodes 100 87367 11 21 41 18692 19710585 0x8248bc59822ad45882486459822a74588247fc59822a0c588247845982298c588247045980efc4587fee04597fb19c587fad34597f6bac587f6184597f19c4587f086c597eb8dc587e9ea4597e4534587e1fbc597db9bc587d85bc597d0f8c587cac1c587c599c597bc0cc587b514c597a97145879ffe4597917945878490c59365ed9fa2b6c399600000000207119312ae249951559f8cb0aa150662a64a195 ([]))
private theorem niC2:RegionCard 2 6 6 153000 60624 496520 2014 4963791333186566049301:=by
 have hp:pageMix 2 6 153000 60624 496520 2014 0 8547050 nrh5=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmB1:Coverage 2 6 153000 60624 60624 60624 6 6 496520 2014 4963791333186566049301 1391000 1426361 0 6:=
 agreeS (xs:=ticketRows 152998 2014 64 0 0 4 0x8f906c00d48a7269000570ee23cab88e1ba808c9000158ec28ec578dcb50befa000055672e3a996151cdac09a0001549b1) Kq
theorem nw9v:RegionPlan 2 6 6 1391000 1426361:=
 ⟨_,_,_,_,_,niC2,nmB1⟩
private def nrh6:List Node:=unpackNodes 1 0 10 19 64 1 7217557 0x72d3084f92db426b5bb0d388d769ff14f284ed0ca3505a7cc6ae02a309ef63e84cb0d98d3621f5a9dba2109c16c94f95d9a9abafc1e13d555109003320034d80427a190e13526b469bdc0f4ff2b174273f00da827c8c3561b6284efc8d4264b1006994d90d4da8b684da73727c8acd0d4a8a8d09d0b0d84cf9949a87a174d43ba3a6a1d166350e2999a86d9e0d3356c26a19dab350c7b89a8602b4d42e2c46a15fec34ca89f9a850158d425dca6a11ced35085389a83d960d31c82e6a0d02b3505de79a829c30d4123d06a07be434c335f9a8142d0d4074e26a00c6f35000001a860bacd2 (unpackNodes 105 94459 11 21 42 19155 19587987 0x88fb349588dd649488dd549488dd449488dd249488dd149487acdc948778e49487679c9487551c9487413494872bbc9487149c9486fb949486e06c9486c2f49486a2dc94867fe49486599494862f94948601649485ce6c9485960494855754948511849484c35494846b8c9484086c94839804948317e49482850c9481dbbc943af042162f1749ac00000000234c09422ea9e9ab172bf8d50bc9306d2e4ce1ab2dfd89aa ([]))
private theorem niC3:RegionCard 3 6 6 153000 63851 729035 2280 5734434961837369504425:=by
 have hp:pageMix 3 6 153000 63851 729035 2280 0 7217091 nrh6=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmB2:Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 5734434961837369504425 1570000 1604656 0 6:=
 agreeS (xs:=ticketRows 152997 2280 64 0 0 3 0x29d00aaea74871d7c00187c2fa68b07a781cb342300060cb869870fcbdb0ec7ad400180612) Kq
theorem nw9w:RegionPlan 3 6 6 1570000 1604656:=
 ⟨_,_,_,_,_,niC3,nmB2⟩
private def nrh7:List Node:=unpackNodes 109 0 9 19 64 1 6114155 0xf143fb4f1103b5f05d9b55fc346d8f690daeecb7b5be0d3472fdac01ec81bb4ebe2fb52ef4e00bbc7148e90b5b48b2c0da5cea26ee68f3b5e474db4e3035b5e0f19b5592f06d850d6dadc13fb5adb17472b83001d5979b4d25c7b52985800a4bfd48c9479b476a9adb4dbfc6dbe75bb5b75cfb4479406e45f526d449946d437926e41a806d4012a6d3e6846d3cee86e3acfc6d38e1c6d36dc06d34fa66e3283a6d3032a6d2dc7e6d2b74e6e28a226d25ea66d234166e202d86d1d2d46d1a1726d170586e13ab06d105c86d0cff26d05abe6e000006d000006d31d2c6c (unpackNodes 109 99778 11 21 40 20735 20647379 0x8c0d54b18c0d3cb18bef7cb08c0d24b18c0d14b18bef4cb08c0cf4b18c0ce4b18bef0cb08c0cb4b18c0c9cb18beeccb08c0c64b18bee8cb08c0c24b18c0c04b18abb34b08a62acb18a477cb18a0c4cb08a08ccb189e484b1899f04b0898f9cb1894074b08925b4b188e6bcb188826cb0884e7cb187f1ecb1876a9cb0870c5cb13d3aba2230e5e9b500000000249b0148308db1b41832e8da0c28286e ([]))
private theorem niC4:RegionCard 4 6 6 153000 65482 516137 1801 6254712585016894406883:=by
 have hp:pageMix 4 6 153000 65482 516137 1801 0 6113689 nrh7=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange4:=Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6254712585016894406883
private theorem nmB3:pageRange4 1650000 1691288 0 6:=
 agreeS (xs:=ticketRows 152996 1801 64 0 0 10 0xb48a79044a82ee0f830673a5ed114776b92798aae0b19b9c9b404b7599d79f8d082c669872cf0e167516360f4e0a19926fb388b77fe68a037d82866029acd38d84505b211be09196eddb315a4c2bc296c3782465769acb7444f87dca609e08994c6eb2aaabd2884d25a682264f37eca449094c675d74a08993517) Kq
private theorem nmB4:pageRange4 1691288 1753753 0 6:=
 agreeS (xs:=ticketRows 152996 1801 64 0 0 10 0xb75fcd010b9d6ff30006b0a62dc1b6ebc0299a982101a8e0fb6bf4e128c49ed7184069e28ad9e0d524a923693e0f1a6335b62f37136c1721f183c693546d796b15a8b7fdc4e0e1a376cb5a0ea9fbd6cdb12838688a56d56dd45c76a398de0d1a0dbdb51534c2fec99dd783467e246d33bec83aa1afd760c19e364) Kq
private theorem nmB5:pageRange4 1753753 1782951 0 6:=
 agreeS (xs:=[⟨130970,1801,1782950,13281360234603233093,0⟩]) Kq
theorem nw9x:RegionPlan 4 6 6 1650000 1782951:=
 ⟨_,_,_,_,_,niC4,(nmB3.join (nmB4.join nmB5))⟩
private def nrh8:List Node:=unpackNodes 1 0 10 19 64 1 9186888 0x70e5287b81d0c3cb1c8cd78620ca36ebd887abdbc36058c8c6dda0b70f6c0ff878aafa0d7569ddb2d3d070f3ed0a5114f0c9b39d8a61ecb8df0e802fc003235e43d8afae1e4d9066bba24251af78643d28ae1b02539836da6ea87abefa43c43fa06a882e2d9d20cd8797c62a887cce4d9965490f4726a874dba39b26a8a4d833d7e6c192fd360c3709b05e9b0d82de8c6c96065360a9719b051418d826da26c128433608d521b242858d81f5166c0eab13606d441b032854d81745c6c8a84f3604b8a9b021688d80a1f26c0000036000001b200000d8000006c00000360c8e19b062ce4d7 (unpackNodes 108 94358 11 21 42 19547 20718357 0x8bff84ac8be184ab8be144ab8be0f4ab8be0acab8be054ab8bfdb4ac8bdf9cab8bdf2cab8bdec4ab8bde44ab8bddbcab8bfaecac8bdc94ab8bdbecab8bdb2cab897a5cab882fccab881174ac87b37cab876c24ab871d9cab86c6dcab8666acab85fbccab85a0f4ac84feccab846884ab83bebcab82fe24ab822284ab814244ac3a7482202e8681b30000000022c839472e0f99b316d2b8d90b76c06e2d8859b32d2309b2 ([]))
private theorem niC5:RegionCard 5 6 6 153000 65158 1047912 1811 6806236124646598084089:=by
 have hp:pageMix 5 6 153000 65158 1047912 1811 0 9186422 nrh8=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange7:=Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 6806236124646598084089
private theorem nmB6:pageRange7 1750000 1811782 0 6:=
 agreeS (xs:=ticketRows 152995 1811 64 0 0 10 0xb8b87465e9eaf77f7346e9516e15daa5b256d26b9cd1b86fcb7f5bc01d5de3e0f72e6da2cede531ce0ce6884c1cb9b4a54b73369f056e8bab47286cafd6db7768fd1929c691ca1b113bb68897434d3e34d97246bda02d90b3a27d48935b1c91ae082b5fd113265ae15317206b2a12d7659d58b84e27e1c81abf3a) Kq
private theorem nmB7:pageRange7 1811782 1915313 0 6:=
 agreeS (xs:=ticketRows 152995 1811 64 0 0 10 0xbdde33af74d6c55975874e6c2f55eff1ecd5f42f9d61d1088bccf195317c43253750739d7ef0ff68b7c418d815d41cbb78bbb00088c7094d95748723e42ecaf9da0e1fb0e1dd21c670abaa801c8e07619b974270fa0ee89a19890d7b255dd09c167db9a3eec6fbbaed0573a6fb9dae4bb3b3bb5c34355ce9bc9de) Kq
private theorem nmB8:pageRange7 1915313 1961246 0 6:=
 agreeS (xs:=ticketRows 152995 1811 64 0 0 2 0xbf5efc2591a748e100077b476f97edef259e054ac001d77f1) Kq
theorem nw9y:RegionPlan 5 6 6 1750000 1961246:=
 ⟨_,_,_,_,_,niC5,(nmB6.join (nmB7.join nmB8))⟩
private def nrh9:List Node:=unpackNodes 1 0 10 19 64 1 8624455 0x733318916fdf9b71319149e41db12da7ff6d8b66c8ddc1f3625df36b12960201b2c52ab71b5b0224827b8a4ab42836f5a41c4ba70ee240062000688288973775c4aa20f0da79634a56352c8966e72b6c4d1d06dbe01112dc85f894917e0db1e79db7ada6b12b2654521094f9b93fef22597e0b121d42336ce46b9b66f49cdb362266d9a49836ccbda9b6629a4db2f9666d96e9236cb0049b65444cdb280906d0016d00098f71b648704db21ff66d1004f36c777d9b637534db196906d8b8ee36c53249b624d68db0bc946d8000036c00001b600000db000006d8000036ccbed9b663c34d9 (unpackNodes 1 866 11 21 43 19794 20691858 0x994635279945f5279945c5279927c52699454527994505279926f5269944652799440d279925f52699434d279942e52799426d2799242d2699415d279940c5279922652698c6cd2795d6852795805d26955e9d279519752794ccf527945b5d269419c52793b04d27931d7d2692b4e527921e25279156b52690af35278fce5527477aa2933b572a250bc2806d2f45f1b73aec522523186948177df8dc3a7282253a13fa2400000000 ([]))
private theorem niC6:RegionCard 6 6 6 153000 65985 952101 1748 7225498295105518931986:=by
 have hp:pageMix 6 6 153000 65985 952101 1748 0 8623989 nrh9=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange10:=Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7225498295105518931986
private theorem nmB9:pageRange10 1770000 1830207 0 6:=
 agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xbe6d3886566d47227e46fb4faf7ebe47c81f58179f79bcb39bd951a01e2ec7f627de6eb286f4bc31654be1c6b9f69b8e09bcd9cba04bfb14927da6dd062f20d121910e65ae9f51b5a27bc36282a72f8385a7d46d0b3aefa320043aebb805f41b2b75bbad6b019918e02e7d06c6536ee3db2b629844939f41b1039) Kq
private theorem nmC0:pageRange10 1830207 1929242 0 6:=
 agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xc380e147a3d9e8ad71e75c0670bfa319497d30cb2009d479bc274e55599134dc1802747c0307a843063e9374fdfe9cf664c163259d7e7321487fa7339670369f82e7b61d8d5fc9ca64ec057ec660293a5c67f271fe2aff53a3d937a94595fb1c58c6bf59e90d6fb04c3a7ec70d016fb796ac3a5b99465f91c0f43) Kq
private theorem nmC1:pageRange10 1929242 2072508 0 6:=
 agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xcacce7570f263c287547e7eef27f1f2ca5595f01dd21f62e1c9281aa83c086f747487c8d8f214545aa430ba411cf1ee3e4c77ea1cfa00526b373c7a92bb1aac63e01a99dbd5cc1e6577c5f9f3a90043a2b973078bfd3151ec9c70da17395c99dfa71c4a6a47d9778defc72677261310144869eeca2091c79d9896) Kq
private theorem nmC2:pageRange10 2072508 2139541 0 6:=
 agreeS (xs:=ticketRows 152994 1748 64 0 0 3 0x335b18e32b4b57c280020a594cc483207a10909e40008089372e684d24ff0333f5d51fdc94) Kq
theorem nw9z:RegionPlan 6 6 6 1770000 2139541:=
 ⟨_,_,_,_,_,niC6,((nmB9.join nmC0).join (nmC1.join nmC2))⟩
private def nri0:List Node:=unpackNodes 1 0 10 19 64 1 7146295 0x782148a3bd72c50bdeb8db8f6eaa67675289ef392b725ea246eeafa71474d1d8a0b9378db73c05bae696b14449945296e9a9bbc5e1a28e0715138033c0037a2c451b7372275727a6e4106052f5860c5151521b929fcc37676888a32a33c504f7a86d9e0d8dd603d68a1c1a5a9494424ddb3e69145615e89d0bdb1ba828d4dc3fd4c6e1f293370f2fd1b876358dc396466e1bed8374d6f79b8679f0dc31cd86e17dc1370b63c1b856a4cdc290226e1364f37490941b84337cdc1f00a6e0e2a2370665e9b82d970dc1406e6e8883737038521b8162fcdc07f326e0000037000001b864d7cdb (unpackNodes 110 99454 11 21 42 19904 20227388 0x8e1084c18e1074c18e1064c18e1044c18e102cc18e1014c18e0ffcc18e0fd4c18e0fbcc18e0f94c18e0f74c18e0f44c18e0f1cc18d3714c18c3044c18c145cc18bf604c18bd4e4c18bb0a4c18b88dcc18b5d14c18b2cccc18af74cc18abbdcc18a799cc18a2f64c189dc04c1897dc4c18912dcc18898ecc1880cf4c1876b74c13d6d622a30fa89bb0000000024b1114d30acd1bb182e68dd0c2f70703053a9bb300631ba ([]))
private theorem niC7:RegionCard 7 6 6 153000 66349 913390 1974 7397215540764831937066:=by
 have hp:pageMix 7 6 153000 66349 913390 1974 0 7145829 nri0=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange14:=Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7397215540764831937066
private theorem nmC3:pageRange14 1810000 1876902 0 6:=
 agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xc3016253e67c22c163c728e970a5da81481a55c758f1c8484c22c61c308acde6363671958f0709f47c96c4a9d98d9c4642c157c5a5a0adc7d1630709c8703dd32f0b6044f9d8c1c0a98c095a8d49ea3ce7062c6fb83f011e6e265afd0e398b1bd6b6bff7ba49ab6cd4f96266efd76ff00105d5dd3ba55899baed6) Kq
private theorem nmC4:pageRange14 1876902 1967217 0 6:=
 agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xc7a958d2aea16ba35707811c31c358cf99e096e055c1dd5bfc670c273e07a8a35568769c3717dfc9fea9ffa7a95a1d82bcc58476c1364ed8fd6427579af1463955dab561385909d3f4ac4ad6cdc1592b9616467480a71109c039ab534669919d0108c3d6c6ea05384db564273879f0db2ec9722561089909cc2c6) Kq
private theorem nmC5:pageRange14 1967217 2121359 0 6:=
 agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xcfa366f0dea66b8f4ca817a3b3b46b6f352c9feb532a01f99cdff66175bd230fd59c7f82933490d18929d4554d671fa0afcc467b3af8c8d5165907d82eb2dc59546dd54bda5641f21e5ca99bf1133269d935847b8c3f2742de067abcef7d611ea7a1c90694e3f99316bf57a79b0cf2162da0b44c90b755e9e3852) Kq
private theorem nmC6:pageRange14 2121359 2317836 0 6:=
 agreeS (xs:=ticketRows 152993 1974 64 0 0 8 0xd9432e3829540c630008d782f5d6333a5100a0cf140a2a2a7d62d853ad4f49add4f289324f544e417bdf8c3c313ca1f9f1d3f82f8610307c684e6869d3b4b551479e77af4c139a15114d1af604db38ab2574d483eb6b42a6514cbe0ced453520acb4) Kq
theorem nw9A:RegionPlan 7 6 6 1810000 2317836:=
 ⟨_,_,_,_,_,niC7,((nmC3.join nmC4).join (nmC5.join nmC6))⟩
private def nri1:List Node:=unpackNodes 1 0 10 19 64 1 8058349 0x775ae8b7b83845cbd4a8de8e3dea7f59aa8b6ec1d37a5e7bc70e862516f39a88b8b6d60dd6eb75bee398f1743b67539687d9bfbdd462ddc7ad1680325003673d45bae8ae2e54fee6f3f56e53b420fc5d47e69be28aa637e3fae8b70e4dc5c4c7486e97c4adf5c45c8b9ae44a9c8c850deab12b17517cd8b4fc3a9be7ab2cde3c2306f9d2a4378e3f51be6e290de359b06f99cba378c7091bc60264df2de646f1609737ca72b1bc4fa5cdf257066f1196d37884019be3cf34de1c2ac6f8cc743785c821be28e4cde11d566f079f737c31f49bc13a14df0707c6f01e2637c00001bc65a34dd (unpackNodes 111 99159 11 21 42 20109 20741485 0x8fb7ccce8fb79cce8f99accd8fb734ce8fb704ce8f98fccd8fb67cce8f987ccd8fb5ecce8fb594ce8f9784cd8fb4dcce8fb47cce8f9644cd8fb38cce8f9544cd8fb274ce8fb1ccce8f935ccd8fb054ce8faf74ce8c3804cd8bd9fcce8b733ccd8b3e04ce8ae204ce8a5e14cd8a0664ce8965f4cd88ec5cce884054ce875e34cd3d6a0a3030f589c00000000024ad0151307b09bf182be8e00c1bf071300f01bf2fd319bf ([]))
private theorem niC8:RegionCard 8 6 6 153000 67031 934830 1600 8024050330043429234392:=by
 have hp:pageMix 8 6 153000 67031 934830 1600 0 8057883 nri1=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange18:=Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8024050330043429234392
private theorem nmC7:pageRange18 1890000 1920243 0 6:=
 agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xc97058a8afa3a1608a07533cb2521f0ba64519292281d4146c920a31caa9d917495274d66723dc21344cbff5ae549d29edc8cd71364c9ae1359527479032291212996010192549d1294c87b308c318aa67794e741b9f2146923f655f489a539cfb3bc82829ee5d602cc394e73be3b1ffc71be106ace3e539ce3e2) Kq
private theorem nmC8:pageRange18 1920243 2025832 0 6:=
 agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xcf00692c2954d6838927ba59f38e00bbdab9aef6e221eb055cd84f3aee42900ce88879f1d333403512362716b61f9e4892cc2f2e4ae7bc1d5f87e7867872e3841129d6ca1061d9deb2fcb1177bf2a0a7a26876771b7b2a50b7fb560bb2921c1da28dca29a75e7109beab870760db326fce379ec56fd9a1b1d644b) Kq
private theorem nmC9:pageRange18 2025832 2205876 0 6:=
 agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xd88f481c635212417f286a2cf5d81f50f1a9029d9f8a152c9d641f9fc6ca8da7a7e283ff1f54898c8836af7995f4a0acc4d429a45f0cec7dd67d281908b4cdf9a87580ff72a2a201b80d25b48bc079b940a8a87f74fb45f7799a5d9af596279f9efcd0a3aea15021461389e7d82eb3f1caa39c0d7b7a6249f2278) Kq
private theorem nmD0:pageRange18 2205876 2466513 0 6:=
 agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xe671e1429d953287762968b43935d39be95a139b9d8a52f1ee33e91bc886488a576292e96f86866c092b859f95d3244597e03255c80348a27174c8f6dcb7b0688459b123561cf23714cdd7b6a744cdbafa673c8c48c770df4a93ea5d0f3a00a2b315dafaf94f4654175d80289636766e5ab2b95f6285dfca1fe9c) Kq
private theorem nmD1:pageRange18 2466513 2496131 0 6:=
 agreeS (xs:=[⟨148788,2545,2496130,16720898718305968582,0⟩]) Kq
theorem nw9B:RegionPlan 8 6 6 1890000 2496131:=
 ⟨_,_,_,_,_,niC8,((nmC7.join nmC8).join (nmC9.join (nmD0.join nmD1)))⟩
private def nri2:List Node:=unpackNodes 113 0 9 19 64 1 8611903 0xf22f5c7f1811c8efe49c75ff0e738f182e4ed3d9c7bcfa9562f31401ea273c7e8d3dc82e04c00b885356e4e69c888204e45a27a72e042dc8dd3c3c7dabefc8d7381c755710737eb5ae4d001bc7a3a91562890c01c751bc7c2a93c8265ac019677355b7177c86a920e4458bc72a91a1c8a0c71c73e1c8733c61a723b21a73394ee7237b1c723642473344a87232ba27330a96722ec3a722d00e732aca67228e5c732697072246967222532731fe2a721dad0731b2867218bae72165a07313bce720d1c47300000720000072000007300000720000073349ee7233b4471 (unpackNodes 113 100327 11 21 40 21603 22264728 0x925e34e4924054e3925dece4923ffce3925d94e4923fa4e3923f6ce3925cf4e4923efce3925c74e4923e74e3925be4e4911a0ce38fc37ce38fbcf4e48f78cce38f6bb4e48f206ce38eedfce38ed3cce48e79fce38e53fce48decece38db7a4e48d3f3ce38cd8fce38c82ece48be4ece38b6ef4e48aabf4e38a09b4e4891274e33e0d02393189a9c80000000024fc3156312139c8186dc8e40c1f1072 ([]))
private theorem niC9:RegionCard 9 6 6 153000 68221 935531 2093 8809033426987118839759:=by
 have hp:pageMix 9 6 153000 68221 935531 2093 0 8611438 nri2=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange23:=Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 8809033426987118839759
private theorem nmD2:pageRange23 1950000 2062372 0 6:=
 agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xd8aba4dde36a09824f67de08f5f6a3f0666357fed3d9f3f12d707581e21e9b79d4ec7c1803592eb81e821ba8fd3b1ed21fd58ca9275c568a094e27a78f7538ff378c5cdefed389e6f8cd439c4c452a7a2334da79036b4eda3eaa450c7e05369e1c89d333c507b69a4ef84d277e0e34b4345b8c29a1fcd349ddcb4) Kq
private theorem nmD3:pageRange23 2062372 2269564 0 6:=
 agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xe43444daa86e97ae4588a85ef8adb522918b49f1d162239b8e135a3e698b5f8264468747d77f89dffd03758fd911a17493de8c4d316f4b2127434845cc375838a8136328ce90d20c42edc352f2aa09beafc42481c4af6d580aabec5149ed092032e9da791cb5fb0626975027fd29f6652ddd02fed0ff5409fb665) Kq
private theorem nmD4:pageRange23 2269564 2597515 0 6:=
 agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xf661e70c5de105b031c9e8a2bd0eb1d573c9559c0c7270b2ef20fcfc1443f948930299cf47c0810defd90aa82cc0a5ea37ee333dafa4e75dc63bc958277b1bd3a81debcae78ef24e553eaa4d68c754895993a491a823a386e8f010b4bd70e923ed85e71c7ae57c8a60d83928dc407969f9d9460405090e4a3093e) Kq
private theorem nmD5:pageRange23 2597515 2674426 0 6:=
 agreeS (xs:=ticketRows 152991 2093 64 0 0 2 0xfac0f8c4d0e4dbd733aa33be7e25d0942dcced2c0cea838c2) Kq
theorem nw9C:RegionPlan 9 6 6 1950000 2674426:=
 ⟨_,_,_,_,_,niC9,((nmD2.join nmD3).join (nmD4.join nmD5))⟩
private def nrg7:List Node:=unpackNodes 1 0 10 19 64 1 8706411 0x2ff0e38e42b92b1dd80a3bbe17ae497c951cbb027c79d48f63c2dfb6385d32372f979f477119a1565b42c72f0ceb8f37a3e47600c6000dc0931e6c3d18ed56d81c8ff53557d18e11e5212c720a4de0e79185a3cc35d71d932531c65f6eb95701063c6afc4ab23290396a7abc79431223b3e810729e614390ecf41c873534e438086721b0e738c00ef80069358e432ce67218799390bc251c85a83ce52ad847180178000a3c59c84d9ace4249b272112da39080379c83b67ce41b4d8720c6db39059d81ca27a88e40ceac720000039000001c800000e4000007200000390d44d9c8684f8e3 (unpackNodes 1 871 11 21 44 20047 20943649 0x9fab6d5e9fab455e9fab1d5e9faaed5e9f8cfd5d9faa855e9faa4d5e9faa155e9f8c0d5d9fa98d5e9fa9355e9fa8ed5e9f8acd5d9f04bd5e9d010d5e9cd9a55e9c918d5d9c7ffd5e9c4ccd5e9c14bd5e9bba1d5d9b93355e9b48155e9af4b55e9a7b1d5d9a30355e99bbd55e9938a55e98a42d5e97defd5d973a455e965c1d5e4ad07aaf3e15f23c0c3e5871318931ca3dac223c24a8c15518add0e63d17fa3b3cd5523b000000003ca8ca3c ([]))
private theorem niB4:RegionCard 10 6 6 153000 68738 853740 2042 9325882461255195276868:=by
 have hp:pageMix 10 6 153000 68738 853740 2042 0 8705946 nrg7=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange27:=Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9325882461255195276868
private theorem nmy8:pageRange27 1990000 2094775 0 6:=
 agreeS (xs:=ticketRows 152990 2042 64 0 0 10 0xddf659a12a374bd15787fdadb74d0126fc304cef15e1fc2d5dc6e01774647ec6556e7e3bcf6effc2ee98d330355b9f6042db0f0b12c02c8ea95667cc64369d2867bdbb3078d599f080fd9d924ac2a78557755e7b7a37654aec467e8e2b31579eba3cd8cb11377e3147325587a57af6189bf122512914d561e79ad) Kq
private theorem nmy9:pageRange27 2094775 2304622 0 6:=
 agreeS (xs:=ticketRows 152990 2042 64 0 0 10 0xe9e43a554d39fdc34da8ca9b7a173f11f7c0dc7b536a2c2aae6d007e510cda3b74c8896b9f95cf3b202deed1a93221fd85e412f64aad8fb9924b686808b8b80b57cda786a1d2da14d20e1abd573785a696e4a683e877827ffeadb0c8cf1529a0b17bdf951b5d5073596b49a81a3677b16456b7f713aa926a02fc8) Kq
private theorem nmz0:pageRange27 2304622 2736743 0 6:=
 agreeS (xs:=ticketRows 152990 2042 65 0 0 10 0x20482cb186c64d0865e94e1333fece1bffee709bd8bd2911457e994eb6bebeef491d150c046fada778d8f07ac2e3949f06d9ecddd47e56e91a1c70d34902bd1b98629e73512890f2600c1785e5ff74445cc77a144a0f74eeec6f14c6ffb10b428922cddda31d63b577e367c82120759badd1ab37989835c904239c90) Kq
private theorem nmz1:pageRange27 2736743 2852721 0 6:=
 agreeS (xs:=ticketRows 152990 2042 65 0 0 2 0x210fda5aefc8338580015c3b841d1ff081a6be4984c52b1801) Kq
theorem nw9n:RegionPlan 10 6 6 1990000 2852721:=
 ⟨_,_,_,_,_,niB4,((nmy8.join nmy9).join (nmz0.join nmz1))⟩
private def nrg8:List Node:=unpackNodes 1 0 10 19 64 1 10181093 0x76a758ffaf30c7ebb6b8e58c786acf40598fae2d23985bc3872e49611ff13768fcb22e8e367229cddd3ab1f41bad5615dd39cdafff63fd47a11f002ef00345b5c7f9abee3e510c472bc564567157bc7f34809cb2666239ddc388fed6a1c7c47408728c52ee654b548fd887cab080708e69ab111fc91868f8e1179cc6d234e53511c7299dfd398c7bf1ca609f0e52ed727316761394acac1ca52bece527b407312d303948eeb9ca43d48e61fc48728ede13946f211cc331c4e5176ba728aa0b3944c901cc21aace50a43a728000039800001ca00000e5000007300000394d4881ca689d4e4 (unpackNodes 115 99744 11 21 41 21304 22652323 0x94672cf39466dcf394669cf3946644f39465ecf3946594f394652cf39464bcf3946454f39463d4f394634cf39462b4f39426e4f29100bcf390d014f3909b4cf39061f4f3902374f38fdf34f38f9474f38f4274f38ee82cf38e8474f38e160cf38d7eecf28d12a4f38c797cf38bcd64f38b0b34f38a2f14f389345cf388155cf33d7b624030f5c1cd000000002487515a306ea9cd17fd00e60bfa70742fbab9cc ([]))
private theorem niB5:RegionCard 11 6 6 153000 69096 1053204 2107 10034448532667389490377:=by
 have hp:pageMix 11 6 153000 69096 1053204 2107 0 10180628 nrg8=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange31:=Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10034448532667389490377
private theorem nmz2:pageRange31 2050000 2158694 0 6:=
 agreeS (xs:=ticketRows 152989 2107 64 0 0 10 0xe4016ef92551099242c83c1978c68139a5e247f950b20b223e2320a53b03e352a42081cf8786141a189e96549908204530e0df147397f1d54a4fe8059fb8150623bcf0554093f9ff22ddfc85ed05d9221fb4f87f37737cf78f3271de3b153e1fa98bdeb2406a7c4837f84f27e14eb78f595ad4677b0c13c9f6685) Kq
private theorem nmz3:pageRange31 2158694 2461511 0 6:=
 agreeS (xs:=ticketRows 152989 2107 64 0 0 10 0xf57a23339a28c9683c6963d1bcd1a5f65e793f1fceaa4fe02ef96ba9dd2e328893949013efb7b1078d615bd2b8e52392d8ec55446a0a74581345e8c82d7ab26b4023f78552517a2b8f2e937bba721b1a59444a8944bf9f59beaf623bab9d12a1f3cde672702d29fb843243a8659ab94eb76299fd4b5590ea14368) Kq
private theorem nmz4:pageRange31 2461511 2969018 0 6:=
 agreeS (xs:=ticketRows 152989 2107 65 0 0 10 0x22513974190cdc4024096a6dcc32a0d8aaf13e487ca9abb5c784de3012250b3d3495355e3ef06c547ae7be50a16282a8b89a081051e3bb643a9a5054b9b0c058890f23e0b706ccb28b89c7f748fab04a581f7196502530fc675a09a455276f30e9db24df3ee70a42e8ae9ca61d36347bde932188dce42e5cf1a6208a) Kq
private theorem nmz5:pageRange31 2969018 3031016 0 6:=
 agreeS (xs:=[⟨153455,2373,3031015,20044944053572305745,0⟩]) Kq
theorem nw9o:RegionPlan 11 6 6 2050000 3031016:=
 ⟨_,_,_,_,_,niB5,((nmz2.join nmz3).join (nmz4.join nmz5))⟩
private def nrg9:List Node:=unpackNodes 1 0 10 19 64 1 8835365 0x7b39b913d4ebc88c31fce7925b0ae7940691303f8ba060cc074ef53b2276c5a910bb2d8e579a2dd1e9843224565256d73601d3c981e44e1aa121803180037c65c89b7bf24456d4673c0f0d57751db4894d4b9cf2991a3a65c6a91319b34884deac739a27ee8dd49f911b220ab68e75ce8ac463225207a910fd3f1d07b19ce73c444741d34a39ce4031d06e194e7358367419bae39cc72b9d05f470e72dd667415cad39ca69a1d04e9a0e72514a739179a3a081de9ce3c6d0e81ba6a738ca403a05a9a1ce28594e80d47473800003a000001ce00000e80000073800003a0d70b1ce69aa4e6 (unpackNodes 115 102056 11 21 42 20923 21756586 0x95a3150095a2dd0095a2a50095a2650095a2250095a1dd0095a18d0095a13d0095a0e50095a0850095a01500959fad00958174ff959ead00959e2500959d7d00959cd500959c1500959b4500930a950091c1ad00917cbd0091307d0090dbe5009060f4ff90148d008f9e75008f1955008e82b5008dd755008d1355008c31fd003f8d024732b5c1d30000000025f0d15f322eb1d218f3b0e90c8a987631b441d2317071d2 ([]))
private theorem niB6:RegionCard 12 6 6 153000 69746 824846 1766 10411439849704572272707:=by
 have hp:pageMix 12 6 153000 69746 824846 1766 0 8834900 nrg9=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange35:=Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10411439849704572272707
private theorem nmz6:pageRange35 2120000 2284522 0 6:=
 agreeS (xs:=ticketRows 152988 1766 64 0 0 10 0xeffe940f27a392de71c8b6fa7ba2faf7a06088c81c3227e86ed212a76e46521d670c888493aec827d66c7f6275bf21c3c1ea9b099f998628236fc85ec7fa6056ce4ec6e6b7dbba1327de8931bb37aee06eb6ee83d0ef9e8f8e3c9469c209b920b5f9e705fa2fd111e6a26e48231e399a1f1155b3ad881b72062f6) Kq
private theorem nmz7:pageRange35 2284522 2701558 0 6:=
 agreeS (xs:=ticketRows 152988 1766 65 0 0 10 0x2113637db5ac0e9eebe949c7ac16f9b42870a7db797d287e30816a60fa8d3f2f88ae84f86d6fdcd15cb4916fb8a5b299dd89f748b67a6892580cb652f30f3e5edcb2255e94cf99ba554da7ba3e35e83d45d2033749872cf50eee5bdf662fff65490c949e66314dd98eb6bdaca91dae7bc5b28477c01b6eb5c723394b) Kq
private theorem nmz8:pageRange35 2701558 3209311 0 6:=
 agreeS (xs:=ticketRows 152988 1766 65 0 0 6 0x24cc0c4c3b430c59488187c2f47ccfbcf806ef6905102f20f18dc66ddd07e00ee4a695c512514e9dfbf88da2af64aab1dc2e1d71843172cac66ca9556c0042e5268a61929bd3952aa087b) Kq
theorem nw9p:RegionPlan 12 6 6 2120000 3209311:=
 ⟨_,_,_,_,_,niB6,(nmz6.join (nmz7.join nmz8))⟩
private def nrh0:List Node:=unpackNodes 1 0 10 19 64 1 9235795 0x30e993a64fe5ac5e7c4e4bc232eeb183de1d7c3bec99de18e4c2f3f43a5ee1375fab2b499165dd5f5d34e7672e389338a3549600c4000dfd5f266e0ab92d5bca1d503a3961d4b9f26534c2754a6d58ed96e9e4cc624f26135771d2668abaf73dd64c6bd12afa38ec3b2ad13c99453de4b3ec08759e9de3aceda81d474184eb3822a751b3583a800e980069478ea3306a75987643a8bcbb9d659f98ea2af0e750016d000a3539d44dacceb2476475112c33ac80141d63b0ccea1b3c4758c5633a8591e9d627520ea0c6e475800003a800001d600000ea0000075800003a8da979d66affce9 (unpackNodes 1 866 11 21 44 20610 21649513 0xa431b585a413b584a4312d85a4132584a412dd84a4304585a4122d84a42f8d85a4116d84a410f584a42e3d85a40ffd84a40f6d84a42c9585a40e2d84a42b3585a40cad84a40bcd84a4289d85a262fd849fe7c5849fbaad859f4bf5849f0e05859e8c2d849e1b65849db96d859d0e4d849c8965859bb5b5849ae44d849a0f8d854c946ac23f8efa4c0c83f07432b899d73f1c8a4c258ec95f1933a0ec3e9a024c3e36ca4b000000003e046a4c ([]))
private theorem niB7:RegionCard 13 6 6 153000 70669 809460 1776 11243368163476054348626:=by
 have hp:pageMix 13 6 153000 70669 809460 1776 0 9235330 nrh0=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange38:=Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 11243368163476054348626
private theorem nmz9:pageRange38 2160000 2354450 0 6:=
 agreeS (xs:=ticketRows 152987 1776 64 0 0 10 0xfae386eb2c5a481b6608fb447e3d1018778f68a3993a3708df78485fa07a1706664e8c4cafd863861813cfec09c6a2b5c8f4ca7e3fbc6c042c71a898b1bcddf3416ec54c5c1c3220fc3f255dca5e6082f3670c871c87c4c31dcd44a497cdc0217e7ff04e671dde9fd9f77008515bbbda959183d7a8259bda10c5c) Kq
private theorem nmA0:pageRange38 2354450 2928206 0 6:=
 agreeS (xs:=ticketRows 152987 1776 65 0 0 10 0x23b9b2f02469ad80a99165726c68282b14de7af29958abb5468b31bffa56892ea1aa655a2010f9149aab244e547538a474d618ca1d8c2e412de2bc5426d7c1a09026576484e917126d82581f853388ab66161ae24c64430169551ebc53ee3c67a963071fe3fed3bf4e58f14cf527d6c3f347998977d9bf3598246994) Kq
private theorem nmA1:pageRange38 2928206 3387606 0 6:=
 agreeS (xs:=ticketRows 152987 1776 65 0 0 4 0x9ce8b3371799439b1ed6761ab31c9c4d5f4aa4f4d464c69a3652ccd9a602d355228697ccb0486ce18749c788fc1322da753) Kq
theorem nw9q:RegionPlan 13 6 6 2160000 3387606:=
 ⟨_,_,_,_,_,niB7,(nmz9.join (nmA0.join nmA1))⟩
private def nrh1:List Node:=unpackNodes 1 0 10 19 64 1 10492702 0x781fe923babd490bd364e88e678aff568391eeb2dba65cfec74e738f24727fb920b6120e96a2b5d3e005324428b757960961d3b475248d69d523802eb0034ddbc919e9de4751eea74bccec57b1c56491379b1d3267183a5e806922dd4949047e20748d39ae9d54099218b86abc80d74e99b86b244973c91ce1849d26dcc0e9356027499e7d3a4c8d11d2611c8e92edd4749690e3a4ad6d1d253150e927af07492e4a3a48f659d243bf8e91fdc6748ee7f3a46ee91d233388e917764748aa433a44c4f1d221b08e90a5d874800003a400001d200000e90000074800003a4d81d9d269f28e7 (unpackNodes 117 101225 11 21 42 21057 22583028 0x96c54d0796c4ed0796c4850796c41d0796a5ed0696c3350796c2ad0796c21d0796c1850796a3250696c0350796bf6d0796bea50796bdbd07969f050696bbbd0796ba8d0792ebed07920bbd0791a0fd0691684d07910a1d0790a22507902f0d078f92bd068f20a5078e8115078dcdd5078d03a5078c02bd068b19d50789ef5d073e4c7a49319521d40000000024f5e95f3108f1d41855c8ea0c0ad8753069d9d42ff7e1d3 ([]))
private theorem niB8:RegionCard 14 6 6 153000 70190 861398 1911 11587751582042076298222:=by
 have hp:pageMix 14 6 153000 70190 861398 1911 0 10492237 nrh1=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange41:=Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 11587751582042076298222
private theorem nmA2:pageRange41 2230000 2460881 0 6:=
 agreeS (xs:=ticketRows 152986 1911 64 0 0 10 0xfdd0b56e87b5be4d54e963343ee45880e2a9b003d53a4fb8cf94dcb4b3b586d3953691a923dd9ec5e9c5c84d694da3edc5f5803f9b1a7157245248dc507d0fec94a59850da949231e3ff305170789e371f35ee8b2cf3c8384a7f5e6ca8e97ba28cfaf113f803e807d0365e4893ae3c21b536f4d4de72d79222ad4) Kq
private theorem nmA3:pageRange41 2460881 3119637 0 6:=
 agreeS (xs:=ticketRows 152986 1911 65 0 0 10 0x24a399c7fa6df3bb86217cd0a4762f9da81adb4540e82da8078cdaf84e5d24fe6f1d0595e031603cc1e377794de43aaed7ea24dab0e7b9c4467e84d568da42ee85d5148a905a504a91de9844e0a0fcd6f0e3b25c509cc705b9afe76654e7414b89e4e7a05a3459141fc7cea93136c6cc01347906259d254d262632d5) Kq
private theorem nmA4:pageRange41 3119637 3565901 0 6:=
 agreeS (xs:=ticketRows 152986 1911 65 0 0 4 0x9fc078ae06820a2b0006cd29939d28cc8897c4f4723cd3859e6a63d8b6428f6b8856d9d71ccb3af9c3a4e471ebccf318c21) Kq
theorem nw9r:RegionPlan 14 6 6 2230000 3565901:=
 ⟨_,_,_,_,_,niB8,(nmA2.join (nmA3.join nmA4))⟩
private def nrh2:List Node:=unpackNodes 1 0 10 19 64 1 9807539 0x3156c3b6567b2d3ed5a257c3af0ef189fb1e3cc334afe20a6572f8c03b5fa3b783b1cfcaf194d5675d9e278738b195f8eb74ac00c1400e0c2f2bee96395d5c201dd0477968d50072bd389177ca67b8f19684257c5b4f2b934111da6489bc1720a6576b49eb3234093c2a7a9caf42afa573e3a6781e36e3bceb5d9de72680ef3783a779ac6e3b800e180067f6cef3223677981ef3bcb92c9de5896cef2a1247700160000a0911de4bfb8ef23caa7790c5e3bc7d041de39d64ef1a8aa778c1023bc56b09de265f0ef0bb9c77800003bc00001de00000ef0000077800003bcde149de6d3b8ee (unpackNodes 1 860 11 21 44 21004 22232079 0xa75525a0a737259fa7549da0a736959fa7364d9fa753b5a0a7359d9fa735359fa75295a0a734659fa733e59fa75125a0a732dd9fa74ffda0a7318d9fa730dd9fa48355a0a366e59fa329859fa30345a0a29c659fa24b059fa20de5a0a18d559fa11e759fa0bf2da0a017bd9f9f97dda09ecad59f9e024d9f9d3935a09c16759f4daa7ad0407ab2580c8c5075337bb1e13fe2aa57260e4166197500f03f54f2573eebca56000000003eb2ca57 ([]))
private theorem niB9:RegionCard 15 6 6 153000 72018 584382 2004 12747808222222528921762:=by
 have hp:pageMix 15 6 153000 72018 584382 2004 0 9807074 nrh2=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmA5:Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 12747808222222528921762 2300000 2642569 0 6:=
 agreeS (xs:=ticketRows 152985 2004 65 0 0 10 0x22f4f32281927fed08954294444f425ee7a582b4ed08a76e428861ce757eb72ada2114d66fb0dd299925af6d1264d897e2e216d1dd3c9235c6469b12b3ba423e5a354b3f8460d3024d6308377cb9938abe611a6048b35b04e339f4a4b97ddf4aa8f74a607157aa66b0f30809551c513c08c72fe0f330b4e527233724) Kq
private theorem nmA6:Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 12747808222222528921762 2642569 3744196 0 6:=
 agreeS (xs:=ticketRows 152985 2004 65 0 0 10 0x2bbe065e6974100ec281c90e1d5e0af0a8999dfeb873378c44a6328c23299dbe0f92169c6374194f94c6ea37e792c2c92c2a780d798bc16f726458587f814d98d72d431c0b93ca12fb2f99676c908bf9f3c9c9895adbd5282b19939c3a9d6f312b12d8e46f6c659adf3612874d5946dc6dcfe256bd52d29112a936ce) Kq
theorem nw9s:RegionPlan 15 6 6 2300000 3744196:=
 ⟨_,_,_,_,_,niB9,(nmA5.join nmA6)⟩
private def nrh3:List Node:=unpackNodes 1 0 10 19 64 1 10486010 0x3098b3b64ba0ad1e3d5655c0688ef180051dfb96c4add848e562ea283b5d8fc77f9cbe4ad11b75655b8c87870b3995b7723caa00bc800daa1b2b6b3ad955524f1dcfc35967ce3032b50875774a1028f18805a56be41d2b1288f1da4bc33bf6277a5666752b2a1b743c287c44ad3236a553ae4a779cae93bcde3f1dc6c5c0ef344d077194da3b800d500061b88ee2f44c77969ea3b8ae2b9de52e14ee277a8770014a00095dd9dc47214ef21538770fa9e3bc74951de35a44ee18af6778b27e3b850611de235d4ee0aa6277800003b800001de00000ee0000077800003b8ddc01de6cb38ed (unpackNodes 1 848 11 21 44 20960 22498088 0xa6f9959da6db859ca6f8d59da6daad9ca6da459ca6f77d9da6d9459ca6f66d9da6d81d9ca6d77d9ca6f4859da6d60d9ca6d53d9ca6f2159da6d3659ca6f0159da6d12d9ca6cfed9ca3ebbd9da1f25d9ca19ea59ca15f359da0dc9d9ca088759d9fee7d9c9f62c59c9ee2859d9e164d9c9d6bc59d9c6e959c9b6e259c9a63ed9d4ca8e2ce3f9402560c84607632b221df3f09a256257e31651924e0f03e6c7a563dfb5a55000000003db94256 ([]))
private theorem niC0:RegionCard 16 6 6 153000 71869 657027 1886 13184869799624071994818:=by
 have hp:pageMix 16 6 153000 71869 657027 1886 0 10485545 nrh3=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmA7:Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13184869799624071994818 2340000 2830631 0 6:=
 agreeS (xs:=ticketRows 152984 1886 65 0 0 10 0x244e9859b25f7201c939598934765fd888f42493751b2a0e9e8cc77d1cfde9ede2236522b31158c66709facb4cf50ea0724623a3238a4e959266a1d39c25c38fa6560bb2f9f4d6ea6540585bf2f6129cb2886add4b5c0308b5cc95f25a71335a0941ff20d5ba31b80a3763cb41245bcc128893a5d1f95cb163240ef5) Kq
private theorem nmA8:Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13184869799624071994818 2830631 3922491 0 6:=
 agreeS (xs:=ticketRows 152984 1886 65 0 0 9 0x59ee1f614a4986b7c6dbbda3aaf39e746f84366d31167336bb5257cd71fa15d79e296dacfc698665fbff3280c4e52da9f34518b9727609a4e5b0c1b3c8de9db4ea882d7a387b1c362619b35f22e4a85fafe58386bf9316614aae9c4426978081574c5e49d2007eccfe8b16d272c53ad) Kq
theorem nw9t:RegionPlan 16 6 6 2340000 3922491:=
 ⟨_,_,_,_,_,niC0,(nmA7.join nmA8)⟩
private def nrh4:List Node:=unpackNodes 1 0 10 19 64 1 9627654 0x7e0ab95feaddcaec6ee4ee95c82b47bd5595f1205bbc62eb878f42132bf912f95cbf1b0ed8074de0edaf12bc683159978929e1d0dea57e51592b0030a00388ec4afbd69e575806877c16b159f5aa74af50e4ddf29a0c3be687295f1e434ae4e6b8779a592efdd7e295db3222ce8e084efabf392bd1b2595cfb2c9de7a81cef3ba9a779d0293bce14d1de6d270ef34c66779975a3bcc4099de5e178ef2d07277957a93bca3561de4d518ef246ee77911443bc7f581de3aef4ef1b0e4778c4d13bc58711de272a4ef0c1e877800003bc00001de00000ef0000077800003bcde279de6d3e8ee (unpackNodes 119 104818 11 21 42 21601 22668005 0x9aa42d2a9a862d299a85e5299a859d299a8545299a84f5299a848d299a8435299a83bd299a834d299aa08d2a9a8245299a81b5299a810d299a8065299a7f9d299a7ecd299a7ded299819d529965c4d299631dd2a95c63d29956f4529950ed52994a39529942bbd2993a56529930e2d299263252991a0c52990dec52a8fc3d52941108a5933f5d9e20000000026d4296a336159e1197ad8f00cd8587a32d791e1327079e0 ([]))
private theorem niC1:RegionCard 17 6 6 153000 72005 681254 1879 13456663421498251922459:=by
 have hp:pageMix 17 6 153000 72005 681254 1879 0 9627189 nrh4=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nmA9:Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 13456663421498251922459 2390000 3267070 0 6:=
 agreeS (xs:=ticketRows 152983 1879 65 0 0 10 0x27edd072bfe5d5dba6118ecfece568a94c0b6cc034df30647397429e804a48a1e3a005b98c52910837abe618b9d400b2016a476506558d190aec91959a28c690f0fce0b37e3014928ef4288fe415d482650c5a7f4dfa6b0ef4aac4737ea49b4fe9909c217ea8839209b0f8ab612c3d5c26e0883785dde8116c24ffcd) Kq
private theorem nmB0:Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 13456663421498251922459 3267070 4100786 0 6:=
 agreeS (xs:=ticketRows 152983 1879 65 0 0 6 0x2e9568ba3e2cd25182b5f4958db357ef826fe8592074bcab20afb39bc421a1b26111972f15d588b2dbab66fe43d232df6692a3908601ba31efca529b1d4cd1647f7134cdae894c2334f86) Kq
theorem nw9u:RegionPlan 17 6 6 2390000 4100786:=
 ⟨_,_,_,_,_,niC1,(nmA9.join nmB0)⟩
private def nrj1:List Node:=unpackNodes 1 0 10 19 64 1 11393565 0x2e12739e2b512bdc9f6246b5806e896de01d78240c8dbc3c6462b82a3957fe174f62b848d008e95c5560e74e934291b3a3ec8a00b4400cb27323638d9919397f1d0e96955ebe0cd2349fd974094128eb6720246adb6d2310ea11ce1665ba5415ae465cc16ae1e57a3a646c548d12d5e4634b4e74998483a0c63a1d06015ce82eb0c74965b539c00c200056914e829a1474140e13a498d99d048ea0e822ab674107e53a47bf71d03a38ce81b33a740ca1f3a05d351d00031000154e47409a5b3a0450c1d01e8a4e90a1d274000003a000001d000000e90000074000003a0d6c49d069d50e7 (unpackNodes 1 827 11 21 44 20408 22473819 0xa28d0d77a26ecd76a28c0d77a26dbd76a28ae577a26c8d76a2899577a26b1d76a2881577a2697d76a2864d77a2679576a2844577a2655576a281cd77a231fd769da16d779d388d769d0245779c8abd769c43cd779bb9c5769b5d7d779abb95769a43bd779982ad7698e6857797fc0d76972f5577960cf57694fe0577938ea5764953e2bc3cc2ca470bd95072306809d33c09924623a2d95b17f618ea3b568a463ada6245000000003a8b7a46 ([]))
private theorem niD8:RegionCard 9 7 7 153000 59979 951963 1979 8200792615810769392422:=by
 have hp:pageMix 9 7 153000 59979 951963 1979 0 11393101 nrj1=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange50:=Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8200792615810769392422
private theorem nmH0:pageRange50 1930000 2032779 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xb2fec747b909f4ad21a7c122aca123df7e7935970859ed5d8b20c19999999d0c02167a9c9ec648bd55c5d9c6dc849e7875b11a061689062305212792712c281a68ac1e30798839e1b12b03620f424d06ec320e77c646bf2ca89cf28d4424829dc80faf6dde5434d61a5620a768efabcfb6cdab9fa56dc829d9196) Kq
private theorem nmH1:pageRange50 2032779 2150986 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xb7ad2f5e85d6b98319e834926dc9e602004b204b066a09e67b6af43facfe793d219a81bedad8dc514a346149b466204104b5cce936154955cc198805e0ed58b6aac63c09bac889fee01b4e85bbe9f72f3ba2227efd42d1b3a1a360cdd3f0879f909eb3f3ab7f8da2c68321e7d87b6cde183a03efd5ad4869f333b) Kq
private theorem nmH2:pageRange50 2150986 2291769 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xbd439e7e652903c012c8be0e2f30405df34f4adf06ca2c456bc38d793e0d26bbb1b28a41d6eebef111bc1c15f06ba25c93bb1a4d2c81bb2fbe1ae888e0aea121ebc673b2c8c6a21ea70b9f0298228d106331a886c57ee56c035d2234efa86921784db8c7b0cb06f97ad51a484fcf2e0cc9bfb5fa9a5fc67a1062a) Kq
private theorem nmH3:pageRange50 2291769 2444507 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xc352559d24066c6c14895336b0af09e8758d40a24512513c8c21a1fa735608f1e14493561b05d785c26c34403c4fa49744c0d46979026d166013e91640b00c5f57dc1d0a5fc4e241ac0bf907dbd1e52a2301388f71fafbbb8ba63cbe92604ca39e3cbe5bcc340fba75c01328d94aef723a100b4ec04044b232c19) Kq
private theorem nmH4:pageRange50 2444507 2601268 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xc985a6f4a8f26d010e09ec4cf23635f4fb915894836276f8dc8300e33e4649ced0d89cbc3f1e1f2a5521a8df1434a6ee91c6ea1cde59dc84d50d29ac64b192ecdda1cfe13c833267492c5ab191190c2fb980cc98d9431429960a9bca168431a5f80ec4781e8e1bf814410c696fbf70fa3325c43166258522585eb) Kq
private theorem nmH5:pageRange50 2601268 2765691 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xd006b3c38cb4b7dc07ca8cdeb3d3094384a2ce1c01d29ec6ace998c3793369e52074a69e07379858da334e56dc1ba96298cd41bf7c1942d6fd06ea48bf33273419156b9ede81a28e35fcbfb9f0434c5e262068a292332d7fa8713b992ea4382865b9cac8cbe598b1d6d60e0a0b12728c3f54107fc0eb83827f2d8) Kq
private theorem nmH6:pageRange50 2765691 2852721 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 5 0x34ddb95468de199d8002b8770d2cbb16714213eef000ad134f489871dc66f5699c20ab0235d17403db7c5c767d082aaf9834302b4d6d33677401f2a7a8a) Kq
theorem nw9L:RegionPlan 9 7 7 1930000 2852721:=
 ⟨_,_,_,_,_,niD8,((nmH0.join (nmH1.join nmH2)).join ((nmH3.join nmH4).join (nmH5.join nmH6)))⟩
private def nri3:List Node:=unpackNodes 1 0 10 19 64 1 10160021 0x7a7ca94583931d724f9565f1ab928dfc48764c12f8efdbb4a51ebb8b28974791d6eb743b7cde0a5189228b1ad8f43b78564ca3bba8250005f0006d6459475c4e4a2a96a8ec7e570b267559946876e3b45018876c4b8d28df8a894494fb0eb27679dbb246d28b3b4b58d0e7a1db46572519aa8b289db693b4e79f9da7035cec36bb8769a6d23b0cd7d9da633cced2f9ee7616fd23b4af9a9d8544c4ed27ff8760015000097e59d848200ed21ce4760fe563b4765d1da367bcec19160768b57b3b051c61da2424ced0ad5876000003b400001d800000ed0000076800003b0dbe99da6bc38eb (unpackNodes 1 852 11 21 43 21384 22709529 0xa5953d91a594dd91a5948591a5766590a593bd91a5934d91a592d591a5749590a591cd91a5913591a572d590a58fed91a58f2591a58e5d91a56fbd90a58c8591a58b7d91a56c9590a27ca591a0ec8d91a09cfd91a0288d909fe495919f794d919ee585909e7d05919de805919d4065919c6705909bac6d919ab79591999ef5914c4be2c83f64d2520c5a6074329459dc3ec5125125567162190b40ee3e2e9a513dc0fa5000000000 ([]))
private theorem niD0:RegionCard 10 7 7 153000 61103 921777 1871 8666028284612385938456:=by
 have hp:pageMix 10 7 153000 61103 921777 1871 0 10159556 nri3=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev na3o:=Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 8666028284612385938456
private theorem nmD6:na3o 1950000 2075812 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xbb9408b40ff460ea3347eb28eebda6a259cd7f9e8cc1f7391ba5a356d3d8d32be3307cea02e6f2a01f556f7714ca9f016eb92158f6c369c1de32a7b2176e21374a40beb9b58c99e8f4bb7f7929e0726f5fa326796daaddaa4c2bb27c1e78c81e2788b6ec7f9dc91e465e32077e35ed9b7651474194b68c71dca25) Kq
private theorem nmD7:na3o 2075812 2233861 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xc2252809075595a02be8858130575efe6a99daf54ae21cd62c09708a5b3b60ad82b8861302ff413c1bb821acb8ac213c1ebf267a85d3ed8ee62b083f772f9f508a5add6bc78aaa0bf9abde356950d7fd4742aa821a26f545992db2b24334cd204d77bcc15b840f82823b33480665af0c60e85666a9cd0cd1fe5b4) Kq
private theorem nmD8:na3o 2233861 2409177 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xc970ffcb3d55e1c6250930b6322a1732c1d34e99c92247a36c7e1c80d175a18c224890c6531c6c82ee1eb3a44890a3e8f2c65690bba3a1e25a2428e8143164296c1ebcc330c8ea357aec4e88f728d9ad5de23a8c65b31117f00d88d69988b122db2ac39a0d6c7855241e2c48a73a30bb30796e2954798afa25ea6) Kq
private theorem nmD9:na3o 2409177 2608400 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xd1bcf9bc8b3f41e41ec9f343f435cc8a601b2e9f879277a0ccff4830b85c535771e49c9c2b3c408279692da52c76a6d407ce2ea121c105cbcb1da9a0417353236cd07b3e27874a62e02cc88c5555c7b0d881d29795832f27f88e3bb01a7895a59cbecb019741798e010e25695507328e03119042936f494250b7a) Kq
private theorem nmE0:na3o 2608400 2837697 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xdb4484d7a5036675110ad330369334ac9e791cec462aaefb2d95a5f556c89964218aaa5da361918b1d77cd4a48602a3f1dd76037ec32b708ea180a77ff3596dd512db4da1705da980dbd55ded6fd23ee886176a48de751812aab371c98085c28c616d38060250bf9e543170a1cc534a87103ca2e373307b282011) Kq
private theorem nmE1:na3o 2837697 3031016 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 8 0xe336c7616666d097000b8ff9f89b6c097f4f5fcdc4bade9d9e16135885a06f2d612eb6215f81483c8dc2fc0d08492d26d5df48cf5f0c4ddf9f124b3172b78f1bd28903653e846ac64bfdd3ea9675b597c9311ab01d1f7101ac653e4b32e8442ba9ce) Kq
theorem nw9D:RegionPlan 10 7 7 1950000 3031016:=
 ⟨_,_,_,_,_,niD0,((nmD6.join (nmD7.join nmD8)).join (nmD9.join (nmE0.join nmE1)))⟩
private def nri4:List Node:=unpackNodes 1 0 10 19 64 1 11449407 0x3102b3ce4d0a2dfe5cc262c07c0f39857b1efb9fecc5d8e16632e7103c5d7e27a79beacc7116296d5b3ce7af024098b73024c400b7800d8f05316a96398d4db51e4f9ea16fcbeb931cf73279c9f4d0f7819b662bb11131921d11e2400d3d35afda63642b0b6a0bd03d27713cc72993262391387a1bc4b3d0d6f61e668b04f4327ae79986583cc00c90005e7f4f42d4907995d3a3d0a6819e64fcd8f425d0479801350008f639e643f98f41fd0c798eef63d06f089e833078f3177387a0a95a3cc4c239e821920f40a76c79800003d000001e600000f4000007a000003cce1e89e86ed68f2 (unpackNodes 1 835 11 21 44 21404 23322760 0xaa7015bbaa6f6dbbaa6ec5bbaa6e05bbaa4f85baaa6c65bbaa6b85bbaa6a8dbbaa6985bbaa4aadbaaa6735bbaa65e5bbaa647dbbaa4535baaa6145bbaa5f6dbbaa5d75bbaa5b3dbbaa3b15baaa5625bbaa532dbbaa4fddbbaa2e7dbaa36245bba26f65bba1ceb5bba11b1dbba03595ba9f6e65bb9e6d3dbb9d48d5bb9bdfbdba4d7f12de40346a630c93e878333a89ea3f7d526225d4f16d195330f53ecc8a623e6b7262000000003e03a262 ([]))
private theorem niD1:RegionCard 11 7 7 153000 62905 925562 1665 9898014057668875544564:=by
 have hp:pageMix 11 7 153000 62905 925562 1665 0 11448942 nri4=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange63:=Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 9898014057668875544564
private theorem nmE2:pageRange63 1990000 2130544 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xc94dbd0e6f9e3c3f49e8209bf2281a0fdec144da54ca0442dc805850d3ac7ee235328041331da5d0282210a23d4b9fdc6ac6bf913c8f0d47b352e7e8d6718542eed62cfd9754a1f6a47c56b908f67e2cd035287cc4db1307ddebf2b8b8ad491ef824c42961fdb45a06ff5247b110f0e40f2e5c0ac87cd479e9061) Kq
private theorem nmE3:pageRange63 2130544 2329767 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xd23ee2a628a2e0b64308e329b44b6806979b3c8750a232f43d05aa6043d73d6324288b9a873e1c847401e0773d2da29dffce90f6f4263feff34b6892bf73660154a63d24afd2ba1f7facca33cdab8ae7ef34ae8693e32eb4afc6bc9917cd29a151f5cad901f4d01a82a54a684254f280dc54f10b22f4d27a0c0b1) Kq
private theorem nmE4:pageRange63 2329767 2584770 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xddb7106b560b6edf3d49dc307718b5ba759acc444f226fe9edb32a12f798999313c89a5b6f6801d8e84fbfd224ef262f18d8f0b70dbc59c8fd3bc9746db5f8e6a4d50c0452111257453d6ae8712cb55ee1f44494324355e1f3aee19876350ea4a4cdd46522744f77f65843a911daf4d43abed568473050c23ea08) Kq
private theorem nmE5:pageRange63 2584770 2895556 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xebaa595d577f71e1300b0bb0fa8ef43c645bf0dd4bd2bb23fe8d02fc63eb300302f4acd6f39d91eda8f4b6864cdbaab938e5f409cba6aec50836ea8f2d792006872ec0f722cd829c031e312acea5f4e7504360a50ebb86d7983ef48dd22cf828c72ae06131d5d65771553e0a1541f7c22b5ca42fb3ac4f527e2e4) Kq
private theorem nmE6:pageRange63 2895556 3209311 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 7 0x3e5d568411d23edc40030f85ef78e2a21473067602b4c0d467d7dbb80486ec7eb4a9afad9ef2f86a460677e561298baa8efc5bd799999bf254ca62e237cefe8559752b999d630cb672f7b4634bd772dbc1c8c02cab46) Kq
theorem nw9E:RegionPlan 11 7 7 1990000 3209311:=
 ⟨_,_,_,_,_,niD1,((nmE2.join nmE3).join (nmE4.join (nmE5.join nmE6)))⟩
private def nri5:List Node:=unpackNodes 1 0 10 19 64 1 11977697 0x7c0eb99fd783cccc39f0f592818b8f8e9d99aff6e3d6603d07bed30333757ff99cb8e18f37347dece4e733343ea75c169089edbc9be66daa1533002d20035aad4cda580667528fe7a3da105c724d14cf39259ea26fb63ddf11199edea24cc47e787a8d5d2f654f3f9998941ae0806f0f69a1673348ad6998df2a9ec6c12cf53478e7a996f93d4c4ee9ea5f1d0f52e06c7b160b23d4a9331ea50f48f5269e87a925d13d48bc01ec41aa8f51ed787a8e6903d46b131ea31610f516ac07b0a3903d4492b1ea203c4f50aa5e7a800003d400001ec00000f5000007a800003d4e29e1ea6fb0cf4 (unpackNodes 122 103939 11 21 42 22157 24203421 0x9f02c54c9ee4554b9ee3a54b9ee2dd4b9ee2054b9ee12d4b9ee0354b9efced4c9ede154b9edced4b9edbad4b9eda454b9ed8c54b9ed7254b9ef31d4c9ed3754b9ed1554b9ecefd4b9ecc754b9ec9954b9ec67d4b9a08654c9763cd4b96d7ed4b963ca54b958fdd4b94cec54b93f6454b931e154c91eec54b90b5d54b8f50e54b40c80269338fa1ee000000002674317332e911ee192320f60ca0587d322cc9ee3191a1ec ([]))
private theorem niD2:RegionCard 12 7 7 153000 63306 925158 1781 10430980424551041124997:=by
 have hp:pageMix 12 7 153000 63306 925158 1781 0 11977233 nri5=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange68:=Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10430980424551041124997
private theorem nmE7:pageRange68 2120000 2292116 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xd34d7e26843b0ac734e8be64f49dfd7f7a6e4de6cf7a2b0f1d19ca56dea46b2333de89a13f42fcd5a738c29038f5a21fadcfe47d67109b5ddc3d6875c2f3c2430d1f1f0553cf4218e69ce30c442b3e845093d085171f355996572ec2f598f220fd25cc9dbadd57822d083c882fb8f2f8f44c5371542f8f0a080a1) Kq
private theorem nmE8:pageRange68 2292116 2547120 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xdeefd53672b6f8ea2f29b76bf76644d272cdfe308b9a66b8cdc65c19e7493786a2e6980f276cdfd861697348f0dba59c06d9fe1863d51fa37e36e94d10f63040d15ee43fa30d8a4cc80d7894824e8336bdf3629192f7594430409c4769fcd623fcfad53b4c3ec8f794773588e7e63509175da8218c434d3a34235) Kq
private theorem nmE9:pageRange68 2547120 2852593 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xece613994b13cfbb21eae1bc3adeb1c098976df9ca5ab0a6cea01d6635b46270e296aa37a7a21bcd4b38a536e8a2aa1165e71205eafc1a557328aa6538b96707fdca7ff830c9f29185ee449a284aa1a76f727ca298ef8be7c954072bded8bfa83418e1a108a5f80243992fe9f07d78116b0f73c5e1d08bca74fd2) Kq
private theorem nmF0:pageRange68 2852593 3244935 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xfecfac9f3e5f13a5162c60e1bf470e40a70767a2058b0f0cefb6af7cc6c3642401d2c1785be6f9439f2f4be7f874afcfd0f80e74a0a578c2ae1c6bd062bd972a7b626315ef871aeb046f4b870f502c7ea95234b87c0bc70997c762e3a9408aad25fbf00e67547264fe0722ab252dfb96162285fb4854087ac0373) Kq
private theorem nmF1:pageRange68 3244935 3387606 0 7:=
 agreeS (xs:=ticketRows 152988 1781 65 0 0 3 0x105687d5433af5f3e17ecec356050a9c64269d74862e595f51c02ae184ebc44be7c5cb22115) Kq
theorem nw9F:RegionPlan 12 7 7 2120000 3387606:=
 ⟨_,_,_,_,_,niD2,((nmE7.join nmE8).join (nmE9.join (nmF0.join nmF1)))⟩
private def nri6:List Node:=unpackNodes 125 0 9 19 64 1 12323820 0xfca1df4fada3f4f88edf3630607d93e88faf4609f3c228777304c600effabf4ecf2bf32f21800bb5ab77e710ff3894e6fa5adb67de0a4df4dc82ff3d8ccff4d416ff353acc7d7c0d4facaa99f49de9f7626fd600bf5d5f4b8c6df324384008e18977ab0f9f462ae2f9405aa7d9afe1f491e5ff337d887d364c87d34b707d331807d316f87d2f8da7c2e0427d2c3f67d2a7187d289ac7d26bac7d24ad87c22e307d20e9c7d1ee867d1cdf67d1acee7d189f47c169bc7d147767d124d87d101e27d0aef07d000007c000007d000007d000007d000007d398ca7d388307b (unpackNodes 124 105345 11 21 40 23734 25681447 0xa1629560a1440d5fa143355fa142555fa141555fa1404d5fa13f355fa13dfd5fa13cbd5fa13b5d5fa139d55fa1383d5fa1367d5fa134955fa132855fa1303d5fa14b8560a12b055fa1280d5fa124bd5fa121155fa11cf55f9fc81d5f98e4c55f9843655f978fd55f96c7355f95e6555f94e93d5f93cb455f9286bd5f9114ad5f418e7a72342651f50000000026f69979335f81f4199100fb0cae807e ([]))
private theorem niD3:RegionCard 13 7 7 153000 64246 922174 1721 11233728994959918374225:=by
 have hp:pageMix 13 7 153000 64246 922174 1721 0 12323356 nri6=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange73:=Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11233728994959918374225
private theorem nmF2:pageRange73 2160000 2359005 0 7:=
 agreeS (xs:=ticketRows 152987 1721 64 0 0 10 0xdcecbaf0dadd14523fc8ffb736ea75cf316e737ecfca39719daa94c1cb1efcb993f28d105f66c7ca28dda3da5920a2f114d8cc84f4fb94db3c4828aa1cb5f956ed5e80d2ca51f225fd0d70271a2c5524f8447c885cbb58755e1d3404c1e11d21ce8cd53b19337183f70d4748617ab516043c42831e3611b213d48) Kq
private theorem nmF3:pageRange73 2359005 2656510 0 7:=
 agreeS (xs:=ticketRows 152987 1721 64 0 0 10 0xeb10a3250aa79e01316a223f7a645ba7b2ad774f8e6280c79e80b04c300d0e9e63989e3fdb9a09ade7508890c8e3271372e4ffef85cac1431338c9a5bbf8e39a34db0e9181901a61a6be245647e9c71151140696caa383f4d7ce263f186902254ae5df971c2b66033ba540893630b78beed3459cb3e94ff24669f) Kq
private theorem nmF4:pageRange73 2656510 3081515 0 7:=
 agreeS (xs:=ticketRows 152987 1721 64 0 0 10 0xff3b37a47aca04a6256bc14abf4e394f2af34536495ae5f26fb3dd0bb8dd3a7f32ccb6e487e4d3c55ec80eaea0b32d131df728fd82c6ed1ccb2bab1b463cec43d66f766a160cdab4a90f1e7f7c388fa5a6b336aae533c0699867e33a1454c9aa2808ee5674fd4bf2b585326a65b13b2439e83a6cbfa34c5a90580) Kq
private theorem nmF5:pageRange73 3081515 3565901 0 7:=
 agreeS (xs:=ticketRows 152987 1721 65 0 0 9 0x459414bcbaebe0ea06db6694c8927c0ad84a2cd9c0db6a47f50fe361b6dc6259871a2d17bd61b6d362cb5ac98323459d59c42e32984df471301c8332f77b83a73b342bba44940fc633a79054cb217d5a426f61f8c3dce2069d558b9bb0caec4d582899c051cb8d6fab19a249aafab2f) Kq
theorem nw9G:RegionPlan 13 7 7 2160000 3565901:=
 ⟨_,_,_,_,_,niD3,((nmF2.join nmF3).join (nmF4.join nmF5))⟩
private def nri7:List Node:=unpackNodes 1 0 10 19 64 1 13488338 0x308283ea4731af5e015674be21efb17de71fbac95cebd079e752db763e5bb557e385d74e90b9d179587847ded3e49d758614e800ac800d21893ae69149d143429f6ef60179c33273acbe597d896ec8fd6eee275b0b8b3a114b41f61e17bef45886755db28bc1ea153f24aaeceb135e2743498a7d998a73ecc6249f65fea4fb2e5947d964453e800b280056130fb295607d93cd63ec96ca1f4481f8fb223ea7d903343ec7a1f1f639448fb1ab6c7d8c6293ec5ae01f4002c40014d1a7d895f23e843319f61d848fb0c1747d800003ec00001f600000fb000007d800003ece7a29f671d30f9 (unpackNodes 1 806 11 21 44 22042 24883186 0xaf86e5e7af85ede7af6735e6af83d5e7af64f5e6af8175e7af6265e6af7eb5e7af5f6de6af7b85e7af5bfde6af77cde7af75b5e7af55ade6af70ede7af5085e6af6b3de7af4a3de6af6465e7af42b5e6a9c735e7a6d635e6a65955e7a5940de6a4f4cde7a4248de7a320d5e6a238e5e7a0fa3de69fcd1de79e3ec5e69cb38de74d9ca2f3404722750ca1a07c332db9f83f845a7525c5e178193b08fc3e8fea743e189a74000000003db29275 ([]))
private theorem niD4:RegionCard 14 7 7 153000 64781 988884 1896 12021150112123478658629:=by
 have hp:pageMix 14 7 153000 64781 988884 1896 0 13487874 nri7=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange77:=Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12021150112123478658629
private theorem nmF6:pageRange77 2280000 2536507 0 7:=
 agreeS (xs:=ticketRows 152986 1896 64 0 0 10 0xe95712e8b5e9c03123a9ad0eb9f35c166096198448ea637b7e64e2f09842340132c296eccf9378d2a18d260454b0a54910e36c31f3aeb65fb02b8935bb78800d3c5648c8660ae2464cae09252a2ae8069cb2ac8fca9f7dacfed8490865a4ab239545de43e70bfb8b77f42a28cdf8b765e280254bbaab0a8a30111) Kq
private theorem nmF7:pageRange77 2536507 2929637 0 7:=
 agreeS (xs:=ticketRows 152986 1896 64 0 0 10 0xfc6cfe1583894a6a170b2cf93e977bdcbb33cb8b05c2c0de0f85e72a97e449d531eaad9f6fd91e7399a2733e487aaac1d7f42d149f1ffbe6631d8a86f4bc97beec5738617e876298a8ef0a82bcd7fb3578a25aa3e52bbb4e7eeb75515c8896a86806ecf8d6774b5d14ea24a9f5b0baca207f0fdfe944092a7457e) Kq
private theorem nmF8:pageRange77 2929637 3450268 0 7:=
 agreeS (xs:=ticketRows 152986 1896 65 0 0 10 0x22b67c87ee4e8d91a0c1a52cdc4cce032064675fd83233d615873d717b9dd9a89d05a64c1170c28e269adf214430b4c6971a13d0dd6158ced22a24987580c1e3f0380c5417bf04930303c829866ac2babc1b10875eeaef02dfaa05affb02db10ebaeaca01376472f72323b03056fff6bfa19a31ac0c58ffc60ad59e9) Kq
private theorem nmF9:pageRange77 3450268 3744196 0 7:=
 agreeS (xs:=ticketRows 152986 1896 65 0 0 5 0x490136807fc9a6820003921c39131e86c822b94c00087140791d6721d560eac632002dc483635b4c0d0e32cec48005b21cbc61282423f4617f6418357520) Kq
theorem nw9H:RegionPlan 14 7 7 2280000 3744196:=
 ⟨_,_,_,_,_,niD4,((nmF6.join nmF7).join (nmF8.join nmF9))⟩
private def nri8:List Node:=unpackNodes 1 0 10 19 64 1 13258938 0x7d3969e7e1834f2c43d8fb940dcbef9b859e3033cbf2610587feea493cf5e439e4b8880f9752f5fce51893c43ef55ed685d9fbbc6de79d9dc33c002ba003579bcf3a1f0278522a27e3d1a05f31c52cf335b05f9269323fddadf9e6d2644f0464707d8ad32fdd34989e57f652f47db4cfe965453cc69d49e0d8411fa68a24fc32f367e989323f0bed11fa5bb34fc2c5367e9535c3f0a3461fa4dba0fc252fa7e9197b3f085bc9fa3ec84fc1d91c7e8dbe93f066679fa2ef9cfc1589a7e89b2f3f045919fa1e764fc0b9987e800003f000001fa00000fc000007e800003f0e98f1fa72bfcfb (unpackNodes 125 104853 11 21 42 22817 25387188 0xa3fef575a3e05574a3df6d74a3de7574a3dd6574a3fa0575a3db1574a3d9c574a3d86574a3d6dd74a3d54574a3f13d75a3d19d74a3cf8574a3cd4d74a3cacd74a3e5d575a3c52574a3c1e574a3be45749c38b5749b9de5749b262d759a667d7499b15d7498e81d74980795749727c57595f1c57494b34d74934ab57491b0957441ede27d3454f1fd00000000272c1980339709fd198010fe0ce2a88232a7b1fc323311fc ([]))
private theorem niD5:RegionCard 15 7 7 153000 65194 947067 1921 12493598911810447056389:=by
 have hp:pageMix 15 7 153000 65194 947067 1921 0 13258474 nri8=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev nbo4:=Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 12493598911810447056389
private theorem nmG0:nbo4 2320000 2612193 0 7:=
 agreeS (xs:=ticketRows 152985 1921 64 0 0 10 0xf0363674fc2fe41e2249f6f83b978281625a5264889274a9cec84d7eb59a389582169ae563abcf30c391d8e41085a63cd5e96e286c12ae881a29e9701479fe5ef18d19e6670a7a54e2ee680b2b590c3b5f429293702f94387c0da5bf634ca4a469e8e39aa0f3911e073a2868fdf178ac2b25e48f3bd74a1a3af22) Kq
private theorem nmG1:nbo4 2612193 3047823 0 7:=
 agreeS (xs:=ticketRows 152985 1921 65 0 0 10 0x20b95bb06e325da7a2c5740c740d9762a94787c1ec58adc6c9807d8581a955c2858a75a1808fe9e8ed9db4c3a1314eb144fdf8ad697d8232ce5238d5cb3d3e8d6951b6877d8e471aaf0767c0873062058f91b8da5494e2f5f7511051107eae1b4a691b5e7ebe6451380423646947f343c8623f591fac9e888d286d24) Kq
private theorem nmG2:nbo4 3047823 3647048 0 7:=
 agreeS (xs:=ticketRows 152985 1921 65 0 0 10 0x246a600af583a907e001bd323c8226939a7365e19c12b6c6468eceac73fc7db60e8256bc4011aaa780241f8f567030d3f6ea2af2fbee4b56b4861359af57c4b51a61371f622c826b28f2a8815b82ac85a951f042637f490d905e7764f95b02084c3c07e15e9107dd801815c1e18104cc214ca812fd82bde43c2f5114) Kq
private theorem nmG3:nbo4 3647048 3922491 0 7:=
 agreeS (xs:=ticketRows 152985 1921 65 0 0 4 0x989ca6dba8a1d41800077b4752e72ea9dbaefac2c000ec1852575b47e98415d596001d18f7498be2491025b1f4400388648) Kq
theorem nw9I:RegionPlan 15 7 7 2320000 3922491:=
 ⟨_,_,_,_,_,niD5,((nmG0.join nmG1).join (nmG2.join nmG3))⟩
private def nri9:List Node:=unpackNodes 1 0 10 19 64 1 13469709 0x7f794a13f364d08c90b101967a4c1fc1cda13130740661d9880f2f734278379a14bd1c8ff7b5c204e9a3942453f46096e5f203c491a84de35d42002bb003675b509aa52e8453e1680be22660b2c5bd0b3c30a0326eca405f6e4a12e11a508480d0808d7b30254db5a118812b047f61d019931b4248144a10dce62046ae310133d8280991b2404c22e2025db05012d1c48095ac0404a62e2024f6d50125fea8111f9c404881d20240279011e194808e0be404683f202300390115ede8089ea3404471aa041f21d010bc6c808000040400002020000101000008080000404ed38a027504100 (unpackNodes 128 107422 11 21 42 23229 25830450 0xa6cf5d8da6ce658da6afa58ca6cc458da6ad558ca6c9d58da6c8758da6a9458ca6c56d8da6a60d8ca6c1ed8da6bfed8da6a01d8ca6bb7d8da69b358ca6b62d8da6b32d8da692158ca6ac2d8da68a658ca6a39d8da6031d8d9dbd9d8c9d340d8d9c60458c9baffd8d9acc158d99b1658c98ae658d974fed8c95fcfd8d945c7d8d42e43a8635484a060000000027b39185346d6a051a0409030ce3588233ae4a0633047a04 ([]))
private theorem niD6:RegionCard 16 7 7 153000 66369 836970 1841 13539120521964780310778:=by
 have hp:pageMix 16 7 153000 66369 836970 1841 0 13469245 nri9=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange85:=Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 13539120521964780310778
private theorem nmG4:pageRange85 2380000 2754287 0 7:=
 agreeS (xs:=ticketRows 152984 1841 65 0 0 10 0x2014e9921eeeefc924f1503773f8bf9f1916a752049e294c297de335761f601cb897c5122c8f98df4cd19935cb32f89fad81eea2ed095404a2425cd3a2adbd59378bdd4ad0c64b9a6b41779c7e67be195433b9b84c45a6f206d12cf2e5ca8937096c2c1e0f36d254aeb72ce6c929f46bbbd013522d658d10d924cc6a) Kq
private theorem nmG5:pageRange85 2754287 3444918 0 7:=
 agreeS (xs:=ticketRows 152984 1841 65 0 0 10 0x2491104c967c4d13e2d9a485ac84b0a24d82d8dcf45b3397af8ee4375e91de59408a9653d511a7b9246139ae430152c6968a2e7808a5370def723798564dc50c187fdd78a3b586f2fc855873a256c030f450690b5c291508e7b9ad271f014f216b1d5fe0c7cb682095947e251d5d2fcc0dd58c11c2221050a3aad674) Kq
private theorem nmG6:pageRange85 3444918 4100786 0 7:=
 agreeS (xs:=ticketRows 152984 1841 65 0 0 5 0x519642080a400d12002be92b19faf954c44ab4a5503278fd0f382426808915156b046e99b7263278775e6d2cb8e149c3a67cac2c0a48c990a65441b682c2) Kq
theorem nw9J:RegionPlan 16 7 7 2380000 4100786:=
 ⟨_,_,_,_,_,niD6,(nmG4.join (nmG5.join nmG6))⟩
private def nrj0:List Node:=unpackNodes 1 0 10 19 64 1 14341932 0x3153a4065188b0be835a86c17cf0298235207bb7650fd78ee872e30e3fdcf8581b93eed0f0ea918359e8881ee73da1b629d50c00a9c00d46f143e7a12a194626a04f1b9184c4de943cc6e1810987410570d2a86b203943914d3202213440d46372865e044c19eac440e4b9450f137ee8634bca81997fa408c5ba2045fac9022e364811631c40400ad00055bf502292968113b5e408969ca0447b7102220928110182408794420438d79021a9a0818c4714085a0b202002ac00149d481094ef4084268a041d24d020c872810038340800002040000102000008100000408edd7a047563901 (unpackNodes 1 799 11 21 44 22669 25844691 0xb4791612b459ce11b475ee12b4567e11b4725612b452ae11b46e4612b44e4611b4699612b4493611b4641612b4434611b45dae12b43c5e11b4561e12b4341e11b44d1612b42a3e11b4423e12b41e4611b434fe12b40f9611b4249e12b3fd4e11b4100e12ae91be11a717de12a5e2d611a4c25612a343e611a1cd1e129feb2e114f451b094198a2870cef0080342ada0640c72287266fc18219b2f1033fdc3a873f42f286000000003ebaea86 ([]))
private theorem niD7:RegionCard 17 7 7 153000 66622 831650 1645 14262911338977165086289:=by
 have hp:pageMix 17 7 153000 66622 831650 1645 0 14341468 nrj0=true:=by decide+kernel
 refine rapidRegion18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev nc6a:=Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 14262911338977165086289
private theorem nmG7:nc6a 2480000 2963757 0 7:=
 agreeS (xs:=ticketRows 152983 1645 65 0 0 10 0x21b6ffa010052140475d69c9642a7ab8d3b536e868e5ac54e683ee443a01f89b351cb570ac3051a4635a505c08e40eaad76e04a18a281237291281d4f32b3fe907aba2546fe0522a916d07eb0f5c2149bba4324550e198fb1bc112e027b1be47a9f2b1df1c283387dd40c8a8f539261bda98aaca4d1fa8111aa67ebe) Kq
private theorem nmG8:nc6a 2963757 3808451 0 7:=
 agreeS (xs:=ticketRows 152983 1645 65 0 0 10 0x273eaba9e6cc85e52485d0e614d7ff39fd2ebeaa0890b8fa3b9902a1c26c5671ef1136faf672b66abd89a9e19ca288d7969a499dc799369b40765e19f9ccc783b894a2b5a98fcb8b2018c8d5dd0bc87f8afab97162110d1767cb9e543564c133ec03dfe2821a286e0bc6d9867d78b3cc4331de840595ad48ebae1d72) Kq
private theorem nmG9:nc6a 3808451 4279081 0 7:=
 agreeS (xs:=ticketRows 152983 1645 65 0 0 5 0x548d2d56b7bc9a8e800414b28a68c975012d493828a17f7fa94900d35cfc589a38194fa2606835c846ec0ef40443d9e30e8cf6fa454c891eb4b47b3b3f4a) Kq
theorem nw9K:RegionPlan 17 7 7 2480000 4279081:=
 ⟨_,_,_,_,_,niD7,(nmG7.join (nmG8.join nmG9))⟩
end Aster71.Bevel
noncomputable section
namespace Peak7114Low
set_option autoImplicit false
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Swell Aster71.Bevel
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
def altStart(b _u:ℕ):ℕ:=131071*b
def altEnd(b u:ℕ):ℕ:=
 if u=5∧b=15 then 2104000 else
 if u=6∧b=2 then 1391000 else
 if u=6∧b=3 then 1570000 else
 if u=6∧b=4 then 1650000 else
 if u=6∧b=5 then 1750000 else
 if u=6∧b=6 then 1770000 else
 if u=6∧b=7 then 1810000 else
 if u=6∧b=8 then 1890000 else
 if u=6∧b=9 then 1950000 else
 if u=6∧b=10 then 1990000 else
 if u=6∧b=11 then 2050000 else
 if u=6∧b=12 then 2120000 else
 if u=6∧b=13 then 2160000 else
 if u=6∧b=14 then 2230000 else
 if u=6∧b=15 then 2300000 else
 if u=6∧b=16 then 2340000 else
 if u=6∧b=17 then 2390000 else
 if u=7∧b=9 then 1930000 else
 if u=7∧b=10 then 1950000 else
 if u=7∧b=11 then 1990000 else
 if u=7∧b=12 then 2120000 else
 if u=7∧b=13 then 2160000 else
 if u=7∧b=14 then 2280000 else
 if u=7∧b=15 then 2320000 else
 if u=7∧b=16 then 2380000 else
 if u=7∧b=17 then 2480000 else
 (b+u)*178295+1
def widthFloor(_b _u:ℕ):ℕ:=2
theorem regions{b u h:ℕ}(hp:Pending b u h):
  RegionPlan b u u (altEnd b u) ((b+u)*178295+1) ∧
  (altStart b u=131071*b∨RegionPlan b u u (131071*b) (altStart b u)) ∧
  (widthFloor b u<start u∨RegionPlan b u (widthFloor b u) (131071*b) (altEnd b u)):=by
 rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
 · exact⟨nw9m, .inl rfl, .inl Kq⟩
 · interval_cases b
   · exact⟨nw9v, .inl rfl, .inl Kq⟩
   · exact⟨nw9w, .inl rfl, .inl Kq⟩
   · exact⟨nw9x, .inl rfl, .inl Kq⟩
   · exact⟨nw9y, .inl rfl, .inl Kq⟩
   · exact⟨nw9z, .inl rfl, .inl Kq⟩
   · exact⟨nw9A, .inl rfl, .inl Kq⟩
   · exact⟨nw9B, .inl rfl, .inl Kq⟩
   · exact⟨nw9C, .inl rfl, .inl Kq⟩
   · exact⟨nw9n, .inl rfl, .inl Kq⟩
   · exact⟨nw9o, .inl rfl, .inl Kq⟩
   · exact⟨nw9p, .inl rfl, .inl Kq⟩
   · exact⟨nw9q, .inl rfl, .inl Kq⟩
   · exact⟨nw9r, .inl rfl, .inl Kq⟩
   · exact⟨nw9s, .inl rfl, .inl Kq⟩
   · exact⟨nw9t, .inl rfl, .inl Kq⟩
   · exact⟨nw9u, .inl rfl, .inl Kq⟩
 · interval_cases b
   · exact⟨nw9L, .inl rfl, .inl Kq⟩
   · exact⟨nw9D, .inl rfl, .inl Kq⟩
   · exact⟨nw9E, .inl rfl, .inl Kq⟩
   · exact⟨nw9F, .inl rfl, .inl Kq⟩
   · exact⟨nw9G, .inl rfl, .inl Kq⟩
   · exact⟨nw9H, .inl rfl, .inl Kq⟩
   · exact⟨nw9I, .inl rfl, .inl Kq⟩
   · exact⟨nw9J, .inl rfl, .inl Kq⟩
   · exact⟨nw9K, .inl rfl, .inl Kq⟩
def measuredWidth(H:Form baseK):ℕ:=
 Banner.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)
/-- An unresolved prime must lie in a specific half-open altitude interval
and exceed the certified width threshold for its total degree and index. -/
def Inside(H:Form baseK)(h:ℕ):Prop:=
 Pending H.totalDegree (Raw.index H) h ∧
 altStart H.totalDegree (Raw.index H)≤altitude (131071+h) H ∧
 altitude (131071+h) H<altEnd H.totalDegree (Raw.index H) ∧
 widthFloor H.totalDegree (Raw.index H)< measuredWidth H
def Interior:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   Inside H D.natDegree→False
theorem inside_of_trace{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):Inside H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(Swell.bounds hh.band).2.2.2.1
 have hp:=pending_of_trace τ g hh
 obtain⟨upper,lower,width⟩:=regions hp
 let d:=131071+D.natDegree
 have hd:d≤132023:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hm:=altitude_degree d hh.prime.ne_zero
 have hlo:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm
 have htop:altitude d H<(H.totalDegree+Raw.index H)*178295+1:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g (Nat.le_of_succ_le he) hd τ.fits).le
 have hq:measuredWidth H≤Raw.index H:=
  (Banner.width_bound _).trans hh.full.index.le
 have hx:altitude d H<altEnd H.totalDegree (Raw.index H):=by
  by_contra! his
  exact τ.haltRegion g hh hu upper hq his htop
 refine⟨hp,?_,hx,?_⟩
 · rcases lower with eq | plan
   · rw[eq]
     exact hlo
   by_contra! hy
   exact τ.haltRegion g hh hu plan hq hlo hy
 · rcases width with hs | plan
   · exact hs.trans_le (full_width hh hu)
   by_contra! hw
   exact τ.haltRegion g hh hu plan hw hlo hx
theorem remaining_of_interior(done:Interior):Remaining:=by
 intro f D S R H τ g hh _
 exact done τ g hh (inside_of_trace τ g hh)
end Peak7114Low
end

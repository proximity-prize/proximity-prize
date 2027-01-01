import ProximityPrize.SubmissionLower.ShortCost18
import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.EightSeven
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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
theorem Trace.haltAtHeight(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:AtHeight H.totalDegree (Raw.index H) D.natDegree):False:=by
 let d:=131071+D.natDegree
 have hd:d≤132023:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178295:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp (altitude d H) (topSlope H-H.totalDegree)
   (altitude_degree d hh.prime.ne_zero) hL (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hq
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
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
section
open Finset Banner Bevel
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z Q:ℕ}{xs:List Node}
/-- The sample bound needs the actual width of the selected form only. -/
structure BandCard(b u Q a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤Q→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem bandCard(h:pageMix b u a w l e i x xs=true)
  (hQ:Q≤u)(hs:∀q,start u≤q→ q≤Q→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  BandCard b u Q a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>bdr_mix ha.positive (hk.trans hQ) ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv
theorem plainBand(hp:pageMix b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→ quickCheck a w b u q i x c xs=true):
  BandCard b u Q a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine bandCard hp hQ ?_
 intro q hq hk
 refine quickBound ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
theorem rapidBand18(hp:pageMix b u a w l e 0 x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→ Prefix71.rapid a w b u q 0 x c xs=true):
  BandCard b u Q a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine bandCard hp hQ ?_
 intro q hq hk
 refine rapidBound18 ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
open Bevel
/-- Vary the interpolation card while retaining one height and one width cap. -/
def EightBand(M b u Q i j g₀ g₁:ℕ):=
  ∀h L g,M≤952→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
   ∃a w l d c,BandCard b u Q a w l d c∧FundsB b u a w w w u u l d c g L h
theorem EightBand.of_card{M b u Q a w l d c i j g₀ g₁:ℕ}
  (p:BandCard b u Q a w l d c)
  (h:ShortCoverage M b u a w w w u u l d c i j g₀ g₁):
  EightBand M b u Q i j g₀ g₁:=
 fun h₀ L g hM hh hd hi hj hg hk=>⟨a,w,l,d,c,p,h h₀ L g hM hh hd hi hj hg hk⟩
theorem EightBand.join{M b u Q i j k g₀ g₁:ℕ}
  (h₀:EightBand M b u Q i j g₀ g₁)(h₁:EightBand M b u Q j k g₀ g₁):
  EightBand M b u Q i k g₀ g₁:=by
 intro h L g hM hh hd hi hk hg ht
 by_cases hj:L<j
 · exact h₀ h L g hM hh hd hi hj hg ht
 exact h₁ h L g hM hh hd (by omega) hk hg ht
theorem EightBand.stack{M b u Q i j g₀ g₁ g₂:ℕ}
  (h₀:EightBand M b u Q i j g₀ g₁)(h₁:EightBand M b u Q i j (g₁+1) g₂):
  EightBand M b u Q i j g₀ g₂:=by
 intro h L g hM hh hd hi hj hg ht
 by_cases hk:g≤g₁
 · exact h₀ h L g hM hh hd hi hj hg hk
 exact h₁ h L g hM hh hd hi hj (by omega) ht
private def ns_eightLeft:List Node:=unpackNodes 1 0 7 16 64 1 4236205 0x1a3c191a05d9336532637f62c46cc407d003167325f8862c01ec9732d8ae9d3259fa62b49ec95c558aba7b2541962a874c944258a888324de3629b9ec92aa98a53cb248c3648b4ec50fd9880ac0043876480eac4ffd191e75313c4b647296c4e24191accb134c36463aac4c38d91700b12cf1645438c4a3c591313b124e064459ac882e190f04b11c8d6433dac4615590ae33114146417b0c4000190000310000640000c400019000031000064b86ec56ead8ad90b1 (unpackNodes 1 766 7 17 64 3235 5234444 0x793bcb77524a507d325058b2c8147dc72b7d263518262b989ff1659db8649d0fe49c61e4270899256e1874924b729cca4d39324d07324b4cb14b1b317416cc7218cbbd17fdba3d7c000000bbce7eb8d57d6e27cb6c1fca48b7b248733246bbb14677316cca4c6ab4cb21f4182077978e17658b72648a2be488d9e421e619207398a9a0fea6037d4054313ff3316289cc6052cb1e7a181e60987e35647c78e49a56fe962dfd5886cb5639ca39823238f9b28dbafe8922fd199618197218 (unpackNodes 1 834 8 18 64 7861 8582042 0x2ca4fc958cbd9162f4645990595627864b1dcb26c66ac9b23772ac436c95802d915fbe6457dc1915f2064b023326bf37c9b053f2abc5cc956fed915b986456cc9915ac964aec172ab5cec98203a5e06f9972a124c4a82a31411f13100c44b148d860522e185564d915506640009801acd97e6a225f4faf24a3ea6d28ac8d332a408c9a5a47d69275f450b718142b4614f666453ac190001600537c99149df6314cec64532e19688d5f99d9e7d2873cc4a199313dbad2cf66b4b66631f598177d0000001456064504898c50eb19 (unpackNodes 101 92250 7 17 64 14560 14480276 0xc35565079480079380079400079400c53066c353e5c353e5c35365096e81079280079280079280c351e5c35165c52c66c3506507918007910007910003f080bd3066bb3765bb0ee5bae565034c00034180050701032b00ba6165ba3265bbd266b9d0e502bf0002b18002a480029780b932e5b8fae5ba8f66b8856502150002050001f58001e500b99366b781e5b73b65b6f2e5031281013300012000010c00b60865b5b4e5b72866b503e5004880003100001880000000b5a9e6b378e5 (unpackNodes 101 96131 7 17 41 24268 23533289 0xbda566bbc965000380000400000380000380bda4e6bbc865bbc865bbc86501df01000300000300000300bbc765bbc765bda2e6bbc6e5000280000200000280000200bda1e6bbc5e5bbc565bbc56500018000018001dd81000100bbc465bbc465bd9f66bbc365000080000100000000000080bbc265bbc1e5 ([])))))
private theorem card_eightLeft:BandCard 8 7 7 69478 26002 451542 870 287084119884186013068:=by
 have hp:pageMix 8 7 69478 26002 451542 870 0 4235740 ns_eightLeft=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightLeft_part1:List Node:=unpackNodes 287 0 12 22 57 1 15088642 0x93cd323464a5268bc915bf629e3c8bd8928cb1221f62d39586789e9aa146220b783b8719c6096167e780e8422b9fde0a8b97e0811fbdf25fe2a17b17df15de65f115e7807aa335da1e3b5074f772325cd5d583971c737af5c05c66d26e76fa491b31b68fc6b16b7c4da51a559c6786714f196d9310363e6254418817ed9a6005d1e15789694c65c25760956855110b57f5107bd575366e753a49fd7145918acd4f1421891328f770e4a33957b11e4d2e224502fd45908cab7203f625bda0f1482ab43941b96d4d785ad97327120940ba836f032aa09da5098c041652160000006f8000001570e639434c20bd6000 ([])
private theorem card_eightLeft_part1:BandCard 8 7 7 230205 84551 1743700 3673 33309185998684269171845:=by
 have hp:pageMix 8 7 230205 84551 1743700 3673 0 15088177 ns_eightLeft_part1=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightLeft_part2:List Node:=unpackNodes 80 0 10 20 64 1 12855699 0x28ab52a5a0d28a7e7ca2e9a9d423a526d5628e99982a265e76683959ba9f64f1c278917fe9c63e6766c8d75a99a2c5065f88dca9661a6aa53844d393607cfe477f5c9901f2e6e397a3b18cdddf922c74b45895c82de1f6ef6a85db0bfa1168ff582597b6e0262cce7ed7dcbdf35c0cb7ad6308de45542577146de5d44e22f73129889c346bf96ed0bd8db23f4c06a8ed8e9a037bca660cf1a58d302f5614b15c97a28ad35c09410d65218bd56c78731501abfe5105e30538147624ac467291f0edc8444314c90309f983d01f684e505e6534c0a0d4c1000002b80000097000001fc515c061101a40f42463000 (unpackNodes 768 680382 8 19 57 33757 34563709 0x8a9b5eb117e3c61b8a76c2beaea8329dcb0388f89ffa06f3f05dda7bb83aaf4a0b49c502e7379dbca6d3498cd659309a2b8deb38bfba6496b6ac5fa6c981e2d6af338a95c5394ab393a81609aceaacc798537d528a1d6a3d3b2c45a6541874a0f1048fcddf91521bca18d47540e96e27b9d1acf028341c7456236a9cbc68cd968c4e92a17777502c9ee9852cb5189c2f2111e493c2164a703d114cc6e9b170c5f42915cfc4825b447c3f740d0634214095bc1e0d6b82c0ae4020000000 ([]))
private theorem card_eightLeft_part2:BandCard 8 7 7 195754 71990 1487633 3033 17482004178120326330289:=by
 have hp:pageMix 8 7 195754 71990 1487633 3033 0 12855234 ns_eightLeft_part2=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nm0x:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1048568 1317229 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc35dee9b3c37a91671c25065b2e4d76309a1f63729dc7013da56b935d1b05906e489af1c04e48f733372a007385d5688870134a24cccdc38bc6e2a854231c04c082f4736f1f5964cb1c6c06f92b9f2d105b66f8e1bbad16f20249e7730676c13fae6859590c809239c5) Kq
private theorem nm0y:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1317229 1350000 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xcc6deb48e3feb37b931c45265bef0d7944d3a8367b80870945881) Kq
private theorem eightLeft_slope0:EightBand 952 8 7 7 1048568 1350000 0 0:=
 ((EightBand.of_card card_eightLeft nm0x).join (EightBand.of_card card_eightLeft nm0y))
private theorem nm0z:ShortCoverage 952 8 7 230205 84551 84551 84551 7 7 1743700 3673 33309185998684269171845 1048568 1210845 1 1:=
 shortAgreeF (xs:=[⟨195150,3673,1210844,47925374908791814569,21570⟩]) Kq
private theorem nm0A:ShortCoverage 952 8 7 195754 71990 71990 71990 7 7 1487633 3033 17482004178120326330289 1210845 1227251 1 1:=
 shortAgreeF (xs:=[⟨165587,3033,1227250,25220126803614397204,18254⟩]) Kq
private theorem nm0B:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1227251 1350000 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 6 8 0x31cb7adb12aab5699e87094996f870b37a6195958019300709470f60328b78dd0e4c19f82647094487c0328b774f5f32a202efc709409670307f75cc6127e2f3c7c7013ca510307f7408eac0eccb0747013823802fdb7248896f58b9c386f933a1f02fdb70be57dba73fa586f92fa09) Kq
private theorem eightLeft_slope1:EightBand 952 8 7 7 1048568 1350000 1 1:=
 ((EightBand.of_card card_eightLeft_part1 nm0z).join ((EightBand.of_card card_eightLeft_part2 nm0A).join (EightBand.of_card card_eightLeft nm0B)))
private theorem nm0C:ShortCoverage 952 8 7 195754 71990 71990 71990 7 7 1487633 3033 17482004178120326330289 1048568 1220688 2 2:=
 shortAgreeF (xs:=ticketRows 195746 3033 65 15 0 2 0x94335d6d441a2fb6deb20004a813e554d708803046b99d6f42e1266a2) Kq
private theorem nm0D:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1220688 1340632 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc785e7dfca784bcdcd1c251d35f1e1794c9f3aea9506c7094593dc69ddfc2561e642b8f1c050882b1a77665e516b193b707013e2f4d7f5d34a26dc18dda91c04e8f7b5fd7313f0f15fd51c070135bc5daadc542b502c4c5621be4c4eaf6ab6feab60c8d13ad46f92d9fd) Kq
private theorem nm0E:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1340632 1350000 2 2:=
 shortAgreeF (xs:=[⟨59659,1095,1349999,426558092625104347,6601⟩]) Kq
private theorem eightLeft_slope2:EightBand 952 8 7 7 1048568 1350000 2 2:=
 ((EightBand.of_card card_eightLeft_part2 nm0C).join ((EightBand.of_card card_eightLeft nm0D).join (EightBand.of_card card_eightLeft nm0E)))
private theorem nm0F:ShortCoverage 952 8 7 195754 71990 71990 71990 7 7 1487633 3033 17482004178120326330289 1048568 1235454 3 3:=
 shortAgreeF (xs:=ticketRows 195746 3033 65 15 0 3 0x270557aeab7e0b70bcc6c0012d9fd9d035d6c3b9fb93bed360004a813e7dd5707f95d0c1ae37d02d1266a2) Kq
private theorem nm0G:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1235454 1350000 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd4ddeb7802821a2a481c25265bf7db7a07bc5de5dd5407094788edf6de364333798797d1c2511f9345d77ac05df053b72470141739d175d85ac4e72594dc1c04f595b4fd748244dce6278246f939572d3f5cbb816f972da521be4d523f9b171502fa808bd3846f9313ab) Kq
private theorem eightLeft_slope3:EightBand 952 8 7 7 1048568 1350000 3 3:=
 ((EightBand.of_card card_eightLeft_part2 nm0F).join (EightBand.of_card card_eightLeft nm0G))
private theorem nm0H:ShortCoverage 952 8 7 195754 71990 71990 71990 7 7 1487633 3033 17482004178120326330289 1048568 1235454 4 4:=
 shortAgreeF (xs:=ticketRows 195746 3033 65 15 0 3 0x2a2357ade323bea5932500012d9fda9975d6900b7ac7c1c9b0004a813eac157075dec5a34ad3dc2b9266a2) Kq
private theorem nm0I:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1235454 1341583 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xe30de82f3c26e0749d1c051e23b8c37973b683f4f8f4470146039e30de36ef4a95adc801c0511f93bb377a18dbf201fbf470141739eecdd832bcfa4f03a11c04f595bb2f747a371f972b3906f939572ecbdcb9b7c3af50b721be4d523fd4b714f3337b30e1686f9313ab) Kq
private theorem nm0J:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1341583 1350000 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xe9cdeb600d5f23f2b51c05265bfa897a6f9f245f00d8c701488ff) Kq
private theorem eightLeft_slope4:EightBand 952 8 7 7 1048568 1350000 4 4:=
 ((EightBand.of_card card_eightLeft_part2 nm0H).join ((EightBand.of_card card_eightLeft nm0I).join (EightBand.of_card card_eightLeft nm0J)))
private theorem nm0K:ShortCoverage 952 8 7 195754 71990 71990 71990 7 7 1487633 3033 17482004178120326330289 1048568 1227251 5 5:=
 shortAgreeF (xs:=ticketRows 195746 3033 65 15 0 2 0xbc4d5df54caad56f63c50004ae7caf9dd721edbfa9de825d4289279dc) Kq
private theorem nm0L:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1227251 1342831 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x7b5af44edba80a5d348e028fadcf6b5e64f863cefaabe1c051971a132bc303175b63d158380a1b3b4265770e9064edfdebc701400648116eb7d66a2b8fe750df2794a3022dcffc5b59c0be9b1be4e08e2290b918246f072e86837c99d0fc52170a675ecb58abb46f92fa09) Kq
private theorem nm0M:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1342831 1350000 5 5:=
 shortAgreeF (xs:=[⟨59651,1094,1349999,426542146834675037,7855⟩]) Kq
private theorem eightLeft_slope5:EightBand 952 8 7 7 1048568 1350000 5 5:=
 ((EightBand.of_card card_eightLeft_part2 nm0K).join ((EightBand.of_card card_eightLeft nm0L).join (EightBand.of_card card_eightLeft nm0M)))
private theorem nm0N:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1048568 1340484 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x8b8ef3c825523e94418df28e887171de5204557b242fe1be516e82450bc066eac422ef0e37ca152dc8a17662d2bb10d05986f93e666a1d2e942c5e93b45130df2744e143a5c9c35e8d73390d1be4d1f529d9b81a73e5a39e58e3789769bd5496e60ac2b6dc19747a92a050) Kq
private theorem nm0O:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1340484 1350000 6 6:=
 shortAgreeF (xs:=[⟨59643,1093,1349999,426510180315184572,8691⟩]) Kq
private theorem eightLeft_slope6:EightBand 952 8 7 7 1048568 1350000 6 6:=
 ((EightBand.of_card card_eightLeft nm0N).join (EightBand.of_card card_eightLeft nm0O))
private theorem nm0P:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1048568 1350000 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 6 4 0x29b7bd58e0178f5794a37ca4cb7e76005e7dad7fd7673691be5174880cb12eef8e72b4339658df2841aa064b770136f47232c59c7292ed37) Kq
private theorem eightLeft_slope7:EightBand 952 8 7 7 1048568 1350000 7 7:=
 (EightBand.of_card card_eightLeft nm0P)
private theorem eightLeft:EightBand 952 8 7 7 1048568 1350000 0 7:=
 (((eightLeft_slope0.stack eightLeft_slope1).stack (eightLeft_slope2.stack eightLeft_slope3)).stack ((eightLeft_slope4.stack eightLeft_slope5).stack (eightLeft_slope6.stack eightLeft_slope7)))
private def ns_eightRight:List Node:=unpackNodes 1 0 7 16 64 1 4236205 0x1a3c191a05d9336532637f62c46cc407d003167325f8862c01ec9732d8ae9d3259fa62b49ec95c558aba7b2541962a874c944258a888324de3629b9ec92aa98a53cb248c3648b4ec50fd9880ac0043876480eac4ffd191e75313c4b647296c4e24191accb134c36463aac4c38d91700b12cf1645438c4a3c591313b124e064459ac882e190f04b11c8d6433dac4615590ae33114146417b0c4000190000310000640000c400019000031000064b86ec56ead8ad90b1 (unpackNodes 1 766 7 17 64 3235 5234444 0x793bcb77524a507d325058b2c8147dc72b7d263518262b989ff1659db8649d0fe49c61e4270899256e1874924b729cca4d39324d07324b4cb14b1b317416cc7218cbbd17fdba3d7c000000bbce7eb8d57d6e27cb6c1fca48b7b248733246bbb14677316cca4c6ab4cb21f4182077978e17658b72648a2be488d9e421e619207398a9a0fea6037d4054313ff3316289cc6052cb1e7a181e60987e35647c78e49a56fe962dfd5886cb5639ca39823238f9b28dbafe8922fd199618197218 (unpackNodes 1 834 8 18 64 7861 8582042 0x2ca4fc958cbd9162f4645990595627864b1dcb26c66ac9b23772ac436c95802d915fbe6457dc1915f2064b023326bf37c9b053f2abc5cc956fed915b986456cc9915ac964aec172ab5cec98203a5e06f9972a124c4a82a31411f13100c44b148d860522e185564d915506640009801acd97e6a225f4faf24a3ea6d28ac8d332a408c9a5a47d69275f450b718142b4614f666453ac190001600537c99149df6314cec64532e19688d5f99d9e7d2873cc4a199313dbad2cf66b4b66631f598177d0000001456064504898c50eb19 (unpackNodes 101 92250 7 17 64 14560 14480276 0xc35565079480079380079400079400c53066c353e5c353e5c35365096e81079280079280079280c351e5c35165c52c66c3506507918007910007910003f080bd3066bb3765bb0ee5bae565034c00034180050701032b00ba6165ba3265bbd266b9d0e502bf0002b18002a480029780b932e5b8fae5ba8f66b8856502150002050001f58001e500b99366b781e5b73b65b6f2e5031281013300012000010c00b60865b5b4e5b72866b503e5004880003100001880000000b5a9e6b378e5 (unpackNodes 101 96131 7 17 41 24268 23533289 0xbda566bbc965000380000400000380000380bda4e6bbc865bbc865bbc86501df01000300000300000300bbc765bbc765bda2e6bbc6e5000280000200000280000200bda1e6bbc5e5bbc565bbc56500018000018001dd81000100bbc465bbc465bd9f66bbc365000080000100000000000080bbc265bbc1e5 ([])))))
private theorem card_eightRight:BandCard 8 7 7 69478 26002 451542 870 287084119884186013068:=by
 have hp:pageMix 8 7 69478 26002 451542 870 0 4235740 ns_eightRight=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightRight_part1:List Node:=unpackNodes 111 0 10 20 57 1 5566337 0xe6c46dcb948e76be30bad8b84bd35adf176d4774ebb49db3fad0756c2738d36a0cbf4480726cf0c9c7b3200b14ca299c2f1f37702c56c6be70b2baefc022cb96f6b32dcbaf4db4ae0ce6c8b52f0af6c9616b3af74aaa6b046e9da90fea4e970f288a26399f679fa6709b25f99a5c31a59930a29363b8fa418a2c88ce16c8a27809ed865ee2060c75d327f5c0405ef69d997818d72dd15c44470154595b04d85267d168c58d3d89b5e8d5d31672d4c8548957353c1dbfb4905ae690b106393c008134d2000002bc0000087168fc15032ab000 ([])
private theorem card_eightRight_part1:BandCard 8 7 7 83772 33018 630443 1302 711205484088894383449:=by
 have hp:pageMix 8 7 83772 33018 630443 1302 0 5565872 ns_eightRight_part1=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightRight_part2:List Node:=unpackNodes 40 0 9 19 64 1 6274322 0xa6f215aa51c757a3af555a1609519fe6f4f9df8f4c9c041499a08146980474395f874093e3f3d915d1398f9f9378d6df348aca730888412d8631b2a83d272781027237e899207c0211d790af197665f1673529127031f0e6d5df0b6a1e50766d0b0363c9d0060086fb5ce18f859574f455728ef521dcec4e254e74a6fae3466dade42aceda3ea8ed53ae58d136b10cb32fa6c72f168c22b434bd27584b723b60b220088ac1c812a61922aa015d369912eb0940fe7e8c0d384850ab1e7d086c275066586d016c663000005a000004e000004114ed43310734200919000 (unpackNodes 392 349296 7 18 57 17223 17532383 0x8b7abec4cf3ee1f08f30bcb77831b7a41167ce0142e2fce86f7c97b6bd5dbade37ad2ee04e77525f2b92db89c37ac2d00a5f65116e3183369878cb2bdd5d65cdaea2cefb4562d2a0ab6bcd5486a628c1f2539fb8c9a91454a3f61240db0117d47c85c8bb419f5d1f444dcedbc687272b236ffd819ee2b4ca04585ce0282c26d314ec4909a824248911f21eb0e8ee046470ec30300c14167309891923c3eba1a18850a09aec403196140ab904000000 ([]))
private theorem card_eightRight_part2:BandCard 8 7 7 94145 36730 716281 1449 1103493406504783901834:=by
 have hp:pageMix 8 7 94145 36730 716281 1449 0 6273857 ns_eightRight_part2=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightRight_part3:List Node:=unpackNodes 106 0 10 20 57 1 5029028 0xdaeb1d13652933dd7328cd35646b2dd3b54c974763f1dcffc8c57388030dc931fc131b002fcc4b46bd309aaeebc01d1b8af72cad9bbae6b46e5486c8b6b60afad1356b5b1dd6ab2bcaeaa2acaa7a66a6b328ea7162a169004a7aa14f89c67792e659ad9096e5e0525094132916422de3a8c7aa8b623b0e23846318560144a0a7ba827f5db349f071892789b0e71d56649571981101b859ca06a54b86d994b96062110f9d783c7c0598d255d532cc93500942012b1d9e54545a6b8fc1060838c097b8c600000298000007f154fc1383067c00 ([])
private theorem card_eightRight_part3:BandCard 8 7 7 77119 31314 550987 1192 552677823008375572667:=by
 have hp:pageMix 8 7 77119 31314 550987 1192 0 5028563 ns_eightRight_part3=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightRight_part4:List Node:=unpackNodes 98 0 10 20 57 1 3931358 0xcb96cc2b26eab02c8557bf319e52f4c4d89bb70bf1ae5c15bab7afdfded6bddeab3ef009ac7b9953afed711ab7b3894abac7016a7afb98a7eb5d1e96ab2b9a36a462285a6c629f291b9273a24a19ae7eac6619d3e39626a3b64e980f2916552b63b9279f8c63e6a6278c72787225c0a128620581e0ae15fc7f3467c5ee3f9e6775b4765cda01ce6edb5705a8689b4651d069d7eb1d9959f4962d4fbc57d4d6ce5b919d815e3f199534de42d3c2fb4f4a4a02e9172052b40863c38eb12446350113a0b80000026c00000761400d1282cd0400 ([])
private theorem card_eightRight_part4:BandCard 8 7 7 65020 29110 380310 1018 362358450678686619338:=by
 have hp:pageMix 8 7 65020 29110 380310 1018 0 3930893 ns_eightRight_part4=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nm1F:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1590001 1647968 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xac565cedaa2f5f2af514e64957eacf9665272baebb9a4531902eda89656fb615d5ba1ec14c639de6a2595025c885ef7ff45318c947b9ce50f07584cb9bbc14c62ac56e739380c55e866e46053188d62b8664b2bd7b4aec1da14c61bebae199241f9a96db45c85318594f) Kq
private theorem nm1G:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1647968 1681858 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xae6e69d9f4f0c966d215066a706c2399b0217e7fa2524541989dbabc6638dd1a5c99d7b14e65a35aad39815a507b4e4268539947d1) Kq
private theorem nm1R:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1681858 1697411 0 0:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 2 0x2f12ba44cfcbee08000cf3415dfacf16ee838efc0019c9a6) Kq
private theorem nm1S:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1697411 1717874 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xaf4e77b2dfade703ab15268d9c6bc99d9c69113bff258549a29adb14e752bbbe23be3641526873a20799d1151bf502f5e4541a1023af0672adcf0d711cd3150680d7ac019c4de26ef2183905419f4f0) Kq
private theorem nm1T:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1717874 1745038 0 0:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 4 0xbe72cbd3ad50b0780035411b7c8a186afd3debb0006a432ef7d4264c4bfeccc000d3b125ece439e9f881520001a5823) Kq
private theorem nm1U:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1745038 1747055 0 0:=
 shortAgreeF (xs:=[⟨61224,1008,1747054,469166255677478177,5654⟩]) Kq
private theorem nm1V:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1747055 1753749 0 0:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 2 0x2fb617f354717c42000d614a5f58ddf47d36c3d8001ab581) Kq
private theorem nm1W:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1753749 1759242 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xa03e878c64384be4a91146b6026971a1a02dddfbd3720451acd4f) Kq
private theorem nm1X:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1759242 1763705 0 0:=
 shortAgreeF (xs:=[⟨83931,1449,1763704,1723062533723164460,0⟩]) Kq
private theorem nm1Y:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1763705 1777157 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xaece8e3273a79929071166c78127d9a327089e94c5b04459b0c56ae968b9aa11277f8161166c0bcac41a29cb6d021210fc459af78c) Kq
private theorem nm1H:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1777157 1805574 0 0:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 4 0x8887046165b832786fa000dc682c43d81818233e43de590006dbf32216c06f051f0824fdc80036a938d31e016f9a21c14573c001b396b) Kq
private theorem nm1I:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1805574 1813054 0 0:=
 shortAgreeF (xs:=[⟨75173,1302,1813053,1114328910736610804,8018⟩]) Kq
private theorem nm1J:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1813054 1835647 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xa6b6a47378b8ddeca911a7009fa989a8bee4e6fe7fc38469bf381a2cea1919c30bf24af1186f92128ada809eecf612494c461bd5f3a27e9ebe42286a47291186f1d86895a75532fe1a695c0461bb8cf) Kq
private theorem nm1K:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1835647 1947333 0 0:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 7 0x30a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525bff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077) Kq
private theorem nm1L:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1947333 1968988 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xa14ed75704efd3a5ac0e4782d6ea23b5681cc35b02734391dfad9a846d431db390367ab0e477aee29fdb4ac7fd2298f468391ddbe79f5ed1c04ea75b14230e477465a9e1b420f85675398c8391dc535) Kq
private abbrev nc51:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm1M:nc51 1968988 2051193 0 0:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm1N:nc51 2051193 2087337 0 0:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm1O:nc51 2087337 2110081 0 0:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 13 0 6 0x3c3393b1688e1c51e0200101940784326083bc44dae51c0020159700064b0a79da75d1408003ffa88000c9487cf0636ce190007fd4a0001925841231354e2a000ff5ff000324462e640e7d55c001fe2d3) Kq
private theorem nm1P:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2110081 2376205 0 0:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x83eeb3bc8fd89c60009108320a87fb7d3a159700023977381da37ebcf3c7a60008cc54e03a1ee80bda46340022b47780d73e742850f220008aae75fec5bb52e1b7998002213e07e31f795767e3eb000853531f49e5fe3a4204a80020c269) Kq
private theorem nm1Q:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2376205 2674426 0 0:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 2 8 0xe33ef4759c0d15880028cef922fa04974ba674cc002847ea22ae73a5953bf7e80027b102225480c5014b92480026fc7a21f7dc2af897f1ec002641f821a5b878ea702d4800259b63215efbf2a8400e1800250c712105626b236095dc002455b1) Kq
private theorem eightRight_slope0:EightBand 952 8 7 7 1590001 2674426 0 0:=
 (((((EightBand.of_card card_eightRight nm1F).join (EightBand.of_card card_eightRight nm1G)).join ((EightBand.of_card card_eightRight_part2 nm1R).join ((EightBand.of_card card_eightRight nm1S).join (EightBand.of_card card_eightRight_part2 nm1T)))).join (((EightBand.of_card card_eightRight nm1U).join (EightBand.of_card card_eightRight_part2 nm1V)).join ((EightBand.of_card card_eightRight nm1W).join ((EightBand.of_card card_eightRight_part2 nm1X).join (EightBand.of_card card_eightRight nm1Y))))).join ((((EightBand.of_card card_eightRight_part2 nm1H).join (EightBand.of_card card_eightRight_part1 nm1I)).join ((EightBand.of_card card_eightRight nm1J).join ((EightBand.of_card card_eightRight_part3 nm1K).join (EightBand.of_card card_eightRight nm1L)))).join (((EightBand.of_card card_eightRight_part3 nm1M).join (EightBand.of_card card_eightRight_part3 nm1N)).join ((EightBand.of_card card_eightRight_part3 nm1O).join ((EightBand.of_card card_eightRight_part4 nm1P).join (EightBand.of_card card_eightRight_part4 nm1Q))))))
private theorem nm1Z:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1590001 1593515 1 1:=
 shortAgreeF (xs:=[⟨60604,1035,1593514,452682636626105649,5948⟩]) Kq
private theorem nm10:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1593515 1632742 1 1:=
 shortAgreeF (xs:=ticketRows 83764 1302 60 14 0 3 0x6b8bb3e600b4d83868c0018e9e5760fb08229a7429614c0018b2d68387ad4ac1903632ce800187edd) Kq
private theorem nm2a:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1632742 1639150 1 1:=
 shortAgreeF (xs:=[⟨60878,1036,1639149,457574104224175707,5491⟩]) Kq
private theorem nm2b:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1639150 1697411 1 1:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 7 0x17895d2267e5f704000679a0aefd678b7741c77e000ce4d35dcbf0b0d01b2dc00019a9c1bb38d027a3a414a0003313b775ae01b92e2c7d300065a35ae9dad2e83db7b36000ca3e8dd086c6121536e700019255f) Kq
private theorem nm2c:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1697411 1711337 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xae06754221dfebdbb01506873a2b7b9d0038eaa0fdf84541a1023adc672bfe6b19d718a150680d7ab6d9c5307915bc4bf85419f4f0) Kq
private theorem nm2d:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1711337 1756496 1 1:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbef94d2f7152a93000359a9f7db0bf9aa38be210006b0a52fac6efa3e9b61ec000d5ac0df458de2638cf254001aa86ebe450c357e9ef5d8003521977bea132625ff66600069d892f6721cf4fc40a90000d2c11de9c588d63feb224001a3671) Kq
private theorem nm2e:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1756496 1759242 1 1:=
 shortAgreeF (xs:=[⟨61293,1008,1759241,470487515651989629,5485⟩]) Kq
private theorem nm2f:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1759242 1767309 1 1:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 2 0x2fddd8753a423fee000d7bc65fa630fb216a3cb0001ae978) Kq
private theorem nm2g:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1767309 1777157 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xa50e8e58ea040b3a8e1166c7812a49a354180e10512d0459b13b6a3168ca1e04d77c7ba1166c315abdda2ea439a03d0c58459b02f2) Kq
private theorem nm2h:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1777157 1798093 1 1:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 3 0x3a1d819b93fa1fed7130006dbf321b3c072f94f01d67b900036a9390d5e01159e3aee200d8001b396b) Kq
private theorem nm11:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1798093 1805574 1 1:=
 shortAgreeF (xs:=[⟨75119,1302,1805573,1112472033152227349,7909⟩]) Kq
private theorem nm12:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1805574 1835647 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xa326a48b23b008750311a7009fa857a8c6fcf12ef098c461bf38187bea1cabe852275ab1186f921284ba80da7f4e55b11c461bd5f3a2ee9ec94afaf473391186f1d86b2da752e5eb312b378461bb8cfa34e9bf95a1a8031631186ea8f68e3a6a016dd2629d38461b9ba1) Kq
private theorem nm13:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1835647 1954199 1 1:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc2d5c3136d0298900077465b0a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525bff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077) Kq
private theorem nm14:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1954199 1968988 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 5 0x293db5d7003cfe904d4391e0b5ba546d5b742f00fd5b10e477eb66943b51216fbc7ccde4391debb8a15ed3a170abd7020a0e4779362847b4b407bee0337e8391ddbe7) Kq
private abbrev pageRange53:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm15:pageRange53 1968988 2051193 1 1:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm16:pageRange53 2051193 2087337 1 1:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm17:pageRange53 2087337 2110081 1 1:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 13 0 7 0x1d3dc9e04a6c9975a8d00080ca03a7d9367f049a3bb93000101206000325e88b93b61b3ec0020056000064b0a79da75d1408003ffa88000c9487cf0636ce190007fd4a0001925841231354e2a000ff5ff000324462e640e7d55c001fe2d3) Kq
private theorem nm18:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2110081 2376205 1 1:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x83eeb3bc8fd89c60009108320a87fb7d3a159700023977381da37ebcf3c7a60008cc54e03a1ee80bda46340022b47780d73e742850f220008aae75fec5bb52e1b7998002213e07e31f795767e3eb000853531f49e5fe3a4204a80020c269) Kq
private theorem nm19:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2376205 2674426 1 1:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 2 8 0xe33ef4759c0d15880028cef922fa04974ba674cc002847ea22ae73a5953bf7e80027b102225480c5014b92480026fc7a21f7dc2af897f1ec002641f821a5b878ea702d4800259b63215efbf2a8400e1800250c712105626b236095dc002455b1) Kq
private theorem eightRight_slope1:EightBand 952 8 7 7 1590001 2674426 1 1:=
 (((((EightBand.of_card card_eightRight nm1Z).join (EightBand.of_card card_eightRight_part1 nm10)).join ((EightBand.of_card card_eightRight nm2a).join (EightBand.of_card card_eightRight_part2 nm2b))).join (((EightBand.of_card card_eightRight nm2c).join (EightBand.of_card card_eightRight_part2 nm2d)).join ((EightBand.of_card card_eightRight nm2e).join ((EightBand.of_card card_eightRight_part2 nm2f).join (EightBand.of_card card_eightRight nm2g))))).join ((((EightBand.of_card card_eightRight_part2 nm2h).join (EightBand.of_card card_eightRight_part1 nm11)).join ((EightBand.of_card card_eightRight nm12).join ((EightBand.of_card card_eightRight_part3 nm13).join (EightBand.of_card card_eightRight nm14)))).join (((EightBand.of_card card_eightRight_part3 nm15).join (EightBand.of_card card_eightRight_part3 nm16)).join ((EightBand.of_card card_eightRight_part3 nm17).join ((EightBand.of_card card_eightRight_part4 nm18).join (EightBand.of_card card_eightRight_part4 nm19))))))
private theorem nm2i:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1590001 1634352 2 2:=
 shortAgreeF (xs:=ticketRows 83764 1302 60 13 0 4 0xe5e76871dd724d2eda00031e05fd72ec386998e8c45a200062dfd761fd7071bc8bc74bd0000c433a760fab64da48329ae2c00185a73) Kq
private theorem nm2j:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1634352 1639150 2 2:=
 shortAgreeF (xs:=[⟨60878,1036,1639149,457587616861500415,5511⟩]) Kq
private theorem nm2s:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1639150 1697411 2 2:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 7 0x17895d2267e5f704000679a0aefd678b7741c77e000ce4d35dcbf0b0d01b2dc00019a9c1bb38d027a3a414a0003313b775ae01b92e2c7d300065a35ae9dad2e83db7b36000ca3e8dd086c6121536e700019255f) Kq
private theorem nm2t:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1697411 1704799 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xac9672d152b6edd698150680d7ab259c5754cc5b6b5a45419f4f0) Kq
private theorem nm2u:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1704799 1753749 2 2:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbed85fcd51c5f108003585297d6377d1f4db0f60006ad606fa2c6f131c6792a000d54375f22861abf4f7aec001a90cbbdf5099312ffb3300034ec497b390e7a7e2054800069608ef4e2c46b1ff5912000d1b38de75df119da7bc60001a1ce8) Kq
private theorem nm2v:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1753749 1767309 2 2:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 3 0x17eeec3a9d211ff70006bde32fd3187d90b51e58000d74bc5f8c674f193b365c001ad809) Kq
private theorem nm2w:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1767309 1777157 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xacfe8e5798905def2a1166c78128dfa35aa56cd6c5c4c459b13b69ede8cba14ce9fa0971146c315aa09a2ee96d795ef004451b02f2) Kq
private theorem nm2x:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1777157 1791133 2 2:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 2 0x2129c07708a7607074880036a93909560135484d4174544001b396b) Kq
private theorem nm2y:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1791133 1798093 2 2:=
 shortAgreeF (xs:=[⟨75064,1302,1798092,1110661797409068495,7342⟩]) Kq
private theorem nm2z:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1798093 1827973 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x9f3ea1afd0c59724471186f921297fa80e74a60dfe994461bd5f3905e9ef7a1a1fdda3f1186f1d86b37a7570a755eb5888461bb8cfa10e9c0c3ac4eb8f741186ea8f688da6a46274f7cd654461b9ba19ede99356116ced3901166e34167b5a5f3062fcf9222c459b7e69) Kq
private theorem nm2k:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1827973 1835647 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0x9f2ea4a74d2df2c79d1187009fa7c7a8cae8b9b3ccc04461bf381) Kq
private theorem nm2l:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1835647 1954199 2 2:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc2d5c3136d0298900077465b0a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525bff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077) Kq
private theorem nm2m:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1954199 1968988 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x9f1ed775ef6f02f4110e4782d6e707b58bb1ba49fa938391dfe4a9aeed5d95cf89b89690e477eb66741b540e77f636a310391df1e99f86d3b29da51698d20e477936270fb4b67e3bbad4f8c389ddbe7) Kq
private abbrev pageRange71:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm2n:pageRange71 1968988 2051193 2 2:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm2o:pageRange71 2051193 2087337 2 2:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm2p:pageRange71 2087337 2110081 2 2:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 13 0 8 0xcebe4f6ef2b50c7f8a80040650184bc9c50eb1b36d72c000809032f339337e394dd9e38800100acb800325e88b93b61b3ec0020056000064b0a79da75d1408003ffa88000c9487cf0636ce190007fd4a0001925841231354e2a000ff5ff000324462e640e7d55c001fe2d3) Kq
private theorem nm2q:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2110081 2376205 2 2:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x83eeb3bc8fd89c60009108320a87fb7d3a159700023977381da37ebcf3c7a60008cc54e03a1ee80bda46340022b47780d73e742850f220008aae75fec5bb52e1b7998002213e07e31f795767e3eb000853531f49e5fe3a4204a80020c269) Kq
private theorem nm2r:ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338 2376205 2674426 2 2:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 2 8 0xe33ef4759c0d15880028cef922fa04974ba674cc002847ea22ae73a5953bf7e80027b102225480c5014b92480026fc7a21f7dc2af897f1ec002641f821a5b878ea702d4800259b63215efbf2a8400e1800250c712105626b236095dc002455b1) Kq
private theorem eightRight_slope2:EightBand 952 8 7 7 1590001 2674426 2 2:=
 (((((EightBand.of_card card_eightRight_part1 nm2i).join (EightBand.of_card card_eightRight nm2j)).join ((EightBand.of_card card_eightRight_part2 nm2s).join (EightBand.of_card card_eightRight nm2t))).join (((EightBand.of_card card_eightRight_part2 nm2u).join (EightBand.of_card card_eightRight_part2 nm2v)).join ((EightBand.of_card card_eightRight nm2w).join ((EightBand.of_card card_eightRight_part2 nm2x).join (EightBand.of_card card_eightRight_part1 nm2y))))).join ((((EightBand.of_card card_eightRight nm2z).join (EightBand.of_card card_eightRight nm2k)).join ((EightBand.of_card card_eightRight_part3 nm2l).join (EightBand.of_card card_eightRight nm2m))).join (((EightBand.of_card card_eightRight_part3 nm2n).join (EightBand.of_card card_eightRight_part3 nm2o)).join ((EightBand.of_card card_eightRight_part3 nm2p).join ((EightBand.of_card card_eightRight_part4 nm2q).join (EightBand.of_card card_eightRight_part4 nm2r))))))
private theorem nm2A:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1590001 1639150 3 3:=
 shortAgreeF (xs:=ticketRows 83764 1302 60 13 0 5 0x7517b55c0ea7816c5e0001902ede9ff665b621c67bf5b80031bbb3b40ec1ccde62d0001b00062b8b3ae1d6cee4539d5fc9e000c3f9a7633ab2b5fbed4b3de400185574) Kq
private abbrev pageRange77:=ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834
private theorem nm2B:pageRange77 1639150 1701105 3 3:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbc759586915a7dd00033e9e17895d2267e5f704000679a0aefd678b7741c77e000ce4d35dcbf0b0d01b2dc00019a9c1bb38d027a3a414a0003313b775ae01b92e2c7d300065a35ae9dad2e83db7b36000ca3e8dd086c6121536e700019255f) Kq
private theorem nm2I:pageRange77 1701105 1750402 3 3:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbeb1bbe8fa6d87b000356b037d1637898e33c950006aa1baf91430d5fa7bd76000d4865defa84c9897fd998001a7624bd9c873d3f102a400034b0477a7162358ffac8900068d9c6f3aef88ced3de30000d0e745e5023520dd04d38001a035e) Kq
private theorem nm2J:pageRange77 1750402 1770227 3 3:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 5 0x5fcc2e29bdceac78001b02f2bf7761d4e908ffb80035ef197e98c3ec85a8f2c0006ba5e2fc633a78c9d9b2e000d6c04df6c2fe6a8e2f884001ac294) Kq
private theorem nm2K:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1770227 1777157 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x2745a3a14ec70b4ad04451b1e04a62e8d7649667abcd71146c4eda91da32f141bfd368a4451b0c56) Kq
private theorem nm2L:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1777157 1784172 3 3:=
 shortAgreeF (xs:=[⟨74962,1302,1784171,1106978354693151088,7612⟩]) Kq
private theorem nm2M:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1784172 1813054 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x9c469c176840e100951166ea8f6119a6b2a79988e4ecc459b9ba19c5e99440b45a3ebf21166e341671fa5f69e1f259b9b8459b7e69a89e964e49ed6b88941166dbf32a29a542632242b1c2c459b6234a8c693b3ae875da93c1166d5272a35a49783a15832ee8459b4704) Kq
private theorem nm2N:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1813054 1835647 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x9be6a4b7ac9409ac5d1187009fa6fba8cef295d3a5c40461bf381a7cea1ae1013e296641186f92129f9a81177e6301042c461bd5f3a7fe9eddd3fae395e21186f1d86a05a75d7b4fda26c08461bb8cf) Kq
private theorem nm2O:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1835647 1954199 3 3:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc2d5c3136d0298900077465b0a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525bff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077) Kq
private theorem nm2P:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1954199 1968988 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x26adb5e298352642584391e0b5b99ced6851d0c6fc0840e478042a45db57ce862edf2314391dfad99456d51d91a29b675b0e477c7a60c7b5261a4199c41f4389debb89a7ed3c7f7f6df1b4a0e47793623c5b4bd7c9554852b8389ddbe7) Kq
private abbrev nc59:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm2C:nc59 1968988 2051193 3 3:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm2D:nc59 2051193 2087337 3 3:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm2E:nc59 2087337 2096453 3 3:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc9614f3b4eba2810007ff5132521f3c18db3864001ff528c92c209189aa7150007faffb24462e640e7d55c001fe2d3) Kq
private abbrev pageRange89:=ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338
private theorem nm2F:pageRange89 2096453 2332532 3 3:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 13 0 8 0x4150ff6fa742b2e000472ee600081da37ebcf3c7a60008cc54c00101d0f7405ed231a00115a3b8002035cf9d0a143c880022ab9d0003fd8b76a5c36f330004427c00007e31f795767e3eb000853530000fa4f2ff1d21025400106134ed51effc6ac8dcc6e4c00203280) Kq
private theorem nm2G:pageRange89 2332532 2639851 3 3:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x8be8125d2e99d33000a11faa2ae73a5953bf7e80027b10289520314052e4920009bf1ea1f7dc2af897f1ec002641f88696e1e3a9c0b52000966d8e15efbf2a8400e1800250c71841589ac8d825770009156c60fbacef23f627180024420c) Kq
private theorem nm2H:pageRange89 2639851 2674426 3 3:=
 shortAgreeF (xs:=[⟨63351,1018,2674425,634934006462498146,0⟩]) Kq
private theorem eightRight_slope3:EightBand 952 8 7 7 1590001 2674426 3 3:=
 (((((EightBand.of_card card_eightRight_part1 nm2A).join (EightBand.of_card card_eightRight_part2 nm2B)).join ((EightBand.of_card card_eightRight_part2 nm2I).join (EightBand.of_card card_eightRight_part2 nm2J))).join (((EightBand.of_card card_eightRight nm2K).join (EightBand.of_card card_eightRight_part1 nm2L)).join ((EightBand.of_card card_eightRight nm2M).join (EightBand.of_card card_eightRight nm2N)))).join ((((EightBand.of_card card_eightRight_part3 nm2O).join (EightBand.of_card card_eightRight nm2P)).join ((EightBand.of_card card_eightRight_part3 nm2C).join (EightBand.of_card card_eightRight_part3 nm2D))).join (((EightBand.of_card card_eightRight_part3 nm2E).join (EightBand.of_card card_eightRight_part4 nm2F)).join ((EightBand.of_card card_eightRight_part4 nm2G).join (EightBand.of_card card_eightRight_part4 nm2H)))))
private theorem nm2Q:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1590001 1590438 4 4:=
 shortAgreeF (xs:=[⟨60577,1034,1590437,452435822953471888,5668⟩]) Kq
private theorem nm2R:ShortCoverage 952 8 7 83772 33018 33018 33018 7 7 630443 1302 711205484088894383449 1590438 1639150 4 4:=
 shortAgreeF (xs:=ticketRows 83764 1302 60 14 0 5 0x7397b56b9dae5b032e8001902ed7387b3d098fa7c3d4100018e75b6e57b1263f51b7007480018b968750fae86eb7db90150c00188dd38307ac2628850b88aa000186715) Kq
private abbrev nc6b:=ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834
private theorem nm2W:nc6b 1639150 1701105 4 4:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbc759586915a7dd00033e9e17895d2267e5f704000679a0aefd678b7741c77e000ce4d35dcbf0b0d01b2dc00019a9c1bb38d027a3a414a0003313b775ae01b92e2c7d300065a35ae9dad2e83db7b36000ca3e8dd086c6121536e700019255f) Kq
private theorem nm2X:nc6b 1701105 1750402 4 4:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbeb1bbe8fa6d87b000356b037d1637898e33c950006aa1baf91430d5fa7bd76000d4865defa84c9897fd998001a7624bd9c873d3f102a400034b0477a7162358ffac8900068d9c6f3aef88ced3de30000d0e745e5023520dd04d38001a035e) Kq
private theorem nm2Y:nc6b 1750402 1777157 4 4:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbfea22b89fb4dec800363c097f95219c89b8aed0006c4edafed42f530da0936000d862b5fcc2e29bdceac78001b02f2bf7761d4e908ffb80035ef197e98c3ec85a8f2c0006ba5e2fc633a78c9d9b2e000d6c04df6c2fe6a8e2f884001ac294) Kq
private theorem nm2Z:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1777157 1891069 4 4:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xbff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077bd7576373613ad90007009faf31dd4c726bd34c001bc761bc1b773b5dd56810006e3416edd46c55556badc001b549c) Kq
private theorem nm20:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1891069 1956840 4 4:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc2f53567d2ac5e7000776f9f0a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525) Kq
private theorem nm21:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1956840 1968988 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x89aed7ab2eba9deacb0e4782d6e415b5a74876a8ad0a0391e010a887ed60c2d09aab01d0e277eb662a5b54da7f89dd9020389df1e98e16d4946ed20d525c0e277aee22d3b4f9c984fb5e8c0389de4d8) Kq
private abbrev nc5O:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm22:nc5O 1968988 2051193 4 4:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm23:nc5O 2051193 2087337 4 4:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm2S:nc5O 2087337 2096453 4 4:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc9614f3b4eba2810007ff5132521f3c18db3864001ff528c92c209189aa7150007faffb24462e640e7d55c001fe2d3) Kq
private abbrev nc5P:=ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338
private theorem nm2T:nc5P 2096453 2332532 4 4:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x82a1fedf4e8565c0008e5dce0768dfaf3cf1e980023315380e87ba02f6918d0008ad1de035cf9d0a143c880022ab9d7fb16ed4b86de66000884f81f8c7de55d9f8fac00214d4c7d2797f8e90812a0008309a5f052bdee38997b800203280) Kq
private theorem nm2U:nc5P 2332532 2639851 4 4:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x8be8125d2e99d33000a11faa2ae73a5953bf7e80027b10289520314052e4920009bf1ea1f7dc2af897f1ec002641f88696e1e3a9c0b52000966d8e15efbf2a8400e1800250c71841589ac8d825770009156c60fbacef23f627180024420c) Kq
private theorem nm2V:nc5P 2639851 2674426 4 4:=
 shortAgreeF (xs:=[⟨63351,1018,2674425,634934006462498146,0⟩]) Kq
private theorem eightRight_slope4:EightBand 952 8 7 7 1590001 2674426 4 4:=
 ((((EightBand.of_card card_eightRight nm2Q).join ((EightBand.of_card card_eightRight_part1 nm2R).join (EightBand.of_card card_eightRight_part2 nm2W))).join (((EightBand.of_card card_eightRight_part2 nm2X).join (EightBand.of_card card_eightRight_part2 nm2Y)).join ((EightBand.of_card card_eightRight_part3 nm2Z).join (EightBand.of_card card_eightRight_part3 nm20)))).join (((EightBand.of_card card_eightRight nm21).join ((EightBand.of_card card_eightRight_part3 nm22).join (EightBand.of_card card_eightRight_part3 nm23))).join (((EightBand.of_card card_eightRight_part3 nm2S).join (EightBand.of_card card_eightRight_part4 nm2T)).join ((EightBand.of_card card_eightRight_part4 nm2U).join (EightBand.of_card card_eightRight_part4 nm2V)))))
private theorem nm24:ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834 1590001 1635881 5 5:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 5 0xfa25cbe54cd9af252500018f6287ceee42f6a99b505b7c000c67ecc591712881e1fe3517200262a35e049b826a27665a655d8003103ab1cc5bddf999a172622c00185f28) Kq
private theorem nm25:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1635881 1639150 5 5:=
 shortAgreeF (xs:=[⟨60878,1036,1639149,457634361677279124,5653⟩]) Kq
private abbrev nc5R:=ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834
private theorem nm3a:nc5R 1639150 1701105 5 5:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbc759586915a7dd00033e9e17895d2267e5f704000679a0aefd678b7741c77e000ce4d35dcbf0b0d01b2dc00019a9c1bb38d027a3a414a0003313b775ae01b92e2c7d300065a35ae9dad2e83db7b36000ca3e8dd086c6121536e700019255f) Kq
private theorem nm3b:nc5R 1701105 1750402 5 5:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbeb1bbe8fa6d87b000356b037d1637898e33c950006aa1baf91430d5fa7bd76000d4865defa84c9897fd998001a7624bd9c873d3f102a400034b0477a7162358ffac8900068d9c6f3aef88ced3de30000d0e745e5023520dd04d38001a035e) Kq
private theorem nm3c:nc5R 1750402 1777157 5 5:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbfea22b89fb4dec800363c097f95219c89b8aed0006c4edafed42f530da0936000d862b5fcc2e29bdceac78001b02f2bf7761d4e908ffb80035ef197e98c3ec85a8f2c0006ba5e2fc633a78c9d9b2e000d6c04df6c2fe6a8e2f884001ac294) Kq
private theorem nm3d:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1777157 1891069 5 5:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xbff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077bd7576373613ad90007009faf31dd4c726bd34c001bc761bc1b773b5dd56810006e3416edd46c55556badc001b549c) Kq
private theorem nm3e:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1891069 1959129 5 5:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc30f6bcae28e1340007793630a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525) Kq
private theorem nm3f:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1959129 1968988 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x1f13b5ec8f4ea1eb42c389e0b5b7c6ed701d0ac336fe70e2780f29f1fb59d2e5efb6ec7c389dfe4a7fa6d61a6901eaf49a0e277eb65f31b56ca83d81c6cdc389df6b95016d55c19618ada260e277c7a6073b529af959a75e40389debb8) Kq
private abbrev nc5T:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm3g:nc5T 1968988 2051193 5 5:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm3h:nc5T 2051193 2087337 5 5:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm26:nc5T 2087337 2096453 5 5:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc9614f3b4eba2810007ff5132521f3c18db3864001ff528c92c209189aa7150007faffb24462e640e7d55c001fe2d3) Kq
private abbrev pageRange117:=ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338
private theorem nm27:pageRange117 2096453 2332532 5 5:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x82a1fedf4e8565c0008e5dce0768dfaf3cf1e980023315380e87ba02f6918d0008ad1de035cf9d0a143c880022ab9d7fb16ed4b86de66000884f81f8c7de55d9f8fac00214d4c7d2797f8e90812a0008309a5f052bdee38997b800203280) Kq
private theorem nm28:pageRange117 2332532 2639851 5 5:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x8be8125d2e99d33000a11faa2ae73a5953bf7e80027b10289520314052e4920009bf1ea1f7dc2af897f1ec002641f88696e1e3a9c0b52000966d8e15efbf2a8400e1800250c71841589ac8d825770009156c60fbacef23f627180024420c) Kq
private theorem nm29:pageRange117 2639851 2674426 5 5:=
 shortAgreeF (xs:=[⟨63351,1018,2674425,634934006462498146,0⟩]) Kq
private theorem eightRight_slope5:EightBand 952 8 7 7 1590001 2674426 5 5:=
 ((((EightBand.of_card card_eightRight_part2 nm24).join ((EightBand.of_card card_eightRight nm25).join (EightBand.of_card card_eightRight_part2 nm3a))).join (((EightBand.of_card card_eightRight_part2 nm3b).join (EightBand.of_card card_eightRight_part2 nm3c)).join ((EightBand.of_card card_eightRight_part3 nm3d).join (EightBand.of_card card_eightRight_part3 nm3e)))).join (((EightBand.of_card card_eightRight nm3f).join ((EightBand.of_card card_eightRight_part3 nm3g).join (EightBand.of_card card_eightRight_part3 nm3h))).join (((EightBand.of_card card_eightRight_part3 nm26).join (EightBand.of_card card_eightRight_part4 nm27)).join ((EightBand.of_card card_eightRight_part4 nm28).join (EightBand.of_card card_eightRight_part4 nm29)))))
private abbrev pageRange120:=ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834
private theorem nm3i:pageRange120 1590001 1656786 6 6:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 8 0x2e9dad2e83db7b36000ca3e880017421b184854db9c00064957dfa1b9a32c411204b318003205dafe05ca5c61f67a41adc0018e51177f6e370d476552a23a000c5f574c7b70de58083ef8e1c0006271b23c3b80ec28f8684b5b00030f45500c5bdc89cddf693e0c00185bb6) Kq
private theorem nm3j:pageRange120 1656786 1711337 6 6:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbcebbe233b4f78c0003439d179408d48374134e000680d7af1d6561a4569f74000cfa785e2574899f97dc100019e682bbf59e2ddd071df80033934d772fc2c3406cb7000066a706ece3409e8e90528000cc4eddd6b806e4b8b1f4c001968d6) Kq
private theorem nm3n:pageRange120 1711337 1759242 6 6:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbf18ce9e32766cb80035b0137db0bf9aa38be210006b0a52fac6efa3e9b61ec000d5ac0df458de2638cf254001aa86ebe450c357e9ef5d8003521977bea132625ff66600069d892f6721cf4fc40a90000d2c11de9c588d63feb224001a3671) Kq
private theorem nm3o:pageRange120 1759242 1777157 6 6:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 6 0x2ffa88ae27ed37b2000d8f025fe54867226e2bb4001b13b6bfb50bd4c36824d8003618ad7f30b8a6f73ab1e0006c0bcafddd8753a423fee000d7bc65fa630fb216a3cb0001ae978) Kq
private theorem nm3p:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1777157 1891069 6 6:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xbff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077bd7576373613ad90007009faf31dd4c726bd34c001bc761bc1b773b5dd56810006e3416edd46c55556badc001b549c) Kq
private theorem nm3q:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1891069 1960889 6 6:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc3246544162b3ee00077aee30a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525) Kq
private theorem nm3r:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1960889 1968988 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 12 0 6 0x31176be16a17a4d88f8713c16b7897b5c49a8dab0d858389e03cac53dad0a8e254648bc1c4eff2562b6d62d188e0036020e277eb6716f6ae1a346d7c5208713bed7388bb55674b6d57b244389df1e9) Kq
private abbrev nc5U:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm3s:nc5U 1968988 2051193 6 6:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm3t:nc5U 2051193 2087337 6 6:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm3u:nc5U 2087337 2096453 6 6:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc9614f3b4eba2810007ff5132521f3c18db3864001ff528c92c209189aa7150007faffb24462e640e7d55c001fe2d3) Kq
private abbrev nc5V:=ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338
private theorem nm3k:nc5V 2096453 2332532 6 6:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x82a1fedf4e8565c0008e5dce0768dfaf3cf1e980023315380e87ba02f6918d0008ad1de035cf9d0a143c880022ab9d7fb16ed4b86de66000884f81f8c7de55d9f8fac00214d4c7d2797f8e90812a0008309a5f052bdee38997b800203280) Kq
private theorem nm3l:nc5V 2332532 2639851 6 6:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x8be8125d2e99d33000a11faa2ae73a5953bf7e80027b10289520314052e4920009bf1ea1f7dc2af897f1ec002641f88696e1e3a9c0b52000966d8e15efbf2a8400e1800250c71841589ac8d825770009156c60fbacef23f627180024420c) Kq
private theorem nm3m:nc5V 2639851 2674426 6 6:=
 shortAgreeF (xs:=[⟨63351,1018,2674425,634934006462498146,0⟩]) Kq
private theorem eightRight_slope6:EightBand 952 8 7 7 1590001 2674426 6 6:=
 ((((EightBand.of_card card_eightRight_part2 nm3i).join ((EightBand.of_card card_eightRight_part2 nm3j).join (EightBand.of_card card_eightRight_part2 nm3n))).join ((EightBand.of_card card_eightRight_part2 nm3o).join ((EightBand.of_card card_eightRight_part3 nm3p).join (EightBand.of_card card_eightRight_part3 nm3q)))).join (((EightBand.of_card card_eightRight nm3r).join ((EightBand.of_card card_eightRight_part3 nm3s).join (EightBand.of_card card_eightRight_part3 nm3t))).join (((EightBand.of_card card_eightRight_part3 nm3u).join (EightBand.of_card card_eightRight_part4 nm3k)).join ((EightBand.of_card card_eightRight_part4 nm3l).join (EightBand.of_card card_eightRight_part4 nm3m)))))
private abbrev na6a:=ShortCoverage 952 8 7 94145 36730 36730 36730 7 7 716281 1449 1103493406504783901834
private theorem nm3v:na6a 1590001 1626671 7 7:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 8 0xa47ae430aaa63fe7bfc000c69174c677156024f301002c00062bf421dcb856f9a66167f328003122870ee5c151be3d46bd2d4001881fd696ae006de6ad50d67a000c395b34b56fb52df183e1007000619488000b7b4897fc2b3bb500030af1c0005bcb9b6dbb2b7fbc00184d3f) Kq
private theorem nm3w:na6a 1626671 1690023 7 7:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 14 0 8 0x2efd678b7741c77e000ce4d30001772fc2c3406cb7000066a704000bb38d027a3a414a0003313b60005d6b806e4b8b1f4c001968d60002e9dad2e83db7b36000ca3e880017421b184854db9c00064957e064b9a4c9f878da5dd0003205db5eb5cb955d560dd64940018f6bd) Kq
private theorem nm3B:na6a 1690023 1741004 7 7:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbe450c357e9ef5d8003521977bea132625ff66600069d892f6721cf4fc40a90000d2c11de9c588d63feb224001a3671bcebbe233b4f78c0003439d179408d48374134e000680d7af1d6561a4569f74000cfa785e2574899f97dc100019e682) Kq
private theorem nm3C:na6a 1741004 1772631 7 7:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 8 0xbfb50bd4c36824d8003618ad7f30b8a6f73ab1e0006c0bcafddd8753a423fee000d7bc65fa630fb216a3cb0001ae978bf18ce9e32766cb80035b0137db0bf9aa38be210006b0a52fac6efa3e9b61ec000d5ac0df458de2638cf254001aa86e) Kq
private theorem nm3D:na6a 1772631 1777157 7 7:=
 shortAgreeF (xs:=ticketRows 94137 1449 61 0 0 2 0x2ffa88ae27ed37b2000d8f025fe54867226e2bb4001b13b6) Kq
private theorem nm3E:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1777157 1891069 7 7:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xbff721b01901785000736bf2fec70a4b1960dbc001cc3e3bec7f7a9744bcf700071d44af735beeda92ebd4001c2077bd7576373613ad90007009faf31dd4c726bd34c001bc761bc1b773b5dd56810006e3416edd46c55556badc001b549c) Kq
private theorem nm3F:ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667 1891069 1960889 7 7:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc3246544162b3ee00077aee30a15c26558da15c001db6c4c1d00fb6860184900075e8fb034ebfdac670a10001d2525) Kq
private theorem nm3G:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1960889 1968988 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 6 0 6 0x5daf961d27cf505e1c4f05ad8bb5d3e64966f09b0389e05da176b6a13eb94c8798713c021406d63577a6a40e5b0e277eb677dab97614b4335da1c4efb5cafb5588975edda294389df1e9) Kq
private abbrev nc5W:=ShortCoverage 952 8 7 77119 31314 31314 31314 7 7 550987 1192 552677823008375572667
private theorem nm3H:nc5W 1968988 2051193 7 7:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc7494d37bdb67340007d31e31beeb38cc951938001f32f3c6afdd6a6693c6f0007c65bb1982551c08a6c18001eff4ac6115b7bb8673b10007b949715b73540f218a9c001eaebec4ca7ca9363564100079e2ab109da6c6c500350001e4234) Kq
private theorem nm3I:nc5W 2051193 2087337 7 7:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 8 0xc8f532b2b314ca70007f66a323636e5d49d8adc001fd07dc8bac10159755c50007f19c72272a1c8087e5d0001fbc65c85eb87ff2eb5e30007ea133206e0cd945d7424001f9207c7d858134bacd250007def0b1e46bba48a73e3c001f641d) Kq
private theorem nm3x:nc5W 2087337 2096453 7 7:=
 shortAgreeF (xs:=ticketRows 77111 1192 60 0 0 4 0xc9614f3b4eba2810007ff5132521f3c18db3864001ff528c92c209189aa7150007faffb24462e640e7d55c001fe2d3) Kq
private abbrev nc5X:=ShortCoverage 952 8 7 65020 29110 29110 29110 7 7 380310 1018 362358450678686619338
private theorem nm3y:nc5X 2096453 2332532 7 7:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x82a1fedf4e8565c0008e5dce0768dfaf3cf1e980023315380e87ba02f6918d0008ad1de035cf9d0a143c880022ab9d7fb16ed4b86de66000884f81f8c7de55d9f8fac00214d4c7d2797f8e90812a0008309a5f052bdee38997b800203280) Kq
private theorem nm3z:nc5X 2332532 2639851 7 7:=
 shortAgreeF (xs:=ticketRows 65012 1018 60 0 0 8 0x8be8125d2e99d33000a11faa2ae73a5953bf7e80027b10289520314052e4920009bf1ea1f7dc2af897f1ec002641f88696e1e3a9c0b52000966d8e15efbf2a8400e1800250c71841589ac8d825770009156c60fbacef23f627180024420c) Kq
private theorem nm3A:nc5X 2639851 2674426 7 7:=
 shortAgreeF (xs:=[⟨63351,1018,2674425,634934006462498146,0⟩]) Kq
private theorem eightRight_slope7:EightBand 952 8 7 7 1590001 2674426 7 7:=
 ((((EightBand.of_card card_eightRight_part2 nm3v).join ((EightBand.of_card card_eightRight_part2 nm3w).join (EightBand.of_card card_eightRight_part2 nm3B))).join (((EightBand.of_card card_eightRight_part2 nm3C).join (EightBand.of_card card_eightRight_part2 nm3D)).join ((EightBand.of_card card_eightRight_part3 nm3E).join (EightBand.of_card card_eightRight_part3 nm3F)))).join (((EightBand.of_card card_eightRight nm3G).join ((EightBand.of_card card_eightRight_part3 nm3H).join (EightBand.of_card card_eightRight_part3 nm3I))).join (((EightBand.of_card card_eightRight_part3 nm3x).join (EightBand.of_card card_eightRight_part4 nm3y)).join ((EightBand.of_card card_eightRight_part4 nm3z).join (EightBand.of_card card_eightRight_part4 nm3A)))))
private theorem eightRight:EightBand 952 8 7 7 1590001 2674426 0 7:=
 (((eightRight_slope0.stack eightRight_slope1).stack (eightRight_slope2.stack eightRight_slope3)).stack ((eightRight_slope4.stack eightRight_slope5).stack (eightRight_slope6.stack eightRight_slope7)))
private def ns_eightShort:List Node:=unpackNodes 1 0 7 16 64 1 4236205 0x1a3c191a05d9336532637f62c46cc407d003167325f8862c01ec9732d8ae9d3259fa62b49ec95c558aba7b2541962a874c944258a888324de3629b9ec92aa98a53cb248c3648b4ec50fd9880ac0043876480eac4ffd191e75313c4b647296c4e24191accb134c36463aac4c38d91700b12cf1645438c4a3c591313b124e064459ac882e190f04b11c8d6433dac4615590ae33114146417b0c4000190000310000640000c400019000031000064b86ec56ead8ad90b1 (unpackNodes 1 766 7 17 64 3235 5234444 0x793bcb77524a507d325058b2c8147dc72b7d263518262b989ff1659db8649d0fe49c61e4270899256e1874924b729cca4d39324d07324b4cb14b1b317416cc7218cbbd17fdba3d7c000000bbce7eb8d57d6e27cb6c1fca48b7b248733246bbb14677316cca4c6ab4cb21f4182077978e17658b72648a2be488d9e421e619207398a9a0fea6037d4054313ff3316289cc6052cb1e7a181e60987e35647c78e49a56fe962dfd5886cb5639ca39823238f9b28dbafe8922fd199618197218 (unpackNodes 1 834 8 18 64 7861 8582042 0x2ca4fc958cbd9162f4645990595627864b1dcb26c66ac9b23772ac436c95802d915fbe6457dc1915f2064b023326bf37c9b053f2abc5cc956fed915b986456cc9915ac964aec172ab5cec98203a5e06f9972a124c4a82a31411f13100c44b148d860522e185564d915506640009801acd97e6a225f4faf24a3ea6d28ac8d332a408c9a5a47d69275f450b718142b4614f666453ac190001600537c99149df6314cec64532e19688d5f99d9e7d2873cc4a199313dbad2cf66b4b66631f598177d0000001456064504898c50eb19 (unpackNodes 101 92250 7 17 64 14560 14480276 0xc35565079480079380079400079400c53066c353e5c353e5c35365096e81079280079280079280c351e5c35165c52c66c3506507918007910007910003f080bd3066bb3765bb0ee5bae565034c00034180050701032b00ba6165ba3265bbd266b9d0e502bf0002b18002a480029780b932e5b8fae5ba8f66b8856502150002050001f58001e500b99366b781e5b73b65b6f2e5031281013300012000010c00b60865b5b4e5b72866b503e5004880003100001880000000b5a9e6b378e5 (unpackNodes 101 96131 7 17 41 24268 23533289 0xbda566bbc965000380000400000380000380bda4e6bbc865bbc865bbc86501df01000300000300000300bbc765bbc765bda2e6bbc6e5000280000200000280000200bda1e6bbc5e5bbc565bbc56500018000018001dd81000100bbc465bbc465bd9f66bbc365000080000100000000000080bbc265bbc1e5 ([])))))
private theorem card_eightShort:BandCard 8 7 7 69478 26002 451542 870 287084119884186013068:=by
 have hp:pageMix 8 7 69478 26002 451542 870 0 4235740 ns_eightShort=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nm3J:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 7 4 0x8570cc9657af695d83b4298c217800b7c631f8e57fbf6a981885daff805e5b0753a9ae17d1b00c22c0806031837e8e5424deac37463953120) Kq
private theorem eightShort_slope0:EightBand 600 8 7 7 1350000 1590001 0 0:=
 (EightBand.of_card card_eightShort nm3J)
private theorem nm3K:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 5 6 0x2b73cc9080eb502c2a62294c217802e998c810713e4869f862176bfe05bc71805f8b112d3970c42eb05c0c6960c69d75e00ea4e18457b258194fbf48675f9935580304a9890031d17e6aad1d2d5ab90711529f8) Kq
private theorem eightShort_slope1:EightBand 600 8 7 7 1350000 1590001 1 1:=
 (EightBand.of_card card_eightShort nm3K)
private theorem nm3L:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 6 6 0x8ee7d924eb67b079b7b4529842f002f198c846f8e17e030062176bfe02e418b032b64fc7ecb461972e8302e438296a9d65af5f146095d527033277e952fe81f1514460953120032d37ddcd34dd03e2dc711512ff) Kq
private theorem eightShort_slope2:EightBand 600 8 7 7 1350000 1590001 2 2:=
 (EightBand.of_card card_eightShort nm3L)
private theorem nm3M:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 5 6 0x39745c91b2f0d821f47e294c2178032218c82ab65a536e0862176bfe05e3b140590f0b112268c32e0b700d00e02b621d878b40a182561e941a61bf4baa19f22ab6e300a9890034837d55ef318c8ba847094fd37) Kq
private theorem eightShort_slope3:EightBand 600 8 7 7 1350000 1590001 3 3:=
 (EightBand.of_card card_eightShort nm3M)
private theorem nm3N:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 2 7 0xec4991d7fef7b367e40521842f02ed991140411f9528b05218260830498c8b882f245d11061976bfe30ef88ecad93eec293c6116d91e35af8057957f97e016860157938376f7e97ac80c0d81fc6015312037c37d04750da2f17d47094f03d) Kq
private theorem eightShort_slope4:EightBand 600 8 7 7 1350000 1590001 4 4:=
 (EightBand.of_card card_eightShort nm3N)
private theorem nm3O:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 6 6 0xaaddf927c0b99579844c521842f002fa39001e58a76a99505217f915031d58c8dd579bfe53a061976bfe034d5880cece0aa75bec6116b5da03c6f7e933f4e43094786015312003cdb7d3c0669c5aaec07014fa44) Kq
private theorem eightShort_slope5:EightBand 600 8 7 7 1350000 1590001 5 5:=
 (EightBand.of_card card_eightShort nm3O)
private theorem nm3P:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 6 7 0x4ab5c649ae9dfe0beb98148610bc00646f1e3681a4c762400a32fa66c034158c8f83dc494bc0061976bfe01d70c4055313419588c304b5af20106b5fd52d0689af0a11805544ac083c6fd1d488b73f0f60c02a62400423f7e14e7155fdc4f870151ceb) Kq
private theorem eightShort_slope6:EightBand 600 8 7 7 1350000 1590001 6 6:=
 (EightBand.of_card card_eightShort nm3P)
private theorem nm3Q:ShortCoverage 600 8 7 69478 26002 26002 26002 7 7 451542 870 287084119884186013068 1350000 1590001 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 5 7 0xf8001926227639bc3228521842f003cd78fd4f24caaf3be85197f340039b18eb9baf75a3bf2c6197c42a03e258c827c91e625de861176bfe04083897b5819dc475806096f1a204a6780cca6c5eff6a2c6015907504b1b7e81d25569ea85c5f953120) Kq
private theorem eightShort_slope7:EightBand 600 8 7 7 1350000 1590001 7 7:=
 (EightBand.of_card card_eightShort nm3Q)
private theorem eightShort:EightBand 600 8 7 7 1350000 1590001 0 7:=
 (((eightShort_slope0.stack eightShort_slope1).stack (eightShort_slope2.stack eightShort_slope3)).stack ((eightShort_slope4.stack eightShort_slope5).stack (eightShort_slope6.stack eightShort_slope7)))
private def ns_eightNarrow:List Node:=unpackNodes 1 0 7 16 64 1 4236205 0x1a3c191a05d9336532637f62c46cc407d003167325f8862c01ec9732d8ae9d3259fa62b49ec95c558aba7b2541962a874c944258a888324de3629b9ec92aa98a53cb248c3648b4ec50fd9880ac0043876480eac4ffd191e75313c4b647296c4e24191accb134c36463aac4c38d91700b12cf1645438c4a3c591313b124e064459ac882e190f04b11c8d6433dac4615590ae33114146417b0c4000190000310000640000c400019000031000064b86ec56ead8ad90b1 (unpackNodes 1 766 7 17 64 3235 5234444 0x793bcb77524a507d325058b2c8147dc72b7d263518262b989ff1659db8649d0fe49c61e4270899256e1874924b729cca4d39324d07324b4cb14b1b317416cc7218cbbd17fdba3d7c000000bbce7eb8d57d6e27cb6c1fca48b7b248733246bbb14677316cca4c6ab4cb21f4182077978e17658b72648a2be488d9e421e619207398a9a0fea6037d4054313ff3316289cc6052cb1e7a181e60987e35647c78e49a56fe962dfd5886cb5639ca39823238f9b28dbafe8922fd199618197218 (unpackNodes 1 834 8 18 64 7861 8582042 0x2ca4fc958cbd9162f4645990595627864b1dcb26c66ac9b23772ac436c95802d915fbe6457dc1915f2064b023326bf37c9b053f2abc5cc956fed915b986456cc9915ac964aec172ab5cec98203a5e06f9972a124c4a82a31411f13100c44b148d860522e185564d915506640009801acd97e6a225f4faf24a3ea6d28ac8d332a408c9a5a47d69275f450b718142b4614f666453ac190001600537c99149df6314cec64532e19688d5f99d9e7d2873cc4a199313dbad2cf66b4b66631f598177d0000001456064504898c50eb19 (unpackNodes 101 92250 7 17 64 14560 14480276 0xc35565079480079380079400079400c53066c353e5c353e5c35365096e81079280079280079280c351e5c35165c52c66c3506507918007910007910003f080bd3066bb3765bb0ee5bae565034c00034180050701032b00ba6165ba3265bbd266b9d0e502bf0002b18002a480029780b932e5b8fae5ba8f66b8856502150002050001f58001e500b99366b781e5b73b65b6f2e5031281013300012000010c00b60865b5b4e5b72866b503e5004880003100001880000000b5a9e6b378e5 (unpackNodes 101 96131 7 17 41 24268 23533289 0xbda566bbc965000380000400000380000380bda4e6bbc865bbc865bbc86501df01000300000300000300bbc765bbc765bda2e6bbc6e5000280000200000280000200bda1e6bbc5e5bbc565bbc56500018000018001dd81000100bbc465bbc465bd9f66bbc365000080000100000000000080bbc265bbc1e5 ([])))))
private theorem card_eightNarrow:BandCard 8 7 6 69478 26002 451542 870 277832982009058911943:=by
 have hp:pageMix 8 7 69478 26002 451542 870 0 4235740 ns_eightNarrow=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightNarrow_part1:List Node:=unpackNodes 76 0 10 20 64 1 11840039 0x26ec82859a1afa0261fa27b96a599d653f6a70931919aa4590e658fa8198236bb65a8bae4952276aa4f87c9692616bde43838c58f6057de377f2848c5f462e2c7a987895e0fc21f75a81861ccd7e1270b61831b7e2e056b5cb7fda156df7659d37c58aa0dea5fa4d78d724c5dc5972f755586f5cd52e167193dcb5be4bfad6d922791af44f12699058d99e3dd18658e87a58d366f9610cb1cd7b2f4225ccade796827f7e57c91c65552104052c767e1401a5dd4d45cc8d29143fc47845785110eba041430cdcf709e513a41f228da05dd932406a94b9000002940000091000001e44db785d0f4e70e82291c00 (unpackNodes 731 650511 8 19 57 32167 32787920 0x82e31d502fbb9dfe85f1bee28df7c5fdb8f418f5de4786abb655d0756559ae623f21c6b1e2b8238c269e397aca746e58eab5b30d2ab25f2955abb2baa96e2fd32cc02a2577333caac8e694d4ecb28667914f2cd1c99446252bf74324376814651cfa88649e50671ba1fbbd703d506d8764bda0e213b19b2a35f33ad4b462eb958bcea29164444d29d2c904f16d1094fda0110523a1fb4a6c3ab34c86858160bd7d2814d224623dc8783dd20d0609314098a0200c334280e02830000000 ([]))
private theorem card_eightNarrow_part1:BandCard 8 7 6 177661 68599 1358488 2799 13164608366114592694898:=by
 have hp:pageMix 8 7 177661 68599 1358488 2799 0 11839574 ns_eightNarrow_part1=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def ns_eightNarrow_part2:List Node:=unpackNodes 115 0 10 20 64 1 17718964 0x3a3053c3e6439eef8ef87b3e166ceb37a65ba3dc2f7e73653cf93d69ace2f4e97b82d0db0deb380f372caeacda71f13760c4c4cd63060734fbe2f6d1aea69b3cb759acd2ce8ab2ab00b5c86b0bfb17a8717c3a90fd303a057abea70ad2f097e94b9a4d93edb8ef7fb4629276c685879aee02c66b07bc86a95db32e9a719a3a39b16ce82671169d986fc26a5c4679755b3b650515b690d2fbee36467558a1043c21a3ba9d82cd9971fc314707b4b0fd5dd276987348aaadbb1e3b46a867fc99815f4161048e45700ec6b56c2e6f54408c684b009a3d12000003d800000d7000002cc745848a16d88154344f400 (unpackNodes 1093 972529 9 19 57 48092 49026511 0xc3d095ec17cf59beb2753bc5ef4eb994748b6c9d42b47653db222938af58132ac8d72ca9c2b26a76f121a4a471ba1d99159e6150f91f8d0a8eee9048be1efe885e4f785c22f282ae8ec7f986e67c7fae079642da75d14d373242ce6f8b4c76c636c16937ebb65950b462622ae5f2b4a85b7cca1583d69b5486094513d68e4d7c88749b6880465de7a428ce733f2866d3ad86653766e5f3309c572f89c512b8fc4a271c642238363c1efea341ae202d16bb226121961e0ddd217099501004d0a080000000 ([]))
private theorem card_eightNarrow_part2:BandCard 8 7 6 265374 102560 2035995 4047 65723276145855975050535:=by
 have hp:pageMix 8 7 265374 102560 2035995 4047 0 17718499 ns_eightNarrow_part2=true:=by decide+kernel
 refine rapidBand18 hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev nbn8:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm0Q:nbn8 1350000 1432438 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbcb60ab9c02bd36411184576dd70dd81aee3bb4d1af9c6115b2e7c3760342c057b3cf47184563b6f0c97ff3376dbcf672860956acec325fd065278531aa41825537df1837e8e5424deac37463953120c265f6fe98446dfa131c4543d1f0997cd68a8b02a5ec87114ea0c) Kq
private theorem nm0R:nbn8 1432438 1514444 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb52e2a16b7ffd4409b1885c6f2f0698997b2edd719ae86216f757c1a6226a9c7dde61ca1885b3b26cb787a48ef84dc58cc6196a63bb2de1a9f1a9140e8e218659f6b701385a2595d75107a86196551fc04e129a4bc3be4fb018658b246f2d83a9d4d70be8d8061160403) Kq
private theorem nm0S:nbn8 1514444 1566308 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb9ce3e032a95f0933718a5f998ee738f196e3f88f58d06297d5b3b9263ab9b51fd116ca18a5f140ae498e36a7680553e906297b1efb8d636fca09a56dbee18a5e7b72e358d1ece7854565086297856db7c631f8e57fbf6a981885daffad4b8b6bfa1130b4c286217403f) Kq
private theorem nm0T:nbn8 1566308 1590001 0 0:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xbc3e46d9bcbaa27b6e14c610bc2dab90f3444daff028852982368b9e6419135e5b990d814a602fc2e798ff06a5d35b31485297f92a) Kq
private theorem eightNarrow_slope0:EightBand 952 8 7 6 1350000 1590001 0 0:=
 (((EightBand.of_card card_eightNarrow nm0Q).join (EightBand.of_card card_eightNarrow nm0R)).join ((EightBand.of_card card_eightNarrow nm0S).join (EightBand.of_card card_eightNarrow nm0T)))
private abbrev na6b:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm0U:na6b 1350000 1410163 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc2e02681f22215b581825611cb1e77fcd085310aae2c60956466c79dfcbf3b7278c85d182552b0f29f7e90cebf326ab0060953120c745f9aab474b56ae41c454a7e31d17dcdbd8a5cb68fc711510ecc54df4c8bf2db645191c453df7f1537c49ba7eb7b74c47114d311) Kq
private theorem nm0V:na6b 1410163 1487435 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb5e61fd2ad3683d1421865ac92b0af870c3d15d11924061968ecec2be183fd48ef4523b186599902d09851d79745b54f3861163db2b4261085c18ce400901845854931a5831a75d7803a9386115ec96c69608ef36ec8221d418457222af0b8160445b37707306095a47d) Kq
private theorem nm0W:na6b 1487435 1546369 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb8f636692f2404293a1885e6202e3d8d0e0a03997a9586217823fba6632041c4f921a7e1885daffade38c02fc588969cb86217582eb78e2d26f328c60cb01885ce9db1398a8476cdd073df862171cbec4e6269e4a8312207a1885be50ad7988d1f940c49ab586196d5c6) Kq
private theorem nm0X:na6b 1546369 1581688 1 1:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xba4e43c5d2d836040414a6089dee9390819b56bd1397052980ffcba6640367c063094be14a5ff606e998faa4e6f5e396385297ed14ba663d1c2868e9339e18a5f729ae998eec16387bb38f86297ce0cb98e3a46be0c3cc78818a5efdc6e638e16190e614a41c6297abf9) Kq
private theorem nm0Y:na6b 1581688 1590001 1 1:=
 shortAgreeF (xs:=[⟨60583,1035,1590000,452296296725370900,5970⟩]) Kq
private theorem eightNarrow_slope1:EightBand 952 8 7 6 1350000 1590001 1 1:=
 (((EightBand.of_card card_eightNarrow nm0U).join (EightBand.of_card card_eightNarrow nm0V)).join ((EightBand.of_card card_eightNarrow nm0W).join ((EightBand.of_card card_eightNarrow nm0X).join (EightBand.of_card card_eightNarrow nm0Y))))
private abbrev na6c:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm0Z:na6c 1350000 1400318 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xcb75feaff0024d81cd1825577f72dd7f1ee070ddbec786095478fcc9dfa54bfa07c545118254c4833277e38955066f551c60952210cb4df7734d3740f8b71c4544bff2d37d406673e53c8847114f9e4c965f281760dd01c5d1c25383232597bbf8b0390c45d87094bd1c) Kq
private theorem nm00:na6c 1400318 1467160 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb87e181ffe6a9b9691184598c5ee1f852bbc69922eeb861163f9bc916110a7d87f5f9b718458707f2458367a2d165888a86115f8a3b90e0a5aa7596bd7c518257549ee4381cfd51e7a289fc6095b59cca8e040eab9ebc7ff31825658472a3805602f1dcbcd3460957a07) Kq
private theorem nm01:na6c 1467160 1534975 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc663211be385f80c01885daffae5d8bac03f8d6ee49862174969b9062c0cad93f1fb2d1865cba0ee418a41e6073ef0fd061970fc5b86626048b9d0f59821865bc41ee19889f8a1d5d058986196cd8bc71e1ee9b0576edc9c1865aa83f1c786de7268dbe0cd061968693) Kq
private theorem nm02:na6c 1534975 1567732 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbb363e99503dccad1f1485fafceecd8f57aa8a1ea78a45217df6fbb3e3c34d6a83e3aee1885f4baaecf8ebea9815efde786217c666babe39c1b110f97f971885ee786eaf8e0506e2483be886217a931ba063678d328fb686d1885e6202e818d11eb3aa9392f46217823f) Kq
private theorem nm03:na6c 1567732 1590001 2 2:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 5 0x2ecd91bcbfae51d5010529842f0ba8e4502cddc12812814a60b9caea390d4edda46a740c52981cd8ab2641b5798e2db418148602cfaac9900dc65efe888305217fb99) Kq
private theorem eightNarrow_slope2:EightBand 952 8 7 6 1350000 1590001 2 2:=
 (((EightBand.of_card card_eightNarrow nm0Z).join (EightBand.of_card card_eightNarrow nm00)).join ((EightBand.of_card card_eightNarrow nm01).join ((EightBand.of_card card_eightNarrow nm02).join (EightBand.of_card card_eightNarrow nm03))))
private abbrev na3l:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm04:na3l 1350000 1398677 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc825fe2e2c1f58ab0a180555e532097f124eefb7da6a06015445ad30dfa5d50cf9155b718054c4834a97e22c9ff0b3c0a070951da9d2a5f6f8b12ef621e81c25435c34837d55ef318c8ba847094fd37d20df2c4811c7e1dee1c2538d0f4517c0ce77d24e075c7094c94e) Kq
private theorem nm05:na3l 1398677 1459047 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xcc1e14ea687bb680b5184590d9b307846b7813ff481646116219bbf860e813b0013489218257ff3efe182e4e7da62a69486095e1c5ce7e0889af86f62d92182570eeb39f8168575db543d5c6095a5b0d00e02b621d878b40a182561e974038018223e7edd64460956f9d) Kq
private theorem nm06:na3l 1459047 1521884 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc562d1f0c5e21b0221865ce36ef158aa32e61f64d62861971f4abc76280b21e162244d1865c16e2f1d894a1edc2d0e8a86196e826c9e6222bc632960fa91865b2a5327987b6d7bf9eba1446196a8c9bd661baafe92077b261845a1bf6f598616187e47b1b7061166532) Kq
private theorem nm07:na3l 1521884 1556871 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc363a97b79bd0ab0b1885f061af0d8e7c98ee1b76f106217bb44bc4638b83bd13affea1885ebb02f118dd3313abee3b486217a072bc1635e1d68a1ce3421885e4892f058d00cbb4f2a0d8462177f11c886320aad9694db821885daffb2498bcda4b493c198062174f3a) Kq
private theorem nm08:na3l 1556871 1581017 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbac643a8b490cacdc514a607f62ed59086a73af6b503052180f59bb5640ad307c573acd1486002beefb8fcfe80f61958905217f205bbee3e15a0cb97d4ec1485f992af298f3eb572e42a3c85217da8ebc663c13b8376309761645f44aef0d8ecb2298adc9b206217c7c8) Kq
private theorem nm09:na3l 1581017 1590001 3 3:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xbb1e4706aec82a726f14a610bc2eb19151d5d1c213a8852983057) Kq
private theorem eightNarrow_slope3:EightBand 952 8 7 6 1350000 1590001 3 3:=
 (((EightBand.of_card card_eightNarrow nm04).join ((EightBand.of_card card_eightNarrow nm05).join (EightBand.of_card card_eightNarrow nm06))).join ((EightBand.of_card card_eightNarrow nm07).join ((EightBand.of_card card_eightNarrow nm08).join (EightBand.of_card card_eightNarrow nm09))))
private abbrev na2i:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm1a:na2i 1350000 1388833 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xddbdfa5eb20303607f18054c4837677e67682421a798060152904dd9df86b935ea0d90a18054736b7917dd20e81550204c709510afde45f5a5c701b7a78e1c25401db7c37d04750da2f17d47094f03ddf0df18ed94bc963d01c2535c07a317bbd83f25013c3c7094bdc5) Kq
private theorem nm1b:na2i 1388833 1434523 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd5160bae83a4933486182578e6b545823d76255366f2c6095c771d7660638b09b86b7ae18256ad235d980f07c8375c7ee460959240d6be015e55fe5f805a18055e4e35af7fda2cea6ffe7ec60156532dba5fd7994732de2401805544af6e97ef99860b1ba25860154126) Kq
private theorem nm1c:na2i 1434523 1497375 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc3be23b2b64fbb0a4f1845b647b0ef88405c449dfb3046116bd66c52e1e4e1c25ffd3c71845a86bb14b86cb06efc0c64d461168200d0461807e10174711318459894b411853ab4c2f968de4611642a4c99611e09a6049b91b182588bdb26583b45d4b8445f4c60960348) Kq
private theorem nm1d:na2i 1497375 1543927 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc7ee358bc28e40cbec1885e3bdb1fb8cf412eadc1620062177d7ac126322e20bc9174441865daffb0038be728178552ec061975247c0f62dacb5ea10a6831865cf91b03d8adb1c0a83e724c6197276acaee291982314f95b01865c423b2bb89964b086d713406196f4d6) Kq
private theorem nm1e:na2i 1543927 1558980 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbe063b6dea41b4c15f1885f270ef818ec2aabec8faa4c6217c576be063a96e61edbf3fa1885f04a6f998e8cbff98a644cc6217bcdbbe6639aeb94d9939151885edfc6f998e4ebfb9dc41aa46217b306bebe3831ed7ab7b6d11885ea4c2faf8db9df173cb9b3462179c13) Kq
private theorem nm1f:na2i 1558980 1572538 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc36408d0fbf1991fa1485ffae6f418fd85af77824cc85217f2a0bd063e6903c323fe451485fa3cef678f600b350f0f0605217df45bd9e3d1cdd18596d811485f6be2f678f2a40b6f25f7345217d6abbd9e3c45b9c252acaf1485f497af958ef426e566a081c5217ce10) Kq
private theorem nm1g:na2i 1572538 1590001 4 4:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 2 5 0xec4991d7fef7b367e40521842f0ec4991805a47461d1a05218347c2ed991140411f9528b0521826082ed990c1177070e3c445218186d2f0d906dd69f196328852180ad1) Kq
private theorem eightNarrow_slope4:EightBand 952 8 7 6 1350000 1590001 4 4:=
 (((EightBand.of_card card_eightNarrow nm1a).join ((EightBand.of_card card_eightNarrow nm1b).join (EightBand.of_card card_eightNarrow nm1c))).join (((EightBand.of_card card_eightNarrow nm1d).join (EightBand.of_card card_eightNarrow nm1e)).join ((EightBand.of_card card_eightNarrow nm1f).join (EightBand.of_card card_eightNarrow nm1g))))
private abbrev na3m:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm1h:na3m 1350000 1387077 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xf21df99ac75c01b7fe18054a913c877e2a4815388f96060151ffbf2a5f7b639b767beb91c05456cbca97dc146df017589070150ed7f2a5f6540c4cfcdda31c0541fefcdb7d3c0669c5aaec07014fa44f36df2dd6a9af98ea01c05393bfd2b7c2dfe0e18f83b07014cf9a) Kq
private theorem nm1i:na3m 1387077 1423467 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xe5fe0778e6233c485a18256e1abaaf813de63734efe4860159f12eabe02c0c81f9beaca18056222fbc580243ac8e9b10d860157203ef15fecccda911dc83180557ff7c577f44db05660843860154df7f15dfbb096b52d87cb18054fe33c6f7e933f4e430947860153120) Kq
private theorem nm1j:na3m 1423467 1481048 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd3561d75a3abc1273e1845a655f5e986a7fc839e4e13061167cd4d7a617e3ae3d7d51331845981477318544022d4b32608609643cedcc61242076cec71c4182589d2f83d83db9f9e51b59b460960ac8e0f60cb4d1d488479618257b91797f8278162a89684cc6095d1c2) Kq
private theorem nm1k:na3m 1481048 1529046 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc7a62fe519452fd9641865d535728b8b88ea568bc5380619742d1ca2e2c1581d4294d471865cb8ef31f8a856636227e52c619719a4cc7e27a7a06d302b751865c02cb445894a01fd7043ef86116e7bfd11622b7fce4a819141845b3b374d5880cece0aa75bec6116b5da) Kq
private theorem nm1l:na3m 1529046 1551397 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc2de38914ec768c89d1865eb0930b78e076668ee85c146197a772c2de37a9e8ac31586c1865e8b071058dc8eb6101f8d2061979e0fc416361b58e258c8f81865e4d571598d4438ad1a0b7c06197889ac56633a5b10ad3a0f21865de9331d58c8dd579bfe53a061976bfe) Kq
private theorem nm1m:na3m 1551397 1553650 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xc296396955b69b38091885ed3c70b78e414205fd15bc46197b0d5) Kq
private theorem nm1n:ShortCoverage 952 8 7 177661 68599 68599 68599 7 7 1358488 2799 13164608366114592694898 1553650 1568877 5 5:=
 shortAgreeF (xs:=ticketRows 177653 2799 65 14 0 4 0xfb563739471b29089e52000bf8367e4f1b743426a84cc4120005f9f0bf718d99df0628d817238002fb3cdfd746bed7f590ea58e480017cd94) Kq
private theorem nm1o:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943 1568877 1590001 5 5:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x2e8991cbc84db3a2c84521842f0ba6e45a03cefcfb0f214860ca8aeff91147bd892a6b0c521824eebbfe4316bfe8b904b2148606302f59907a84bd9d57f1852180c92bd664101feb40f7a78148600b52fa39001e58a76a99505217f915) Kq
private theorem eightNarrow_slope5:EightBand 952 8 7 6 1350000 1590001 5 5:=
 ((((EightBand.of_card card_eightNarrow nm1h).join (EightBand.of_card card_eightNarrow nm1i)).join ((EightBand.of_card card_eightNarrow nm1j).join (EightBand.of_card card_eightNarrow nm1k))).join (((EightBand.of_card card_eightNarrow nm1l).join (EightBand.of_card card_eightNarrow nm1m)).join ((EightBand.of_card card_eightNarrow_part1 nm1n).join (EightBand.of_card card_eightNarrow nm1o))))
private abbrev nbn9:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm1p:nbn9 1350000 1392935 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x835afddfcb50ee18bf8c02a824d078dfa3a9116e7e1ec18054c4820f1bf27181d68f55d8300a938342137e114faa1ebbd2c60151ceb847efb80bd6ca69d678e02a1fdd0bb5f5b8b22e7e4d791c0540bc2176be6eb6146c26cfe380a75ec44497c4548052a1b6f07014d4bf) Kq
private theorem nm1q:nbn9 1392935 1439096 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x7fdf06a0a11e5a6d640c12beaeef70e0a8e1f5d39ee621805763d5ee1c102a677f981cf6300adfcf40e18163d0bb893b2746015a64681c301ac98125d85ed8c02b1f7f054e012f2e74600b0818055e4e20a9bfe7515d1b90628300ab29941ad7f54b41a26bc2846015512b) Kq
private theorem nm1r:nbn9 1439096 1494743 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xdb1622bf8168d4392d1845b3b5bae1880aa626832b1186096b5e4eb861dbb8ae540a0d21825a73cfb4986d25edcba950f860968401ed26187a0e38f729d5182599dfff698565b6a1afa106460964afdfda612cb59e36af3eb18258b9effef83feca73a54d770609611f9) Kq
private theorem nm1s:nbn9 1494743 1534975 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd056323e0f71252f001865daffb91d8c22ef6007c499861175c40e4762ece924225f80d1845d2bbfa078b46896e136d1c06117399ee81e2b3c8d813e6eb61845c9a1ba478a5743fae5e04886117136de91e272ddb62dde3961845bf66b6c5894b2a6caef3d346116e7c7) Kq
private theorem nm1t:ShortCoverage 952 8 7 177661 68599 68599 68599 7 7 1358488 2799 13164608366114592694898 1534975 1566385 6 6:=
 shortAgreeF (xs:=ticketRows 177653 2799 65 15 0 8 0x828d1b7217ea8bb747360005f9ac20e846cfd304dfeac43340017dbde84791b182df7c2bf2cf70005f4cda17bc6b6c96e2321a93780017c621884f1a8ee6ae644cf5040005ed6d228cc69545c71ad8faa3c0017a9308c931a07b0ce5232f4f90005e62023ebc66ba1dba990a65dc0017856d) Kq
private theorem nm1u:ShortCoverage 952 8 7 177661 68599 68599 68599 7 7 1358488 2799 13164608366114592694898 1566385 1569501 6 6:=
 shortAgreeF (xs:=ticketRows 177653 2799 65 15 0 2 0x81511baad20f1577271a0005fcb7205446e38974629e3ebb00017ecc6) Kq
private theorem nm1v:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943 1569501 1579146 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc9643296da3cf5673148606226fd990a83d84d2f12ac52181330bf6641c95b41a92b61148602a8afd99059778517587a05218065bd30e40e502f8747a0a14660084f4c3902040910fd388c5197fe46d30e401d04c02bd8691465fe9e34c38ff28411e9d28085197f6aa) Kq
private theorem nm1w:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943 1579146 1590001 6 6:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xb6c6474693bf16777d148610bc2e519179af777eb48605218349cbc9644b7acda119df914860a252f2590eb89fc92d96d452181de2) Kq
private theorem eightNarrow_slope6:EightBand 952 8 7 6 1350000 1590001 6 6:=
 ((((EightBand.of_card card_eightNarrow nm1p).join (EightBand.of_card card_eightNarrow nm1q)).join ((EightBand.of_card card_eightNarrow nm1r).join (EightBand.of_card card_eightNarrow nm1s))).join (((EightBand.of_card card_eightNarrow_part1 nm1t).join (EightBand.of_card card_eightNarrow_part1 nm1u)).join ((EightBand.of_card card_eightNarrow nm1v).join (EightBand.of_card card_eightNarrow nm1w))))
private abbrev nbo0:=ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943
private theorem nm1x:nbo0 1350000 1413238 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x94cf01994d8bdfed458c02b20eb299e00ccbe7caf0d7118055dce641ebfce0100ac97d7c2fcaaefec83d7f1270b65cd50105f95478f9636fd03a4aad3d50b8bf2a62413345f790682b31a9f61be545ffe7f1beaf40dd897673a37ca823a4fe37c758a916a67e8c6f94df3a) Kq
private theorem nm1y:nbo0 1413238 1476826 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x8abf0dc053daac85a38c12d11b3157e186255074acdc818259a3aa1d2c2abaea8015b3e0300b247d43a5848f5361ae3f3146016290b89c7079159038b01d30c02c1237138e0c065543c9532318057a4b249bc117e187823f708300ae49e49378181c39813cc9086015acd9) Kq
private theorem nm1z:nbo0 1476826 1523516 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x732b16e741b491cbad0c22e7e76e6562c12b02d2ab16c1845cb74dfe7c54622c7ec13dd8304b8e35bfcf8a048dd25cd170460970707810712f6b033b88eb00c12de345020e238d9de16738e21825b64be0b3c422bb05abe3f72304b605e4167879990b7dcc8d906096a4cb) Kq
private theorem nm1A:nbo0 1523516 1537417 7 7:=
 shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xb606335bcfbdae29751865dd623e258c827c91e625de861176bfefb1e30ebd277909fde1845d8337ec78bcfcf82625943c61175004) Kq
private theorem nm1B:ShortCoverage 952 8 7 177661 68599 68599 68599 7 7 1358488 2799 13164608366114592694898 1537417 1558641 7 7:=
 shortAgreeF (xs:=ticketRows 177653 2799 65 14 0 8 0x18e35ecf6b79bb45678000be438012f1ae31b8cb011b70d0005f10a80768d5a322c370097c78002f74221ef46a51fcf2353265480017b2e2018e34d02ae0966512fe000bd4a700651a35fe11f611507a0005e796c0a38cf96cfd17df225c8002f1f83e02c667daf015f2a820000177f11) Kq
private theorem nm1C:ShortCoverage 952 8 7 177661 68599 68599 68599 7 7 1358488 2799 13164608366114592694898 1558641 1564933 7 7:=
 shortAgreeF (xs:=ticketRows 177653 2799 65 14 0 5 0x191fc6d8f3ebd1d3885080017e104bfea36a8e2718c7c4a34000beecadaaf1b4512a6d332914a0005f689a7458d955e1c1ebd69d28002fa816f2146c532a3e1023f5d80017cf28) Kq
private theorem nm1D:ShortCoverage 952 8 7 265374 102560 102560 102560 7 7 2035995 4047 65723276145855975050535 1564933 1589099 7 7:=
 shortAgreeF (xs:=ticketRows 265366 4047 67 15 0 6 0xdfc16343f5c8c0a4bc56c00183f6aeeab62cfebcbae578e0f400182c1aef11626f430159228159c00181aefef6762194a4e609c9a5ac00180bacefa761ce05000ed659f700017fe1beff561918479bf17c51800017f340) Kq
private theorem nm1E:ShortCoverage 952 8 7 69478 26002 26002 26002 7 7 451542 870 277832982009058911943 1589099 1590001 7 7:=
 shortAgreeF (xs:=[⟨60574,1034,1590000,452476963778597489,23⟩]) Kq
private theorem eightNarrow_slope7:EightBand 952 8 7 6 1350000 1590001 7 7:=
 ((((EightBand.of_card card_eightNarrow nm1x).join (EightBand.of_card card_eightNarrow nm1y)).join ((EightBand.of_card card_eightNarrow nm1z).join (EightBand.of_card card_eightNarrow nm1A))).join (((EightBand.of_card card_eightNarrow_part1 nm1B).join (EightBand.of_card card_eightNarrow_part1 nm1C)).join ((EightBand.of_card card_eightNarrow_part2 nm1D).join (EightBand.of_card card_eightNarrow nm1E))))
private theorem eightNarrow:EightBand 952 8 7 6 1350000 1590001 0 7:=
 (((eightNarrow_slope0.stack eightNarrow_slope1).stack (eightNarrow_slope2.stack eightNarrow_slope3)).stack ((eightNarrow_slope4.stack eightNarrow_slope5).stack (eightNarrow_slope6.stack eightNarrow_slope7)))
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
open Clipped Bevel
theorem Trace.haltEightBand{M Q:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hM:M≤952)(hm:D.natDegree≤M)
  (hp:EightBand M H.totalDegree (Raw.index H) Q i j 0 (Raw.index H))
  (hw:Banner.width (toE H)≤Q)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) hM hm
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
/-- At full width, a surviving monomial has three factors in the last two coordinates. -/
private theorem pair_of_widthSeven(hu:Raw.index H=7)(hw:Banner.width (toE H)=7):
  Bevel.topPair H=3:=by
 refine le_antisymm (nc6c hu.le) ?_
 by_contra! hl
 have hp:Bevel.topPair (toE H)≤2:=by rw[SlopeTrim.base_pair];omega
 have ht:Banner.width (toE H)≤6:=by
  refine Finset.sup_le fun x hx=> ?_
  have hv:Finsupp.weight DoubleCut.tag x≤2:=
   (Koala73.Loom.highest DoubleCut.tag (toE H) _ hx).trans hp
  rw[DoubleCut.tag_eq] at hv
  change Banner.tail x≤6
  rw[Banner.tail_eq]
  omega
 omega
theorem Trace.haltEight(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hb:H.totalDegree=8)(hu:Raw.index H=7):False:=by
 let d:=131071+D.natDegree
 have hd:d≤132023:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178295:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have hi:1048568≤altitude d H:=by
  have hp:=altitude_degree d hh.prime.ne_zero
  rw[hb] at hp
  exact(Nat.mul_le_mul_right 8 (Nat.le_add_right 131071 D.natDegree)).trans hp
 have hj:altitude d H<2674426:=by rw[hb,hu] at hL;omega
 have hf:Raw.index H≤12:=by omega
 have hq:Banner.width (toE H)≤7:=
  (Banner.width_bound (toE H)).trans (hh.full.index.le.trans hu.le)
 rcases lt_or_ge (altitude d H) 1350000 with he|hl
 · refine τ.haltEightBand g hh hf (M:=952) Dp τ.short ?_ hq hi he
   rw[hb,hu]
   exact eightLeft
 rcases lt_or_ge (altitude d H) 1590001 with hr|he
 · by_cases hm:D.natDegree≤600
   · refine τ.haltEightBand g hh hf (M:=600) Dp hm ?_ hq hl hr
     rw[hb,hu]
     exact eightShort
   by_cases hw:Banner.width (toE H)≤6
   · refine τ.haltEightBand g hh hf (M:=952) Dp τ.short ?_ hw hl hr
     rw[hb,hu]
     exact eightNarrow
   have hwidth:Banner.width (toE H)=7:=by omega
   let v:=topSlope H-H.totalDegree
   have hs:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
   have hv:v≤7:=by have:=(slope_range H).2;omega
   have hhigh:600<D.natDegree:=by omega
   by_cases ht:Clipped.endWeight H≤1
   · exact τ.routeEightLinear g hh hhigh hb hu ht hwidth hs hv hl hr
   have he:Clipped.endWeight H≤2:=by
    refine Finset.sup_le fun x hx=> ?_
    have hx':Contact.ord x≤Raw.index H:=
     Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw[Clipped.tag_eq]
    rw[ord_eq] at hx'
    omega
   exact τ.routeEightSeven g hh hhigh hb hu (by omega) (pair_of_widthSeven hu hwidth) hs hv hl hr
 refine τ.haltEightBand g hh hf (M:=952) Dp τ.short ?_ hq he hj
 rw[hb,hu]
 exact eightRight
end
end Aster71.Swell
end
end

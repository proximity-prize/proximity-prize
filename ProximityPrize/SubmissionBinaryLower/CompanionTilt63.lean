import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (v:0≤ i)
 (f6:0≤ b)
 (a5:0≤ -i+e)
 (f1:0≤ 1-e)
 (p:0≤ H)
 (d3:0≤ 1-i-H)
 (f3:0≤ -H+e)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (N:0≤ 2*o+4*g-m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (g1:0≤ k-2*a-4*R+4*H-2*xr)
 (rowX63:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (K:0≤ a-o+2*R-T-2*g+uu)
 (b5:0≤ a-o-yy+R-g+zz)
 (c5:0≤ -a+o+yy-R+g-zz)
 (U:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ -xr∨0≤ -yr)
 (D:0≤ yr-uu∨0≤ yr-zz)
 (x:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (V:0≤ -4-yy+g∨0≤ yy-g)
 (d7:0≤ -H∨0≤ -1+H)
 (d2:0≤ -d∨0≤ -1+d)
 (e3:0≤ -k+l-o-2*g∨0≤ -4+k-l+o+2*g)
 (e5:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusred:0≤ -g∨0≤ -yy)
 (plustail1:0≤ -(zz+(-1)*(g-yy))+(0)∨0≤ (zz+(-1)*(g-yy))-(2))
 (plustail130:0≤ -(xr+(1)*(2*R))+(-2)∨0≤ (xr+(1)*(2*R))-(0))
 (plustail131:0≤ -(xr+(1)*(2*R))+(0)∨0≤ (xr+(1)*(2*R))-(2))
 (plustail5:0≤ -(zz+(-1)*(2*g))+(0)∨0≤ (zz+(-1)*(2*g))-(2))
 (plustail51:0≤ -(yr+(1)*(2*R))+(0)∨0≤ (yr+(1)*(2*R))-(2)):
 0≤3*k-2*l+4*a+12*d-6*o-6*z+12*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_11)) (.branch 4 row68_25 (.branch 5 row68_7 row68_9))) (.branch 9 (.branch 7 row68_32 (.branch 8 row68_8 row68_4)) (.branch 11 (.branch 10 row68_5 row68_17) (.branch 12 row68_13 row68_10)))) (.branch 19 (.branch 16 (.branch 14 row68_3 (.branch 15 row68_33 row68_26)) (.branch 17 row68_0 (.branch 18 row68_35 row68_1))) (.branch 22 (.branch 20 row68_108 (.branch 21 row68_15 row68_19)) (.branch 24 (.branch 23 row68_81 row68_29) (.branch 25 row68_14 row68_24))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 row68_23 (.branch 28 row68_22 row68_28)) (.branch 30 row68_37 (.branch 31 row68_72 row68_70))) (.branch 35 (.branch 33 row68_43 (.branch 34 row68_60 row68_227)) (.branch 37 (.branch 36 row68_52 row68_55) (.branch 38 row68_536 row68_399)))) (.branch 46 (.branch 42 (.branch 40 row68_54 (.branch 41 row68_164 row68_12)) (.branch 44 (.branch 43 row68_112 row68_252) (.branch 45 row68_815 row68_293))) (.branch 49 (.branch 47 row68_79 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.neg (.num 2)))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 0))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14)))) (.num 2)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.lt (.add (.sub (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 1))) (.mulL 4 (.var 3))) (.mulL 12 (.var 4))) (.mulL 6 (.var 5))) (.mulL 6 (.var 6))) (.mulL 12 (.var 7))) (.num 0)))))))))
  (.step 43 (.step 40 (.step 45 (.sum 14 6 0x3070c0e3011c1a214205a) (.step 37 (.sum 21 11 0x51a0080b5680502b8250191081d8503c4220720e0af05ad08080c402) (.step 48 (.sum 14 9 0x14125010c183050c2e90210504159060) (.step 35 (.step 19 (.step 49 (.step 32 (.step 34 (.sum 16 13 0x1c1c60406436642060442c12dc1a1026246834349c102c006424) (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400)) (.step 51 (.sum 15 13 0x2c326824501060d3826a83c31a2824640c3861c1418305066) (.step 44 (.sum 14 13 0x204090da41a9078c68812143430ba4088161062d042424) (.sum 14 14 0x4101436d068c689030c3050d20504161060419b410d001424))))) (.step 47 (.sum 15 12 0x4081908221c0c68c08c70c0a1a605a40bcc181a086400) (.step 31 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 14 8 0x503941a20f943a812205c4178860)) (.sum 15 15 0x8101210241a207c90e0634141840908118a0a0c3028688181a084400)) (.sum 16 12 0x80403412641e603e44380c681c181c141434605a405e3400)))) (.sum 15 10 0x1207341a204c31a32061c30c0a0c189a084400)) (.step 51 (.step 39 (.step 36 (.step 34 (.sum 14 12 0x31a084e81110269080c1cf069c18504a4103019400) (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400))) (.sum 16 12 0xc6830608050204e20481c301026241e241a3410640c6400)) (.step 39 (.sum 15 9 0xc6840cc4138c251432104cd069a095400) (.step 30 (.step 39 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.step 34 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400))) (.sum 17 14 0xa0780c32820915068704c841e0e3420120585ca40838271c140c0cc4400)) (.sum 15 12 0x207830c9a0d082618d11060825340c185d50218272066)) (.step 38 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.step 31 (.step 34 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.sum 15 12 0x40891068634204820949030618205040b84181a086400)) (.sum 15 13 0xc3248251068813103e18d0906121d20481094413102e1410))) (.step 50 (.sum 14 9 0x2412906902631a2418812084c4191410) (.step 39 (.step 49 (.sum 15 13 0xc6820c481410272048185c409920f241a882450412042400) (.step 22 (.step 46 (.sum 16 12 0x283c941218261468502c70480c34304e3050305c18666400) (.sum 14 11 0x2412906902631a202c906243a213205c4191410)) (.step 46 (.sum 17 14 0x1007820260e34100b04091240c2618050d140a1e05c48311819928206400) (.sum 16 13 0x9c12741a30261c68082c243a2048104c584e4850205c54105c00)))) (.step 46 (.step 22 (.sum 15 12 0x18d0c18302e6050409080f0a1a1c308058d0432066400) (.sum 16 13 0x303c1c32a40408260c68182c6c18204a704e4056c05c60666400)) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 31 (.sum 16 16 0x1432c404541a3026103e1468082cbc18443a204c0c2e2408604e5050405c2066) (.sum 16 14 0xc328404841a3826103e1c68082cbc18443a204c504e2050405c4410))))))) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))))) (.step 44 (.step 49 (.step 36 (.step 46 (.sum 15 10 0x634205c20b04129024441a18303051a085400) (.step 34 (.step 30 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.step 38 (.step 31 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.sum 14 12 0x31a08664171058213083e50e9026507b41a9063410)) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))) (.sum 15 11 0x31a102e105820948121022441a18303051a085400))) (.sum 14 11 0x241a409a41e31a24188120c2e9022058418b410)) (.sum 14 12 0x503b41a2098c68506204630c0c344189066d043400)) (.sum 14 13 0x341a2098c68506240c30c0c3481410584181066d043400)))) (.sum 12 3 0x846c0c850))))) (.step 45 (.step 40 (.sum 14 5 0xc1c3039850314a05a) (.step 48 (.sum 15 9 0x141c6834306060a0c2e4810914a02d1060) (.step 19 (.sum 18 10 0x31a03060a01681c3004098a41c85068341031038640a) (.step 46 (.sum 12 2 0x85085c) (.step 38 (.sum 16 12 0x241ca41a10260c682c18243a0c2a104c4452a05a205c3410) (.step 30 (.sum 17 13 0xc6810305016820780c34061802098a839241a0a0c0d040c81c240a) (.sum 19 13 0x1641c0185031080c20701c160c07921068621c024680c0980d0d2602d0c410))))))) (.step 40 (.step 48 (.sum 14 10 0x30a241231a24183050c2e90230504181410) (.step 37 (.step 35 (.step 19 (.sum 20 12 0x1dc6839060af05072046044421cc3013026284220a41cad410084026a400) (.step 30 (.sum 19 15 0x29070160b1303c238d070118742508402058281d0c1421109c34ce0a0841832a0804442) (.step 38 (.step 44 (.sum 17 9 0x54684c2c761402884a422160e7504048047c00) (.step 46 (.step 22 (.sum 21 16 0xae14103058ae0780fc68570165c011897094044022e218051088578683e058b802e2e0180b682002442) (.sum 22 17 0x20c2802b058ae03c0771a05702c8501186704a2b9030024022c30c00a42215d0d124058b08171610602c104001442)) (.sum 18 13 0x7c6828172a050141301442290e82c2a14098a422330616412590402402))) (.sum 19 15 0x1d0a1f2101040e2a82c7c0f1f21c06c68350947c13012010a4221f86920169320801442)))) (.sum 21 11 0x390701d8502bc1600a345a102ad008c5704a062010f1088080b406442)) (.step 19 (.step 32 (.sum 14 10 0x41014365048c682128c34c142410d001424) (.step 31 (.step 35 (.sum 20 12 0x1dc6839060af05072046044421cc3013026284220a41cad410084026a400) (.sum 14 15 0xc1c8102420704903e90e0c689062046905143430bb8507041c00)) (.sum 14 14 0x31a3850212a04040fa43830d242030714185051c127043c00))) (.sum 14 8 0x504882631a1418212b0509043400)))) (.step 46 (.sum 12 2 0x85085c) (.step 34 (.step 19 (.step 32 (.sum 16 13 0x1c1c60406436642060442c12dc1a1026246834349c102c006424) (.step 31 (.step 47 (.step 48 (.sum 15 14 0x10206420c82510e06343418682850d0e17640860ad816902f3060) (.step 35 (.sum 15 12 0x4081908221c0c68c08c70c0a1a605a40bcc181a086400) (.step 44 (.sum 15 12 0x4081908221c0c6838307050a1a3058c0b48179a083400) (.step 49 (.sum 14 8 0x5048c18502b0463050c2e4159062) (.sum 16 14 0x20402420241a103e24380c68640a1c3014342058205a40623410c400))))) (.step 35 (.step 36 (.step 48 (.sum 15 11 0x906860c243a18550120617240848a5017102f1060) (.sum 14 8 0x503941a20f943a812205c4178860)) (.step 48 (.sum 15 15 0x81012104412483490e06342c181854812120a1434285d102082b2060) (.sum 15 15 0x8101210241a207c90e0634141840908118a0a0c3028688181a084400))) (.sum 15 14 0x20203412c834c0f921c14689831811a60a2434385c8179a083400))) (.sum 15 14 0xe0e4040c8408110e094c1a407d10e06341c18382850d0e081c00))) (.step 30 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.step 37 (.step 39 (.sum 15 12 0x18d18168e29184e2095811101364205830b0486081c06) (.step 38 (.step 39 (.sum 15 11 0x31a302d3452309c412b0222026c840b060a092410) (.step 50 (.step 44 (.sum 14 9 0x241a4098c68906084c816205a4193410) (.step 39 (.sum 15 10 0x3209141a304c31a0425104c680cc13a02d2064) (.sum 15 10 0x634106440b44161827084c204c906aa0c3404))) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 44 (.sum 16 14 0x103c3404641a38261c68182c5c18443a104a0c341058405c40649410) (.sum 15 14 0x81e3404504c31a0c163c188874812861a645220b101720323410))))) (.sum 19 15 0x1d0a1f2101040e2a82c7c0f1f21c06c68350947c13012010a4221f86920169320801442))) (.step 38 (.step 31 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.step 36 (.sum 15 13 0xc3248251068813103e18d0906121d20481094413102e1410) (.step 50 (.sum 14 9 0x2412906902631a2418812084c4191410) (.step 39 (.sum 14 12 0x31a084e81110269080c1cf069c18504a4103019400) (.step 39 (.sum 14 11 0xc68213a044409a4203073c1a7060c12b040c00) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 44 (.step 42 (.sum 15 13 0xc328834409881f0c68483090e8425104c40a8816102e3410) (.step 39 (.sum 15 12 0x2079104b20d282638d020b1e0c0c34209d01532084400) (.sum 16 11 0x2c685054604e0c425422b41a64188c10640414025400))) (.step 39 (.step 42 (.sum 18 14 0x90c86412790689026100f83c68180b2043a06130c04ea8152005c74191b410) (.sum 15 12 0x2079104b20d282638d020b1e0c0c34209d01532084400)) (.sum 15 9 0x34046834209863444181094c13902c3400))))))))) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))))) (.sum 12 3 0x84485085c)))))) (.sum 17 9 0x2c1c4e0977068a8d0240252114e158f8001442))
  ⟨⟨⟨⟨⟨v,⟨f6,a5⟩⟩,⟨f1,⟨p,d3⟩⟩⟩,⟨⟨f3,⟨M,q⟩⟩,⟨⟨a1,f8⟩,⟨N,c4⟩⟩⟩⟩,⟨⟨⟨a6,⟨B,b0⟩⟩,⟨L,⟨h,y⟩⟩⟩,⟨⟨a7,⟨I,d0⟩⟩,⟨⟨c1,n⟩,⟨g1,rowX63⟩⟩⟩⟩⟩,⟨⟨⟨⟨j,⟨K,b5⟩⟩,⟨c5,⟨U,b3⟩⟩⟩,⟨⟨D,⟨x,V⟩⟩,⟨⟨d7,d2⟩,⟨e3,e5⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug2,plusaug26⟩⟩,⟨⟨plusaug81,plusaug95⟩,⟨plusintA,plusintD⟩⟩⟩,⟨⟨plusred,⟨plustail1,plustail130⟩⟩,⟨⟨plustail131,plustail5⟩,⟨plustail51,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤3*k-2*l+4*a+12*d-6*o-6*(a%2)+12*i:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree63tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey nc nd;omega
 ·clear * - ex nc nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

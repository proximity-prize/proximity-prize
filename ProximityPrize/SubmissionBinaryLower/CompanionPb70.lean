import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree70pb_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.var 14))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12))))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13)))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 1)) (.var 5))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 20))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 20)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.branch 41 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 2)) (.num 0))) (.le (.num 0) (.sub (.var 2) (.num 1)))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 5)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.var 12) (.var 3)) (.var 5)))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 1))) (.le (.num 0) (.sub (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 14 (.var 0)) (.mulL 8 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 10 (.var 5))) (.mulL 12 (.var 6))) (.mulL 74 (.var 7))) (.mulL 18 (.var 8))) (.mulL 1 (.var 11))) (.mulL 10 (.var 12))) (.mulL 12 (.var 13))) (.num 0)))))))))
  (.step 36 (.step 27 (.step 41 (.step 45 (.step 26 (.sum 19 19 0x31018aa19324402883ca9068620a32048be8003303812342a03407860050f0ba05144384606c84149902d0cc12) (.step 50 (.step 38 (.sum 18 13 0x2414b21300c3e750001468580d0b430210803c0c290e1185220169b064) (.step 47 (.sum 17 14 0x385c341434264d000f81c0c683206190e0606c9052202d08178f8241422) (.sum 17 16 0x6220130b86829284c602435001581c0c683205190e1206c9052202d2817958241422))) (.step 38 (.step 43 (.step 34 (.sum 18 15 0x4402150b84428341104424031a1340c05138a0362414a4056101681064530108412) (.sum 19 18 0x62200a4280f098301200e1f5f400200882902052120346810068110c096060c438690a460168483214412)) (.sum 17 13 0x984cba000303818d05034161819028289c9052502b1016820c80c12)) (.step 47 (.sum 17 14 0x385c341434264d000f81c0c683206190e0606c9052202d08178f8241422) (.sum 17 16 0x6220130b86829284c602435001581c0c683205190e1206c9052202d2817958241422))))) (.step 37 (.step 26 (.step 22 (.sum 12 2 0x82c85a) (.step 22 (.sum 20 21 0x35c326e44035c1e6b41a13414374286e04895400084686b0343302c04426cc41c024303a4202640c6043867036900522105a6e412) (.step 42 (.sum 16 17 0x2440242e441414282048f4000c68102c1426640c64384036905260548c0424121422) (.sum 20 20 0x44432a84404441e8841a9bc1454428a80480a40008468880346b82c54426024306040c604388403690052a8054e605a6e422)))) (.step 42 (.step 22 (.sum 12 2 0x82c85a) (.step 22 (.sum 16 17 0x2440242e341414282048f4000c68102c441c640c64384036905260548c0424121422) (.sum 16 17 0x2440242e441414282048f4000c68102c1426640c64384036905260548c0424121422))) (.step 22 (.sum 12 2 0x82c85a) (.step 22 (.step 46 (.sum 14 8 0x6128c2820b241c3031054816885c) (.sum 17 18 0x1780c24143a1453000c81064240634240d02058441c261805060c8709052642a1817038241422)) (.sum 20 18 0x1204a1844061c145042818048224082242406468140343d82c2e4260a4304840c484386c052a0054c605a4a422))))) (.sum 21 15 0x474128238043e41408e1400b0f8238480a4680221d03f028c481846438052272a61480580823412))) (.step 50 (.step 22 (.sum 18 15 0xc06111006414101200c3e2d0381468200b0240a27030a4384714238521c190b412) (.step 22 (.sum 17 16 0x60311100c82824282024030f8e81c14681016210717818a4388e2876148e0c8b412) (.sum 18 16 0x2f0188440410500c28201204c3e091a0402c030983c0a4103064387f143b0521c1901412))) (.sum 21 14 0x4804024280161f009090148d00443a38e060210e01489ca9c508e82907c1900580804412))) (.step 26 (.step 41 (.step 22 (.sum 19 19 0x31018aa19324402883ca9068620a32048be80033038123407034640580f0c00a1e1740a288708c0d908290cc12) (.step 22 (.sum 19 21 0x22432a88808907a220d18414358515012346000446804068640b00e136441c028603f0290606304388406d20149aa0902422) (.step 34 (.step 42 (.step 48 (.sum 18 18 0xd0c8341e190689c14070a29c00051a0382c070988c0a0f030c438180d920522c150a060050103412) (.sum 22 19 0x864323e91008641e3150a0fa0480150f96504410d04019c681d80b0c54268790807440c4790e10c0367181491d06002b01147412)) (.sum 20 20 0x44432a84404441e8841a624141ac28a8048b6c0008468040343202c1ac260243039c0a26c0c604388403690052350546e422)) (.sum 16 19 0x4432a440441e841a64143428a048d40020440c68302c3426440c6438803690520c0464121422)))) (.step 22 (.sum 17 19 0x1f018a864a4402a0f290684828a0481207031a08068e02c1218190284870144e301b25143d0a42412) (.step 22 (.sum 17 19 0x3018e86524403a0f39068c8285c289024030f828d0582cb20e0f0290818a438701b4714340a4b412) (.sum 17 19 0x3018e86524403a0f3906978285c289024030f828d0582c2e130f0290818a438701b4714340a4b412)))) (.step 41 (.step 45 (.sum 19 19 0x31018aa19324402883ca9068620a32048be8003303812340703407860050f0ba05144385406c84149902d0cc12) (.step 22 (.sum 12 2 0x82c85a) (.step 22 (.sum 20 21 0x35c326e44035c1e6b41a13414374286e0489540008468040343302c04426cc41c024303a4202640c604386b036900522105a6e412) (.step 42 (.step 51 (.sum 18 19 0x843239100841e41050742838122d400071a0702c1d099240c490e100366c1490054101981c04090483422) (.sum 17 19 0x3d0ca8880f41e120d3f05148514048f200051a13058a4266206310e3c06d2052402a3819828086412)) (.sum 20 20 0x44432a84404441e8841a9bc1454428a80480a40008468040346b82c54426024306040c604388803690052a8054e605a6e422))))) (.step 22 (.sum 17 19 0x1f018a864a4402a0f290684828a0481207031a08068e02c1218190284870144e501b25143d0a42412) (.step 22 (.sum 17 19 0x3018e86524403a0f39068c8285c289024030f828d0582cb20e0f0290818a438701b4714340a4b412) (.sum 17 19 0x3018e86524403a0f3906978285c289024030f828d0582c2e130f0290818a438701b4714340a4b412)))))) (.step 41 (.step 35 (.step 34 (.sum 18 15 0xb41e38120e400391081c0e1e1103c68090582c3a2c11af4201d13ba0520f0101c12) (.step 37 (.sum 19 14 0x230251e41e3c09079108682202c681a82c110e8f023284181a81894148160205422) (.sum 21 15 0x474128238043e41408e1400b0f8238480a4680221d03f028c481846438052272a61480580823412))) (.step 26 (.step 34 (.step 38 (.sum 24 19 0x1b743203642866904c52c048e9640052c44206fc0e3480440dbc1007346811141636e03402e43a0364261b74301b704687e42000e44e7ba052) (.sum 21 14 0x2d098b2048c1a002c9108b281c5d0440b63409905812875624200ba2760c148b282416422)) (.step 38 (.step 22 (.sum 18 17 0xc43231079841aba1306048fd0006442381101c68290598034900b0c4303906044200d139b052) (.step 22 (.step 45 (.sum 18 17 0xc43231079841aba1306048fd0006442381101c68290598034310c0e41811080344e6c14a405a) (.step 42 (.sum 16 15 0x14286048f40064420c681416102c441c4418640c905240540c0424121422) (.sum 21 21 0x57c320a2012bd068c78516204c0221f051090578540846805e0b2bc0d09f0593e41c2be18002118778305c40c2821c23014a930a8fe05a))) (.sum 19 17 0x24320483c11068ac261e0480c87d3d000f22104c6808068280b012180f4185884011032582919422))) (.step 45 (.step 43 (.step 46 (.sum 16 16 0x2428284c204894002442240824240c684420440c144e90528056405a205c4412) (.sum 17 20 0x3203090c8483c441a0e1463000281c1c080e12031a0806824301a0c07030c8709052402d1217088241422)) (.sum 18 14 0x11050184ce5001240e281101c68050608420490e1b05248158c05a490483422)) (.step 22 (.sum 12 2 0x82c85a) (.step 22 (.step 42 (.sum 16 15 0x14286048f40064420c681416102c441c4418640c905240540c0424121422) (.step 46 (.sum 14 9 0x1c0630a184c20b241c3031054816885c) (.step 49 (.step 47 (.step 44 (.sum 19 14 0x14265a4001e81c0b1a00a1d1140c3c870ac149202c0c05c2e0bc781887a0905422) (.sum 17 21 0x7c061219090788834a414121404123780014420634100d04058841c121819030a8709052702c1418888241422)) (.sum 18 16 0x30a0184cb10009c0e071a0082c030e8241c2b061243868149185c4617920622b0483422)) (.sum 16 17 0x24144428384c9400340834240c68102c441c1418640c643890522054606264121422)))) (.sum 16 13 0x84c6048940064420c680c16182c34184420240c9052205a7422)))))) (.step 34 (.step 38 (.step 43 (.sum 20 17 0x1440214c285204803c3e6ac00524424384400c0814c240a468184160443ab44200644ea88525205629412) (.sum 19 16 0x30098801200a1f6f40040884270381822054681a068090e836183c4200c89d54148d02b09c12)) (.sum 21 14 0x2d098b2048c1a002c9108b281c5d0440b63409905812875624200ba2760c148b282416422)) (.step 43 (.step 42 (.step 22 (.sum 18 13 0xc048030fac400311081c680d058c02c15060c42017030144e6a148f054) (.step 22 (.sum 16 15 0x14286048f40064420c681416102c441c4418640c905240540c0424121422) (.sum 16 13 0x6048b40064420c681416102c34184420240c905220540c045422))) (.step 38 (.sum 22 18 0x4f10a31284c5681225a400569108e60444ab0212ac2408d1a2300340390e811c264610c0a44182c10804a43896814a78054) (.step 46 (.sum 14 9 0x1c0630a204c3020c243031054815885c) (.step 22 (.sum 17 17 0x8c06120a150a2b80054082a12031a0e068402c1e1805060c87090523c2a1817058241422) (.step 22 (.sum 17 18 0x1780c24143a1453000c81064240634240d02058441c261805060c8709052642a1817038241422) (.sum 16 17 0x440634143c28ec003c083c240c684034102c243014181c0c643890527054485c5422)))))) (.sum 21 15 0x1250183e82915400006070e81100a8d0270340121d04f0c0508700544e2b0291d81580182405422))))) (.sum 19 17 0xc0217828030a04024084420881c0309016340143a0383075030121c0544e568a122148160205412)))
  ⟨⟨⟨⟨⟨a6,⟨I,w⟩⟩,⟨A,⟨b5,h4⟩⟩⟩,⟨⟨h8,⟨b0,b3⟩⟩,⟨⟨x,V⟩,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨f0,M⟩⟩,⟨h6,⟨y,b7⟩⟩⟩,⟨⟨e7,⟨rowX63,b9⟩⟩,⟨⟨e1,N⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,b2⟩⟩,⟨⟨f9,a2⟩,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug37,plusaug55⟩,⟨plusaug75,plusaug80⟩⟩⟩,⟨⟨plusaug90,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 3))) (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6))))) (.branch 9 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 10 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))) (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12)))))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 28 (.leaf (.le (.num 0) (.neg (.var 18)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))) (.branch 32 (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 1)) (.var 5))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 1)) (.var 5))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 20))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 20))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))))) (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 2)) (.num 0))) (.le (.num 0) (.sub (.var 2) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 5)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.var 12) (.var 3)) (.var 5)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 14 (.var 0)) (.mulL 8 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 10 (.var 5))) (.mulL 12 (.var 6))) (.mulL 74 (.var 7))) (.mulL 18 (.var 8))) (.mulL 1 (.var 11))) (.mulL 10 (.var 12))) (.mulL 12 (.var 13))) (.num 0)))))))))
  (.step 35 (.step 39 (.step 42 (.step 41 (.step 40 (.sum 17 13 0x2c2e120b030f3a800145c42110f041487054368c273614100a89c04) (.sum 18 15 0x13402090589c2a270980c5c090304410090e0144a2413a2050901484054030104414)) (.step 45 (.step 36 (.step 26 (.sum 18 18 0x2d0c9a43e2d0801c0a590706416b2121a046030f2e4000517160342d0c0bc0c290e1184e78151205a) (.sum 18 13 0x2416b21200c3c75000145c580d0b430210883c10290e1184e20151b05a)) (.step 43 (.sum 17 14 0x385c341634244d000f8240c5c3208190e0686c904e202a08158f8281424) (.sum 17 16 0x621f130b8682d284860233500158240c5c3206190e1286c904e202a2815958281424))) (.step 36 (.step 26 (.sum 18 18 0x510cac43e51080ac0aa10720848b01180c3cdd000145ca00d084302f0304438610d9184ec0150305a) (.sum 17 13 0x9848ba000304818b850341618190302894904e50291015020b40c14)) (.step 43 (.sum 17 14 0x385c341634244d000f8240c5c3208190e0686c904e202a08158f8281424) (.sum 17 16 0x621f130b8682d284860233500158240c5c3206190e1286c904e202a2815958281424))))) (.step 40 (.step 44 (.sum 19 13 0x7c2e2482d41000162e0143a048186d040f21c0f4365609c6e140282c20c04) (.step 22 (.sum 12 2 0x82c854) (.step 22 (.sum 16 19 0x1402443e2c2e3416142a4046c4000c5c102c441e641064385436904e28502058ac0444143424) (.sum 16 15 0x443e2c2e44164046b4000c5c102c641064385436904e28502058ac047424)))) (.step 22 (.sum 12 2 0x82c854) (.step 22 (.sum 17 16 0x3a0109058d8540c26062e180b3083c240c2208090e02894904eb0285015018084414) (.sum 22 18 0x2090085443e0790b940c1625d0a8540460d90f015408055170c282c25d0a02a40c271040244380f10d94404e97014262054))))) (.step 41 (.step 45 (.sum 21 17 0x54060ca010510f89082c0cc2a0a0230150f01984c0a45c0221d1bd040c8870a744c830270b8148740b432414) (.sum 22 18 0x650082843e0590b80cc2a0a01180a43c0330981445c0210e8de4100e10e02c4365391321b04e0a81484805a13901032414)) (.sum 20 15 0x2c060a43e244160a04602c3c194120545c0243a1d40c1ac103243853c4cac84e3c05219414))) (.step 39 (.step 33 (.step 34 (.sum 18 15 0xb42038118e400391001c121e1083c5c090602c3a2c112f4221d12ba04e0f0101c14) (.step 44 (.step 26 (.sum 20 18 0x2c320541c54046cc4005444030412220420a45c0c418050340443a02c3002844964220944aac04e0b05830414) (.step 41 (.sum 19 18 0x7a010a42e0f85478118f220210420f84c0b170620c0143a7884409040a21b2b04e8c0a41416156021e414) (.sum 22 16 0x51811b2b400519100c2c121bc1082845c099060140340410e80a4308fd08826c4aac0138280520a6160c2c14))) (.sum 25 15 0x3370b855008c16743c4212000aa1100c480840ff45c08c20c01990ea09684433643800f625066d0d9f7609c3bc858))) (.step 40 (.sum 20 17 0x14020241600c2a3a046914003a44000c260545c0243a2241a3a410024385604e1c05005404024140a424) (.step 26 (.step 22 (.sum 18 20 0xf0c83c201d0703416190abb40048108c40819098245c1c0d1702c0f0c0641a190898438901383850530504424) (.step 22 (.sum 20 21 0x1b4321b4203641c0a4164242abd4006a04261c081fc260ac5c360342282c8a41e1b4302b41a144227e438bd04ea50506341415424) (.sum 21 20 0x1221909108090838554162121557d001640847cc081d61304f170900683902c03e140910c07a834384227521c57c13a100a0ed424))) (.sum 19 17 0x1f41641855410020021414084184c15171181a0243a2386015069e21c5604eeb0a019038660a0a424)))) (.sum 20 17 0x14021641600c2a12046124400841200c260545c0243a0441a3a410024380a44a5644c9104e054040a414)))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨P,⟨h4,r⟩⟩,⟨h8,⟨b0,x⟩⟩⟩⟩,⟨⟨⟨V,⟨c7,h⟩⟩,⟨Q,⟨f0,M⟩⟩⟩,⟨⟨h6,⟨y,b7⟩⟩,⟨e7,⟨rowX63,e1⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨f1,B⟩⟩,⟨d6,⟨p,j⟩⟩⟩,⟨⟨e4,⟨a4,L⟩⟩,⟨a9,⟨b2,f9⟩⟩⟩⟩,⟨⟨⟨a2,⟨a0,old62⟩⟩,⟨plusaug29,⟨plusaug30,plusaug37⟩⟩⟩,⟨⟨plusaug55,⟨plusaug80,pluspbc129⟩⟩,⟨pluspbc31,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr)
 (p:0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 3))) (.branch 8 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12)))))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.sub (.var 18) (.var 19)))) (.branch 29 (.leaf (.le (.num 0) (.neg (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13)))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 1)) (.var 5))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 1)) (.var 5)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 20))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.branch 42 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.neg (.var 8)))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 2)) (.num 0))) (.le (.num 0) (.sub (.var 2) (.num 1)))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 5)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.var 12) (.var 3)) (.var 5)))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 1))) (.le (.num 0) (.sub (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 14 (.var 0)) (.mulL 8 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 10 (.var 5))) (.mulL 12 (.var 6))) (.mulL 74 (.var 7))) (.mulL 18 (.var 8))) (.mulL 1 (.var 11))) (.mulL 10 (.var 12))) (.mulL 12 (.var 13))) (.num 0)))))))))
  (.step 38 (.step 37 (.step 44 (.step 39 (.step 51 (.sum 19 15 0x1e813ad2212fc2260831681302a350643c0587cc81299e083243a8d8a8b0162e03305406) (.step 35 (.step 47 (.sum 21 15 0x110d26c09c10442192112981181c8301004c15e0a03b0b80a8784b04a012120210e00e0bc0a402) (.step 48 (.step 45 (.sum 19 17 0xf434308001f050b6170546a0487878128320e3a41078874790e2b22a3c05a740c015019e20b0a426) (.step 24 (.sum 24 21 0x1bc342bf40457e44251cc2203741e15fc2c57e04c15fc2806e46a037436b2903000fc3c01bc3203743e53804a6f845431305a4e185e50a06022606657e416) (.step 24 (.sum 17 19 0xd0d04808c41812166100038282c2e0a35080c10840204a6208310e8c8712454602d05019c82c2426) (.sum 17 16 0x1a1a39062c8001c141617051a84060204a6208310e8c8712454602d05018c82ca426)))) (.sum 20 18 0x2d43464442140466404c804001bc1414c2e0846a0243c0443e3641c5043a5a438804545a05ec00600840622416))) (.step 52 (.sum 23 20 0x1ea8691dc13807a021d24423208442d906007a161d204c0cd85c0791a81a21e00f42a2d00944d1090b421d1ea4383688a82681603d43401e406) (.sum 18 14 0x781181418b10002c6a050f0341c710901410790eab4543c1a42c063d0585426)))) (.sum 23 17 0x3043486e09c0bf0883020f0d841804d8d40410d80a21e00843200187c039038d5e080a043a0968a41410e145e2a006c06)) (.sum 23 15 0xac9108c46110c7c0c360830ac81301923503643c02387c6681290860719a43a03c8a4b8f1522602c032406)) (.step 46 (.sum 19 19 0x31020aa1a3244228844a9078620c3204cbe8003304812350743607864050f8ba071443a4687085151902e0cc16) (.step 39 (.step 43 (.step 44 (.step 36 (.step 52 (.sum 15 8 0x286881390240c2e482090e202c0868) (.step 24 (.sum 12 2 0x83085c) (.step 24 (.sum 19 19 0x450d016020e41e188300b0b3760010048048d40a0c052100143e200949d040a21d22438428a870160503402406) (.sum 19 19 0x450d016020e41e1d8300b0b3760010048048d40a0c016150143e200949d040a21d22438428a870160503402406)))) (.step 50 (.step 24 (.sum 12 2 0x83085c) (.step 24 (.sum 17 18 0x280824421a0c050b0409934002824031a8206044200a08190e928a82056403203018882c1426) (.sum 17 14 0x48844418102649000a0900c6a081805040c8749454102b20190180c5426))) (.step 47 (.step 52 (.sum 15 8 0x2868813861724104870817a0320868) (.step 45 (.step 24 (.sum 12 2 0x83085c) (.step 24 (.sum 19 19 0x390d016020841e05859330000a3502030018542108070251841018874710e0922a0c05a180bc60190503401406) (.sum 19 19 0x390d016020841e058592b0000a3502030058543812812121641018874710e0922a0e05a180bc60190503401406))) (.sum 18 17 0x14344d079dc18e7000246a030f0143e6b041443a090e2045480168405e041908869090188c16))) (.step 45 (.sum 19 17 0xf4343c88479078f02678400058d41d0680a1e0f04a22820790e8f21c2b454640b430178160305426) (.step 24 (.sum 12 2 0x83085c) (.step 24 (.sum 18 19 0x34340b010142219078c4180b0b28c00051a8283029080204a31040c43a190e12454301681406290582426) (.sum 18 15 0x343405088641e3b0626400051a8283008128c410310e8643849150c05a05018c426))))))) (.step 49 (.sum 19 12 0x248317d00016350143c2281c31040f21d2b454280ac78160283102c06) (.sum 18 14 0x2110864182013334000b1a8143c150398424790eab45498160f0620b0194426))) (.step 24 (.sum 12 2 0x83085c) (.step 24 (.sum 14 7 0x184e3010c2c20c2420815a05c) (.sum 14 8 0x6138c043060c2c20c0c2a815a05c)))) (.sum 23 17 0x3043486e09c0bf0883020f0d841804d8d40410d80a21e00843200187c039038d5e080a043a0968a41410e145e2a006c06)))) (.step 43 (.sum 20 17 0x14040241800c2c3a04c914003a44400c280546a0243c2241c3a4100243a564541c05605406024160a426) (.step 44 (.sum 23 21 0x543448680802907829a0c121c2c09a09813511090e14002c2e0288d40290d80421e00543202a8383a104001a1d0284522b08a91aa15a4182c023416) (.step 36 (.step 40 (.step 49 (.sum 22 18 0xd50d0354222e0140d604c829000d644406b0486484806b0501c46a05d0686a4360430f0354326910901ec5275d15019862) (.sum 26 16 0x145d01051742c05521401284404e24120223c6a26590680db43c145d0aab304241de90e83644528e8515145c0561de8161819062)) (.sum 21 14 0x2d0a0b204cc1a002c9110b28245d0480b63509906812879624240ba2960d150b282c16426)) (.step 24 (.sum 18 20 0xf0d03c221d0783418190b3b40048120c40a190a0246a1d0d970300f0c8641c19091843a911503856530584426) (.step 24 (.sum 20 21 0x1b4341b4223641e0a4184242cbd4006a04861c0a1fc280ac6a36436228308a4201b4322b41c144247e43abd454a50566341615426) (.sum 20 20 0xc4340c4221841e2841813c2cc04004c0482740a13c280946a18436180300c4321641c204246c43aa24544e0561e05872426)))))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨P,⟨h4,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨⟨f0,M⟩,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨⟨b9,e1⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,U⟩⟩,⟨⟨b2,f9⟩,⟨a2,G⟩⟩⟩⟩,⟨⟨⟨a0,⟨old62,plusaug30⟩⟩,⟨⟨plusaug37,plusaug55⟩,⟨plusaug75,plusaug80⟩⟩⟩,⟨⟨plusaug90,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr)
 (p:0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12)))))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.var 18))) (.branch 29 (.leaf (.le (.num 0) (.neg (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13)))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 1)) (.var 5))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 1)) (.var 5)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 20))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.branch 42 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.neg (.var 8)))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 2)) (.num 0))) (.le (.num 0) (.sub (.var 2) (.num 1)))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 5)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.var 12) (.var 3)) (.var 5)))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 1))) (.le (.num 0) (.sub (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 14 (.var 0)) (.mulL 8 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 10 (.var 5))) (.mulL 12 (.var 6))) (.mulL 74 (.var 7))) (.mulL 18 (.var 8))) (.mulL 1 (.var 11))) (.mulL 10 (.var 12))) (.mulL 12 (.var 13))) (.num 0)))))))))
  (.step 24 (.step 46 (.step 38 (.sum 19 19 0x31020aa1a3244228844a9078620c3204cbe8003304812350743607864050f8ba061443a5487085151902e0cc16) (.step 43 (.sum 20 18 0x14040141800c2c3c04c914003c44400c280546a014360243c00c322341c3a410564541b85603406024160a426) (.step 36 (.step 49 (.step 40 (.sum 22 19 0x354340d5088b80503581320a4003591101ac121921201ac140711a81741a1a90d810c3c0d50c9a442407b1486a43875d15019862) (.sum 21 14 0x2d0a0b204cc1a002c9110b28245d0480b63509906812879624240ba2960d150b282c16426)) (.sum 23 16 0x15e8082bd0b06e02601bc401b8888d58120296351b441a0428782bd0ab61212035c1014a8a55bf1515e02b32a062)) (.sum 19 17 0x1f418418594100200244140a41850151a91a1b0243c2386415071e21d56454eb0ac19038660b0a426)))) (.sum 12 2 0x83085c)) (.step 38 (.step 46 (.sum 19 19 0x31020aa1a3244228844a9078620c3204cbe8003304812350743607864050f8ba061443a5487085151902e0cc16) (.step 49 (.step 43 (.step 44 (.step 24 (.step 48 (.sum 21 20 0xea1a0530103a8443a41e1b20c0530b2158000846a0a4180090f0a48405e4103021d0e90e1188a814058200300401881080c52416) (.step 47 (.step 45 (.step 39 (.step 36 (.step 35 (.step 37 (.sum 20 14 0x4434ca04e1e4226a04602418110481cc1409c2e0343c2d04a0e424084381005806402) (.sum 19 16 0x28868a107b1a0017048058d4050f0a0252442420820790e9421c2b454640b048180283102c06)) (.sum 19 16 0x50868a108a802304418a2800a41203e350743cf8849690ea821c794548c0b008180783107c06)) (.step 37 (.step 35 (.step 51 (.sum 17 15 0x5c139c8848422320c38130a0900c6a0a1e20128c874745410300418940cc0c06) (.sum 22 18 0x270d2c604e099108834226141182604c1990502242e00f1a80ec3c2f61282d42404d0e0224540461780706205419803c06)) (.sum 20 17 0x41434564426642282046444185604c8b400180480ec6a1043c2504a86424ae43a82438e54541d0620ec06)) (.sum 20 17 0x14434324422841e114183204c854001b04802c6a0143c1404a024241e43a284382b454330600506202c06))) (.sum 22 17 0x2d4349881381e42222906016c1401f0b81446a02d0f00740c379040b443a03d1485a4385491504605606418814406)) (.sum 18 19 0x343409010441e31060242c810000c14070b8146a080c0842031040c43a190e12454301681406310582426)) (.sum 21 18 0xbe868be4425f02645d0005f8282ec2e086350190f00487c7541c5f21d2f90e22e8a8be05ec1030043018b882c19426))) (.sum 15 8 0x2868508920f0c18106090e202c2062)) (.sum 19 12 0x248317d00016350143c2281831040f21d2b454280ac78160283102c06)) (.step 40 (.sum 21 21 0x8f43442221479078528300542c98828210131588000540a23e170291a94086c0443c02a151410c86c8183e4243c21d4790e1588a8ea856) (.step 24 (.sum 14 8 0x9020c2ca140c0a20c2420815a05c) (.sum 14 9 0x24083060c2ca140c0a20c0c2a815a05c)))) (.step 44 (.step 39 (.step 45 (.step 48 (.step 37 (.sum 19 17 0xf434308001f050b6170546a0487878128320e3a41078874790e2b22a3c05a740c015019e20b0a426) (.step 47 (.sum 22 16 0xc90d020c2219107a6740005b1a80743c0470f946c103210e86443854b1513805a1441795006006418816c06) (.sum 19 17 0xf4343c88479078f02678400058d41d0680a1e0f04a22820790e8f21c2b454640b430178160305426))) (.step 47 (.step 36 (.step 35 (.step 37 (.sum 20 14 0x4434ca04e1e4226a04602418110481cc1409c2e0343c2d04a0e424084381005806402) (.step 52 (.sum 17 14 0x2868b04e1a021110a008c342c202628120185c342a5208090e180c44868) (.step 24 (.sum 19 20 0x1c8680b010420f02c2c81800301200a3502030018542108070250c42418820310e8e21c12454300b030180503401406) (.sum 18 19 0xe4340b010841e0b0b3cc0030120146a080c02c2a38129042421040c43a710e1245460160e060281a01406)))) (.sum 23 16 0x2308683c308918023001c408608005781202ba3502f43c04f87d469091a421d00a4524608715211508c02c052c06)) (.step 52 (.sum 23 20 0x31286803d012812210ea41801e8594081308920019704816185c0971a801a1e00f42a05087c4890e98921c2254547840c024418862434025c06) (.step 35 (.step 37 (.sum 21 14 0x26c09c10442192112981181c8301004c16e0a0330b80a8784b04a0121201c178100d20a402) (.step 50 (.sum 23 17 0x284344088841410787520c20404c80280065c12012e3500343c05087c4890e82821c2254541b00c015418943032025c06) (.step 24 (.sum 19 20 0x1c8680b010420f02c2c81800051a8101800c2a108403812862120c41018874710e0922a0c05e180c060190503401406) (.sum 18 19 0xe4340b010841e0b0b3cc00051a820300b0a8e04a410908410310e9c43849150c05e381818064281a01406)))) (.sum 20 14 0x5a046024188140007c6a0343c0841c584245a43a814540105e2d06907c062d4160f426)))) (.sum 21 18 0xbe868be4425f02645d0005f8282ec2e086350190f00487c7541c5f21d2f90e22e8a8be05ec1030043018b882c19426))) (.step 24 (.sum 18 19 0x343409010441e31060242c810000c14070b8146a080c0842031040c43a190e12454301681406310582426) (.sum 17 16 0x1a1a11079c831e400060a070b828d420306208310e8c8712454602d05018882ca426))) (.sum 19 15 0x110d3d82703c221083c6106026350243c0187ccf040821d09452108712f150103104c06)) (.sum 18 14 0x2110864182013334000b1a8143c150318424790eab45498160f0620b0194426)))) (.step 43 (.sum 20 18 0x14040141800c2c3c04c914003c44400c280546a014360243c00c322341c3a410564541b85603406024160a426) (.step 36 (.step 49 (.step 40 (.sum 22 19 0x354340d5088b80503581320a4003591101ac121921201ac140711a81741a1a90d810c3c0d50c9a442407b1486a43875d15019862) (.sum 21 14 0x2d0a0b204cc1a002c9110b28245d0480b63509906812879624240ba2960d150b282c16426)) (.sum 23 16 0x15e8082bd0b06e02601bc401b8888d58120296351b441a0428782bd0ab61212035c1014a8a55bf1515e02b32a062)) (.sum 19 17 0x1f418418594100200244140a41850151a91a1b0243c2386415071e21d56454eb0ac19038660b0a426)))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨r,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨⟨f0,M⟩,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨⟨b9,e1⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,U⟩⟩,⟨⟨b2,f9⟩,⟨a2,G⟩⟩⟩⟩,⟨⟨⟨a0,⟨old62,plusaug30⟩⟩,⟨⟨plusaug37,plusaug55⟩,⟨plusaug75,plusaug80⟩⟩⟩,⟨⟨plusaug90,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 rcases d6 with d6|d6
 ·exact tree70pb_part2 a6 u I w A b5 P h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact tree70pb_part3 a6 u I w A b5 h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part5 {k l s a d o z i b R H T v g e m π₀ yr:ℤ}
 (I:0≤ -i+e)
 (e0:0≤ 1-e)
 (w:0≤ H)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))))) (.branch 13 (.branch 11 (.branch 10 (.leaf R) (.leaf H)) (.branch 12 (.leaf T) (.leaf v))) (.branch 15 (.branch 14 (.leaf g) (.leaf e)) (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf yr))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 14)))) (.branch 2 (.leaf (.le (.num 0) (.sub (.num 1) (.var 14)))) (.leaf (.le (.num 0) (.var 10))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 5 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 15)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 15)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 13))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 11))))) (.branch 12 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 9))) (.var 14)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 14)) (.mulL 4 (.var 15))) (.var 16)))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))) (.mulL 2 (.var 17))))) (.branch 15 (.leaf (.le (.num 0) (.neg (.var 17)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 9)) (.var 11)) (.var 12)))))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 11))) (.mulL 4 (.var 12))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 9) (.num 0)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 9))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 11))) (.mulL 2 (.var 12))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 14 (.var 0)) (.mulL 8 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 10 (.var 5))) (.mulL 12 (.var 6))) (.mulL 74 (.var 7))) (.mulL 18 (.var 8))) (.mulL 1 (.var 10))) (.mulL 10 (.var 11))) (.mulL 12 (.var 12))) (.num 0))))))))
  (.step 22 (.step 24 (.sum 20 16 0x14001f40e00c1800c160543202420054103a4083c41e564289142a1c02c1d030054040240c0a414) (.sum 21 19 0x906802800044120060c0030900182c0bc32022100090880482083c080520f03509808838c0c28a2a150840c0148080240c)) (.step 23 (.sum 14 6 0x9000c18305940280b202e) (.sum 21 14 0x7c81c02c2411a050290c80884021406286041190781484ca9c28a02151180b8058082340c)))
  ⟨⟨⟨⟨I,⟨e0,w⟩⟩,⟨h4,⟨h8,b0⟩⟩⟩,⟨⟨x,⟨V,h⟩⟩,⟨⟨Q,y⟩,⟨b7,rowX63⟩⟩⟩⟩,⟨⟨⟨B,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨old62,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug37,plusaug55⟩,⟨pluspbc8,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (e0:0≤ 1-e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree70pb_part4 a6 u I w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact tree70pb_part5 I e0 w h4 h8 b0 x V h Q y b7 rowX63 B p j e4 f4 a4 old62 plusaug29 plusaug30 plusaug37 plusaug55 pluspbc8 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70pb_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (e0:0≤ 1-e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 rcases p with p|p
 ·exact tree70pb_part1 a6 I w A b5 P h4 r h8 b0 x V c7 h Q f0 M h6 y b7 e7 rowX63 e1 N f1 B d6 p j e4 a4 L a9 b2 f9 a2 a0 old62 plusaug29 plusaug30 plusaug37 plusaug55 plusaug80 pluspbc129 pluspbc31 pluspbc8 bad62
 ·exact tree70pb_part6 a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 plusaug29 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62

set_option maxHeartbeats 140000000 in
private theorem tree70pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (e0:0≤ 1-e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc31:0≤ (T-a+o)-0∨0≤ -2-(T-a+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v:=by
 by_contra! bad62
 rcases rowX63 with rowX63|rowX63
 ·exact tree70pb_part0 a6 I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 b2 f9 a2 G a0 old62 plusaug29 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact tree70pb_part7 a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 plusaug29 plusaug30 plusaug37 plusaug55 plusaug75 plusaug80 plusaug90 pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤14*k-8*s+6*a-12*d+10*o-12*(a%2)+74*i-18*b+1*H-10*T+12*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree70pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

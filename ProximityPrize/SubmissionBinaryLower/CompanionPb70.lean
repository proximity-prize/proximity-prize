import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option linter.all false
set_option Elab.async false
section ProofsCompanionPb70
set_option linter.all false
set_option Elab.async false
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
end ProofsCompanionPb70

section ProofsCompanionHaX70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree70haX_part0 {k l s a d o z i b yy R H T v w g m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusaug14:0≤ 1+o)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf m)))) (.branch 20 (.branch 18 (.leaf xr) (.branch 19 (.leaf yr) (.leaf uu))) (.branch 21 (.leaf zz) (.branch 22 (.leaf rA) (.leaf rE))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 5 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.var 9))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 19)))) (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 20)))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.var 18))) (.le (.num 0) (.var 18)))) (.leaf (.le (.num 0) (.neg (.var 17))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.sub (.var 18) (.var 20))))) (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.branch 31 (.leaf (.le (.num 0) (.var 21))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 21))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 21)))) (.branch 34 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 18)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 2)) (.var 21))))))))) (.branch 45 (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 17)) (.mulL 4 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 17)) (.mulL 4 (.var 21))) (.var 22))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 21))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 4)) (.var 10)) (.var 12)) (.var 17)) (.var 22))) (.le (.num 0) (.sub (.add (.add (.neg (.var 10)) (.var 12)) (.var 17)) (.var 22))))))) (.branch 43 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 17)) (.mulL 4 (.var 21))) (.var 22)))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.mulL 4 (.var 9)) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 20))) (.mulL 4 (.var 21)))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 20))) (.mulL 4 (.var 21)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 21 (.var 0)) (.mulL 13 (.var 1))) (.mulL 6 (.var 2))) (.mulL 11 (.var 3))) (.mulL 24 (.var 4))) (.mulL 13 (.var 5))) (.mulL 7 (.var 6))) (.mulL 70 (.var 7))) (.mulL 36 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 18 (.var 13))) (.mulL 4 (.var 14)))))))) (.branch 48 (.branch 46 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14))))) (.branch 47 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 16 (.var 0)) (.mulL 12 (.var 1))) (.mulL 6 (.var 3))) (.mulL 10 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 63 (.var 7))) (.mulL 10 (.var 8))) (.mulL 16 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 8 (.var 13))) (.mulL 4 (.var 14))) (.num 0)))))))))
  (.step 41 (.step 24 (.step 48 (.step 49 (.step 38 (.step 22 (.step 39 (.step 43 (.sum 25 23 0x3229008d2c09c221c1802a20342d107a2e884c599c4044d22216110102f88cc34b4223b821500c10e137884888045e0bf232117907040888c5dec3c00f62d26870687700ad174030) (.step 40 (.sum 24 23 0xdc4288cc41e3d4426178c1614a444049c042454661b34222fa40801cc0036602c589c120494364424241b80509a0060320464b9a41c14a44606845a0dc41a06e0563d4030) (.sum 19 22 0x11a01034066483cb1098aa2003444188080d0d01a3308422200587f091702806414108b8491781a3204c1c0688c650f21a0d2c030))) (.sum 27 21 0x38ddc0218ce09cf669060195a031bb241e63388803d2d110b8c202074946617c58458ce0130b86016013dc38022082414430d8967a12237a0600c628c908890707492230d20052)) (.step 39 (.step 43 (.sum 25 23 0x3229008d2c09c221c1802a20342d107a2e884c599c4044d22216110102f88cc34b4223b821500c10e137884888045e0bf232117907040888c5dec3c00f62d26870687700ad174030) (.sum 19 23 0x149008a21408c06c483cc9099422000c16368887d0105a1a05c6624844250ba30163c424208289d17822320641c360a591068502b32030)) (.sum 25 21 0x129240218ec2729290601b480cc2441e63b220100b110fd0808504434141233112108891b85d8ec04c7510160b610e03788247514245de22f07a919222e838720052))) (.sum 28 23 0xc19406760c41e4d5442604644160a98444138c40414104660195422084004c8ab44000f69c202a6142402104540041458ac600600f698620710464339741c076e446011a052040645a084041a4d54030)) (.sum 28 21 0x3bc24020bc4c06729941e48ad4260200c160dcc444118b40410f1c661029422184942e77144000b274202738424938f060217506205784642b5c41c05c34460809052038445a48ad030)) (.step 22 (.step 37 (.sum 26 20 0x2a810089d74063a910783fc426154f05855044424390285ecc6602a90882284360ff10908b884a050b1636ed45e7464182005c1c0ff111815405202ad1683fc030) (.sum 21 20 0x912013590791884c0544421a020150d04a8cc43c223620421c0b1188484d84a0ca0a019172e48bdf90602820e015118108b48c030)) (.sum 20 20 0x7240217c068a41e464261f44419c040543412c661a4221542e4602c464240cc140345cb945e9f8602841c1f0520445a46030))) (.step 39 (.sum 27 22 0xd6c201037504e33f9820ef390a0cee20f0dd44401cca82c4c4511030821a0520466131184411b1020cfe6061de74240c4682850211783e723210f141c1f380a4021916abbb20d3bce030) (.step 48 (.sum 25 23 0x226900800a09c9b7c10e2e21445b907802887c7ed41646fa2208290d089e8cc465c22131a04390d00136f818e38424cbb03011a1191d78838014446468029034116b890835c5c030) (.sum 20 23 0x664020104e334108842817c065441e0443e22c16324440143412c66174223340c464242f414b945eb90602841c044462f0520445a8441a88030)))) (.step 48 (.sum 22 17 0x6e4020d70184841e1d70581d4040950d072c66079088d942ed810002a43627510bb5060071192be41c2741481845a) (.step 36 (.sum 20 18 0x2a4020f41010c0616c160e0480543412c66084223542e0f40c074362544215414ab45eab0606e41c250520445a) (.sum 20 17 0x1e4020fc060c41e0fc160140a0e0480543412c66054222342e0743619442ab45eac0606e41c190520445a))))
  ⟨⟨⟨⟨⟨d3,⟨B,b5⟩⟩,⟨I,⟨d0,b0⟩⟩⟩,⟨⟨e4,⟨d5,C⟩⟩,⟨⟨g5,p⟩,⟨a2,E⟩⟩⟩⟩,⟨⟨⟨t,⟨q,L⟩⟩,⟨e5,⟨c0,h⟩⟩⟩,⟨⟨Q,⟨F,c4⟩⟩,⟨⟨d4,c1⟩,⟨y,J⟩⟩⟩⟩⟩,⟨⟨⟨⟨b9,⟨g7,g0⟩⟩,⟨a6,⟨s2,S⟩⟩⟩,⟨⟨V,⟨j3,a3⟩⟩,⟨⟨r,b6⟩,⟨h6,c3⟩⟩⟩⟩,⟨⟨⟨B8,⟨j5,r3⟩⟩,⟨l0,⟨u2,old62⟩⟩⟩,⟨⟨score61,⟨plusaug14,plusaug29⟩⟩,⟨⟨plusaug30,pluspolar62⟩,⟨plusprev,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part1 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf rE))))))
  (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16))))) (.branch 7 (.leaf (.le (.num 0) (.var 3))) (.branch 8 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 17)))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 17 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 9)))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))) (.leaf (.le (.num 0) (.neg (.var 19)))))) (.branch 33 (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15))))) (.branch 34 (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14))))) (.branch 35 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13)))))) (.branch 39 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))))) (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 22)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 23))))) (.branch 43 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 23)))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.mulL 4 (.var 10)))) (.le (.num 0) (.mulL 4 (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6)))))))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 2)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.neg (.num 1)) (.var 16)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 22))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 28) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 32)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23)))))) (.branch 52 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 4)) (.var 10)) (.var 12)) (.var 18)) (.var 23)))) (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 4) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 15)) (.var 22)))))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.neg (.num 16)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.num 12) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22)))))) (.branch 57 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.mulL 4 (.var 9)) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 21))) (.mulL 4 (.var 22))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 32) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 36)) (.var 0)) (.mulL 2 (.var 6)))))))) (.branch 60 (.branch 59 (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 21 (.var 0)) (.mulL 13 (.var 1))) (.mulL 6 (.var 2))) (.mulL 11 (.var 3))) (.mulL 24 (.var 4))) (.mulL 13 (.var 5))) (.mulL 7 (.var 6))) (.mulL 70 (.var 7))) (.mulL 36 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 18 (.var 13))) (.mulL 4 (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14)))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)))))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21)) (.var 18)) (.var 23)))))) (.branch 69 (.branch 68 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))))) (.branch 70 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.branch 71 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 16 (.var 0)) (.mulL 12 (.var 1))) (.mulL 6 (.var 3))) (.mulL 10 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 63 (.var 7))) (.mulL 10 (.var 8))) (.mulL 16 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 8 (.var 13))) (.mulL 4 (.var 14))) (.num 0))))))))))
  (.step 47 (.step 31 (.sum 25 23 0x3229018d2c0bc221c2002a20742d109a2e8868599c5044d22916110302f891c34b42c3b821c00c111937886488047e0bf24511790904088a85dec4c00f63b26870887708e117403e) (.sum 22 23 0x1a04061521795f4189910d8a84263311408641e379148404420812386f42c10d0f00841057d051324322290707047e0d12284e42422719bfc4220871c2a703e)) (.step 45 (.step 29 (.step 64 (.sum 27 21 0x38ddc0618ce0bcf669080195a071bb242663388a03d2d148b8c206074948e17c58598ce0168b8601d013dc4602208341443110967a19237a0800c62915088909074922a0d20466) (.sum 29 22 0x180ec80c125c05e17a76071879109892e08a01ce84520e1be06099cb23845f685892e005a21a981d035490581aa482811694441766219035c7072bb4e8fd416f88076b12120691515029fe8cc0654476)) (.step 64 (.step 43 (.step 48 (.sum 26 21 0x3ce040611b9039afe42630011419684521cd110852048e32d10b180005a398900180003a116111870b85630010ca8f80601cf91b00b6474aa402019e242448a9198034476) (.step 70 (.sum 12 4 0x86088cc4cc22) (.step 31 (.step 21 (.sum 18 22 0x290199426a50d0c450b00a8245213048344207238142c150f2805aa90e13c003b0692432e0180f080e82302466551c2903e) (.step 68 (.sum 25 21 0x4cf40602ea24325d098fe686817e4520b3221078923817e8580a943c4a9a00089d0a03990ac3a5432027a3a44ac20044e11005348a212a1205f91980708ec7f303e) (.sum 17 24 0x102f07038285c14342a280a0a85818148eb02d190e108001c0a0e23130683864306038400a22641187c24122a0d1c07804103e))) (.sum 15 6 0x42f143c80c03198638103e)))) (.sum 29 21 0x5828406094102f086c1038e1fc84c4a08450209e2291f491030426091c0e0e42c4a0802d45919000dde00741940446138542b128210ca054010005b048a55ac212094811505d3c8cc03a8476)) (.step 43 (.step 68 (.sum 29 21 0x5828406094102f02b11038e1fc84c4a084500e0e22905bb10484a40884213048e0707216250401684a088501940446117ec2b40a811f9046c100250408802d82452ad610905d3c8cc03a8476) (.step 21 (.sum 17 20 0x8203081792830340e521321141405484521206052386859005ab01d021598864a47e30402422448a88466) (.step 65 (.sum 12 2 0xc7e882) (.step 65 (.sum 19 22 0x152030105e8b8303d0388213284501905455148ea060548e0b85910168621c6e03a78864b8201904152089148a831198323819402) (.step 65 (.sum 30 22 0x9eff90180cda05e6cdb909833684504d65114832a641208f81108388048e26b290b066d005a5c3500e80f5a4461f9d2158b86a43201049071e18c47e214082088502089034c1228c0f2424509b919809a4476) (.sum 19 22 0x152030105e1e81c4109942280c82a168a47503052210548e0b85910168621c7803a78864c91f9704045882a411231198323819402)))))) (.sum 30 21 0x218840606e281783ef040e261d909804fa42e1b8a114022ac4523dad1030437048e37140168afb003a18e5215819404441b8a10ca402047eaff782000bf048a5fce10902ca0454046591980b48476)))) (.step 50 (.step 44 (.sum 27 22 0xa4b20300ff05e374d8304c710381fe22015b242607f889c262307a477a090b53c8e02538586e9b05026a22203fc43258450b0292c190111e3a679b47e87698481fe11501a9233014d476) (.step 31 (.step 68 (.step 61 (.sum 22 25 0x27742674d0d0134500471286448e10b0b06905a1990e1464100cd02831c287490693bc324a41901f46c0491d32707a1992103188835d22a27c242911508f422bd1009d303e) (.step 61 (.sum 20 22 0x48406204260f44a0640c1048e0842c4005a4641001c16074282241a1043215058300641046c8007a0847e068880848aa24242045440422) (.sum 23 22 0x3552130a64089868680c303092a4704bc2c04e870b6f04069a1431d43203c0b083819034e3a3fb07aa348fc09d2106984419648a73b8485dd150382334c303e))) (.step 29 (.sum 27 22 0x1ac1203665a42687268682a2303075ba47117dc2c02be87077270408a801d054c4285b12834cebd0c92130320579c7497dc8fc057d2107f204411ce48a564384849ed150826233439303e) (.step 65 (.sum 12 2 0xc7e882) (.step 65 (.sum 22 23 0x2fc4060c703b9e426cc50d0a64504b90303b48e2b30b1fa05a2c50e0ca03a8d10c9c60642a11b004c741850718e0822c52103048a1570906d454d1908b3103e) (.step 65 (.sum 24 21 0x1ab40608744043a42608840c11d48e15742ca1841078303a54c41a487c3234405843a06405747421647e44408244408924348a469c2418c4542ae466087422) (.sum 22 23 0x2fc4060c70386d4262991412e40c0ed238acc2c7e8168b1438fec0ea34432718190a846c0131d06141c6391fb310822c5213310890c122855c241b515346422)))))) (.sum 26 21 0x13c740672f10d879e4404ef109866741e063112841248e19cb0b221c4101ba9069290c323046161483064010d1d00c74841c55229ae0c241e79150c1e4669485089d8303e))) (.step 31 (.step 64 (.step 29 (.sum 27 22 0x134ea03060c40e749984c83d70d040aa0f06a6c521b0481832af23857821608de05aa37c8004ea20e80dc6221c86c32046f8d9a258200255a453257c2408de8a80a751d846f21120f583e) (.step 43 (.step 68 (.sum 25 21 0x4cf40602ea24325d098fe686817e4520b3221078923817e8580a943c4a9a00089d0a03990ac3a5432027a3a44ac20044e11005348a212a1205f91980708ec7f303e) (.step 52 (.sum 23 24 0x80080cce90603020708e4342088a06c11482320605044205c91c3610b12202d1bc438604074186158e421900647413c8387302019d0448124245208443791c0d803408e03e) (.step 70 (.sum 24 21 0xd874060a344874042660245212444218648e30142c73805a5e940051b03a0b94461c985628dc321ce46cd1708000448ac5308c6f9c2443446603d476738422) (.step 48 (.step 67 (.step 60 (.sum 28 19 0xb75c4060f3b40e70ee42601ef41e585c452401a40403524420c4948e2c2e42c155e42843198560060444091c41c401a0787a1a080924c0861e50424585c46602a8476) (.step 60 (.sum 28 18 0x9d94406131940e6b8a426066341e4a4c452047e442109f48e252642c155e42838d885602044440b9241c401a078a22e080413408638184244a4c4660398476) (.step 60 (.sum 21 24 0xeb2034b10385884cf4452992020911082491c7a42c8702d1c90e2ac0745685655a19368180f48d9320781e0401c9212b410d320890f2450b5090108cd0e422) (.step 46 (.sum 16 11 0x840624264452242c2856605c8060246c408624666402) (.sum 22 24 0x91901b14c18ad50994f434079139234523f90305cc8e2150b29f4105500e95e432c52171920601751b03ec1cc521e39d080078230c8424065150ad4660511d94f03e))))) (.step 67 (.sum 23 22 0x28e203005448a0e84ccbd0d020a2828e45212291c3c90b02f82d3f140044c074bff0c91c0300b646c0788e9694200da0430bbc241548a84b919870a1132f03e) (.sum 25 22 0x216080c3534481fb6074a750996ce868a0245211aa470ca70b02f20b463f03a55561926dc1805988d805dc74727840305c2182389147bf4241d7a2a0e1d1982f2844b6703e))) (.step 49 (.sum 17 17 0x24181431030b8481024340a06090f080b444382a084018020c8447c1044891c020d0203e) (.step 55 (.step 53 (.sum 18 22 0xb9018906e1f03b1426d50d144505d148ec0c0b238942c7016924382b000203a790c9246c3c1a8cc1c642005454c908b503e) (.sum 18 22 0xb90187c0ec509b54345114174523b0302c8e250b1c05a490e0ac00080e9e432491b0c06a330719080151532422251c3503e)) (.step 67 (.sum 20 21 0xae4064f862a006e54436b140e30440364260c44e574520648e25c2cd84008403a484324b46c1e41c3c0809c0860c4547842276470) (.step 67 (.sum 18 22 0xb901b1426b10d0b4505d1487c120b238942c7016894382b000b03a790c83060251b0cc1c642009484582185454c908ac03e) (.step 57 (.step 60 (.sum 18 24 0xd01810721d098245229010148e24168743821000803a051185432e4180241c281e0808019210a089150902454171988422031c0b868) (.step 60 (.sum 21 21 0xba0620e2101711209c84c0c42e46a090d91084e91cbd4002b2140221580a8340c432300304701e1341001a08912245301090308a818068) (.step 60 (.sum 21 24 0xd2030ee1c87681c1643406a291f90100891c02c2c4602d1710e08407430432b8030051070fc0f028080102420a0218fc11208454282110791c0360d01603e) (.sum 12 4 0xc18878886c02)))) (.sum 20 21 0xae4064f872a006e544361540e30440364260c44e574529c4120648e25c2cd84008403a484324b46c1e41c3c0800c4547842276470)))))))))) (.sum 23 20 0x23080c0bb039492131a24341308a46750303124702ac2c81280057c0e84042b1a24320298e8ed0200042450b7c240868a815519805a3b1a203e))) (.step 29 (.step 44 (.sum 26 20 0x2a810189d740e3a910983fc434154f07855045224390485ecc8e02a90b02284440ff10c88b8858050b1d36ed47e7464202005c240ff115015446602ad1d83fc03e) (.sum 21 20 0x91203359099188680341e02a291190300a8842548e21e161b10410e0748c43226c2c071072e48fdf608028212015150108ec8c03e)) (.step 43 (.step 68 (.sum 19 21 0x184060981cd9099121a074520282415108424703c2c118501a1588a1901c7404839411f9b840088881d8481d1980a3b2203e) (.step 60 (.sum 21 21 0x1c44063fa0c449099888a42141226a020791086091c6242ccc01d0d215998864094740620e1341e3c08fd2f0806604495d091888cc06476) (.step 60 (.sum 25 20 0xd0a2030e750625b484c05241e6b722907890481d88842b648e35ba164ec00e8ac30ac9d843231d83c5e711f84701009d80890702451bc1091adc8cc090476) (.step 60 (.sum 18 24 0xb10193c0e15098645045149b412a501054420d2388c2c681689438e00e9c432211b00c74250729078791fb9080252129089070926422) (.step 65 (.sum 12 2 0xc7e882) (.step 65 (.step 48 (.sum 23 22 0x17d203098c0e70e84c7310d0ad2290b5c0c0468841d723856a1600f4383980747310c8f603007b46c0af838f862024b84100f4841f48483411980ca3b1cc03e) (.step 49 (.sum 18 22 0x9018e4182418834262d0d0445005148840c03239405a490e10c10190cbc0600b0713c7c14208e08905150a422251c0b03e) (.step 55 (.sum 18 23 0x2e406c5060406e1f03844345114174523b0302c8e250b1c05a490e3303a790c9246c33070a8806420b1089151532422151c0403e) (.sum 19 23 0xd90198e0c21062880dca90d86220184263089c6d1480e470c42c42074490c8c23607c1c8d0f156200784115088068a8790897a3846c02)))) (.step 65 (.sum 22 22 0xd7101aeb4262f50d00641e6b91484a48e3350b15f03a2b2159184320e10705e078b911f8900802e42085b0892810901445466919810476179008bd03e) (.sum 12 4 0xc10878882c02)))))))) (.sum 21 20 0xa2030290605e81cd64264621a00d078148a49e40c12a472080e8148284385646219071072e48fde208028212029150108ec8c03e)))) (.step 64 (.sum 25 23 0x226901800a0bc9b7c18e2e21b45b909802889c7ed41e46fa29082910889e91c465c2c131a08390d00136f828e38432cbb04011a1229d7884801445446823303411db890845c5c03e) (.sum 20 23 0x664060105e334188843617c0e544260444e22c1e324520144212c8e1742c33414464322f41cb947eb908028424044542f46604476844228803e))))))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨b1,B⟩⟩,⟨⟨N,d8⟩,⟨b5,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨b0,e4⟩,⟨d5,C⟩⟩,⟨⟨g5,p⟩,⟨a2,⟨E,t⟩⟩⟩⟩⟩,⟨⟨⟨⟨q,L⟩,⟨e5,W⟩⟩,⟨⟨c0,M⟩,⟨c2,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨F,c4⟩,⟨d4,c1⟩⟩,⟨⟨y,J⟩,⟨b9,⟨g7,g0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨G,a6⟩,⟨s2,S⟩⟩,⟨⟨V,a3⟩,⟨r,⟨g4,h6⟩⟩⟩⟩,⟨⟨⟨c3,j4⟩,⟨B8,j5⟩⟩,⟨⟨C8,k1⟩,⟨r3,⟨w6,n9⟩⟩⟩⟩⟩,⟨⟨⟨⟨l0,D4⟩,⟨u2,C6⟩⟩,⟨⟨old62,score61⟩,⟨plusadv12,⟨plusaug0,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug29,plusaug30⟩,⟨plusboost63,plush1⟩⟩,⟨⟨plusparA,pluspolar62⟩,⟨plusprev,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part2 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf rE))))))
  (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16))))) (.branch 7 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 11 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))) (.leaf (.le (.num 0) (.neg (.var 19))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))) (.branch 34 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))))))))) (.branch 52 (.branch 43 (.branch 39 (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 22)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 23))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 23)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.mulL 4 (.var 10)))) (.le (.num 0) (.mulL 4 (.var 10))))))) (.branch 41 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 2)) (.var 22)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.neg (.num 1)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23)))))))) (.branch 47 (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23)))))) (.branch 46 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 4)) (.var 10)) (.var 12)) (.var 18)) (.var 23)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))))) (.branch 49 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 4) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 15)) (.var 22))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 8) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 12)) (.var 9)) (.var 15)) (.var 22))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.neg (.num 16)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.num 12) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 21))) (.mulL 4 (.var 22)))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 21))) (.mulL 4 (.var 22))))))))))) (.branch 61 (.branch 56 (.branch 54 (.branch 53 (.leaf (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.var 10)) (.var 12)) (.mulL 4 (.var 15))) (.mulL 2 (.var 21))) (.mulL 4 (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 21 (.var 0)) (.mulL 13 (.var 1))) (.mulL 6 (.var 2))) (.mulL 11 (.var 3))) (.mulL 24 (.var 4))) (.mulL 13 (.var 5))) (.mulL 7 (.var 6))) (.mulL 70 (.var 7))) (.mulL 36 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 18 (.var 13))) (.mulL 4 (.var 14)))))) (.branch 55 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)))))))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5))) (.num 8))) (.le (.num 0) (.sub (.num 6) (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5))))))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))) (.branch 59 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 60 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))))) (.branch 65 (.branch 63 (.branch 62 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.mulL 2 (.var 10))))) (.le (.num 0) (.sub (.add (.var 4) (.mulL 2 (.var 10))) (.num 0)))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 7)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 6)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21)) (.var 18)) (.var 23)))))) (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))))) (.branch 68 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.branch 69 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 16 (.var 0)) (.mulL 12 (.var 1))) (.mulL 6 (.var 3))) (.mulL 10 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 63 (.var 7))) (.mulL 10 (.var 8))) (.mulL 16 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 8 (.var 13))) (.mulL 4 (.var 14))) (.num 0))))))))))
  (.step 28 (.step 26 (.step 43 (.step 60 (.sum 24 23 0xdc4308cc4223d442e178c1c14a448049c0c24548a1b34282fa41001cc00366034589c1804943e44242c1b80569a0078320486b9a42014a44a06846c0dc41e06e4683d4038) (.step 39 (.sum 25 22 0x7f880c1544301ff207152908815485c2dac1c0ff224100104854f91410a43e0aa2160f821385500ac0acc6ac3ba3b33d41e1dbf8401fe44a01fa3605510781548d00aa038) (.sum 23 23 0x14610182821831442247885c02f0703c2240d940c1099144290a146a082140344c88585561385002b02cc6aa5a8edc741e065e1007844a00e8d81410781423423c038))) (.sum 19 22 0x11a030340e64844b10b8aa2303448188180d0f01a4508428200687f0b1702b0641a108e4491d81a4304c20068946510a1a0f2c038)) (.step 38 (.step 43 (.sum 26 22 0x4211018de04300075038e9e42209fd0708ea448051d2283964283a680d028984c20b10b20b005601a11a82b241a2c191d827848001c12181e042006f91284b445a416107882c468) (.step 66 (.sum 18 20 0x25018740eb908a842e5d118643c0d228943627090604c3f0b2205631069a47626210148607080b442e507a8038) (.step 60 (.step 55 (.sum 22 23 0x1054160d90889c446165070364482d50101848a00d0a00a4006900d00384c3a90b23c056195068b506e1801e1ba085091218364200c11280645a68110ad841e) (.step 55 (.sum 21 21 0xa4060b60b09508898838054480a20904b228820683184c01e1f08d0b20e0ac4e41a480372c81e14d10a4b42002a2541d108088d90741e) (.step 55 (.step 42 (.sum 17 25 0x17406302a2d03aa845142e3a23411216808248a3214190c8480120349e160506960dc807832402c214690c4c2022254510be83d1038) (.step 68 (.sum 12 4 0x856888c42c1e) (.step 19 (.sum 17 22 0x1c80c30541a074b08a185c24445813151205818243c0a450b0a108647c003c1a030618858a056503c2120041110838) (.step 40 (.sum 19 23 0x44150b2070ec22058541b0b842230b826118240b22a00280643243800c20d0560c1e42c2e0dc641e062402288554110151281a3406838) (.sum 18 24 0xb9019640e8b089ac2e2111974483b0102c8a250a1c050190c99400720d1e42c19180cc1a3a1b9907831200e8851512b241e0d1a1a838))))) (.step 56 (.sum 19 22 0x62034d4228e85c61118820e0144806808150f01a451441005098910b3202b1f41a3a0dc801c0f03c03085028953110be20f47038) (.step 56 (.sum 21 22 0x1480c3bc220b6171310700a89014412096450aa0d06309803c3e11a1641c1589c834900705903c240214968400544a83a210111b20e83c16838) (.step 56 (.step 68 (.sum 12 4 0x856888c42c1e) (.step 42 (.step 47 (.sum 19 23 0x131018202a0cc160f81cb1088f217264484a8180b22886141443201800640d0f2161005e19834321c0c83c144800a8942516866011e038) (.sum 18 22 0xb901890541f03b1422b10b8b4465d120ec0c0b2289428250c8ac002c0d1e42c0c178cc1a641e0948015129c442c907ac038)) (.step 19 (.sum 17 22 0x1c80c30541a074b08a185c24445813151205818243c0a450b0a108647c003c1a030618858a056503c2120041110838) (.step 40 (.sum 18 23 0x80540d038f422050a8d42e09118582623030148a88140643239000903419060c42c061c0a07819200408578220244a33008d038) (.step 50 (.step 47 (.sum 13 3 0x21930bcc68) (.step 65 (.step 46 (.sum 18 22 0xb90187c0ec508ac42e2d11924483b030543c0b22894287014094322b0010034790b0305e33069907825203241e24172c038) (.step 44 (.sum 17 24 0xb20307058681d34228a17091191818148a261428140c8643400281a310b160b034602a0d061c140f0648012253907838051038) (.step 51 (.step 62 (.step 41 (.sum 14 19 0x2406305906650b944830a1436414243261494604178c1a41f088222150887009038) (.step 63 (.sum 19 23 0x1e9019aa0b270660981c910b862233a4480687807228ea14400509c864490b1d23011c1a818e83c1e0a03e4407e39104d4214520f24038) (.sum 17 23 0x79058e860443a26110f0a9881014447a060322b9820b034321678148c0b0d05e160d781b8a0f1a87e0a252907878d0705c))) (.step 49 (.sum 19 24 0x882c810c01e0724c22078543f0b8a2231f40c059140c14162002783408814790b0102c0406e320f0641f068310544a9683c411a0382e0f838) (.sum 18 24 0xf90191c1660198640e7108b042e41119b4487b030443c09228dc28381430432610b1b46029068a870501e070850822120622b00b0038))) (.step 62 (.sum 18 22 0xf101830661f03b4c22b30b8144665120b40c150f02c8a330a23050350c8f834790b064604106990781c1f13480ad07ac838) (.sum 18 22 0x590183066190c07c0ead08a342e51118644853030543c0b228342840141cc00640d1e42c191806c1a641e0c07cf907a3038))))) (.step 65 (.sum 17 24 0xb2031305a6845142e1223251204878148a261428140c8643400381a310b068c0541a1837061c140f064805c413907898051038) (.sum 12 4 0xc1686e882c02)))) (.sum 19 24 0xb480c0d05820320dc0eae844fd0b922241fc0c12878132289214300500c86443001681a3642c2d8340c1c1683c244809c83c2d1a01a013f038)))))) (.step 42 (.step 51 (.sum 22 23 0x1b5406300150600660b503a064228b10b8d3446301120a440c0e90f01d48a1810a0c04321340d13cc2c1c81585241a3381e01548607f0811f44281507a2c038) (.sum 20 23 0x1e40604054150662a430614224142e24446064480943c04c8a0342808c1024c002b0343642c16c1a1606e160702d0780245a40442b241e41038)) (.step 19 (.sum 19 24 0x5080c681501e0b0e43ae58459b0b872225902610890310f032450442844864ff0014c1a0ec18908596815890370e870780f0892001e0166838) (.step 40 (.step 68 (.sum 12 4 0x856888c42c1e) (.step 44 (.sum 16 24 0xf4061054340e4c220c2e44460826540c248a2c2880506432a40018343440342c9058e07864800885f420444a14020838) (.sum 15 11 0x41506150c08104d01406081c0a283041604374088))) (.sum 20 23 0x1e4062a430614224142e20446064480943c04c8a034284405008c1024c002b0343642c0246016c1a1606e160702d07804480b241e1746841038)))))))))) (.step 61 (.sum 12 2 0xc7687a) (.step 61 (.step 42 (.sum 18 22 0xb901890541f03b1422a50b8e4465d120ec0c0b2289428190c8e034790b0cc1a2a1e1907a19200544a0d1696442c907a9038) (.step 19 (.sum 18 21 0x24406181507c0e050eaec22a70b814446409924481d0302c8a1b0a13432360d1e42c5c1592078641e934801512a9838) (.step 40 (.sum 19 23 0xa9018682a0f40eab845170b882230c8261689075030521e0548a0b850b014062193283478858b81e1903d184801910a191a0ca0145838) (.step 47 (.sum 18 21 0x2e4061f03b14228d0b824465d120ec0c0b2289428701414034790b0605e33068a878641e924801512b241e251a23038) (.step 63 (.sum 16 22 0xa4061c0ea422942e244644482c0c143c0c8a2428605024323034642c24602c1a1878507a107e2480a41e9038) (.sum 16 18 0x24061c0e8422742e44466c0c143c0c8a20505034642c605e2c1a7878507a907ea41e7038)))))) (.step 61 (.sum 19 20 0x880c3905812110844620838091201a090148a2c0682e13062164c0562a834851d0523b2007a5c10a0912a22215441e) (.step 19 (.sum 16 22 0x84061c0e1422144630264448240c0c8a1c283432b034642c3056141a54763078887a34808885144a2442441e) (.sum 18 23 0x204061f038742225118382641120ec0c0b2285c281d0cb7034790b01056170699476461e2687a2d202a08515129641e091a07402)))))))) (.sum 19 23 0x510188218464225085c811180a0e1644856818152283214014105c0682a13182160241a248ec2121862100a44a188b541078423428038))) (.sum 26 23 0xbd84062e9705a28643048810886dc4462221070d39448038d03034f48a13970a02ff4102e9705114342c0a05068d9e4761379218b494200db91289cb45a01991b303e41e06dd1a1f18038))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨b1,B⟩⟩,⟨⟨N,d8⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,C⟩⟩,⟨⟨g5,p⟩,⟨a2,⟨t,q⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨W,c0⟩⟩,⟨⟨M,h⟩,⟨Q,⟨F,c4⟩⟩⟩⟩,⟨⟨⟨d4,c1⟩,⟨y,J⟩⟩,⟨⟨b9,g7⟩,⟨g0,⟨s2,S⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨V,a3⟩,⟨r,g4⟩⟩,⟨⟨h6,c3⟩,⟨j4,B8⟩⟩⟩,⟨⟨⟨j5,k1⟩,⟨r3,w6⟩⟩,⟨⟨n9,l0⟩,⟨q1,⟨D4,E7⟩⟩⟩⟩⟩,⟨⟨⟨⟨u2,old62⟩,⟨score61,plusadv12⟩⟩,⟨⟨plusadv34,plusaug14⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusboost63,pluscut0⟩,⟨pluscut6,plush1⟩⟩,⟨⟨plusparA,pluspolar62⟩,⟨plusprev,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part3 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 rcases u2 with u2|u2
 ·exact tree70haX_part1 d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 D4 u2 C6 old62 score61 plusadv12 plusaug0 plusaug26 plusaug29 plusaug30 plusboost63 plush1 plusparA pluspolar62 plusprev plusred bad62
 ·exact tree70haX_part2 d3 x b1 B N d8 b5 I d0 b0 e4 C g5 p a2 t q L e5 W c0 M h Q F c4 d4 c1 y J b9 g7 g0 s2 S V a3 r g4 h6 c3 j4 B8 j5 k1 r3 w6 n9 l0 q1 D4 E7 u2 old62 score61 plusadv12 plusadv34 plusaug14 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut6 plush1 plusparA pluspolar62 plusprev plusred bad62

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part4 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (c1:0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf rE))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16))))) (.branch 6 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 10 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 15))) (.branch 17 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21))))) (.branch 29 (.leaf (.le (.num 0) (.neg (.var 19)))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21)))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.branch 32 (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.leaf (.le (.num 0) (.var 22)))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 22))))) (.branch 40 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 23)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.mulL 4 (.var 10)))) (.le (.num 0) (.mulL 4 (.var 10)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 2)) (.var 22))))))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 22)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))) (.leaf (.le (.num 0) (.sub (.add (.add (.neg (.var 10)) (.var 12)) (.var 18)) (.var 23)))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 21 (.var 0)) (.mulL 13 (.var 1))) (.mulL 6 (.var 2))) (.mulL 11 (.var 3))) (.mulL 24 (.var 4))) (.mulL 13 (.var 5))) (.mulL 7 (.var 6))) (.mulL 70 (.var 7))) (.mulL 36 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 18 (.var 13))) (.mulL 4 (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14)))))))) (.branch 57 (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))) (.branch 56 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))))) (.branch 59 (.branch 58 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21)) (.var 18)) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 16 (.var 0)) (.mulL 12 (.var 1))) (.mulL 6 (.var 3))) (.mulL 10 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 63 (.var 7))) (.mulL 10 (.var 8))) (.mulL 16 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 8 (.var 13))) (.mulL 4 (.var 14))) (.num 0)))))))))
  (.step 42 (.step 47 (.step 43 (.sum 23 18 0x79202125c0c1cc8480b70b08f60e04c4461be8202d71e088a1c07a4422510ac2d81780aa333c346cbaa8444451482da30006468) (.step 55 (.sum 20 19 0xdc4042140c0a4241f40a194782842a324387843655400284420c85401418024408205ea606e78472dc4223245228460) (.step 56 (.sum 12 2 0xc6c870) (.step 56 (.sum 24 19 0x79640417140c028c241f040a12fc7814042a1d94384acc3611c442062c4045905e0054666ee06e8de0704acc72a0f4221d945222cc6000fc68) (.step 56 (.sum 25 20 0xb020f02d90b02d08f05224380eda1701810da34c81c095c14234e1303d41511f00ac08246670823671d81b994e0e00604720ff21105b11483988c000c468) (.sum 21 20 0xd920214f030f481445478236151f50e22486c2042631221428178058cc0141af72365d01b8c00e112472fde111f51490a8c001468)))))) (.step 55 (.step 29 (.step 49 (.step 46 (.sum 24 20 0xc042c29c4321c741c04d4461af4784f643806d42ed3e400184c14081c26098440fb005c047466d3e06eb6b42218045256c46002a4683ec06229c03a) (.sum 21 23 0x6190109d818c84323722818f028aa87c2ac781ba152810e2a886ce3c0018a200510c1180b841c1aa38375511cbd48451d460b42245a10806e0c4c803a)) (.step 44 (.step 59 (.step 20 (.sum 25 22 0x7c8882164241152163bc11321c00503ca41011523c778016034c86d53c40029360a06df0987948301fa44011521845c81b834c8e4bee076a10a11115114847c8c03bc062) (.sum 28 24 0x81844420f242c1d9e4323c6844c2cb802817d441c0a964782e5a43878d00580efa40059704080ee842610f58542b34418077a44002384302cb805e52d006eb62407656e8422152c45232ca4600f1a0621d9e03a)) (.step 20 (.sum 20 23 0xc4042441e0c4240442c680280e450114100b478d8058384365f4000dc1404c26104422d4180b4304e06e38472d807650422164520a46036062) (.sum 20 25 0xb40c1a42c18406144321f8280b40a064781c438d8058224363b4003f4080ac260744236418024302805e2e06e22472d8076234220c45220460360621403a))) (.sum 25 23 0x2b490100ab818e74432120e0e0ff1140b6a8144b543e12d63c07f90a9720871a0405885221b09691002e486068146403420d28541ba1488e4230474d662114ca5183408840e7403a))) (.sum 30 21 0x115c44340b1590b0979c41c17a491e18a76438d16610004c72c14065ef098064e0540a5c910007dd43007171198327041ad7b401b82bc04728a8e108858ac452211b1180057846850611081418403a)) (.step 29 (.step 20 (.sum 18 20 0x9030442c810c94028190404478990e204362b0503c26090604440050c2046c981ba0472a10888452a1182003a) (.step 53 (.sum 12 3 0x86a86ec02) (.step 53 (.sum 24 22 0x2f44423142c8584063b443219a82819641c057478379438027c14096426147418038c3042c05e67b06a33746cec406e0dcc2203645246246000f4683354023b403a) (.sum 18 21 0x840c110b20432140a0440a111e26438810d85c140f0984440050c0206a811b2606e811ca84222114a84602900a003a)))) (.sum 23 22 0x13060b1aa4340cf8585610183620e094c100e38f08ed0e016a170864141ef84c2b017861e0d46f46ccb70dc0511c8782110234521c68c00611a0df2101be03a)))) (.step 45 (.step 29 (.sum 24 23 0x27a05a3fe42402242c1d840680c43214e41c22640a07c43e0604782204382104360c040e0bb85431843005e41a2104720f04741684220444524ce4609e84489e842080c03a) (.sum 25 23 0x59c16851f82c62a43400861609450188d689828941c0b4a05059d0f81888f01524380c42070a3f0482050a806a44013e61806d51d0d678440214520c423004c512206284062a03a)) (.step 55 (.step 29 (.sum 22 20 0xc90b0284320bf0702d446383028324780f10e0284360a5038d4c0016815005c1802d100284301d81b8284728c1088644522311802803a) (.sum 22 19 0x664340d30b065c1c083118bdc0a1131e0694380df039c6400138150134400cd0c01046660c1ba334221a5148694601990806603a)) (.sum 26 22 0x1181683d640c04610f013642c01e101811844a0439070a1840a0dc11e04ba43612a21501ca44004610c003c44e04a1069ecc46c9f381b84ba4725f010882304521b81180096468))))
  ⟨⟨⟨⟨⟨d3,⟨x,B⟩⟩,⟨⟨N,d8⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨E,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨W,c0⟩⟩⟩,⟨⟨⟨M,c2⟩,⟨h,Q⟩⟩,⟨⟨F,c4⟩,⟨c1,y⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨b9,g7⟩⟩,⟨⟨g0,G⟩,⟨a6,s2⟩⟩⟩,⟨⟨⟨S,V⟩,⟨j3,a3⟩⟩,⟨⟨r,g4⟩,⟨h6,c3⟩⟩⟩⟩,⟨⟨⟨⟨B8,j5⟩,⟨k1,r3⟩⟩,⟨⟨w6,l0⟩,⟨old62,score61⟩⟩⟩,⟨⟨⟨plusaug0,plusaug29⟩,⟨plusaug30,plusboost63⟩⟩,⟨⟨plush1,plusprev⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part5 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 rcases r3 with r3|r3
 ·exact tree70haX_part3 d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 plusadv12 plusadv34 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut6 plush1 plusparA pluspolar62 plusprev plusred bad62
 ·exact tree70haX_part4 d3 x B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 h6 c3 B8 j5 k1 r3 w6 l0 old62 score61 plusaug0 plusaug29 plusaug30 plusboost63 plush1 plusprev plusred bad62

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part6 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 rcases c1 with c1|c1
 ·exact tree70haX_part0 d3 B b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 c0 h Q F c4 d4 c1 y J b9 g7 g0 a6 s2 S V j3 a3 r b6 h6 c3 B8 j5 r3 l0 u2 old62 score61 plusaug14 plusaug29 plusaug30 pluspolar62 plusprev bad62
 ·exact tree70haX_part5 d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 plusadv12 plusadv34 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut6 plush1 plusparA pluspolar62 plusprev plusred bad62

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part7 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (r6:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (A0:0≤ 56-k+2*z∨0≤ -60+k-2*z)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf rE))))))
  (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17))))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 15 (.leaf (.le (.num 0) (.var 15))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14)))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))))))))) (.branch 53 (.branch 44 (.branch 39 (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 22))))) (.branch 38 (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 22)))) (.leaf (.le (.num 0) (.var 23))))) (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 23))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.mulL 4 (.var 10)))) (.le (.num 0) (.mulL 4 (.var 10))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6)))))))))) (.branch 48 (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 2)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.neg (.num 1)) (.var 16)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 4)) (.var 10)) (.var 12)) (.var 18)) (.var 23))) (.le (.num 0) (.sub (.add (.add (.neg (.var 10)) (.var 12)) (.var 18)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 4) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 15)) (.var 22)))))) (.branch 51 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23)))) (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 8) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 12)) (.var 9)) (.var 15)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 8) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 12)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.mulL 4 (.var 22))) (.var 23)))))))))) (.branch 62 (.branch 57 (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 56) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.add (.neg (.num 60)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.neg (.num 16)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.num 12) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22)))))) (.branch 56 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 32) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 36)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 21 (.var 0)) (.mulL 13 (.var 1))) (.mulL 6 (.var 2))) (.mulL 11 (.var 3))) (.mulL 24 (.var 4))) (.mulL 13 (.var 5))) (.mulL 7 (.var 6))) (.mulL 70 (.var 7))) (.mulL 36 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 18 (.var 13))) (.mulL 4 (.var 14))))))) (.branch 59 (.branch 58 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7))))))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 66 (.branch 64 (.branch 63 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 65 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21)) (.var 18)) (.var 23)))))) (.branch 68 (.branch 67 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))))) (.branch 69 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.branch 70 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 16 (.var 0)) (.mulL 12 (.var 1))) (.mulL 6 (.var 3))) (.mulL 10 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 63 (.var 7))) (.mulL 10 (.var 8))) (.mulL 16 (.var 9))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 12))) (.mulL 8 (.var 13))) (.mulL 4 (.var 14))) (.num 0))))))))))
  (.step 41 (.step 28 (.step 63 (.sum 24 21 0xa2e40402d44410e43c3cc42210e44821941a1d8c4e0594461e648c21c42847b8384bf40015144219505210e42e043c64bd907e063488d0342021c450036472) (.step 69 (.sum 24 20 0x3be4042e642208644e16141017348c0c042818003813cc12069c2404e44209e85207941604a44004342ed4e47cc3507e57808a76242008645004c472) (.sum 25 22 0x147d8080cf4442912111c2112016283403cc46148a4607090a0a8c070151c1203861201371082a30a40a6c40070a170709192a1e8f8fc907e3840453f410803848a006c472))) (.step 48 (.step 27 (.sum 28 21 0x97f640417d043c3e5e42217d044802ee41a320a44e034f44608464100c0048c1f354281e00036081e442156485217d042e05f446402ca4184d4c47c51a442011a0450265e06000cc472) (.step 43 (.sum 24 21 0x9a240417c43c67042217c44844044e57ec1009143e0e8c8c2204282f80361f005205944017c42e22f05605f46405fc1829ac7a86347c50a42049f060028472) (.step 29 (.step 69 (.step 19 (.sum 26 20 0xaa5101183a42202c10c080c02655291382f144610f92307874280529038eb0036119a1486164162b390b92e447c712022a03a42018f1140f0e06001211c80b003a) (.sum 29 21 0x1006f404477f21104a0a099029c89c168d4460f812460a1f50a01a1681c3bac0360315e12008b51084aa60a43a084161b002171f5491f20028114fd7f420182a228143e8180036c8e42505402)) (.step 19 (.sum 20 21 0x3c4041c43c4e422a8448600262444e044460848c0a4280a40054036038522c4163242e2a4642047c044888c08a2e420104503e060) (.step 67 (.sum 24 23 0x2444044824220ff42ac804480c902618b44612243e1b048c2a803805542c15c40e1fbc2412f85230441632046448847c1b8886c8008afbe4201fe450122060008472192402) (.step 47 (.step 45 (.step 63 (.step 46 (.sum 24 23 0x891c0445342246e4480018260f844622cc0a11bc8c11bc28100c0e249036014c42129416232c2e46e05c45305e00dc7032a07e00188746e08aa3f42021c450237060003402) (.step 55 (.sum 18 21 0x4404161b95c224f0c028262d028148c210d0840e0a0d8c42e1016a005c081788464281f884820a21c245025009383a) (.step 54 (.step 52 (.step 44 (.sum 22 23 0x186e0610300e4221830a82044a1e80982540a01d233840580610d0214002680d9664083450585442e2cd1307205a3651904607e0612087a087d102280e450) (.step 66 (.step 58 (.sum 20 21 0x3c06e1206c14444008263f4101243e0948c240582443481c00144240a8520c4166085a3605c618741607e6e884260870c48830420) (.step 58 (.sum 20 21 0x9d06e2606c1b4442644a0b826e04102643e1348c4c434584001740837c2422852364164c05cef0741f07e2508454087214885a420) (.step 58 (.sum 19 23 0xc901018365fc0c328781d0881a240a8260a9181f0a0aa1a65c00dc06cf10b9dc2d1905e08831421d1903f0f482671096c21c52281041e) (.step 60 (.step 49 (.sum 17 21 0x164042437310320844e430422505230985040587a00200d9885cb05ec031141e140fc50841228241a2883ce03a) (.sum 18 22 0xb90107c0cc508ac4302d128ec0a0b23094287016094342b000b036790b9705e0c188c878641f89482151409068c907ac03a)) (.step 49 (.sum 18 23 0x286e090881c2a71120148c880e1042c69038540019020444205130346440189e0741c1e0207e14211e086702294420091418402) (.step 53 (.sum 18 20 0x161a844044f050e40c090882826052308434580d8c42e10168205e211920062281f884820c2116087091409402) (.step 51 (.sum 20 22 0x2506a66c043543c1342235448068262040a09c8c134283940e90400300360bc4221c2e3905e4807e0688739c20cd06613450260680d402) (.sum 19 23 0xa90107a061643cab8452f0c0b2240c8263a814152302e14124345c8008a0d9e2171505e0e8c8c81f892410c8870c0cc29140ca014b83a)))))))) (.step 66 (.sum 19 22 0x152024ec14060d8650f03a11134481904c3d0402a4605c282a868b9003701b3c42e2a0bc11191903f0f482581096c21c522819402) (.sum 19 22 0x152024ec14060d8b1030ca1e0742226890320982a4605c282a868b9003701b3c42e2a0bc11191903f0f4823a1096c21c522819402)))) (.sum 21 23 0x1f030168780542211a154e51205804c0ec0a016460250d015800370364120412f0583c85c4144c1502d00c170320fc0948216043cb82280a8a04f068)) (.sum 19 25 0x35404180dc7c1b0ba192540c96844890c1aa240b0260a918250a21200490367585c70178aa322e07e4e9042c21c0a4401c20148a025078b2012203a)))) (.sum 12 3 0x85a87ec02)) (.step 64 (.sum 12 2 0xc7c880) (.step 64 (.step 59 (.sum 12 2 0x85a876) (.step 59 (.sum 27 21 0x4edbc045da284418ae09828da230955c8c1c268500169038eeb01b0116c4218fc0a442b5058a6a6170c5705a4ff20bd3ab81d9929040062b88782198402f4d140e1303000db472) (.sum 19 24 0xc818210f146110442a4186141120741301c462681411230621a094003306c850b8e82d14464240ec7020062410e887901143d08042282083a))) (.step 64 (.sum 26 22 0xadc1011bfe4221521120113c460f1d23098f42856700d87f205231150b80fb856583017815246400d9061c4a47c26842009a108700e122054808a437d0802ee45051c0180094472) (.sum 19 23 0xbd0104a061343c1484424098d2050548c12850490d3281b018520482cdf0b8902d1c05e4c8f924200924152087069101308052281341e))))) (.step 59 (.sum 20 23 0x743c044221642ac84481c0260b40a0248c0643423036594083741613c2e2805e324642a0760847c064821c08703488c108a04c200445009402) (.step 59 (.sum 21 23 0x4a1010808790e422f42241c00992889c26446172460710a01c81cfc0362dc293790595885c7a464e803b2711f0e010fa808abe210171141640c0e0402) (.sum 20 23 0x743c044221642a21406c84481c0260b40a0248c0643418400230363840813c2e2805e32464370760847c064821c08703488c108a04c2004450))))))) (.sum 26 22 0x930101042641c2dfd0c830543c6ac5088e844484549138092c460a990f82df48c22a50a0d6303613f8148c7142e02361583a14644f891f01104882cbd0814f3060018d1c8b7f03a)))) (.step 47 (.step 43 (.sum 23 18 0x79202125c0c1cc8440b70a88f60d04c4461be8202d72308881c07a4422510ac2d81780aa383c347cbaa8404451402d830006472) (.step 63 (.sum 20 19 0xdc4042140c0a4221f40a1948c28428320387843455400284420c85201416024408205ea607e78482dc4203245028060) (.step 64 (.sum 12 2 0xc7c880) (.step 64 (.sum 24 19 0x79640417140c028c221f040a12fc8c1404281d90384acc3411c442062c4045905e0054706ee07e8de0804acc82a0f4201d945022c86000fc72) (.step 64 (.sum 25 20 0xb020e02d90a82d09185220380eda1601810d234c81c095c12234e1203d41491f00ac08247070823e71d81f994e1000604820ff21005b11403980c000c472) (.sum 21 20 0xd920214f030f48144548c236141f40e2248682042431221428178058e001418f723e5d01f8c010112482fde101f51410a0c001472)))))) (.step 60 (.step 29 (.step 63 (.step 19 (.step 69 (.sum 17 19 0x610504888242a5218400984918a038521a4900038248c241217481f94904608a1a1011141c0c0a03a) (.step 59 (.step 58 (.sum 19 21 0x6041410888210a942183402610918b80e1421a48400098248f0902a17060740c0ec181e2403f284821884041141c0302803a) (.step 58 (.sum 26 22 0x895d07008d4441a4d0a8b1c430225506810548c5f740e060fc2c07fd001908408147b0901e98523210178f5b87464201d899d07826941f8295c200289140d2606000b51c8b1c03a) (.step 58 (.sum 21 23 0x91101081805c2a282181e0099948201243e076460cc0e0c48691140020e120670582885cc48746243b17c1f8c49040c4880aa1002d140da0c05003a) (.sum 18 24 0x8d050342a410c0844860098248c380e10434590002c1211020ac2409058342e081782464181d1407e41208808a11141406009009003a)))) (.step 59 (.sum 17 19 0x610504888242a5218400984918a038521a4900038248c241217181da40fca4821a1011141c0c0a03a) (.sum 12 2 0x876878)))) (.step 69 (.sum 27 23 0x15e91118a2211156742ad25b8608118098acf20d05e648c712b070639f0d20462040ac24241ac10a45851058ec8217204605e6b040fc639f20b57a84509cc42015108a10ed6180014639692d83a) (.sum 22 25 0x30c0c12d0a88c4309111206902607702816c8c2940e0b44341d7000d240808d0900a05226b058134400290b86905e245190bb07e2d120a4408a2f90802d4502e41808c03a))) (.step 59 (.sum 12 3 0x87687ec02) (.step 59 (.step 19 (.sum 22 21 0x213c140830a83440650009872c1012f2302b0380090b056434083048bc4240fb0581a05e6f81daf347ce661f8564822310802745025c1800e472) (.sum 24 22 0x2f44423142a8584063b443019a82619641a05748c379038027c12096424147416038c2e42c05e67b07633747cec407e0dcc2003645046206000f4723354023b403a)) (.sum 12 2 0x876878)))) (.sum 23 22 0x27b20e37243210884413d0a81a203298448364834105118212462e203807c81c0821484721701a05e14c8c85d81e04623e0084825148402111407120f37a03a)) (.step 42 (.step 29 (.sum 18 20 0x9030142a210c0741a2102a605405230c038050b08434130481c2405101c418211f0848229080245028180803a) (.sum 23 23 0x4010c81a2150e44062008904e906a5a02a01448c35c07014d0b054e09038c240ae0a40111003002f0404646f08302411f0062440624200108a00a01800223910003a)) (.step 19 (.step 29 (.step 63 (.sum 20 21 0x36c043e4305d0261544e7b0543443e1a48c0ac281f038874343c40019c4208c400fc2e920786807e8748216488f5c20720603e03a) (.sum 15 18 0x3e0a0c2a88618098e0820541918c0e221a2c24285c61e2a3e687e89045142830403a)) (.step 63 (.sum 25 23 0x84108894089006c02603e2270a9015041887c28648c01f21411980e1970800226c1205be1204c910003a85c12846428803c40601f89409041b048891e2100bf01800c08e44a003a) (.sum 22 21 0x247c140610c818c2a2811210e0261e7040da0541232309f03830b0901942e0a119079878b551f34e87e221208784200c5140910600311c8a003a))) (.step 69 (.sum 21 19 0xaf0a85704c1fc1a1522319c150579185703821a070910201d84805c406103c0a11f0189115c08af6a1015d140ae0c033402) (.step 29 (.sum 26 25 0x48d42a20e50188344308ac112062e82609f10281d648c28f00e0b7243408cd038c5d408083f09013944003490b856e05e22b11910940780bc91f0b724820cf92222b008a445d0803ac4502f8018083403a) (.sum 28 24 0x3f64320a8042210b4c2ab1b444816e902603dfc460cce054054048c1014038002c40e2dd240807a3424051f052006e44004b342e16e905e2c6d464328007814a847c0b04482a2ba08a2b074200a804500efa03a))))))))) (.step 48 (.step 63 (.step 67 (.step 69 (.sum 28 20 0xd3e404136440c2a9042203ea41a078044e054a40a145848c00f0428b7d240009e9c24056844002d042ebe4807e09e988600964882d4608a62c542005a045001e00600462472) (.sum 26 22 0x57d07062bc0c4cd908807842a61f112025f44e0d0f028703c8ce58f0004f3c240be510826ac16069f0b861f464f7541f84f3886025d22187c08a749708034f45014bc180157472)) (.step 69 (.sum 24 20 0x2d8c0419240c4394221d144e1e640a196c8c086428f3a4000ddc240c9c420b4852070416062c2ee4e07e2988865f608a6f1c200c545010c06004d472) (.sum 25 22 0x5048440e742a3d8224025913801688c6ce40a0f1246020903a8048000e24240962210b2e14853882c13242e0f623202c11c20480fc2a60863d804521690804c88a001e060))) (.step 43 (.step 69 (.sum 26 19 0x244404154d030862422054506812244e187904043148c08cb0480bbc24012214816244002450b83c00569c991f1f6607e27b02296e442004891400e8472) (.sum 27 22 0x2785a0e09bd4442e398187081088345e1505a5406e1008901eed23028be0901b2c240b4a884183c14811fa0b068bc2e2b140ac7081190097e38384747ce100114b98d08068ba280f09060)) (.step 27 (.sum 25 21 0xcaa40420221e0e510888088900f344e2baa05072923051385065140e30a01b05911081fb0a440442e22ac2b040519016c830f1c47cc5103f23f10803e88a0034472) (.sum 25 21 0x8240420221e0e510881018544044485c4a0503cd0f839491803d40e38381b059110880f0a440442e0a5c2b040519016c830f1c47cc5103f23f10802028a0034472)))) (.step 63 (.sum 28 22 0xc9240c039843c039842a0398448035741a227f40a00b443e0bea48c118a43483774000f8e852064c440039842e00e646402c541868ac07e118a48200784885398420073045017d406001fe472) (.sum 30 22 0xd8e903014e843c05de90a82608406053a112013aa41a2fd010283f1048c151990d0568f8520809910014e842e01491130053a464845511f2bfda07e1519920809404886e30108029d04501f8801800a8a472))))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨B,N⟩⟩,⟨⟨d8,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨⟨b0,d5⟩,⟨C,g5⟩⟩,⟨⟨p,a2⟩,⟨E,⟨t,q⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨W,c0⟩⟩,⟨⟨M,c2⟩,⟨h,⟨Q,F⟩⟩⟩⟩,⟨⟨⟨c4,d4⟩,⟨c1,y⟩⟩,⟨⟨J,b9⟩,⟨g7,⟨g0,G⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a6,S⟩,⟨V,j3⟩⟩,⟨⟨a3,r⟩,⟨g4,⟨b6,h6⟩⟩⟩⟩,⟨⟨⟨c3,j4⟩,⟨j5,k1⟩⟩,⟨⟨r3,n9⟩,⟨l0,⟨q1,r6⟩⟩⟩⟩⟩,⟨⟨⟨⟨A0,D4⟩,⟨C6,old62⟩⟩,⟨⟨score61,plusadv12⟩,⟨plusaug0,⟨plusaug24,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug29,plusaug30⟩,⟨plusboost63,plush1⟩⟩,⟨⟨plusparA,pluspolar62⟩,⟨plusprev,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part8 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (r6:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (A0:0≤ 56-k+2*z∨0≤ -60+k-2*z)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 rcases l0 with l0|l0
 ·exact tree70haX_part6 d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 b6 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 plusadv12 plusadv34 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut6 plush1 plusparA pluspolar62 plusprev plusred bad62
 ·exact tree70haX_part7 d3 x B N d8 b5 I d0 b0 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 S V j3 a3 r g4 b6 h6 c3 j4 j5 k1 r3 n9 l0 q1 r6 A0 D4 C6 old62 score61 plusadv12 plusaug0 plusaug24 plusaug26 plusaug29 plusaug30 plusboost63 plush1 plusparA pluspolar62 plusprev plusred bad62

set_option maxHeartbeats 14000000 in
private theorem tree70haX_part9 {k l s a d o z i b yy R H T v w g m xr yr uu zz rA rE:ℤ}
 (d3:0≤ i)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr-zz+rA)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 rcases r3 with r3|r3
 ·rcases l0 with l0|l0
  ·rcases u2 with u2|u2
   ·rcases B8 with B8|B8
    ·rcases y with y|y
     ·linarith only[B,B8,C,L,Q,V,a3,a6,b5,bad62,c0,c4,d0,e4,h,plusaug29,plusprev,q,r,r3,score61,t,u2,y]
     ·linarith only[B,B8,C,F,J,L,V,a2,a3,bad62,c0,d0,e4,h,p,plusaug29,plusprev,q,r,r3,score61,t,y]
    ·rcases d4 with d4|d4
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases y with y|y
       ·linarith only[B,F,I,L,Q,S,a2,b5,bad62,c0,d3,d4,g7,h,plusaug30,plusprev,q,r,score61,t,y]
       ·linarith only[B,C,F,L,a2,a3,b9,bad62,c0,d0,d3,e4,g7,h,plusaug30,plusprev,q,r3,score61,t,y]
      ·rcases y with y|y
       ·rcases b6 with b6|b6
        ·rcases h6 with h6|h6
         ·linarith only[C,I,a2,b6,e4,h6,p,plusaug26]
         ·linarith only[B,B8,F,L,Q,S,b5,b6,bad62,c0,d0,d4,h,h6,old62,plusaug29,plusaug30,q,r,r3,score61,u2,y]
        ·linarith only[B,F,I,L,Q,S,a2,b6,bad62,c0,d4,g5,g7,h,plusaug29,plusaug30,q,r,score61,t,y]
       ·linarith only[B,C,F,I,L,S,a2,a3,bad62,c0,e4,h,p,plusaug29,plusaug30,plusprev,q,r,r3,score61,t,y]
     ·rcases w6 with w6|w6
      ·rcases y with y|y
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[B,F,L,Q,S,a2,a3,b5,bad62,c0,d3,d4,h,old62,plusaug30,plush1,plusprev,q,r,r3,t,w6,y]
        ·linarith only[B,F,I,L,Q,S,a2,a3,b5,bad62,c0,d4,h,old62,plusaug29,plusaug30,plush1,q,r,r3,t,w6,y]
       ·rcases h6 with h6|h6
        ·linarith only[B,B8,C,F,L,S,a2,a3,b0,bad62,c0,d4,e4,h,h6,plusaug29,plusprev,q,r,r3,score61,t,y]
        ·linarith only[B,C,F,J,L,V,a2,a3,bad62,c0,d0,d4,e4,h,h6,plusprev,q,r,r3,score61,t,w6,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[B,F,J,L,S,a3,b5,bad62,c0,d3,d4,g0,g5,h,old62,plusaug30,plusprev,q,r,r3,score61,w6]
       ·rcases plusred with plusred|plusred
        ·linarith only[B,C,F,I,L,a3,b5,bad62,c0,d4,e4,g0,g5,h,l0,plusaug29,plusaug30,plusred,q,r,r3,score61,t]
        ·linarith only[B,F,L,S,a3,a6,b5,bad62,c0,d0,d4,g0,g5,h,old62,plusaug29,plusaug30,plusred,q,r,r3,w6]
   ·rcases y with y|y
    ·rcases d4 with d4|d4
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[B,F,I,L,Q,S,a2,b5,bad62,c0,d3,d4,g7,h,plusaug30,plusprev,q,r,score61,t,y]
      ·rcases h6 with h6|h6
       ·rcases b6 with b6|b6
        ·linarith only[C,I,a2,b6,e4,h6,p,plusaug26]
        ·linarith only[B,F,I,L,S,a2,b0,b6,bad62,g7,h,h6,plusaug29,plusaug30,q,r,score61,t]
       ·linarith only[B,F,L,Q,S,a2,b5,bad62,c0,d0,d4,h,h6,old62,plusaug29,plusaug30,q,r,score61,t,y]
     ·linarith only[B,F,I,L,Q,V,a2,a3,b5,bad62,c0,d4,h,p,plusaug29,plush1,plusprev,q,r,r3,t,u2,y]
    ·linarith only[B,C,F,L,V,a2,a3,bad62,c0,d0,d5,e4,h,old62,p,plusaug29,plusprev,q,r,r3,t,u2,y]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases d4 with d4|d4
    ·rcases plusred with plusred|plusred
     ·linarith only[B,F,I,L,S,a2,b5,bad62,c0,d3,d4,d5,e5,g7,h,j3,l0,plusaug30,plusred,q,r,r3,score61]
     ·linarith only[B,E,F,L,S,b5,bad62,c0,d0,d4,g0,g5,h,j3,l0,plusaug30,plusprev,plusred,q,r,r3,score61]
    ·linarith only[B,F,J,L,S,a3,b5,bad62,c0,d0,d4,g0,g5,h,l0,old62,plusaug30,plusprev,q,r,r3,score61]
   ·rcases d4 with d4|d4
    ·rcases h6 with h6|h6
     ·linarith only[B,F,I,L,M,S,a2,b0,bad62,d5,e4,g7,h,h6,j3,l0,old62,plusaug29,plusaug30,q,r,r3,score61]
     ·linarith only[B,F,J,L,S,b5,bad62,c0,d0,d4,g0,h,h6,j3,l0,old62,plusaug29,plusaug30,q,r,r3,score61]
    ·linarith only[B,F,I,J,L,S,a3,b5,bad62,c0,d4,g0,g5,h,l0,old62,plusaug29,plusaug30,q,r,r3,score61]
 ·rcases k1 with k1|k1
  ·rcases c3 with c3|c3
   ·rcases g4 with g4|g4
    ·linarith only[B,C,I,L,b5,bad62,c0,c3,c4,e4,g0,g4,g5,g7,h,k1,plusaug29,plush1,plusprev,q,r,t]
    ·linarith only[C,F,M,a2,a6,b5,bad62,c3,d0,e4,g4,g5,g7,h,j3,plusaug29,plush1,plusprev,q,r,r3,t]
   ·rcases d4 with d4|d4
    ·rcases l0 with l0|l0
     ·rcases y with y|y
      ·linarith only[B,I,L,Q,a2,b5,b9,bad62,c0,c3,c4,h,k1,l0,p,plusaug29,plush1,plusprev,q,r3,score61,t,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases g4 with g4|g4
        ·linarith only[B,G,I,L,S,b9,bad62,c0,c4,g0,g4,g5,g7,h,k1,plusaug30,plush1,plusprev,q,r,t]
        ·linarith only[F,I,L,S,a2,b5,bad62,c0,d3,g4,g7,h,k1,plusaug30,plush1,plusprev,q,r,score61,t,y]
       ·rcases h6 with h6|h6
        ·rcases b6 with b6|b6
         ·linarith only[C,I,a2,b6,e4,h6,p,plusaug26]
         ·linarith only[B,I,L,M,a2,b0,b6,b9,bad62,g7,h6,j3,plusaug29,plusaug30,q,r3,score61]
        ·linarith only[B,F,L,S,b5,bad62,c0,d0,g0,g7,h,h6,k1,p,plusaug29,plusaug30,plush1,q,r,t,y]
     ·rcases g4 with g4|g4
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[B,G,I,L,S,b9,bad62,c0,c4,d4,g0,g4,g5,g7,h,k1,l0,plusaug30,plush1,plusprev,q,r]
       ·rcases plusred with plusred|plusred
        ·linarith only[B,I,L,a2,b9,bad62,c0,d4,d5,e5,g4,g5,g7,h,plusaug29,plusaug30,plusred,q,score61]
        ·rcases h6 with h6|h6
         ·linarith only[B,I,L,S,a2,b0,b9,bad62,c0,c4,d5,e4,g7,h6,k1,l0,plusaug29,plusaug30,plush1,plusred,q,score61]
         ·linarith only[B,L,S,b5,bad62,c0,c4,d0,d4,g0,h,h6,k1,l0,old62,plusaug29,plusaug30,plush1,plusred,q,r,score61]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[I,L,M,S,a2,b5,bad62,c4,d3,d4,g4,g7,h,j3,l0,plusaug30,plush1,plusprev,q,r,r3,score61]
       ·linarith only[F,I,J,M,N,S,a2,b5,bad62,d4,g4,g7,h,j3,l0,plusaug29,plusaug30,plusprev,q,r,r3,score61]
    ·rcases h6 with h6|h6
     ·rcases b6 with b6|b6
      ·linarith only[C,I,a2,b6,e4,h6,p,plusaug26]
      ·linarith only[B,C,I,L,M,a2,b0,b6,b9,bad62,e4,g7,h6,j3,plusaug29,q,r3,score61]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases g4 with g4|g4
        ·linarith only[B,I,L,S,b9,bad62,c0,c4,g0,g4,g5,g7,h,h6,k1,plusaug30,plush1,plusprev,q,r,t]
        ·rcases y with y|y
         ·linarith only[F,I,L,M,Q,S,a2,b5,bad62,d3,d4,g4,g7,h,j3,plusaug24,plusaug30,q,r,r3,score61,t,y]
         ·linarith only[B,F,I,L,S,a2,b5,bad62,d3,g4,g7,h,plusaug24,plusaug30,q,r,score61,t,y]
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug29,plusboost63]
        ·linarith only[B,C,I,L,S,b5,bad62,c0,c4,e5,g7,h,k1,plusaug24,plusaug30,plusboost63,plush1,q,r,r3,score61,t]
        ·linarith only[B,L,S,b5,b9,bad62,c4,d0,e5,h,h6,plusaug24,plusaug29,plusaug30,plusboost63,plush1,q,r,r3,score61,t]
        ·linarith only[B,I,L,S,b5,bad62,c0,c4,e5,g0,h,k1,old62,plusaug24,plusaug29,plusaug30,plusboost63,plush1,q,r,r3,t]
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[B,C,L,S,b5,bad62,c0,c4,d0,e5,g7,h,k1,plusaug24,plusboost63,plush1,plusprev,q,r,r3,score61,t]
       ·linarith only[L,S,a6,b9,bad62,c0,c4,d0,e5,g0,h,h6,k1,plusaug24,plusboost63,plush1,plusprev,q,r,r3,score61,t]
       ·linarith only[B,L,S,b5,bad62,c0,c4,d0,e5,g0,h,k1,old62,plusaug24,plusaug29,plusboost63,plush1,plusprev,q,r,r3,t]
  ·rcases l0 with l0|l0
   ·rcases w6 with w6|w6
    ·rcases g4 with g4|g4
     ·rcases c1 with c1|c1
      ·linarith only[B,C,a2,a6,b9,bad62,c0,c1,d0,e4,g4,g5,g7,k1,plusaug29,q,r3,score61]
      ·rcases y with y|y
       ·linarith only[M,Q,a2,a6,bad62,c1,c2,c4,d0,d5,e5,g4,g5,g7,k1,plusaug29,plush1,plusprev,q,r,r3,t,w6,y]
       ·linarith only[F,M,a2,a6,bad62,c1,d0,d5,e5,g4,g7,h,k1,p,plusaug29,plusprev,q,r,r3,score61,t,w6,y]
     ·rcases c1 with c1|c1
      ·linarith only[C,F,M,S,a2,a6,b5,bad62,c1,d0,e4,g4,g5,g7,h,k1,plusaug29,plusprev,q,r,r3,t]
      ·linarith only[F,M,S,a2,a6,b5,bad62,c1,d0,g4,g5,g7,h,k1,plusaug29,plush1,plusprev,q,r,r3,t,w6]
    ·rcases g4 with g4|g4
     ·rcases c1 with c1|c1
      ·linarith only[B,C,a2,a6,b9,bad62,c0,c1,d0,e4,g4,g5,g7,k1,plusaug29,q,r3,score61]
      ·rcases c3 with c3|c3
       ·linarith only[F,L,M,V,a6,bad62,c1,c2,c3,d0,d5,e5,g0,g5,g7,k1,plusaug29,plush1,plusprev,q,r,r3,w6]
       ·rcases y with y|y
        ·linarith only[M,Q,a2,b5,bad62,c1,c3,c4,d0,d5,e5,g7,h,k1,l0,p,plusaug29,plush1,plusprev,q,r,r3,t,y]
        ·linarith only[F,M,a2,a6,bad62,c1,c3,d0,g4,g7,h,k1,l0,p,plusaug29,plusprev,q,r,r3,score61,t,y]
     ·rcases c1 with c1|c1
      ·linarith only[C,F,M,S,a2,a6,b5,bad62,c1,d0,e4,g4,g5,g7,h,k1,plusaug29,plusprev,q,r,r3,t]
      ·linarith only[F,M,N,S,a2,a6,b5,bad62,c1,d0,d3,g4,g7,h,k1,l0,plusaug29,plusprev,q,r,r3,t]
   ·rcases c1 with c1|c1
    ·linarith only[B,C,E,F,S,a2,a6,bad62,c0,c1,d0,d5,e4,g5,g7,h,k1,l0,plusaug29,plusprev,q,r,r3]
    ·rcases y with y|y
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[G,I,M,Q,S,a6,bad62,c1,c2,c4,d3,d5,e5,g0,g7,k1,plusaug30,plush1,plusprev,q,r,r3,t,y]
      ·linarith only[M,N,Q,S,a6,b0,bad62,c1,c2,c4,d5,e5,g0,k1,p,plusaug29,plusaug30,plush1,plusprev,q,r,r3,t,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[F,L,M,S,a2,a6,bad62,c1,d3,d5,e5,g7,k1,l0,old62,plusaug30,plush1,q,r,r3,score61,y]
      ·linarith only[C,F,L,M,N,S,b0,bad62,c1,d5,e5,g7,k1,l0,p,plusaug29,plusaug30,plush1,q,r,r3,score61,y]

set_option maxHeartbeats 140000000 in
private theorem tree70haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (b6:0≤ -1-d∨0≤ d)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (c3:0≤ -rA∨0≤ -2+rA)
 (j4:0≤ -e∨0≤ -1+e)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (r6:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (A0:0≤ 56-k+2*z∨0≤ -60+k-2*z)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (u2:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusred:0≤ -g∨0≤ -yy):
 0≤16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w:=by
 by_contra! bad62
 rcases r with r|r
 ·exact tree70haX_part8 d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 b6 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 r6 A0 D4 E7 u2 C6 old62 score61 plusadv12 plusadv34 plusaug0 plusaug14 plusaug24 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut6 plush1 plusparA pluspolar62 plusprev plusred bad62
 ·exact tree70haX_part9 d3 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 S V j3 a3 r g4 b6 h6 c3 B8 k1 r3 w6 l0 u2 old62 score61 plusaug24 plusaug26 plusaug29 plusaug30 plusboost63 plush1 plusprev plusred bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤16*k-12*l+6*a+10*d-7*o-3*(a%2)+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=row_i61 r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree70haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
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
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - prev67;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX70

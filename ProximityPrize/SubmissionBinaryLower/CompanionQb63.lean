import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x490d0360c8350a0dd09825088fa081f50780b0686406065048c90405503a6b02191010a0e
private def Zb:Proof:=0xd098a19204c381831e9e08143080ac41684311476880880f078d
private def Zc:Proof:=0x9020486c0c021e071307818190048063d030b0309c14300a213307020cc14761211080f0891
private def Zd:Proof:=0x583190d8a01141e48682131024147a280050506141430488c81990352476c84580f0792
private def Ze:Proof:=0x32044418280490c8426147a3858500220a243068844199035146c48ec9110790
private def Zf:Proof:=(.d 53 (.d 36 Zc Zd) Ze)
private def Zg:Proof:=0x1204243618043079e09184c18f430b22001430288430708331476484480f0790
private def Zh:Proof:=0x29020d009103a109990c82130d1e8b0b0d00180e190c15109419851b191d8812980f0811
private def Zi:Proof:=0x1102290d8b008b0399098b0783030b1e850b0900150c09108b0708198d1b151da9089812a80f0813
private def Zj:Proof:=0x4408581d5099a19084c38f450b1a18185420b86189237147640f180f078f
private def Zk:Proof:=0x24083008c0e5099432504884c31e8c2c50c186251b907880f070e
private def Zl:Proof:=0x9020c02303942650c8c7a30b1c0050c085451b907880f070d
private def Zm:Proof:=(.d 30 (.d 42 (.d 49 Zj Zk) Zl) Zg)
private def Zn:Proof:=0x90d94029098c1e5049c0651ea40030a1430307185091c2078908a04a80f0711
private def Zo:Proof:=0x1c02703b42650c940c71e8c0050a1430c14105c91b347680f070e
private def Zp:Proof:=0x1c627180c5e2150852813a43e30f10205072416702a406700870e
private def Zq:Proof:=0x213b0fa153058604
private def Zr:Proof:=0xc090b0f2f01870b07029b1890060702030e8a130310901502168f178d180d068810
private def Zs:Proof:=0x61e340220409051a31141c308c30110293c5eb8c0714078c
private def Zt:Proof:=0x1804c0a631214a8bcc606003140688
private def Zu:Proof:=0x5040404854061a01070b0381408284a31110706099245e0a002514088d
private def Zv:Proof:=0xb0f2f0199009b189006030e82130310901502168f17a5180d06880d
private def Zw:Proof:=0x3462f8c0f178e28184618788098a0e141a1808d00878b
private def Zx:Proof:=0x604b301b2012020285450288142462185cb078607084830988098e02085af8c11058792
private def Zy:Proof:=0x50090290f0d900878080d91882813829100aa118030e04b0102c158b41609d17a7d18039140a0f
private def Zz:Proof:=0xd0191008608030aa5050d028918850b88138d03891006118c0998160417251803068d058812
private def ZA:Proof:=0x824680c7008c105c1438147188e0f184e181c7100c131c0420b0d18078f
private def ZB:Proof:=(.d 44 Zy (.d 19 Zw (.d 19 Zz ZA)))
private def ZC:Proof:=0x30247a03290094040b40a5231281394880341c0c23030e11809c0560a2f5118088f
private def ZD:Proof:=0x28745058a120c26283831faa10205e6064504a2361c1a1820300078e
private def ZE:Proof:=0x250e8642448128643829098647e710202450301684c14070c3006e1106944100903090f
private def ZF:Proof:=0xd0d80c1c191f8145013028605a09038a406c01b81c1a4700090b
private def ZG:Proof:=0x300a1a21b8603
private def ZH:Proof:=0x121b091f8c0b42420060a21038408c8406102f100c81825046c80370506888e
private def ZI:Proof:=0x110e8443611090441c191f9005a07051440e201190406500c81c12501907068c11b2c06e59078911
private def ZJ:Proof:=0x48fcf86e8236061a0a0b430460a1b100c81838640e16051101888c
private def ZK:Proof:=0x91f9f0dd046c0c3418168408c24362019110801838840e06052101888d
private def ZL:Proof:=0x121b091f8c0b40c14420708119080c403206091019020d1046c80370907888e
private def ZM:Proof:=0x486c247e302d03051081c202210232101840bc403206091019208d9006e0a0d11078890
private def ZN:Proof:=0x121b091f8c0b40c14420708119080c403206091019208d9006e0a0d0907888e
private def ZO:Proof:=0x51f880c88190319a11b081b8306890a09030809
private def ZP:Proof:=0x11058405c242c060e091f8884040324032411b030dc1c1a0e080b03088d
private def ZQ:Proof:=0x612861c240850b48192235441048505030789
private def ZR:Proof:=0x886c20128160e0a47e2884041018a01918064a08d8161b83e0d05c10308503b03098e
private def ZS:Proof:=0x70e8709090e07072102190818178c120c0c9c160819231a8706af04150a0b030810
private def ZT:Proof:=0x700860b890e070b21021016181820190b1a9104090a1103080c
private def ZU:Proof:=0x2105a100870f050e0d0f910206130c12141620181019211a8c1f110a0903080f
private def ZV:Proof:=0x50f0382e090e03c2c111f8840804130ac0408120803218160e060501902068811b0406e51040c42811078913
private def ZW:Proof:=0xe20283418fc5062411103230c911b0837187c282050a078c
private def ZX:Proof:=0x70f1812940d051f890606132408a417880c8c19211b081b8904090a080e
private def ZY:Proof:=0x44168804612861c240850b10181032446a4850503078b
private def ZZ:Proof:=0x130f140d051f990f890612132408a417880c8c19211b081b981f0904090a080f
private def Z0:Proof:=0x4c360f88024128281a0a47e2480c500c860325046c0d0dc1e1f0160d06c10318503703098f
private def Z1:Proof:=0xdc02060b86034290e01c2ca1020c418c0089405840190586e801e0a428a103090e
private def Z2:Proof:=0x300882e30e0c2c90208462162060819086e503070b
private def Z3:Proof:=0x20b841a1c38185890fb20440566830c160c30186e40f9f04078d
private def Z4:Proof:=0x24400a0b820340b0b0447e09060c022070108032201804064811b0a06e081f0a41019030910
private def Z5:Proof:=0x2305b500860d0b0e29020d063008941628181019041b881e110a080d
private def Z6:Proof:=0x1705ba010834387090fb20440566830c163030106e40f890a078d
private def Z7:Proof:=0x61d309288104a81941f0686
private def Z8:Proof:=0x4436100940b070523f0a04c2884041018a01918064a08d8161b83e0d05c10308503b03098f
private def Z9:Proof:=0x243a1212101285838247e302631081006480648236061b878341c1022140b03088f
private def Zaa:Proof:=0x61d0c24209450e0e0e440840b59081221103218d481d0e0d3c1028503030790
private def Zab:Proof:=0x543a15090282e0b0b0447e3111044201f012805e78121203228182046c201b8c074090688410210a0912
private def Zac:Proof:=0x143a409450e2204205a18285010618106020dd504078b
private def Zad:Proof:=0x2875505a201204a2871102102d0c141861018078a
private def Zae:Proof:=(.d 48 (.d 37 ZQ Zac) (.d 37 ZQ Zad))
private def Zaf:Proof:=0x300a18a1b8603
private def Zag:Proof:=0x308217a122188604
private def Zah:Proof:=0x1c361a3f031404814305a0a071501818cc906ec0390306888b
private def Zai:Proof:=0x14020817050b05838247e6210111088065046c1437101c880e818781e0d1103088f
private def Zaj:Proof:=0x308208a17a120604
private def Zak:Proof:=0x612861c240850b08192235407848515030789
private def Zal:Proof:=0xd0d81c3c080d0447e0d028184c11038c4060c120803218162046c441b8141a150a090f
private def Zam:Proof:=0x8150c1c31a88787068705
private def Zan:Proof:=0x285418fcd080a21103220c511b08371074282050a078b
private def Zao:Proof:=0x50d861e0c7e60a4511102d084c70b8c08a2031048206511b2037107480f09068791
private def Zap:Proof:=0x50d861e0c7e20a4511102d084c70b910398114406209040ca236406e20e89068791
private def Zaq:Proof:=0x140d051f8d110c08880c8818a11b081b861d8904090a080b
private def Zar:Proof:=0x20b830b051f941707010910880c88180818a11b101b841d061d9104080e
private def Zas:Proof:=0x9058900851f94170910880c88180818a11b081b841d061d890a080d
private def Zat:Proof:=(.d 48 Zab (.d 48 ZT (.d 48 Zar Zas)))
private def Zau:Proof:=0x90e870089091012840b860d0b0e050b290211111008900c94160a180c18881b881daa1e33030813
private def Zav:Proof:=0x20b9415030b051f87010910880c88180818a11b101b841d061d901e1103080f
private def Zaw:Proof:=0x81ba019181810160814890e060b870b090a290421021301080c
private def Zax:Proof:=0x50d861e0c7e60a4511102d084c20451018824103288d901b9c38087680f09068791
private def Zay:Proof:=0x305b00a14a1821e0605
private def Zaz:Proof:=0x143a284861284170c381858902122244203809817a024203250b081812351076c8205030793
private def ZaA:Proof:=0x143a284881284170834387030b3204203260b06181831186e80e1f04078f
private def ZaB:Proof:=0x143ab82dd008a12204a106870e3204203260b18181831106e80e090a078f
private def ZaC:Proof:=0x243c1305c080d0321c09c2c188fc61020202b0204c2d80810120c0190c058480c0c019302361806e60820790a0993
private def ZaD:Proof:=0xb0d80c3c111f80c500d028084c0d038940604120203214162046c381b8141a050a090f
end
section ProofsCompanionQb63
set_option linter.all false
set_option Elab.async false
section UnitCompanionHaX63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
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
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (f7:0≤ -xr∨0≤ -2+xr)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (b6:0≤ -1-d∨0≤ d)
 (m1:0≤ 3-d∨0≤ -4+d)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (u0:0≤ 8-k+2*z∨0≤ -12+k-2*z)
 (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (s9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusred:0≤ -g∨0≤ -yy)
 (plusumn:0≤ -uu-4∨0≤ uu):
 0≤k-l+a+2*d-o-z+4*i+4*yy+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycv k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ys (YG (YR (Y0 (Yad row68_6 (Y9 row68_27 row68_104)) (Y4 (Y7 row68_167 row68_7) (Y1 row68_9 row68_8))) (YX (YW row68_4 (YT row68_18 row68_5)) (YM (YY row68_115 row68_109) (YQ row68_105 row68_2)))) (Yy (YI (YD row68_3 (YC row68_33 row68_65)) (YO (YJ row68_0 row68_35) (YH row68_1 row68_150))) (YB (YF (Yw row68_116 row68_191) (Yi row68_129 row68_130)) (Yj (Yl row68_151 row68_135) (Yh row68_179 row68_343))))) (YA (Yk (Yo (Yf row68_152 (Ym row68_153 row68_237)) (Yz (Yt row68_307 row68_344) (Yv row68_231 row68_181))) (Yr (Yx (Yg row68_209 row68_228) (Yn row68_124 row68_426)) (Yq (Yp row68_192 row68_345) (Yu row68_711 row68_45)))) (YU (YL (YE row68_803 (YK row68_427 row68_63)) (YN (YP row68_408 row68_490) (YS row68_409 XDs))) (Y3 (YZ (YV row68_457 row68_710) (Y2 row68_569 row68_804)) (Y6 (Y5 row68_327 row68_134) (Y8 (Yd (Ye (Yc Xa (Yb Xno XD)) XtE)) (Yd (Yah (Ya (Ya (Ya (Yb (Yb (Ya (Ya XkJ Xp) X2) Xq) XB) XbQ) XaF) XM) Xa)))))))))
  (.d 45 (.d 31 0x29022c4202d039e444791304412451d0342e180f82c160b05024460d0d0440278168b41c29090911 (.d 22 0x9060908091229112913200b0904a11d100f87058905030a890d0900a81689070d090811 0x306050805121503b51135130a0b0312a91d140f8d050b0d1500b41685071b0915010811)) (.d 47 (.d 42 (.d 31 0x451d1e05a40151e44e09118603e0d0d0342e29092c4222d0702c160b05044122d038a40811008911 (.d 22 0xa0c140e489c80b0a3a4054207c30586150c3440b4217878c 0x9060111207503919138380b00d128d51d230150700f80305843050390d071009181680d070910900417871010a12)) (.d 20 0x40a0c1eb01ac0c8150c1c908905eb010709 (.d 31 0x110211060d039913880a0307830183030d1d050b8815080f850d18168f07390883010811 (.d 41 0x110211060d039913880a0307830183030d1d050b8815080f8814850d18168f07390883010812 (.d 32 0x214a100602 (.d 33 (.d 43 0x210215060d038a0a19140d018d0320158d1d090b990f1015040f8814830d1d07191b91088d010813 (.d 56 0x21521c3088603 (.d 22 (.d 52 0x111d1c1c101a11130512151110108810210f110d850d200b020a070905068506050485008812 0x19020b43a051204c0e1d098b44e080b0345005048d056231d01c2e340f86c3405008405a1c1a0346e07092442202178915) (.d 52 (.d 48 (.d 57 0x581d51116133c36289840b04140c0c58e890f0e00403e486841a060e387248449010792 (.d 49 (.d 50 (.d 46 0x51207039c17110d871d1810050ca10f0815050094189016901a0d07181c0709061910108812 (.d 53 0x64363226040b0105014061a061c1001864c43c50310d070c0d520701a021810888f (.d 51 0x220415061086c2828122805049680c14740a172c1003865243c402a3018900b480683a0e091b900e030665a0220108896 0x19021d0e8903851120170d130d14150e1903091d070b900f890d20180907141a8d1b941ca1088e198814))) 0x22041418105091412061474285c90f0a081400207c30d2031341c48dc4190790) (.d 53 (.d 44 (.d 50 0x7060d03990d820b040a1501a010050cb10f201618168d07181ab01c0619190118108811 0x1444521b31130405810282e06031d160800c32a21e0304040c110582a0e281abe0e00864220228108893) (.d 50 0x1418303944420a14125018c748151058d088864501070c (.d 46 (.d 54 0xd903b62221005c2c86c611308016080280c895391d008202c43c15868c100810300a41c78848581b142110085e4080858108995 0x110e8512051104170913890e0d1d040f830d05009016081c8709081b2508880f) 0x248880c0a8c2e49130805820284206271d1007c0c46221a0500a40c02c24243221010890))) 0x111d060e4406a40311113828901444181f210e868701c340a13070922844141a0a0905008891))) 0xf020706150391111113820b040a0914171d050b890f080f8311850d050090180d07091b8b09310885010815) 0x2e4082fa1d02d1205181c3b42634a270080b0020501745003a0918c158a18e80bc2e3401f0d10d0168042e05a1d8340410702e8dc10c24a4211011010a97)))) 0x42f20544084410121d0c3488445078a0e140c280c501078c)))))) 0x141812890451100a051e44e14824991d00a0a014461680478168d20e12c249a8442217898f))
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨I,⟨d0,b0⟩⟩,⟨⟨e4,d5⟩,⟨C,g5⟩⟩⟩⟩,⟨⟨⟨p,⟨a2,E⟩⟩,⟨⟨t,q⟩,⟨L,a1⟩⟩⟩,⟨⟨⟨e5,W⟩,⟨c0,M⟩⟩,⟨⟨c2,h⟩,⟨Q,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨F,⟨c4,d4⟩⟩,⟨⟨c1,y⟩,⟨J,g0⟩⟩⟩,⟨⟨⟨G,a6⟩,⟨S,V⟩⟩,⟨⟨a3,f7⟩,⟨c8,b6⟩⟩⟩⟩,⟨⟨⟨m1,⟨n,P⟩⟩,⟨⟨w8,j5⟩,⟨k7,u0⟩⟩⟩,⟨⟨⟨v5,n0⟩,⟨p0,s9⟩⟩,⟨⟨plush1,plusred⟩,⟨plusumn,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤k-l+a+2*d-o-(a%2)+4*i+4*yy+2*v:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree63haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHaX63

section UnitCompanionPb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0≤ b)
 (I:0≤ -i+e)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (h4:0≤ a-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b1:0≤ 2*a+2*i+4*R+m)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusred:0≤ -g∨0≤ -yy):
 0≤k+a-d+2*o-z+4*i-2*T+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YD (YR (Y0 (Yad row68_27 (Y9 row68_11 row68_9)) (Y4 (Y7 row68_8 row68_4) (Y1 row68_17 row68_10))) (YY (YT (YW row68_2 row68_3) (YX row68_33 row68_35)) (YQ (YM row68_80 row68_19) (YG row68_114 row68_24)))) (Yw (YJ (YC row68_22 (YI row68_37 row68_154)) (YH (YO row68_433 row68_60) (Yy row68_30 row68_131))) (Yl (Yi (YF row68_45 row68_371) (YB row68_504 row68_164)) (Yh (Yj row68_12 row68_78) (Ys row68_79 (Yd (Yah (Ya (Yb (Ya (Yb (Ya (Yb XsH Xt) XW) XB) XbQ) XJ) XM) Xa))))))))
  (.d 23 0x8850503a0170c0a5830d0e92041416c848d03078a (.d 22 (.d 25 0x202c3008c067040c1220c8706 (.d 25 0xc0bb42a7029c3ab049408305a0327030709 (.d 28 0x20ca0e0602 (.d 27 (.d 17 0x41620b983cc2ae1d5041045412e043081848c3041920e068e (.d 13 0x9010507320b05051101840b850a830ea9040808910483020908080d880e02068810 0x9012a0b03050d01840b850a830ea50411048302040c840d8206880d)) 0x1082c78173d0a8f8753410061341048e810b434501b0500088b)))) 0x205902ea153029874c1260b3030688))
  ⟨⟨⟨⟨u,⟨I,A⟩⟩,⟨⟨P,h4⟩,⟨b0,x⟩⟩⟩,⟨⟨⟨V,c7⟩,⟨h,M⟩⟩,⟨⟨h6,b1⟩,⟨q,B⟩⟩⟩⟩,⟨⟨⟨a8,⟨h9,f2⟩⟩,⟨⟨j,e4⟩,⟨L,a9⟩⟩⟩,⟨⟨⟨D,a2⟩,⟨old62,plusaug2⟩⟩,⟨⟨plusaug26,plusaug80⟩,⟨plusred,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤k+a-d+2*o-(a%2)+4*i-2*T+2*v:=by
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
 refine tree63pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPb63

section UnitCompanionQa63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63qa {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (c6:0≤ z)
 (h0:0≤ m)
 (d3:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (u:0≤ -l+2*s-o)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤k-d+o+2*z+3*i-2*b+T:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycw k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YQ (Y1 (Y0 (Yad row68_11 (Y9 row68_25 row68_9)) (Y7 row68_8 (Y4 row68_18 row68_17))) (YT (YR row68_2 (YW row68_33 row68_26)) (YY (YX row68_35 row68_36) (YM row68_39 row68_114)))) (YH (YC (YG row68_60 (YD row68_38 row68_160)) (YJ (YI row68_816 row68_497) (YO row68_54 row68_12))) (YF (Yy row68_16 (Yw row68_31 row68_20)) (YB (Yi row68_430 row68_331) (Yl row68_89 (Yd (Yah (Ya (Yb (Ya (Ya (Ya XF4 Xq) Xaa) XeV) Xb8) Xb) Xa))))))))
  (.d 24 0x20c30a0602 (.d 24 0x221a4030584c90886072c0cc8103018788 (.d 21 0x221a402a584c90886072c0cc8103018788 (.d 24 (.d 25 0x20ca0c0602 (.d 25 (.d 11 (.d 16 (.d 12 (.d 23 0x20c902e40a882050788182058c145022404300070b 0x90d100b830b1109880811078205830383030d02a102080b) Za) (.d 23 0x486840b8616402a8850808220e0816181c303078a 0x90d102e30b202ad0a102090708163038c0c902070b)) (.d 23 (.d 16 (.d 12 0x90d120ca80b830b200a910a08060a05890503038303110221011300080e Za) 0x121a0832405c30b201544284041107040b0c0e1818300078c) 0x486820c90170c2c485020586070c0c8810300078a)) 0x221a6032106110a16132422181cb030788)) (.d 16 0x418509904141e6055020686 (.d 11 0x2434206030b101544282040907040b0c0e1818902078b (.d 18 (.d 25 0x121a1832185960aa21420244041107040b0c0e1818700878c (.d 25 0x486820c90180c2c885020586070c0c8810300078a 0x486900c90180c2c8850209040b0c0e1818302878a)) (.d 18 0x121a0c2c805510a10122020883820586070c0c180c300078c (.d 18 0x2434185860aa2142024102c30386062408180c700878b 0x20c2093023000604)))))))))
  ⟨⟨⟨⟨I,⟨g9,c5⟩⟩,⟨d6,⟨c6,h0⟩⟩⟩,⟨⟨d3,⟨h,M⟩⟩,⟨⟨u,S⟩,⟨C,p⟩⟩⟩⟩,⟨⟨⟨d1,⟨g8,a2⟩⟩,⟨⟨e5,score62⟩,⟨plusadv12,plusaug26⟩⟩⟩,⟨⟨plusaug29,⟨plusaug30,plusaug32⟩⟩,⟨⟨plusaug35,plusboost62⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤k-d+o+2*(a%2)+3*i-2*b+T:=by
 have score62:=row62c r pr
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
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree63qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r45;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQa63

section UnitCompanionQb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (t:0≤ 1-i-H)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (b9:0≤ 1+2*d-o)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (B:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (d2:0≤ 1+yy+v-g)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (rowX63:0≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*yy+2*v)
 (d3:0≤ -2-k∨0≤ k)
 (b6:0≤ -a+z∨0≤ -2+a-z)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R):
 0≤2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YD (YR (Y0 (Yad row68_69 (Y9 row68_11 row68_25)) (Y4 (Y7 row68_9 row68_5) (Y1 row68_17 row68_13))) (YY (YT (YW row68_3 row68_26) (YX row68_0 row68_35)) (YQ (YM row68_1 row68_20) (YG row68_205 row68_15)))) (YF (YO (YI (YC row68_19 row68_113) (YJ row68_47 row68_114)) (Yy (YH row68_14 row68_24) (Yw row68_37 row68_58))) (Yj (YB (Yi row68_74 row68_384) (Yl row68_518 row68_189)) (Ys (Yh row68_142 row68_587) (Yf row68_62 (Yd (Yah (Ya (Ya (Ya (Yb (Ya (Yb (Yb (Ya (Ya XpB Xp) X2) Xq) XB) XrP) Xg4) XaF) Xb) XM) Xa))))))))
  (.d 29 0x300b0130020e8604 (.d 17 0x305b0c30f3052088605 (.d 29 0x305b0c30f30520e8605 (.d 16 0x305a0830c30f3050605 (.d 17 (.d 26 (.d 29 (.d 27 0x20db0220e8603 0x382c50a1217142618649041e011836181c70f181a3c04183cd0012150c1410451018792) (.d 16 (.d 29 0x20820e8602 (.d 29 0x20d20e8602 (.d 29 0x1c16304050a1217142618649041e010c0e3878f010e040c1e680090a860a082260751018793 (.d 18 0x2416408243090f082420d2400905203a901870a 0x3c162c10030c948201c0216070f0f0a048b0340e020f02018283438301d5101888f)))) 0x2082804c0a41a5010685)) (.d 27 (.d 13 0x582d30c041b4c3c103480d060c0c089801305078a (.d 13 0x582d30c06014c3c103480d060c4c009828808878a 0x25059a86024120606040d8181cf43c0c0d090b0c0681c181a040307a0800d4141811050e0891)) 0x9058a182410482440d8a07243c485840d220014143044307078d)) (.d 13 0x1a1824104824d009e05140e887840692163404283050232003414a0443070790 (.d 13 0x90c240290f081a7010c1890024148088709 0x50a090b910c0509890485030303990f0606890b070609020307a900090a91051c08870711018813)))))))
  ⟨⟨⟨⟨f,⟨b1,d4⟩⟩,⟨⟨t,e1⟩,⟨b8,b2⟩⟩⟩,⟨⟨⟨b9,a3⟩,⟨a5,j⟩⟩,⟨⟨A,d8⟩,⟨c2,r⟩⟩⟩⟩,⟨⟨⟨⟨e5,B⟩,⟨n,c9⟩⟩,⟨⟨K,G⟩,⟨h,d2⟩⟩⟩,⟨⟨⟨I,J⟩,⟨rowX63,d3⟩⟩,⟨⟨b6,old62⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤2*k-l+a+2*d-o-(a%2)+9*i-3*b+4*yy+T+2*v:=by
 have old62:=row_d r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree63qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nd;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r40;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQb63
end ProofsCompanionQb63

section ProofsCompanionHb63
set_option linter.all false
set_option Elab.async false
section UnitCompanionHaU63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haU {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee restU restX restZ:ℤ}
 (d3:0≤ i)
 (F0:0≤ i-b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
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
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (l9:0≤ rB)
 (h9:0≤ 2-rB)
 (t3:0≤ rB-rD)
 (n1:0≤ -rB+rD)
 (b6:0≤ -1-d∨0≤ d)
 (u:0≤ -R+T∨0≤ -4+R-T)
 (b4:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug111:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug204:0≤ -(zz-restZ+(-2)*(g-yy))+(-4)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug226:0≤ -(uu-restU+(2)*(R-T))+(-4)∨0≤ (uu-restU+(2)*(R-T))-(0))
 (plusaug227:0≤ -(uu-restU+(2)*(R-T))+(0)∨0≤ (uu-restU+(2)*(R-T))-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut6:0≤ (0)-(xr-1*rB+restU)∨0≤ (xr-1*rB+restU)-(4))
 (pluscut7:0≤ (-4)-(R-1*T+uu-1*restU)∨0≤ (R-1*T+uu-1*restU)-(0))
 (pluscut8:0≤ (0)-(-1*R+T-1*xr+2*yr-1*uu+rD)∨0≤ (-1*R+T-1*xr+2*yr-1*uu+rD)-(4))
 (plushirestU:0≤ 2-restU)
 (plushirestX:0≤ 2-restX)
 (plushirestZ:0≤ 2-restZ)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusuu:0≤ 2*fee+restU)
 (plusux:0≤ 2*fee+uu-xr+restX∨0≤ 2*fee+uu-zz+restZ):
 0≤2*k-2*l+a-z+10*i-b+4*fee:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcE k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee restU restX restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ym (YD (YR (Y0 (Yad row68_6 (Y9 row68_69 row68_104)) (Y4 (Y7 row68_167 row68_7) (Y1 row68_9 row68_8))) (YY (YT (YW row68_4 row68_18) (YX row68_5 row68_115)) (YQ (YM row68_109 row68_105) (YG row68_2 row68_3)))) (YF (YO (YI (YC row68_33 row68_65) (YJ row68_0 row68_35)) (Yy (YH row68_1 row68_116) (Yw row68_191 row68_129))) (Yj (YB (Yi row68_130 row68_135) (Yl row68_179 row68_343)) (Ys (Yh row68_152 row68_237) (Yf row68_307 row68_344))))) (YK (Yx (Yz (Yo row68_60 (Yt row68_38 row68_284)) (Yk (Yv XE0 XEs) (Yg row68_45 row68_208))) (Yq (Yr (Yn row68_117 row68_309) (Yp row68_301 row68_233)) (YA (Yu row68_271 row68_267) (YE (Yd (Ye (Yc Xa (Ya (.neg (Ya (Yb Xc Xbp) (.mulL (-2) XjT))) XX)) (Yc Xa (Yb (Ya (Yb Xc Xbp) (.mulL (-2) XjT)) Xa)))) (Yd (Ye (Yc Xa (Ya (.neg XAf) XX)) (Yc Xa (Yb XAf Xa)))))))) (Y2 (YS (YP (YL (Yd (Ye (Yc Xa (Ya (.neg XAf) Xa)) (Yc Xa (Yb XAf XD)))) row68_12) (YN row68_16 row68_31)) (YV (YU row68_253 (Yd (Ye (Yc Xa (Yb Xa (Ya (Yb Xg (.mulL 1 Xm)) XaA))) (Yc Xa (Yb (Ya (Yb Xg (.mulL 1 Xm)) XaA) XD))))) (YZ (Yd (Ye (Yc Xa (Yb XX (Yb (Ya XnJ Xi) Xpg))) (Yc Xa (Yb (Yb (Ya XnJ Xi) Xpg) Xa)))) (Yd (Ye (Yc Xa (Yb Xa (Ya (Yb (Ya (Yb Xje (.mulL 1 Xg)) Xbd) XgC) Xf))) (Yc Xa (Yb (Ya (Yb (Ya (Yb Xje (.mulL 1 Xg)) Xbd) XgC) Xf) XD))))))) (Y8 (Y5 (Y3 row68_450 row68_568) (Y6 (Yd (Yc Xa (Yb Xu Xbp))) row68_428)) (Yab (Yaa row68_134 (Yd (Yc Xa (Ya XhB XaA)))) (Yac (Yd (Ye (Yc Xa (Ya (Yb (Ya XhB Xi) Xg) Xcf)) (Yc Xa (Ya (Yb (Ya XhB Xi) Xc) Xbp)))) (Yd (Yah (Ya (Yb (Ya (Yb (Ya Xu6 Xp) XB) Xgd) Xal) (.mulL 4 XU)) Xa)))))))))
  (.d 39 0x306282084e60a5178685 (.d 46 (.d 51 (.d 28 (.d 30 (.d 38 (.d 45 0xb0631080500a10c8d078213051e85000b05090c0d071016991b091d900f080f (.d 36 0x19020140221038243225078140c90120147a070b030380e13824306d070105c0d1b02476040f0911 (.d 49 (.d 41 0xd098a19204c381831e9e08143080a441684311476880880f078d (.d 41 (.d 43 Zb (.d 43 (.d 57 0xf10205e0719426328685d030663d0f42c3c070050f87a1850052400ac64168543146072328ec29090991 0x210815099d0c88130303071e8b0411068d0c04170618911b201c8d1d980f080f) 0x214a158602)) (.d 43 Zb (.d 43 0x214a158602 0xc02709ac32213304831e8c1050c1852c15885c71b147680f070e)))) (.d 43 0x215a18b010603 (.d 43 (.d 41 0x214a18b010603 (.d 41 (.d 57 0x331e8ca3b46072158c064169002b500520287c780e0ca1a0f4301e8586509852120bc0e2e818f1020991 0xd1e8c8ed00724a360c18860b8184c581e040e1c864643006162109a0840841a12040d008891) 0x214a158602)) 0x90085039309af0c8b0782131412091e910c3c158e1708189f1b111da00f080f))))) 0x19020500890ca1048e13051e870b25000c0e090c04170d1b091d840f080e) (.d 38 Zf Zg)) (.d 30 (.d 45 0x1418c840300a2191c1e182431e8a0014142860707102d346c28ec80f078f (.d 53 0x19080430081b038810c825078350485b1e88f002dc0e02b0580f0a00d0f8210c1e911934171e8199e81a8b51d879091340f0a14 0xc2041f008f81d54267a190d030f8f4642c26003d0c18884705a2033201a888d8f4764222380f0892)) (.d 38 Zf Zg))) (.d 29 0x20eb10219b1b0604 (.d 44 (.d 30 (.d 28 0x20ea0e310219b1b0605 0x390d81c020d0b8c40a290c8ac1e070481c7a3d00010380d0c064402b070e058141706066391b0e4700d1daa422140f0915) 0x210d8300850b91028f078304831e8c0e9500050c09100f070c1608198d1b0d1c051db908940f0813) (.d 30 (.d 52 (.d 60 0x15062a4202100a8432350789412291e93400130589c14050f8a43051100a41c5019a8068f11b1446e501e0a424500f0915 0x2042100744360968041510b8a820523843222283c1450482ba3d1f840005182c0370a00321f0574301508803fd0701d02c0a80664700d0b811b03a2380ae0780788482b80f0b98) 0x710805a4020690b86840a3b10c82a41e1a10487647a7280e94640017b0581fc280390f8214300d11020c05c0d019b2c0683b11d88c4248300f0b15) (.d 52 0x31e8a3b346c40d080f121b24322860908a2101c1e38385060a0a0c1218045000791 0x3ec4361290085242e5210290a41e5410d0504121591eb4203a7b900028c160370a00643e1550c0a44403e1070a40665401a0ac4760f1093ec422fb00f0b16))))) (.d 51 (.d 37 (.d 30 0x2881084024a072909948642c1e0606291e8a8589c00060d050f94860a442502e2819a88eca424a025500f0894 (.d 38 Zf Zg)) (.d 50 0x3182190602 (.d 50 (.d 30 (.d 38 0x1a1314324098703063d3c102860417222f086428ec80f078c (.d 28 (.d 42 0x4408581d5099a19084c38f450b101c343030a84170c32246c68ed00f078f 0x24083008c0e509943231e8c2c700103850c085451b147640f070e) Zh)) Zi) (.d 50 (.d 30 0x1c02703b42650c940c71e8c0050a1430417306491b347680f070e 0x90d9402503a4263078c0c51e8c0030a1430307186491b2476908a04a80f0711) (.d 40 (.d 60 (.d 38 (.d 30 0x8c02c213210c9b80c704c1a06231e8b8204c2842183614100b8946c8a3b400f088f 0x886c700a213141e380c4130a061c7a182030a1218141c30a0d1b1a3b4422809500f0792) Zm) (.d 30 Zn Zi)) (.d 40 (.d 30 Zo 0x90d9402503a4263078c0c51e8c0030a1430307185091b2476908a04a80f0711) (.d 40 (.d 38 0xc02b01984c3030c7a5050c28a14146c51d870a (.d 60 Zm (.d 30 (.d 28 0x28408710d8fc024f03a7426450c8741e08130fc7a290b0fc00440e1f4300d108741c0c199c4700d1d9c07871089604ab40f0916 Zh) Zg))) 0x3042142193010604))))))) (.d 29 0x20eb10219b1b0604 (.d 30 (.d 60 0x21020b008b039d09950c85030b1e890b040e8700150c051004170419951b941e2c0f0811 (.d 37 0x1680411038a2190541e128243d1e9401d184000f82c0b0a00a0d0243e0a86078170f23b14424a0094c80f0992 (.d 28 0x20ea0e310219b1b0605 (.d 44 (.d 36 (.d 50 0x3182190602 (.d 50 0x121b0c0e284c50c920f140c809031e8a18441c20b021912381078884480f0790 (.d 50 0x31e851d851b06190413a812030a0b079f070b0383030300880c 0x110d870087038f0787032012071e840e850a050c1f0704160c19111c0c1e19088c0f0811))) 0x190d870083038d098d0c890785049012071e8b000d0c0c16191c0c1e3108980f0810) (.d 58 0x16a1b10c020781c650d0820916c7a140749b0007a0b05428128340d0f82a182d470960e8b41e0f2122d42232094500f0994 (.d 21 (.d 41 (.d 40 Zn (.d 40 Zo (.d 40 0x900900a9904891e880ea1000305870a0906850c101410149016201d101e100f0810 0x19060900900a891e880e91000305870a0906850c08141016201d101e0901100f0810))) (.d 41 0x1106110d8900900a910d0904891e9100080e0305870a0906850c3014911c101e110890128812 0x11060900900a8904891e880e91000305870a050c08149016201d101e100f080f)) 0xb40225038502a11048f47a500e9d4000b0582c2841068243e150c1e058f01d1e07851090a404780f0912)))))) 0x443618043038a13141e286831e901d0c002860507082e1476884500f078f)))))
  ⟨⟨⟨⟨⟨d3,⟨F0,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨⟨I,d0⟩,⟨b0,e4⟩⟩,⟨⟨d5,C⟩,⟨g5,p⟩⟩⟩⟩,⟨⟨⟨⟨a2,E⟩,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨W,c0⟩⟩⟩,⟨⟨⟨M,h⟩,⟨Q,a5⟩⟩,⟨⟨F,d4⟩,⟨c1,y⟩⟩⟩⟩⟩,⟨⟨⟨⟨g7,⟨l9,h9⟩⟩,⟨⟨t3,n1⟩,⟨b6,u⟩⟩⟩,⟨⟨⟨b4,e3⟩,⟨plusadv12,plusaug0⟩⟩,⟨⟨plusaug111,plusaug2⟩,⟨plusaug204,plusaug226⟩⟩⟩⟩,⟨⟨⟨⟨plusaug227,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusboost63,pluscut6⟩,⟨pluscut7,pluscut8⟩⟩⟩,⟨⟨⟨plushirestU,plushirestX⟩,⟨plushirestZ,plusintD2⟩⟩,⟨⟨plusred,plusuu⟩,⟨plusux,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haU (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha true (k+4*H) o l a g yy R T v fee):
 0≤2*k-2*l+a-(a%2)+10*i-b+4*fee:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine tree63haU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) (restU:=((uu)%4)) (restX:=((xr)%4)) (restZ:=((zz)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHaU63

section UnitCompanionHb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (f6:0≤ k+2*i)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a8:0≤ -2*l+4*i+3*m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (D:0≤ 2+yy+v-g)
 (f9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (f5:0≤ -4-k+2*z∨0≤ k-2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (k5:0≤ -zz+rA∨0≤ -2+zz-rA)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (pluscut3:0≤ (-4)-(4*v-1*xr+rB)∨0≤ (4*v-1*xr+rB)-(0))
 (pluscut5:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-l-s+a-3*z+9*i+2*yy+H+v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Yct k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YB (YM (Y1 (Y0 (Yad row68_11 (Y9 row68_7 row68_4)) (Y7 row68_5 (Y4 row68_13 row68_10))) (YT (YR row68_94 (YW row68_2 row68_3)) (YX row68_33 (YY row68_26 row68_0)))) (YJ (YD (YQ row68_79 (YG row68_35 row68_80)) (YC row68_1 (YI row68_108 row68_15))) (Yy (YO row68_123 (YH row68_95 row68_81)) (YF (Yw row68_29 row68_14) (Yi row68_22 row68_40))))) (Yg (Ym (Yh (Yl row68_28 (Yj row68_37 row68_454)) (Ys row68_60 (Yf row68_181 row68_209))) (Yz (Yo row68_180 (Yt row68_537 row68_21)) (Yv row68_124 (Yk row68_632 row68_455)))) (Yu (Yr (Yx row68_635 (Yn row68_398 row68_538)) (Yp row68_817 (Yq row68_54 row68_163))) (YK (YA row68_164 (YE row68_112 (Yd (Ye (Yc Xa (Yb XX (Ya (Yb Xb9 Xnb) Xe))) (Yc Xa (Yb (Ya (Yb Xb9 Xnb) Xe) Xa)))))) (YP (YL row68_604 row68_27) (YN row68_6 (Yd (Yah (Ya (Ya (Ya (Ya (Yb (Ya (Yb XpB XS) Xp) XcN) XrP) XaJ) XR) XE) Xa)))))))))
  (.d 35 0x90194025188846303245e5140707 (.d 39 (.d 16 0xd0d8d018f008a0811188c138703830e8c118d0f8b010517b91803069905880f (.d 18 0x8243879b01a60130209815318a027140e283910f8e021c5ea8c1105878f (.d 45 (.d 12 0x206213b0fb058604 (.d 38 (.d 20 (.d 41 (.d 42 Zp (.d 42 Zq Zr)) (.d 41 Zs (.d 41 (.d 42 0x718b46031798546148c3c40a0825408141c303bc06700870d (.d 42 Zq Zr)) Zt))) Zu) (.d 44 0x409521e5406c8044080615140a88c50060a0e184c1884c16042d245ec8c05068791 (.d 41 (.d 42 Zp (.d 42 Zq Zv)) (.d 41 Zs (.d 41 (.d 42 (.d 20 0x209461e4c06380440808141c62381c6148c2a105818bd118078d 0x409470f310193008c08020a13188d03870112148e1504160717ab18080e) (.d 42 Zq Zv)) Zt)))))) (.d 19 Zw (.d 19 0xd040809050d850f05019100860815029118a013a107210f900985178706b5058810 (.d 36 (.d 38 (.d 20 0x618c5211781c2d22c50210980e1200e1c03c2e0d8584c0a060130fc1e4e83839068e20b05c104880c5b008992 Zu) (.d 41 (.d 20 Zx 0x38128b0f2980d3c026810050a9d81418287e31090b9483cc04e5a0e08121887c80263e020c14840b42c5e923071058896) (.d 41 Zs (.d 41 (.d 20 Zx (.d 42 0x809490f3f01a1009008030a820a19188d0384130901161492150917bf18080f (.d 42 Zq 0x809490f2d01a1009008030a9302820a19188413090104148c150917ad18080f))) Zt)))) 0x440924406510081c2a370290462510c03c0819038243a50121744450098a4040c168445e81180c41a61058913)))))) (.d 16 0xd018f008a08190511188c1387038d10030e8c118b010517b9180306880e (.d 18 (.d 46 (.d 41 (.d 43 0x3c120a4062880450081920a00c0a288c4501381a07144403108c050e0882911056048bda9180990 (.d 43 ZB ZC)) (.d 41 Zs (.d 41 (.d 43 0x209070f2d0193008c0811051318850385070701121492158717a718080e (.d 43 ZB ZC)) Zt))) (.d 20 0x7824950194020150b11c0a780a14462290c1404e350394440290702846050e0740428170245eb5180912 (.d 41 0x140245da03051008f00401942c21e050960a0f08c4324303c027175038f0880398460321c0d1010960a43205c0622f655180a93 (.d 41 Zs (.d 41 0xc80929840610f008e60200b50b06bc0a10e0a1094621690c0e604e325038e64400470e804c383d1010870521681702c45e9b1180b13 Zt))))) (.d 46 0x48094161e2bc0212040190a8720a144621885c10138220704440018744a118602e12c5e8d8c01f140991 (.d 37 0x409490f3101870b0904b105090893029918ad0c8d0c03022c13ac128c170917a9180811 (.d 20 0x11a094410d23301939009680800d0b1b702abc0a169188190c1281389b03969101f5070130e040128181702517a0f180a13 (.d 38 Zu (.d 44 0x9518ad11802517810170e416070138d813071100130e8110c0650a8c009460080110683d041450186701213008a12 (.d 41 0x280924c40639808039c2c35d02855028399188824303981390140e3991000bc3803c1305ac042a8148690582081701745e94d180b13 (.d 41 Zs (.d 41 0x280258da0311b008a80400642c14a050740a0d28c40c4302a0271bd038a88800ac3a27e020e8148560b00c05c0aa2f419180a93 Zt))))))))))))
  ⟨⟨⟨⟨⟨q,⟨K,p⟩⟩,⟨J,⟨c6,a9⟩⟩⟩,⟨⟨f6,⟨d4,A⟩⟩,⟨U,⟨V,x⟩⟩⟩⟩,⟨⟨⟨c0,⟨t,e2⟩⟩,⟨d0,⟨M,a8⟩⟩⟩,⟨⟨C,⟨n,b9⟩⟩,⟨⟨S,Q⟩,⟨c4,c3⟩⟩⟩⟩⟩,⟨⟨⟨⟨c1,⟨E,D⟩⟩,⟨f9,⟨d9,F⟩⟩⟩,⟨⟨g3,⟨d5,l6⟩⟩,⟨h3,⟨f5,e5⟩⟩⟩⟩,⟨⟨⟨k5,⟨g2,d3⟩⟩,⟨score62,⟨plusadv12,plusaug0⟩⟩⟩,⟨⟨plusaug2,⟨plusaug81,pluscut3⟩⟩,⟨⟨pluscut5,plusnnB⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-l-s+a-3*(a%2)+9*i+2*yy+H+v:=by
 have score62:=row62j r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree63hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHb63
end ProofsCompanionHb63

section ProofsCompanionFourM64
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64fourM {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (m3:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -xr∨0≤ -yr)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (g3:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (a4:0≤ -1-d∨0≤ d)
 (d5:0≤ 2-d∨0≤ -3+d)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (f5:0≤ -d∨0≤ -1+d)
 (k3:0≤ -4-yy+g-yr∨0≤ yy-g+yr)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug122:0≤ -(R-T)+(0)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(2*yy-2*g+zz)∨0≤ (2*yy-2*g+zz)-(0))
 (pluscut5:0≤ (-4)-(4*g-2*zz)∨0≤ (4*g-2*zz)-(0))
 (plusintA:0≤ -a∨0≤ a-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusuu0:0≤ -uu∨0≤ uu-4):
 0≤2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yo (YC (YW (Y7 (Y9 (Yad row68_6 row68_11) (Y0 row68_25 row68_7)) (Y1 (Y4 row68_9 row68_8) (YR row68_4 row68_18))) (YM (YX (YT row68_5 row68_17) (YY row68_13 row68_10)) (YG (YQ row68_2 row68_3) (YD row68_33 row68_26)))) (Yi (YH (YJ (YI row68_0 row68_79) (YO row68_35 row68_80)) (Yw (Yy row68_1 row68_36) (YF row68_20 row68_39))) (Yh (Yl (YB row68_15 row68_95) (Yj row68_81 row68_29)) (Yf (Ys row68_14 row68_24) (Ym row68_23 row68_22))))) (YP (Yr (Yk (Yz (Yt row68_40 row68_28) (Yv row68_37 row68_56)) (Yx (Yg row68_72 row68_70) (Yn row68_539 row68_400))) (YA (Yq (Yp row68_456 row68_142) (Yu row68_45 row68_543)) (YK (YE row68_210 row68_156) (YL row68_55 row68_545)))) (Y5 (YV (YS (YN row68_54 row68_163) (YU row68_725 row68_61)) (Y2 (YZ row68_164 row68_12) (Y3 row68_16 row68_31))) (Yab (Y8 (Y6 row68_112 row68_331) (Yaa (Yd (Ye (Yc Xa (Yb XX (Ya (Yb XaJ XN) Xi))) (Yc Xa (Yb (Ya (Yb XaJ XN) Xi) Xa)))) row68_806)) (Yae (Yac row68_815 row68_62) (Yaf row68_814 (Yd (Yah (Ya (Yb (Ya (Yb (Ya (Ya (Yb Xco Xbv) X0) Xfu) Xaa) XeX) Xc3) Xs) Xa)))))))))
  (.d 50 (.d 47 (.d 25 (.d 35 (.d 55 0x1b43a1460b0b9098108383647e07a0401f1406c8400dc301b02f0480cb600dc2b41a10a000bd030a8f 0xb0e8b09090e0507051fa10205080505101184179c0c85048719a11b3c1b870689030811) 0x543a2a12110e0b838247e82040f02948408046502f380ca08d86c1ad6001103088f) (.d 25 ZD 0xa1d141628483098a0e0c7e48408179819141260c911b0e0d0c101800d078790)) (.d 45 (.d 23 (.d 37 (.d 61 0x31b21e8602 (.d 61 0xcc160a804050d83c250502e02838150a8623f024500b0b40b04b003d0341a228203903098f (.d 61 0x5058c02212882e30e0c2a902185a51a887ad04070b (.d 61 0xc16425216982546a83d5030687 (.d 61 0x109485a43d5040684 (.d 61 0x182cc12a3521e8684 0x505884a30e2408616941281ea4105030709)))))) (.d 42 0x50e8282c204a0a1c4015088384408102d030501860446a620d1103088d (.d 55 0xd0e890918128b0e04150909851fad02031414168705030c201ba504080e (.d 61 0x31b21e8602 (.d 61 0x250e819090481282015019098491f8210201114013050070c0501ba401e83104029030a0e (.d 61 (.d 25 0x1c3a382c70918251c3840a85073204305a60647049037107ac820d07878f (.d 25 0x50e8905870085091012860b890e070aa102101685050817880c841b821ea1040810 0x50e8905870085090812860b890e070aa10210168505080c8819041b821ea1040810)) (.d 61 0x2874505902514388810816860a0c3080f5103078a (.d 61 (.d 25 0x28745091025143820a8509a204205a182880c8609306e20f4d04078e (.d 25 0xa1d141628045092025102e387050ab204305a28288179019206e10f59040790 0xa1d141628045091025102e387050ab204305a282880c9032206e10f59040790)) (.d 61 0x182cc12a3521e8684 0x3058c38902105a304906e81e94105030709))))))))) (.d 37 0x2416280461284170c381854902142d346a8820503078b (.d 55 ZE (.d 25 0x50e8e0b1402284881284171c38183830ab204305a182880c8c370c1a98207030791 (.d 25 0x143a282c5008a12404a105c50e0615440840b4505102f203220dd104078f 0x143a282c5008a12204a105c50e0615440840b45051019206420dd104078f))))) (.d 55 ZF (.d 59 (.d 17 (.d 52 ZG (.d 52 (.d 35 (.d 25 0x343a1a12090e048fc8408120508168782880223023280c8782410688236601b888f (.d 25 ZH ZI)) (.d 25 ZJ (.d 25 ZK ZL))) 0x208a1a0602)) (.d 35 (.d 25 0x170e8143617090647e35028e44434168e40e38088b046110197032c11b3006e1c1d8341a65078911 (.d 25 ZH ZM)) (.d 25 0xb0d8447e1502824442a168d40e080885846290188032811b2006e041d8241a0907890f (.d 25 0x130d8447e050282444321686420450383846490188032811b2006e041d8241a0907890f ZN)))) (.d 17 (.d 52 ZG (.d 52 (.d 25 (.d 35 0x123f101685828440e50111011880bc444220190b04820d1046c8037081d888e ZJ) (.d 25 (.d 35 ZH ZK) (.d 35 ZI ZL))) 0x208a1a0602)) (.d 35 (.d 25 0x50e8243605090647e19028e05a0b051040e20088a04621018805e380c82c12c11b3006e0d068911 (.d 25 ZH ZM)) (.d 25 (.d 39 0xb0d8143c111f8540a2a168d40e04138402216118a406081788032811b2006e0906890f 0x286c247e1205141681828640e082708088608c440620190304840c9046c803705068890) (.d 25 (.d 39 0x130d8143c111f8140a32168442045038104e0e1192406081788032811b2006e0906890f 0x2436123f1816848400c14420704138408c840620190304840c9046c80370506888f) ZN)))))))) (.d 23 (.d 55 (.d 25 0x6d058360b835098370b0030706d1f8190200d140480c8d8193601b83b068610008d030a0e (.d 25 0x1416105c30986160c7e284040c9032406e1834303078b 0xbc160d05c1b0b0423f01408018a007050501910064800dc0d068360807c000883c2303098f)) (.d 44 (.d 25 ZO (.d 25 ZP 0x982c282e061c0b0b048fc2408060a100c820b060648236061b828343c10120f0b030890)) (.d 25 ZO (.d 25 ZP 0x590581b0d8340b8350b0791f80f140110504d018480c83416088193c11b0d01b821068090786d030a10)))) (.d 55 (.d 45 (.d 37 ZQ ZE) ZF) (.d 36 (.d 25 ZO (.d 25 (.d 37 ZR 0x4436100940b070523f144202080c20120a01918064a08d8161b83e0d05c10308503b03098f) (.d 38 (.d 44 (.d 35 (.d 47 ZS (.d 17 (.d 52 ZG (.d 52 (.d 62 (.d 43 (.d 48 0x50f060b890e070b210210158413100893010812181618183019081a111ab104110a0811 (.d 48 ZT (.d 48 0x143c105c30b202b104c80447011024205840c10191034446a8820903078f ZU))) (.d 48 ZV (.d 48 ZT (.d 48 0x30f020b850e030b0d0f9102101589060213070104120c1608180c1f210411078810 ZU)))) (.d 26 ZW 0x421d16c02108484910014170a034108700b0b0223f204082483130088802318032080c8811b1c4371207c0482019030994)) 0x208a1a0602)) (.d 26 (.d 37 0x70f1812940d051f8906061324089811a417880c8c19211b081b8904090a080f ZX) (.d 37 (.d 52 ZG (.d 52 (.d 43 0x30d890f1a12a0158813200890118901a01786161819101a191a890a0d03080f (.d 48 ZV (.d 48 ZT (.d 48 0x50e85090c12820b850e030b11021015890607010811880c8c160818210411078810 ZY)))) 0x212a08a11a17a1a0605)) (.d 60 0x309430e1204184850b0819223540784851503078a (.d 52 ZG (.d 52 (.d 43 0x50d8b0f1c12a8158a1328089101a81788121819141a0d1a8c1e050a080e (.d 48 ZV (.d 48 ZT (.d 48 0x186e30c0c16202b204a287470e041a2032105c30b0a123418f821902078f 0x130eb582df40226122a12830686c38da040314200acc4180c240c0c9d0b1c0601032150a0891)))) 0x212a08a17a1a0604))))))) (.d 26 (.d 47 ZS (.d 17 0x70f140d051f8906061324088c118c12080c8c19211b081b8904090a080e (.d 37 (.d 62 ZZ Z0) ZX))) (.d 47 ZS (.d 17 (.d 60 Z1 (.d 43 0x9804243c0417080d038700c2c320420158409980222c231012030b0606424370d030890 (.d 48 0x243c1705c080d0521c0bc2c188fca1020202b0204c3980810120c01918058580c10019302361006e90820990a0993 (.d 48 Z2 (.d 48 (.d 62 Z3 Z4) Z5))))) (.d 62 (.d 52 ZG (.d 52 (.d 43 0x286cac3c6a1f4015950990022220340178a09030586032201a188d4d07c221419030890 (.d 48 ZV (.d 48 Z2 (.d 48 Z3 Z6)))) 0xc3ca1f213204505e83441f0687)) (.d 37 (.d 48 0x211002a0b8080d0090e02b0b0411f8210206701010118800c8a0180c0192011b0a01b8201f01106881040790a0a12 (.d 48 Z2 (.d 48 0x1c3609100304a0a0b808340b0b0447e190106406200c8986010192046c2e1b8207c05068bc1019030912 ZY))) Z7)))))) (.d 57 0x31b21c8602 (.d 57 0xd0d80c1c191f8145013028240e290186058461bb00720706890b (.d 57 0x410d80d0f003070791f8111400c130e101818120300c86816020193c11b1361b86a1c81f068390a0a10 0x5c021086c0d0f02c1705c2c188fc290281826204060c090600c8502c04064c08d88e1b8b0390641a1883c11030993)))) (.d 37 Z8 Z9)))) (.d 38 (.d 35 (.d 26 (.d 47 (.d 25 ZO (.d 25 ZD (.d 45 (.d 58 (.d 37 ZQ Zaa) (.d 48 Zab (.d 48 0x943a110089424100b84c38110b1240849110685a0a11b605e9a121203240181207411040242825030912 Zae))) (.d 60 (.d 44 (.d 49 Zaf (.d 49 Zag (.d 57 0x31b21c8602 (.d 57 Zah (.d 57 0x21ca1e0602 (.d 58 Zai (.d 17 Zaj (.d 37 Zak 0x143a0601050904094082e601a090e0185884084222600884064405830310a1b840e48074503c21030893)))))))) Zal) (.d 42 Zam (.d 49 Zaf (.d 49 Zag (.d 58 Zan (.d 17 Zaj (.d 44 (.d 46 (.d 41 Zao Zap) (.d 59 Zaq Zat)) Zal)))))))))) (.d 17 0x4e1e2303401870251f82a0401c502083026132481101046280905c19242361406e1e820110a0990 (.d 37 0x270f1a8252303401870251f82a0401c502083026132481136046920bc5c19242361406e1e820110a0991 0x270f1a8252303401870251f82a0401c502083026132481101046920bc5c19242361406e1e820110a0991))) (.d 44 (.d 60 (.d 47 (.d 49 Zaf (.d 49 Zag (.d 25 ZO (.d 25 ZD (.d 58 (.d 37 Zak 0x61d0c24209450e0e0e4408c8409108819205818d481d1c3c1c1a28511030790) (.d 17 Zaj (.d 57 0x31b21c8602 (.d 57 (.d 37 Zak 0x2687412416130250911f818810064500222202b0501804409c30170374801c8080e8220780320d0f1030a90) (.d 57 0x21ca1e0602 (.d 48 Zab (.d 48 ZT (.d 48 (.d 42 (.d 37 Zak 0x50e8812b0150902911107053008830c091a901d1906880b) (.d 59 (.d 37 Zak Zau) Zav)) 0x300b03a1821c8604)))))))))))) (.d 17 Z1 (.d 37 Zak 0xdc02c0128182e180d0a438070b28408310630022c0179405840190586e801e0a428a1030910))) (.d 42 Zam (.d 47 (.d 49 Zaf (.d 49 Zag (.d 25 ZO (.d 25 ZD (.d 58 Zan (.d 46 (.d 17 Zaj (.d 41 (.d 45 (.d 37 ZQ 0x1d0e84c021d090e04a020b82034250e18054030b0205299020145048168203248188686e91040911) Zao) (.d 45 (.d 37 ZQ 0x210e8dc0221091004a060b86034290e01c2c2014a840841111405ac0089003230188586e401d20410290a0913) Zap))) (.d 59 (.d 41 (.d 56 (.d 48 Zaw (.d 48 ZT (.d 48 (.d 45 (.d 37 ZQ Zac) (.d 17 Zaj Zax)) Zay))) (.d 48 Zaw (.d 48 ZT (.d 48 (.d 37 Zaz ZaA) Zay)))) (.d 56 (.d 17 Zaj (.d 37 0x643a070d864242a128d05205141e444310804406a8179e0481e161e46aa01c0f07649068910 0x843a2d8042109080250282e14068190e016161805230810c1111801110032180b0071aa00381807618834190a0993)) (.d 48 Zab (.d 48 ZT (.d 48 (.d 37 0xa1d1424309430e082924084889108302f40484064a1622351076882090a0790 ZaA) (.d 37 ZY ZaB)))))) Zat))))))) (.d 17 (.d 43 0x9804243c0417080d038700c2c320420158409980220c231612030b0606424370d030890 (.d 25 ZO (.d 25 0x61221328410228194190686 (.d 48 ZaC (.d 48 ZT (.d 48 0x50e8d008509020b860d0b0e030b29021015950620088811880c8c1602181e1b9b040811 Z5)))))) (.d 41 (.d 48 Zaw (.d 48 ZT (.d 48 (.d 43 (.d 62 0x94025b0f0102e100d03438050b2543e3102100565a13300220c11b005e0c160c064241ba507c19030912 (.d 37 0xd0e8221b03424388810212806282e05664044e01187a033205e010b0701907a350d078380f859068991 0x143a0d008a44080128183448159e022030c1e05e28190246a141e0a07c1906890e)) (.d 62 Z3 (.d 37 0x190e8c848a440cc250f0e208101450120c2008a808c805e642c28191c8d4a07ca2080d030891 0x990e8850086d090e1103d0128420d0a30e2ad02013140a9062a0088170c2a017944160e0190381b8e01f2190404d030a13))) Zay))) (.d 52 ZG (.d 52 (.d 49 Zaf (.d 49 (.d 48 0xa0b84068643816166102088301c04602c2018200c50064c208190a088d (.d 48 ZT (.d 48 0x700840b860d0b0e050b0814a9020d0614160a1830189019081bab04080e 0x1b05ad00860d0b0e0814a9020d061416201830189019041b910a080d))) 0x218a1a0602)) (.d 37 0x212a08a11a17a1a0605 0x212a08a17a1a0604)))))))) (.d 25 ZO (.d 25 0x90e8486c4424120e0d1f84098e420520710119080ce032402c1019038cd846cb0370f068891 ZaD)))) (.d 44 (.d 47 (.d 25 ZO (.d 25 ZD (.d 45 (.d 58 (.d 37 ZQ Zaa) (.d 48 Zab (.d 48 Z2 Zae))) (.d 60 (.d 49 Zaf (.d 49 Zag (.d 57 0x31b21c8602 (.d 57 Zah (.d 57 0x21ca1e0602 (.d 58 Zai (.d 48 Zab (.d 48 Z2 (.d 48 (.d 17 Zaj (.d 42 0x90da60a8147e22051911080b4104c0e0a1903a40440c304203080c908d8606e303a29068891 (.d 59 (.d 26 Zaq (.d 37 Zak Zau)) Zav))) 0x300b03a1821c8604))))))))) (.d 42 Zam (.d 49 Zaf (.d 49 Zag (.d 58 Zan (.d 17 Zaj (.d 46 (.d 41 Zao Zap) (.d 59 (.d 56 (.d 41 Zax (.d 26 0x40d288902283821d8685 0x2601090d8105c20340616051f900a4e444202d39039c04484061019211b0d0ddb070383b29068892)) (.d 48 Zab (.d 48 Z2 (.d 48 (.d 26 Zaq (.d 37 Zaz ZaA)) (.d 26 Zaq (.d 37 ZY ZaB)))))) (.d 48 Zab (.d 48 Z2 (.d 48 Zar Zas)))))))))))))) (.d 17 (.d 52 ZG (.d 52 (.d 60 (.d 26 0x50f100d030e09020906041320088211881202160819081b881e0503080e Z1) (.d 25 ZO (.d 25 0x61221328410228194190686 (.d 43 (.d 26 0x30f1034415884cc0890484190707 0x13008543c020b82034030b1405614132402228120c064181a01c6a181e090d) (.d 62 (.d 48 0x143c0a0b82c2c111f8104c1f0102048200c8a060301902068811b0806e21040842811078910 (.d 48 Z2 (.d 48 (.d 26 0x70f020b940d030b051f89060613240887010c12080c88180c19211b101b91040810 Z3) (.d 26 0x9058900870f140d051f8906061324088c12080c88180c19211b081b890a080f Z5)))) (.d 41 (.d 48 Zaw (.d 48 Z2 (.d 48 (.d 26 0x81b885881590522118c3880d20229062410902070b Z4) Zay))) (.d 26 ZW 0x4c0209100082e080d00c2c111f8605209060c022200c84064811b0686e081f02410210a0910))))))) 0x208a1a0602)) (.d 26 (.d 37 (.d 25 ZO (.d 25 ZR (.d 62 ZZ Z0))) 0xf0f28094d034061c0d1f868100c50320c0e1336045b05e082c2419308d8606e3a08090a0891) (.d 45 (.d 37 ZQ 0xdc02c0128182e180d0a438070b2840831061405ac008b005e40190586e81040a42821030910) (.d 25 ZO (.d 25 0x443607070647e17028805a31080440e41018c03220193046c5a1b84c1a210a090e (.d 43 (.d 62 0x2601310f0105c20340e1c030b2887c6408402b3013300441846c02f06160c0c8486ea03e0d030892 (.d 37 0xb0d8444012128447e10158085a29018803218192046c081b8407c11068a4281d03090f Z7)) (.d 62 (.d 48 ZaC (.d 48 Z2 (.d 48 Z3 Z6))) (.d 48 0x21100260b8080d0270b0411f8181685b01018118800c890180a0192011b0b01b8201f01106851040690a0a11 (.d 48 Z2 (.d 48 0x490d8391002e0b8100d02f0b0791f808158901685b01121018f00c8a8183c11b2401b8381f01906879030a11 (.d 37 ZY Z7)))))))))))) (.d 25 ZO (.d 25 0x50d851f8908110384119101880c8c160319a11b201b8306880c ZaD)))) (.d 35 (.d 37 (.d 25 ZO (.d 25 ZR Z8)) (.d 25 ZO (.d 25 0x310e8c42440128443833070247e41020c04cd10808046700c98064411b1386e370683c1003030911 Z9))) (.d 62 0x343833070647e610f8e40805141804cc1080604660193046c4e1b9807c370685c1013030910 (.d 25 ZO (.d 25 (.d 37 ZR 0x190e990919103012850e03098d07031f910235080811b40c9819111b121b981f0f0683040812) (.d 37 Z8 Z7))))))))))
  ⟨⟨⟨⟨⟨⟨w,D⟩,⟨g9,j⟩⟩,⟨⟨c6,e0⟩,⟨y,f7⟩⟩⟩,⟨⟨⟨t,p9⟩,⟨f3,C⟩⟩,⟨⟨d6,r⟩,⟨b6,x⟩⟩⟩⟩,⟨⟨⟨⟨f,g6⟩,⟨J,a8⟩⟩,⟨⟨u,b7⟩,⟨b1,S⟩⟩⟩,⟨⟨⟨h6,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨N,k6⟩,⟨e4,h7⟩⟩,⟨⟨m3,Q⟩,⟨e8,g3⟩⟩⟩,⟨⟨⟨d3,c2⟩,⟨a4,d5⟩⟩,⟨⟨n4,e7⟩,⟨f5,k3⟩⟩⟩⟩,⟨⟨⟨⟨plusadv12,plusaug0⟩,⟨plusaug122,plusaug14⟩⟩,⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plusaug93,plusboost62⟩,⟨pluscut0,pluscut5⟩⟩,⟨⟨plusintA,plusone62⟩,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64fourM (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four true (k+4*H) o l a g yy R T v fee):
 0≤2*k-2*s+2*a+1*d-2*(a%2)+8*i-8*b+2*R:=by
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine tree64fourM (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - pc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionFourM64

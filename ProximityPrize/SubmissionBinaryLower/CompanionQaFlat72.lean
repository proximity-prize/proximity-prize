import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x3152180602
private def Zb:Proof:=0x90694884443a3e08091b18800244a26091113038ac485e7030291a038d56416120c090c8891
private def Zc:Proof:=0x110f8ae0706110843040090901d1b02d0e00e0b969000e81001111819048090a0c51520d158681688d1a0551a9090581d060b50c8a15
private def Zd:Proof:=0x150f85038a4424208150f0783c246ce20002100a8242c28722a25158c0bcf86010311419148d16416120c250c8895
private def Ze:Proof:=0x90f86071510890e8704090f0907851b020bb9000512850a1d150d15a4181219151a0d1aad0585060d0c8815
private def Zf:Proof:=0x290f8ac070591084f04015090211b0490e0100b97100114100291181f0482f018150a0e11528b158a11a0331a93905821060b90c8a15
private def Zg:Proof:=0xc90f82d04065090291b0c90e0030d0d9010be100c91188b018650a029130ed1520915a80168c91a0f1058151383d060a13
private def Zh:Proof:=0x310f85110827040310f071090e00a859098111b0e10082d028130482d020390186115297158b817016198511a0b10580913811060410c8a16
private def Zi:Proof:=0x710f80f040b5090f80a8111b0710e1f1008050d1830102011071118030482d018390a0691532715b6016810188511a04105839060a15
private def Zj:Proof:=0x791087c0c0950400b078191b021081510003f028c010071048a91522915910188a4190791a0491a90905819060a90c8a13
private def Zk:Proof:=0x780606843a2360800d078288d80542068200039029480883444a25e091010d85780c1244c5ae291911a0ad8d51c41623227051060a94
private def Zl:Proof:=0xa442180c0dc100d078246c7100050402d048c45441158705e24180b864291a22416051382418390c8912
private def Zm:Proof:=0x120941d1081c10144441c068190483a201843c088f4d1010622803c2c028a470178203514476188f1210683a070441cbc8004d0d8996
private def Zn:Proof:=0x361283a211c4163c888460d04a09074403a878191ea02020ec500785815149502f2906a3c8ec491e2120d0641cfe800650d8995
private def Zo:Proof:=0x44425b07838340d0484440340c06c26091e8a43a0e11b6404230b0e05e46188d86a291d8647831068241c290d8914
private def Zp:Proof:=0xb1089078b100a0c031eaf0e840c950124120b0b031486160e178e1a921c981d0b1d871e03070f000814
private def Zq:Proof:=0x38824015058148880343a0121f0070a00a06002c2a0123401d0daef08c01c4c010252410602482805c4e01c2f0081807d0c40a46401633059068a96
private def Zr:Proof:=0x313a168602
private def Zs:Proof:=0x543e180c01c1021099042c051a124042d018340823128744ec914270540417054645d060141a1d0c8912
private def Zt:Proof:=0x543e1c0c01c1021099042c051a124042d0183c0c090583c0a0d0201c4a1d13b2450a4150f05c15190b4181d0c8914
private def Zu:Proof:=(.d 24 Zs Zt)
private def Zv:Proof:=0x1188548c43a1220e033040c805c4442c082120511a1e086d5840208e090b7020f085018c504e02e191190a98cd0441823224051068a94
private def Zw:Proof:=0x9d90a93b21d03fc101a405c0510802d2344384360108693b10081e206066c120d98106910a0072270c5c503fc0b8709190e2e334924182588902a9068b95
private def Zx:Proof:=(.d 23 Zv Zw)
private def Zy:Proof:=0x1150a9150e851050990400d080391a00f08a2900833030a00f0530488b0a03b1195113aad1422c14919190c519a650601d12039068a15
private def Zz:Proof:=0x290a8a43a1c079843e2f040246871008203c230484c08150a0e44e37140405238168205c291901c66b9060241a110c8915
private def ZA:Proof:=0xc9060c446380c87414091c01c22590e1204e71010441a1d0582c0c09160a46c311b84410191504400390d0913
private def ZB:Proof:=0x382125060c88c28321e13051c168706408382617030c8143c2a0a2c58170a8d85c101a2a05070892
private def ZC:Proof:=0x28c1281b4180491180543c00d1c02143802b0d80304e00c0c230048029010028503610681b4160211480285e1901900f46c0051b8b13
private def ZD:Proof:=0x382125060c88c28325a200909028e0b438b2021013028143c2a0a2c2c168a8d8546e1a2a05070892
private def ZE:Proof:=0x2a20c3c446308788505006100a470dc870281385018304040381c30140920b174528c0b45417992360946e1483805000994
private def ZF:Proof:=0x3612838215e4184888c460c84a0a074403a874191c2121c404041d0a00f0a82a292a05a520c4791b092370641cfe800650d0995
private def ZG:Proof:=0x390b070211c4184c88c1d05022384843808060710102e0701416138181d0a83a291c458380b410188a2360c46e0882011070995
private def ZH:Proof:=0xf10b07808478418482230790500b8400e4708921c0381381c06078404086070901101282c1e42a09a29189161540b44646c15237039070a95
private def ZI:Proof:=0xe42c3810ae418691185032091c3243803048204e71010240c1d0a8405e36190a46c451b824101d150241c2d000914
end
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part0 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcA k l s a d o z i b yy R H T v w g m xr yr rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YF (YY (Y4 (Y9 (Yad XaM XaE) (Y0 XaR XJl)) (YW (Y1 Xus (YR Xaz XP)) (YT XaV (YX XaN XC)))) (YI (YG (YM XaK (YQ Xx Xxn)) (YD XO (YC X9 Xcc))) (YH (YJ XmZ (YO Xe5 XgS)) (Yy XdP (Yw XaL Xpb))))) (Yv (Ys (Yl (Yi (Yd (Yc Xa XkQ)) (YB XdR Xb4)) (Yj (Yd (Yc Xa (Ya (Ya Xv Xl) Xi))) (Yh Xcw (Yd (Yc Xa (Yb Xc5 Xg)))))) (Yo (Yf Xan (Ym (Yd (Ye (Yc Xa (Yb XhQ Xg)) (Yc Xa (Ya XdU Xg)))) (Yd (Yc Xa (Yb (Ya XaB XG) Xi))))) (Yt (Yd (Yc Xa (Yb Xfy Xbd))) (Yz XfJ Xlh)))) (Yp (Yx (Yk XaH (Yg Xz XeE)) (Yn (Yd (Ye XkV XC5)) (Yr Xa3 XtK))) (YA (Yq Xjm (Yu XbT XoG)) (YE (Yd (Yc Xa (Ya Xjg Xg))) (YK X3 Xm8)))))))
  (.d 43 (.d 30 0x1b4181fa171a5038368b802c1e5020021c0f03f88003412206080f10186d884bd44a43a2c05516a5282802c0c0ce0b0450a0a93 (.d 39 (.d 41 (.d 40 0x11060510e02d038111706f078e100015040030207112a1813860140e81485116119168b10507103011058710a0a12 (.d 29 (.d 19 0x9060a43830098e42e4b038245c5507a983a7100074403f040e44ae8139e852291624c5ab9051540c09058913 (.d 42 0x1026307903a3029050414a0545168708 0x131061510b89f038350802d07031172110b0150aaba0e9d100085029200f0a9100690f8690c0930405f0192912900150f11601f168f9058a16)) (.d 27 0x9060a43817038245c03078e8360b0404c061d10a5c48391289050291601c5a590500c0c09058911 (.d 19 0x2418290e0c0262f038245c0d07a583a71000b03623040e44a06148a4581f16ae4140d0302416390a0912 (.d 42 0x790e07c098430380b070191702107a7a0e9510003f028c00d81f040a91285214910150791609b1690905019058a90a0a13 0x2e21a2810609085c3340e2e21905f070448b97642c1081d5210008d814cc03c122200f50185c84425442772251f81503c0acaa45814a2d089058a96))))) 0x506150e090b93038517190005100d0409109d128c14861595162d050505850a0810) (.d 38 0xa90d0390b80503855080211700d0a889010710002f028c00f01d100a90f819048cb0206501855088a91296013218138a11609d030111108d058a17 (.d 42 (.d 29 (.d 13 0xd200d12c43834885c03b0386921003c45c070854157013fac1d0d244034887d361048d221806bc1013480c3e1129c202712c458528828079110b94 0x7006a621c1c42e4781c39080222e24c04a907439100e21f08412388607b04072031844a70098f0138a22c644147081809110995) (.d 18 0xd0d150e07038d080c09051719008d01300e8d0f8d0189108b119d12ac13841515162d0505058813 0x490d0090e01b03879080a809011170490b151008ff0124a0e8490f8030403101825088151087112a4813810150511606905011058a15)) 0x1921a2fc181681c65080522e3242c01854d9011921f22c06328442910866243b44ae109cbe151922c3c4140a8883d058994)))) 0x90614870642e22070308048b8141e52000d100287c14300a08030208884e44a482b29160c8b564140e0609058895)
  ⟨⟨⟨⟨⟨f,c5⟩,⟨d6,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,a0⟩⟩,⟨h,⟨g6,q⟩⟩⟩⟩,⟨⟨⟨u,⟨F,J⟩⟩,⟨a9,⟨c0,a4⟩⟩⟩,⟨⟨j,⟨b1,Q⟩⟩,⟨x,⟨d1,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨W,⟨g8,a2⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨e3,⟨f5,g2⟩⟩,⟨f7,⟨old62,score62⟩⟩⟩⟩,⟨⟨⟨plusaug14,⟨plusaug26,plusaug30⟩⟩,⟨plusaug42,⟨plusaug64,plusaug93⟩⟩⟩,⟨⟨plusaug98,⟨pluscut0,plusintO2⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part1 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcA k l s a d o z i b yy R H T v w g m xr yr rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yj (YQ (Y1 (Y0 (Yad XaM (Y9 XaE XaR)) (Y7 Xap XJI)) (YT XCE (YY XAz XsS))) (YH (YC (YG Xx (YD Xxn XO)) (YJ (YI X9 Xb0) (YO Xcc Xyj))) (YF (Yy XmZ (Yw Xe5 XhY)) (YB (Yi Xml XgS) (Yl XdP XaL))))) (Yp (Yz (Yf (Yh Xgb (Ys Xpb (Yd (Yc Xa XkQ)))) (Yo (Ym Xb4 (Yd (Yc Xa (Ya (Ya Xv Xl) Xi)))) (Yt Xcw (Yd (Yc Xa (Yb Xc5 Xg)))))) (Yg (Yv (Yd (Ye (Yc Xa (Yb XhQ Xg)) (Yc Xa (Ya XdU Xg)))) (Yk (Yd (Yc Xa (Yb (Ya XaB XG) Xi))) XkZ)) (Yn (Yx (Yd (Yc Xa (Yb Xfy Xbd))) XfJ) (Yr Xlh XaH)))) (YP (YA (Yq Xz (Yu XH Xdk)) (YK (YE (Yd (Ye XkV XC5)) Xa3) (YL XtK Xjm))) (YU (YN Xcm (YS XbT XoG)) (YZ (YV Xcj (Yd (Yc Xa (Ya Xjg Xg)))) (Y2 X3 Xm8)))))))
  (.d 51 0x3152198602 (.d 51 (.d 48 Za (.d 50 (.d 45 (.d 46 0x120d29108b820246cb2000b04908101c4ca22b24168f0b8e0665234191aac82c840c120c2d0c8892 (.d 32 0x9068a44217040246c03080e8400b0484c061d1325c5224170e066291a01c6a590580c0c09060911 (.d 14 0xd0f83a0d2881c408844b0400e120746c068717100194200344610824070a3922b1e05a620cc8d1a0aa354a4160e830b90c8995 (.d 44 0xb90f881068c1040b90f027078811b3e10007302860100810185d0a0c9133c115a801638019a811a1011ab0105881061390c8a14 (.d 34 0x4a0d0181c2a874910404a3600c2070800c0110562516c122a80c47130182c3f0665a8d0191ab320b03c0c128301d0c8994 (.d 49 (.d 24 0x501c3c8844c0c0ba080446c09840e10008c20114127e8ac2816020311c066288d0311aae20b0ec0c08830710c8993 0x89108c03039040246c0f081c40032100b4129d159805868188506438198a468191aae4160f0302418390c8913) 0x2e21f28106890874334102e21e05f078448d976438a420011b029980882444a1ea030b90a04a898214563f031078191dc0ccaa46814a35089060a96)))))) (.d 21 0x1710f8e88843cc10282121100a8388d818438442011af010b888c19c12312030310a068898e8c569802d2a0199188d11c41607227071060a95 0x943e051082c1035091102a091b0943889009ac04251187406130a02c4ceb15bf05a30198a46835058144e09060914)) 0x5069510890e8704051b1900051289130d1592191c19951a0d1aad058506050c8810)) (.d 51 (.d 47 0x217a19b1a8603 (.d 48 Za (.d 48 Zb (.d 34 0x210e8dc10111b1840050110444a23048844c611501c56221794468171aac416091384418110c8911 (.d 32 (.d 36 (.d 46 (.d 21 0x290f8510505110841040290f081091000a86d098111b1210081012023028290482302071152f9158cc17030178511a0b105811060490c8a16 (.d 50 0x2910884101d090e02a091b04c2008120541213020e45481158c05c181785064291a16416250302418390c8913 0x2910834101d090e02a091b04c20081204c0839152545630170105e14190a468151a96416250302418390c8913)) 0x291085c10091b0142008120d0400b048744c87148e45424170385e291a02c6a59058140c09060911) (.d 21 0x621f1041a288840304062120c02a088d86100940242c0401888c07048422663c52330bc511a006352c4161c89c11060994 0x89068a11080504063090c40a8211b0c900948121ca1000d048411332d148d0178a11a1610587113821060610c8a12)) (.d 48 0xc87c391084208034241583c111b0321c2c4003e080191181a0903428308a915158382f1f860288d01d1a9320b0244e08830590c8996 (.d 36 0x1487c791089e08054242b83c211b0521c08048b880012100522307c120a850e11510e2b0b85e810c0a11a066354e41610830b90c8996 (.d 45 (.d 23 (.d 14 Zc (.d 50 (.d 49 Zd 0x3487c790e926081a43c2383c211b2c21c704001f814c01107a25234121a85119148722a2d05e4a0c08818a5432284682a89c21060996) Ze)) (.d 14 Zf (.d 50 (.d 49 Zd 0x287082e8224188684) 0xa87c381c52210d040a878341e1236040bb88002c28722a3515820bd00603032291a0a8d58416120c250c8894))) Zg)))))))) (.d 51 (.d 34 0x210e8dc10111b1840050110444a23048e406211318454071585866511a2c416091384418110c8911 (.d 48 Za (.d 50 (.d 49 (.d 24 (.d 45 0x15108c0601c100a3621081c800340646281d15320b41062a833151a2e82c840c0a0c1d0c8891 (.d 32 (.d 21 (.d 46 Zh 0x20c18a105a42e5058685) Zi) Zg)) (.d 32 (.d 46 (.d 21 Zh (.d 45 0xa442180601704012361642038800190281609064061d8a439152502d1a062670cc291a0b20b1040c04830390c8993 Zi)) 0x40c0c20302945241720624198707) Zj)) (.d 22 0xaa43e4b10686e43a4900b03d4220a91b1ce43802b03b244003f01103744a2a91191140639d0a00744ca9114a280621661900a0663491a09344e0a9060b16 0xf10e8070405c0b029078351b23d0e1e10007902938110791292d0182f0a03f1300d141371484d150ec188fa199051a09113835060a15)) 0xc9109190e8291b00b080190d01703a310008d1283302075018c9148c1151ea19120198c91a1b90583d0301513919060a13))) (.d 51 (.d 32 0x2102198602 (.d 48 Za (.d 45 (.d 48 (.d 24 0xa0d15108906054100a3605081880040401e0903131e8ac70602a340d1aa882c140c0a0c190c8892 (.d 47 (.d 23 (.d 49 0x791087c0c0430400b078191b021081510003f028c01001f048a91527b1585217910188791a09b1a90905819060a90c8a13 (.d 34 Zk 0x643e248743d0401a1203c1e148d9590e098172440015814901104a25064461e80c0d0a0ba26074568c0c07018992340f46a3082c29060997)) 0x141a2a21120c0a820146c0a10120b9880040401e0903131e8ac70602a340d1aa882c140c0a0c190c8893) Zb)) (.d 23 (.d 48 0x421f0c1108428200442415e0f0391b02c8700702e5a2001d01001088c0c412022141891520c8ac3405a414301191a0548d4844160720c1690c8a96 (.d 14 Zc (.d 50 (.d 24 (.d 47 (.d 44 0x340c09c10091b03c20040b9c40009028e8401b048e454bf158a058121781860291a0ac6a990582418390c8913 0x1c0716442180c0bc10091b0102e710002040230484c0639150dc5630160e060291a01c6ab90582418390c8913) Zl) (.d 49 Zj (.d 34 Zk 0xd43e3d0e87c10350f0e41e111b2c4382a0bb84000b02980441f1281c121b0186c2823149c4549e1811062511a05c6a11060916))) Ze))) (.d 48 0x290f8591084f0401509057078211b0490e0100b97100114100291181f0482f018150a0e11528b15902180a11a0331a93905821060b90c8a16 (.d 14 Zf (.d 24 (.d 50 (.d 47 (.d 44 0x300c09c10091b03c20040b9c40009028e8401b048e454bf158a058121781860291a0ac6a990582418390c8913 0x1c0716442140c0bc10091b0102e710002040230484c0639150dc5630160e060291a01c6ab90582418390c8913) Zl) 0x90f8a0709051510820c0704090f0507851b020bb900050a1d151d15a0181219151a0d1ab5058506150c8815) (.d 34 0x600c066080446c1805ce100020202c0441b824610d82e0310c56288d0531aae20b0e44e08830710c8991 (.d 49 (.d 50 Zj 0x50f9510820c070403090b07851b310004100511830a1d151d159e1808188a19151a0d1aad058506190c8815) 0x287082e8224188684))))))) Zg))) (.d 48 Za (.d 51 0x18114524333030684 (.d 21 (.d 24 0x710f851108d00c08f040e1091500a871098111b2a10090301039028711187b048390203901861153ef15b00198511a2510580913811060a16 0x2921f1191085406040424170150391b0b880438c0406205149118078240c4082da030490a01089803c502ce2b4101988c8d09a41618a27039060a96) 0x6487c0b4102461217c0a8148d8324385f2010030d12a80832446116030650a0148983b454a022b578198648d03c41602a2703d060a94))))))))
  ⟨⟨⟨⟨⟨f,⟨c5,d6⟩⟩,⟨h2,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨d3,a0⟩⟩,⟨⟨h,M⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨J,a9⟩⟩,⟨⟨c0,b6⟩,⟨a4,b9⟩⟩⟩,⟨⟨j,⟨b1,a7⟩⟩,⟨⟨e1,Q⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h1,⟨c2,W⟩⟩,⟨⟨a2,E⟩,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨g2,d9⟩⟩,⟨⟨f7,old62⟩,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug42,plusaug64⟩,⟨plusaug93,plusaug98⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,plusintO2⟩⟩,⟨⟨plusone62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part2 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30;exact tree72QaFlat_part0 f c5 d6 h2 h0 f0 r a0 h g6 q u F J a9 c0 a4 j b1 Q x d1 c2 W g8 a2 E f2 P e3 f5 g2 f7 old62 score62 plusaug14 plusaug26 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62;exact tree72QaFlat_part1 f c5 d6 h2 h0 f0 r d3 a0 h M q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W a2 E f2 P f5 g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part3 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -2+k-xr+rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcA k l s a d o z i b yy R H T v w g m xr yr rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YO (YT (Y7 (Y9 XAw (Y0 Xap Xa0)) (Y1 XJI (YR Xaz (YW XP XaV)))) (YG (YY (YX XaN XC) (YM XaK (YQ Xx XO))) (YC (YD Xb0 XmZ) (YI Xe5 (YJ XgS XdP))))) (Ys (Yi (Yy (YH XaL Xpb) (Yw (Yd (Yc Xa XkQ)) (YF Xb4 (Yd (Yc Xa (Ya (Ya Xv Xl) Xi)))))) (Yl (YB (Yd (Yc Xa (Yb Xc5 Xg))) Xan) (Yj Xdp (Yh (Yd (Yc Xa (Ya (Yb XbH XG) Xi))) (Yd (Yc Xa (Yb Xfy Xbd))))))) (Yz (Ym (Yf XfJ Xlh) (Yo XH (Yt X8 Xjm))) (Yk (Yv XbT XoG) (Yg (Yd (Yc Xa (Ya Xjg Xg))) (Yx X3 Xm8)))))))
  (.d 32 (.d 33 (.d 25 (.d 35 (.d 26 0xa1c1a00641803c8600390a801a16001c1c00c89805509a2c01902240200e87000d0d8d820903641001c8740281085f02301e44800e894109050b94 (.d 17 0xe83409060a43030088e42a4b038d42c1b070244cd90087438350d8fc10381001842291207c4ab90502416ab000914 (.d 34 0x11834290c09022390a8cc0e2d0b01c1a17070244cc90084c0a1d0e0b43627040e04016109404429120bc4a590502416c3000916 0x11217191060be860c542a51a070890b0068342144c2321404709a52065ce40204a0518b0e14c82051c0408a0f31010086088a544892a0a341058a96))) 0x19060f2181c42a0981c0d0b00e0e0644c0384cf9008721c03436088101d0e938200c8426508c79120ea25424140881855058995) 0x1242e1106024301b039d42c17070444c490a2d832e9008b436030402c0813010941e150e9c040511207c4a690502c0c11058916) (.d 35 0x2485c090c18a071d42c0b83811130921422406748042d0d9620802c081283c150e8c21f30042b008c51120d20a02c0c0487811058996 0x90614860642a4207050b01838244c72010d0e0286c54100604110e9c080404208232912048956414060609058895)) (.d 17 (.d 16 0x590b82a0c194302d044210a8ea073a42c2c0401d0702a265840208870910d8ae0802c3a4687d6c100ca240f44ac882815058995 0x283054302411190a9081cac2c2c100b070289964021a1c2b0d8d8200c3a3a1f40100a890344aa20a05058894) 0x3a170d0c05044b42c120e0513048516402221b05010783c143e582015120a89494141a1e05058892))
  ⟨⟨⟨⟨⟨vb65,f⟩,⟨h2,c6⟩⟩,⟨⟨h0,f0⟩,⟨r,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨g6,q⟩,⟨u,⟨F,a9⟩⟩⟩,⟨⟨b6,j⟩,⟨b1,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,c2⟩,⟨W,⟨a2,E⟩⟩⟩,⟨⟨P,e3⟩,⟨B,⟨g2,f7⟩⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨plusaug29,⟨plusaug30,plusaug98⟩⟩⟩,⟨⟨pluscut0,plusintO2⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part4 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases g2 with g2|g2;exact tree72QaFlat_part2 f c5 d6 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W g8 a2 E f2 P e3 f5 g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62;exact tree72QaFlat_part3 vb65 f h2 c6 h0 f0 r a0 h g6 q u F a9 b6 j b1 Q x d1 c2 W a2 E P e3 B g2 f7 old62 score62 plusaug29 plusaug30 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part5 {k l s a d o z i b yy R H T v w g e m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v w g e m xr yr rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ym (YD (YR (Y0 Xn8 (Y4 XjY (Y1 XbK XcI))) (YY (YT (YW Xb7 Xaj) XAA) (YQ (YM XbV XaN) XAM))) (YF (YO (YI (YC Xx Xhq) (YJ Xcg Xex)) (Yy XBa (Yw XjA Xes))) (Yj (YB (Yi Xay XaC) (Yl Xml XgS)) (Ys (Yh XdP XaL) (Yf Xfb Xb4))))) (YK (Yx (Yz (Yo Xaw (Yt Xao (Yd (Yc Xa (Ya XAh Xc))))) (Yk (Yv XEI Xan) (Yg (Yd (Ye (Yc Xa (Yb XhQ Xk)) (Yc Xa (Ya XdU Xk)))) Xdp))) (Yq (Yr (Yn (Yd (Ye (Yc Xa (Yb Xl0 Xc)) (Yc Xa (Ya Xnq Xc)))) XkZ) (Yp (Yd (Yc Xa (Ya XfS Xar))) XfJ)) (YA (Yu Xlh Xe4) (YE Xmu Xz)))) (Y2 (YS (YP XCl (YN (Yd (Ye Xmj (Yc Xa (Yb Xk Xr)))) Xa3)) (YV (YU XtK Xjm) (YZ Xeg XbT))) (Y8 (Y5 (Y3 XoG (Yd (Ye (Yc Xa (Yb XD (Yb Xa7 (.mulL 2 (Yb XjT Xk))))) (Yc Xa (Yb (Yb Xa7 (.mulL 2 (Yb XjT Xk))) XbG))))) (Y6 (Yd (Ye (Yc Xa (Yb Xa (Yb Xa7 (.mulL 3 (Yb XjT Xk))))) (Yc Xa (Yb (Yb Xa7 (.mulL 3 (Yb XjT Xk))) Xu)))) XxE)) (Yab (Yaa XdL XEq) (Yac X3 Xm8)))))))
  (.d 26 (.d 47 (.d 38 (.d 51 (.d 49 0x9078a444300d034121d0a1143c091e8cc2423140e04c390f8e05e6c188f066291d95478b9068cc0e090708400390d8915 0x51110c01a054121c850850f0223d03424218a070130e21f16c0a1c81060179183114476b883467038122a0441c72800710d8995) 0x5079511060d0704890a110f051e850909141013110f87149c178619951d871e3906850385071700110d8815) (.d 53 (.d 54 0x12d1088706813c1225a203490f01e8f44b43a00a1c349010d28a032418152040970b0ce0bc0f06a5143612d1d8048f0e141ad72000790d8a95 (.d 23 (.d 39 0x37108f2221503412824511001e140d82e48878191e8302732404248a01a1302a292a05e3c8ec491e3620d0641cfe8004b0d8995 (.d 49 (.d 37 0x1ae128a9109010787905879110cc0d02504921100550a1200b9450f03d0a8191e8e8138a314078130a8178c4188791d8491e2a106819070a16 (.d 16 0xe0942442301015110382424400a14080b828f4a404382f0418820d4286c2a3b0d1e16834141ca200150d8894 Zm)) 0x391084a0b0a444210680d048ba20074282e05c130a8123d0904c028103817908310206a340d8291d82a3c3741a0483901000995)) (.d 37 0x212b1020ba130604 (.d 16 0x382516080a88808340e09050a0405c147a52021c17820d4306c2a3b0d1e18834141caa001d0d8892 Zm)))) 0x22210441e20888580d0560904440088f4110e9c2020bc140f810090b0e03514476258f151068722a0441c0d800610d8994)) 0x34420907874441e0d034120d100b43c091e8343a610105c50130281c2c05148e45c90178a476191e2241a13038241c250d8916) (.d 38 (.d 39 0xbe82c8d1117c1a0141231850c90f03a3d11c248009c6514188260b4186287c2d1711a3b284789a834470389a2a01c1c2a800c50d8996 (.d 49 (.d 57 (.d 37 0x380945510a020f1e444330682b0a16a1e0647a0c8201c139520216c502a0982b0b1522e220623c0e4791d8923c4241a0c838550d8996 (.d 47 (.d 16 0x7e128441e60081444419048e428290f0447a17090545070131c43e25021c05e511d83478b10685c0e11072e400710d8915 (.d 53 Zn (.d 35 (.d 36 0x1c884241e281013048e850247a5a12110ea308c60487026070507810742c702f291d858f1241aaa0709070894 0xe1109020f1c428108f48b092c21d024380282114118260630048700981d020e2163405e300d4381c9423b0f4783c81c71070995) 0x2d108641e020d05c283d0f0547a650ea6046410107c502c1305408170b084528c178f072651d8a47879068541c210d8915))) (.d 48 0x2d108641e020d05c283d0f0547a410107c502c1305408170b084528d172605e64180f072651d8a47879068541c210d8915 (.d 16 0x570942d108f410134440f824170a0421e0647a16874f901022280b04c14810170b1222e6e05e3c8ec2d1e1ba0d034540c8387d0d8996 (.d 52 0x31721a0602 (.d 52 0xb442150780820170a0f43c151e9943a410107c502c1305408170b084529817a30683c1c99476291e1e41a05038541c210d8916 (.d 52 0xea12891108a808125110490a0ed0f0291e91101077140901306d020490b0f1173241785c181501a0641c8c91d8211e2150681515029070890d8a17 0x62884460818a200342230878211e9421d03410e0808311403a0418c2c608b97417960341a072508ec551e1820d04454108381d0d8996))))))) (.d 47 (.d 51 (.d 50 0x9078a4440d0483428150f0247a3b09104040b140604c190f8e05efc188c0646c198a476851e1641a3b038241c390d8915 (.d 35 (.d 36 0x1c884c41e281a13048e850247a5a12110ea308c60487026070507810742c702f291d858f1241a5a0709070894 (.d 53 0x1c11087ed0081e11110b80d01510a08a10f00611e83f70903490404511402a01300e10f84150500e10b02a0178f5819082419a1d01a83f61c81e11d89451e04210680610700e10d8c18 0x70884810783a011c428108f48b092c21d0243802821141180a06300487009839020e2163405e300d40e1c9423b084783c81c71070996)) 0x1a4425c83c3d008901a0d42805844790f0523d3243a8808ce10107a281a04c32810350b042294605e0f0e4c91d82a3c3c41a14838710d8997)) 0x2d10bd078d009a0d190a190f091e9709290e91010d143013050f970b38179419861ca91d851e3106910389070d0d8817) (.d 53 0x244227079441629110b0340d04814283d0f0247a610107c5008130142c39172385e12188e86a291d8647859068241c310d8916 (.d 16 0x5108e0f2820388830a063d143aa8084130a040c2c88b43171831406a58ec91e260d1c541838b0d8795 (.d 52 0x31721a0602 (.d 52 0x151089078d008e080b0a190f091ea90ea9010d14141315020b0b0914b817b81a061ca91d851e310697038907150d8817 (.d 52 0x195108eb0784500952081c3110cb0a0d90f05b1e84f041c50106d1419413231020cb0b21116833172821a2d41a8221c9c31dbdf069231505b070e30d8a18 0xb442120f0d008d040a4400614190f048f4a43ad2020d140209854082e1639172c0bcb8680c39291d828f0c41a120e0d0d8897))))))) 0x974421e20f149059408887483425e141050f0408f40f4240420804c1392480820c504b826341020978590c0625023b5810681e81c704541020e1250d8a97)) (.d 47 (.d 35 (.d 53 (.d 37 (.d 23 0x1384a39108541eb1058a444440d03412611007428600b9b43c150a8247a37140a04c38179f06a291d8647859068241cc5000916 0x212b1020ba130604) Zn) (.d 16 0x1910a1078a08020d07049910051e950e8501b9010d020d0b1c17981a951d990685070d00050d8813 (.d 36 (.d 48 0x31108641e37049044009098647ad10112048101304c142b020642c2914aa05e30181e4761f1e3641a190727c00290d8915 (.d 56 0x910880200c0d0ac1209100247a7101060481f0505c08050b0e05e501808070291d80c78a9069040e090708c00310d8915 (.d 54 (.d 24 0x1d108a83c082006091d100806024260a3d290eac80930482a04170b060bc386c4038151d82834140e122a05070895 (.d 58 0x21221821d3068604 0x551086a0f04c12568803c0c05a130347a488755901048241604c10810490b0a82f0a86c140e00c1d07a3b0147806838e5000995)) (.d 55 0x5108808020d07048510051ea9011412030b05149c179018121b081b951d8d1e3d06910385071d00110d8815 0x6d1085a0f09412528801d098323d1b43aa480834120702608c081b8581f149502f0186c0a0dc791d84e3c2741a0c838f7000995)))) (.d 49 (.d 25 (.d 48 0x35d1080341246110020c2608d1e810c380fa0ca6c4042941204104c07b0206bc2c350179540601681a8af4760e91e02d41a321071274000790d8b15 (.d 43 (.d 57 (.d 58 0x31121821d3068604 (.d 24 Zo (.d 44 0x29109083c48201a09291002060247a521d100ca88085c2c12292415920b0e05e7035291d8c8f0c41a120e39000895 (.d 44 0x3112162183068604 Zp)))) 0x711099c1e28081c440111eac43ae101180480d0505408390b09056701787862561a84872511d874781b038441c3f000915) (.d 43 0x41020ca08d05683141a8686 (.d 43 (.d 57 (.d 58 0x31121821d3068604 (.d 24 Zo (.d 44 0x74421c1025100c06014260a3d5d0e86820403292024812040986c2c382b1c160e0bc706a4839301d0a8eca4780a0e49000897 (.d 44 0x3112162183068604 Zp)))) (.d 58 0x31121821d3068604 (.d 44 0x11910888081191001f088291ea190e819040600ca3101150120750208d0b140158ec16118178981a82a1c8601d0c91d9451e029071e5000a16 (.d 44 0x3112162183068604 (.d 24 Zo 0x38884190789c101c4400c060111ebe21d0c83270809a01208a161a056280b07017918311b06a1a0e5401d0a23b26478088384d000996))))) (.d 51 (.d 55 0xe4423e804140d01a09314402384c091e8521d62404038186012118260742c3e0ac38179503119066180dc291d8620d1dc0e048390d000997 0x35d1083a40203d1100341246110020c2608d1e95443a0430e03e8329b10104104c07b0206bc2c0e8158d405e1681b8af4760b50683a40e321071274000790d8b17) (.d 57 0x46884570083e0923440188f5990e898194640404818a81208e1618c522b0ad5017874331a06a2a0e4f11d8f20d13c0e1883917000996 0x14442350789c02070494440151eb143a0a0ca840460120a42c1f14838568c178b866341a83072651d8641a03038541c77000916)))))) 0x287483282441a8684) (.d 24 0x2d108c41e0e08034122d10060300d098247a290e81406a10106408230b0e05e281a8a47631068740e0907074000d0d8915 0x1c884941e1c100d049c8803030123d290e8e80dc4043204230b1c0bcf0623835291d98834740e120e41000894))))) 0xaf4421e10782d4440be0d0214124111001e43c0ab0981947a1410e801c385b411a0840403d1405504c08f02057c2c2b01787d4760991e0c341a0a1070b16) 0x3a210d1105068b4401213051e8487564042026050207858145c582f151d8a8f0941a1a2a05070892)))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨⟨d6,h2⟩,⟨h0,f0⟩⟩⟩,⟨⟨⟨r,d3⟩,⟨a0,h⟩⟩,⟨⟨M,g6⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨⟨F,J⟩,⟨a9,c0⟩⟩,⟨⟨b6,a4⟩,⟨b9,j⟩⟩⟩,⟨⟨⟨b1,a7⟩,⟨e1,Q⟩⟩,⟨⟨x,d1⟩,⟨c2,b4⟩⟩⟩⟩⟩,⟨⟨⟨⟨g8,⟨a2,E⟩⟩,⟨⟨P,e3⟩,⟨f5,B⟩⟩⟩,⟨⟨⟨g2,d9⟩,⟨f7,old62⟩⟩,⟨⟨score62,plusadv12⟩,⟨plusaug0,plusaug26⟩⟩⟩⟩,⟨⟨⟨⟨plusaug29,plusaug30⟩,⟨plusaug42,plusaug64⟩⟩,⟨⟨plusaug93,plusaug98⟩,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨⟨plusintO2,plusqhero25⟩,⟨plusqhero28,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part6 {k l s a d o z i b yy R H T v w g e m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases f7 with f7|f7;exact tree72QaFlat_part4 vb65 f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62;exact tree72QaFlat_part5 vb65 I f d6 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 c2 b4 g8 a2 E P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part7 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v w g m xr yr zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yl (YQ (Y1 (Y0 (Yad Xbj Xv5) XwE) (YT (YR XaX (YW Xus Xaz)) (YY XAA (YM XbV XaN)))) (YO (YC XHr (YI Xxn XA0)) (Yw (YH Xb0 (Yy Xcc Xyj)) (Yi (YF XmZ (Yd (Yc Xa (Ya Xu0 Xg)))) (YB Xe5 XgS))))) (Yn (Yo (Ys XM7 (Yf (Yd (Yc Xa (Ya Xv Xi))) (Ym Xaw Xao))) (Yv (Yt (Yd (Yc Xa (Ya (Yb (Ya Xv Xl) Xg) Xk))) (Yz Xcw XEI)) (Yg (Yk Xan Xdp) (Yx (Yd (Ye (Yc Xa (Yb (Ya XaB XG) Xc)) (Yc Xa (Ya (Yb XbH XG) Xc)))) (Yd (Yc Xa (Yb Xfy Xar))))))) (YK (Yq (Yr XfJ (Yp Xlh XaH)) (YA (Yu Xz XeE) (YE (Yd (Ye Xmj (Yc Xa (Yb Xk Xr)))) Xa3))) (YN (YL XtK (YP Xjm XbT)) (YU (YS XoG XEq) (YV X3 Xm8)))))))
  (.d 49 (.d 47 (.d 48 (.d 45 (.d 46 0x11078511102d048111a06f090e100815050030307115a1816860170e81785119119198b10687104011070710d0a12 (.d 33 0x9078a44417048246803090e8420b0504c081d13a5c5439158905c291901c66590680c1009070911 (.d 44 0x3850b8e14400a1078724120a11a098c240130d9c24020c903843c141c30b01bc4e43d159a90588e81692f85e321191a346674506866c10155070b15 (.d 16 0x1107b782051110b412111a3840270108541471159805a7e170305e51190f466b1068441c710d0911 (.d 35 0x6302055d110cb43a38d0481d46805d09007c3654c11996402197130ce41413f020bc4563181602205a07418091464815068dd4101a1070b14 0x210b8844020081a4442f04824681e119c402230504c08110b0e45620160205a08180a4640719ae41a41040241c190d0915))))) (.d 37 (.d 44 0x4510b9144401150488a4281291a00f4361730391404a6790611443c00d05071c0c33d0208a42c1e5139e8456a18162bc05a12818172464b4106815410045070b17 (.d 35 (.d 16 0xd201012c44434887403b0486921403c46807086c15701bfac230d244c348095361060d221e06bc141348103e1159c202d12c464528834079140b94 0x7008262221c43a47824390a0223424c06a908c39130e02508418388787b050720418456700b0f0168a2326441a7082009140995) (.d 24 0x2e217171101848887041212a140ec0c0368d021438510230910081e0940f43c23e0a1450202185830c4e5ea2b150168360c087464e020d06d070a96 0x250b89440291103412190a0c030091a09438190104c06961186408130b02c4e27148e45670168206029191f41a09070915))) (.d 25 (.d 24 (.d 35 (.d 36 Zq 0x1004829110c032390e92c12390f87426091a384021d130e04a3f050e4560a1782060291908c66b9068241cc3000914) 0xa90b8a910121110a00c8e7048b90f8090a0c80c0110a8191a23e1193100809038b8128c305009030a91582617818180791906f19b9906819070a17) 0xa444300c8e43a4b049e43e400c07426091a384021d131e04a3f050e4560a1782060291908c66b9068241cc3000914) (.d 24 (.d 35 (.d 36 Zq 0x11848291109032390e8cc122d0f81c22170982468c90084c0e1d130b04a27050e45616179406029190bc6659068241cc3000916) 0xa90b8a910121110a00c897048b90f8090a0c80c0110a8191a28e1193100859038b81287305059030a9158761795818079190bf19a5906819070a17) 0xa444240c8e43a33049cc3e070891830170982468c90084c0e1d131c84a27050e45616179406029190bc6659068241cc3000916)))) (.d 35 (.d 36 0x112048109078a54441350e826c120851a00dc36d3e1189a40209b131504180770504d44e3311582106029519055c665ad068b12 0x64240c1078fa888af43a4a2090651a01e86d01046af20115f131388283d40847a2b064180fa8c91341a00a282bd070a92) 0x490b924402107944443f0484468490e15846910089c14110306c08250b0544e711584060511905c66f9068441011070915)) 0x5079511090e9304851a190085130d0509139d158c17861895192d068507050d0810) 0x241e5222190e88824246806123100868981414060611139c8ac906252321919ac8341410120e09000893)
  ⟨⟨⟨⟨⟨vb65,⟨f,c5⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨a0,h⟩,⟨M,g6⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨J,⟨a9,c0⟩⟩⟩,⟨⟨b6,⟨a4,b9⟩⟩,⟨⟨j,D⟩,⟨b1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨W,⟨g8,a2⟩⟩⟩,⟨⟨E,⟨f2,P⟩⟩,⟨⟨e3,B⟩,⟨g2,f7⟩⟩⟩⟩,⟨⟨⟨old62,⟨score62,plusaug14⟩⟩,⟨⟨plusaug26,plusaug30⟩,⟨plusaug42,plusaug64⟩⟩⟩,⟨⟨plusaug93,⟨plusaug98,pluscut0⟩⟩,⟨⟨plusintO2,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part8 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcA k l s a d o z i b yy R H T v w g m xr yr zz rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YB (YM (Y1 (Y0 (Yad XaM (Y9 XaE Xap)) (Y7 Xa0 XJI)) (YT (YR Xaz (YW XP XaV)) (YX XbV XAD))) (YJ (YD (YQ Xx (YG Xxn XO)) (YC X9 (YI Xb0 Xcc))) (Yy (YO Xyj (YH XmZ (Yd (Yc Xa (Ya Xu0 Xg))))) (YF (Yw Xln XhY) (Yi XgS XdP))))) (Yg (Ym (Yh (Yl XaL (Yj Xfb (Yd (Yc Xa (Ya Xv Xi))))) (Ys (Yd (Yc Xa (Ya (Yb (Ya Xv Xl) Xg) Xk))) (Yf Xcw XEI))) (Yz (Yo (Yd (Ye (Yc Xa (Yb XhQ Xk)) (Yc Xa (Ya XdU Xk)))) (Yt XkZ (Yd (Yc Xa (Yb Xfy Xar))))) (Yv XfJ (Yk Xlh XaH)))) (Yu (Yr (Yx Xz (Yn XH Xdk)) (Yp (Yd (Ye Xmj (Yc Xa (Yb Xk Xr)))) (Yq Xa3 XtK))) (YK (YA Xjm (YE Xcm XbT)) (YP (YL Xcj XEq) (YN X3 Xm8)))))))
  (.d 42 0x610a0610e0b10f05703871088e10a84109011188e1008210284304021020230106113267138a01505117817181710500911811058110c0a16 (.d 32 (.d 43 (.d 23 (.d 46 0x3132170602 (.d 46 0x210a0210e1110f00c0b89b03811088210a83118830100f1000530404f0105d1110313950170f1178431826905031058790c0a14 (.d 46 0x215a173180603 (.d 46 (.d 41 0xa43c300b8bc0e09189041e08101c40023040640423128e44cc814a185c2917ae414410302416390c0912 0x20b989105242a5050685) (.d 46 (.d 29 0x20ea170602 (.d 44 0x3132160602 (.d 44 0xa43c300b8bc0e091883c1e08101c400320e88c10a7138285638160a45e23182e4140f0302416390c0912 (.d 44 0xa43c140b8840e0f070246208101c400400e8541005010e44cb5138a858291785460810502416390c0912 0xa43c300b8bc0e091883c1e08101c400320e88c10391329c4e0a1583858291788c60b90502416390c0912)))) (.d 46 0x181144a42e3030684 0x20b989085482e5050685)))))) 0x102e307a040302944a41510565180708) (.d 29 0x1504950f11038b08950a8b0905188307a9008410240e8b040f1121129d1308150c159517ad05030305058815 (.d 44 0x3132160602 (.d 44 0x6428190e1443c330384462190d0404071000403a1b04034261d111ec4e16159c058511786c60c90504416210c0914 (.d 44 0x290f0a4362b038641c09188204071001503a151087c10391320c4e0e1592058291782c60590502416110c0913 0x290a0a438290f0840e0f0702462290d0204071000583a15040542639131844e04158a858291785460810502416110c0915))))) (.d 43 (.d 45 (.d 23 (.d 31 0x890a0890e0600b8b703845088890a8191883d079000f89304011110a9130af1380615818168791784f182d90503d03019058a14 (.d 41 (.d 29 (.d 46 0x3132170602 (.d 46 0x290f05c0e09188141e340e82c100f010744487128905408168e05c291782c6059050140c09058911 (.d 46 0x215a173180603 (.d 46 0xc1e20ea44a814905c3030706 (.d 46 0x20ea170602 (.d 46 0x181144a42e3030684 0x214a170602)))))) (.d 40 0xa90a0a90e0140b8250381507019188170795100053028c00e8d00f855098a913285139f01405c1581816879178a51809105019058a15 (.d 13 0xf6069443c2d0384462e1002003a15041c44c5014a58540c158405a51178f460b10504416710c0911 (.d 44 0x3132160602 (.d 44 0xa43c300b8bc0e091883c1e71000c83a230429c4e0a158e05808168a45e23182e4140f0302416390c0912 (.d 44 0x2e069c43c23038146205078e400200e874100d010744c5c140905216151805804168545e8905014161d0c0913 0x290a0a4381c069843c2f038246271000203a230404c0415098e44c37138405038160205a291781c60b90502416110c0915)))))) 0x20b989105242a5050685)) (.d 40 (.d 46 0x3132170602 (.d 46 0x190a0c8704c0e060e09188283cc400160507040684c444436274014080a80856102d3817148bc6c60920a09058895 (.d 46 0x215a173180603 (.d 46 0x40b8c1e302944a415205a4170707 (.d 46 0x390a0e438100b86c0e0307024620d079c400130283c101d098e44cd313980501a158a05a40170a45e33181a41409058915 (.d 46 0x181144a42e3030684 0x102e3028c08415205a8170706)))))) 0xa90f1282e31038146221078e4002b040ac4a1d132505032150785698168545e2b18304142103014161d0c0913)) (.d 29 0x1487801c0e012310150c8b60740ec100160201d112638943b0540102d029178018c016414012230d1058a90 (.d 22 0xe85074381607140b058401462621a6100110741c10321315132f89c0856082d1517898c0d4140a2305058894 0x9d90a13b21c03fc0e1a40580510702d2314384340108653b10001e205066c100d9808691098072260c5c4e3fc0b4709178e2e3049241425888c2a9058b95))) (.d 29 0x1904950f0f038d08990a8d090518b10084102c0e8b040f112d129513061510159517ad05051185058814 (.d 40 0x1290a1290e011048790381707039188381025100043028900e8410409509831111191327113a4014119178e1182790503911839058a15 (.d 13 0x46069543c310d8dc0e17088b42a17090246219000e83a19108b41031130b44e2c14070562917a1414051182416090c0915 (.d 44 0x3132160602 (.d 44 0xc428310e0241818069643c2f038246271000203a23040642637138485638160a45e07182e414310302416090c0914 (.d 44 0x406a43c3038c063042c4a8141054215a058905070b 0x20850410e0800d3443c1086c670382231384000888453040421302c4a3089840140642b20058288bc07182e20a024460882c110c0996)))))))))
  ⟨⟨⟨⟨⟨f,⟨c5,h2⟩⟩,⟨c6,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨a0,h⟩⟩,⟨M,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨J,a9⟩⟩,⟨c0,⟨b6,a4⟩⟩⟩,⟨⟨b9,⟨j,D⟩⟩,⟨⟨b1,a7⟩,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,W⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨d9,f7⟩⟩,⟨old62,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusaug30⟩⟩,⟨plusaug42,⟨plusaug64,plusaug93⟩⟩⟩,⟨⟨plusaug98,⟨plusboost63,pluscut0⟩⟩,⟨⟨plusone62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part9 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v w g e m xr yr zz rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yl (YQ (Y1 (Y0 (Yad Xd1 Xv5) (Y7 XaR (Y4 Xap XbK))) (YT (YR XcI (YW Xb7 XP)) (YY XAz (YM XaN XC)))) (YO (YC (YG XaK (YD Xx Xhq)) (YI Xcg (YJ Xex XV))) (Yw (YH XT (Yy Xes Xyk)) (Yi (YF Xct XaC) (YB XgS XdP))))) (Yn (Yo (Ys (Yj XaL (Yh Xb4 Xyq)) (Yf (Yd (Yc Xa (Ya (Yb XAh Xk) Xi))) (Ym Xcw (Yd (Yc Xa (Yb Xc5 Xi)))))) (Yv (Yt XDU (Yz XkZ (Yd (Yc Xa (Yb Xfy XL))))) (Yg (Yk XfJ Xlh) (Yx XaH Xz)))) (YK (Yq (Yr XH (Yp Xdk (Yd (Ye Xjk XqD)))) (YA (Yu Xa3 XtK) (YE Xjm Xeg))) (YN (YL XbT (YP XoG Xcj)) (YU (YS XxE Xyd) (YV X3 Xm8)))))))
  (.d 48 0x313a180602 (.d 48 (.d 45 Zr (.d 46 (.d 30 (.d 43 (.d 33 (.d 42 0x1487c5c1012340810988042c1216041111938a0205470302919078cd6418120d190c8890 Zu) 0xa41c2887c2d04072131c42c088d01b0883021054120381431022022818056380c051191620c0840e08834710c8993) 0x290f85c10091a01422340f02c120f020744687130905608170e060291902c6659060140e09068911) 0x490a9243a510f8fc10111a02422490da4402280f09c120b02094281511adc5010171c060511909c66f9060240e11068915) Zx)) (.d 48 (.d 44 0x2162183198603 (.d 45 Zr (.d 30 (.d 33 (.d 43 (.d 47 0x290f884101d098e42c091a04c2208108541213028e44e81140c05618160505e29191641825038241a390c8913 0x290f834101d098e42c091a04c22081084c0a3913a545030158105814178a46415199641825038241a390c8913) 0x290f85c10091a0142208108d03c0b048744687130e44e241583858291902c6659060140e09068911) 0x89070a10f80504063098c50b0211a0c901148109ca0f00d0484111b2d130d0160a1191610607112021068610c8a12) (.d 41 Zy (.d 33 (.d 15 0xc01e290f85c100b098542c091a0204249008d83c0b048e44e971403858291902c6659060241a390c8912 0xa90a8a90e89c07a010f8e704009098110b0291a02810a11008ab048550a119138af140901486a160c91900f19b990613903829068710c8a16) (.d 46 (.d 15 0xc01e290f85c100b098542c091a12402360f02c123913a5c500e160205c291902c6659060241a390c8912 (.d 45 0x290a8a43a1c079843e2f040246871008203c23048542837140405212160e05a08170a4640719ae41839038241a110c8915 (.d 45 0xc01e890f8bc100b098542c091a12402360f08c1239139fc5060148605860168205c0e180a464b9060241a390c8914 Zz))) Zx)))))) (.d 48 (.d 45 Zr (.d 46 (.d 42 (.d 24 0x150f8c0601c100a3421089c804340846251d13b20a8105ca83015192e830840e0a0d1d0c8891 0x150f860300704014682d088e4020d03034080b128644c1d13a505434171b06015190b41821038141a1d0c8913) Zu) Zx)) (.d 48 (.d 30 0x20f2180602 (.d 45 Zr (.d 41 Zy (.d 46 (.d 15 (.d 42 0x3003c510f85a0801c2606858111a192011e83c0a8247113a5a280e054080b85119062332c41808834710c8992 Zu) (.d 45 0x390a8e43a14079443e2f040246805088443671008503c230482c081d0a15c5038168205c291903c66b9060b40e09068915 (.d 45 (.d 42 0x3007a243e2f040246871009003c230484c0839139fc5060148a05460168205c291901c66b9060241a390c8913 Zu) Zz))) Zx)))) (.d 48 0x181544c4303038684 (.d 45 Zr (.d 42 0x2152180602 (.d 46 Zu Zx)))))))))
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨d6,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,a0⟩⟩,⟨⟨h,M⟩,⟨g6,q⟩⟩⟩⟩,⟨⟨⟨u,⟨F,J⟩⟩,⟨a9,⟨c0,b6⟩⟩⟩,⟨⟨a4,⟨j,D⟩⟩,⟨⟨b1,a7⟩,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,W⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨d9,f7⟩⟩,⟨⟨old62,score62⟩,⟨plusaug14,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug29,⟨plusaug30,plusaug42⟩⟩,⟨⟨plusaug64,plusaug93⟩,⟨plusaug98,plusboost63⟩⟩⟩,⟨⟨pluscut0,⟨plusintO2,plusone62⟩⟩,⟨⟨plusqrr,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part10 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases b1 with b1|b1;exact tree72QaFlat_part8 f c5 h2 c6 h0 f0 r a0 h M q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusone62 plusv1 pluszs bad62;exact tree72QaFlat_part9 I f c5 d6 h2 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part11 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30;exact tree72QaFlat_part7 vb65 f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 Q x d1 c2 W g8 a2 E f2 P e3 B g2 f7 old62 score62 plusaug14 plusaug26 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62;exact tree72QaFlat_part10 I f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part12 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (f7:0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcA k l s a d o z i b yy R H T v w g m xr yr zz rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YF (YY (Y4 (Y9 XAw (Y0 XaE XJl)) (YW (Y1 Xus XCF) (YT XP XAz))) (YI (YG (YM XaN Xqe) (YD Xx (YC Xxn XO))) (YH (YJ X9 (YO Xb0 Xcc)) (Yy Xyj (Yw XmZ (Yd (Yc Xa (Ya Xu0 Xg)))))))) (Yv (Ys (Yl (Yi Xe5 (YB XhY XgS)) XM7) (Yo (Yf Xb4 (Ym (Yd (Yc Xa (Ya (Yb (Ya Xv Xl) Xg) Xk))) Xcw)) (Yt XEI (Yz Xan Xdp)))) (Yp (Yx (Yk (Yd (Yc Xa (Ya XfS Xar))) (Yg XfJ Xlh)) (Yn Xz (Yr XH X8))) (YA (Yq Xa3 (Yu Xjm XbT)) (YE XEq (YK X3 Xm8)))))))
  (.d 25 (.d 40 (.d 43 (.d 23 (.d 15 0x1d0b0743c0a078c4400e0c83c100f098702e250e8145c1311824121c140105615160345a81060141a65000913 0x1742c2e878140795a200e0321c8201b09868171f43a088b8790087e23084120a85470140202b14458188b5d906052060441ab4800150d0997) (.d 41 (.d 42 0x9070a440300c83410450e8245c17089c40223118e0506c148f05429161545ab90605c0c0906a4400390d0913 (.d 15 0x39070a207919100550405b098b40b88d0e839170c1008471183b121881407e151191602b16a690603906a23001150d0a13 0x310b0c43c180796440230401426080b8643a0917184020d1185c12190a8e0500e1502056291602c5ab9060c40c090696c00090d0917)) 0xa1100c00c8290405b098b40b9090e82117003088590088511871018c014118148a1162e106003030111282106b89000e10d0a14)) 0x11070a2201a0321982011171c201044161b82417018e02b14458298b58106072250241a09800710d0991) 0x141c2a20120c86820443a0a2e31008488c1c121a0403120e89cf0502a2c0d16a8830340c0a0d190d0893) (.d 23 (.d 40 (.d 43 0x38858710f0520e1241460880420c8720806c261a05c7d0e8222e1e4021f88c210483e151c050360ac51160622d644180883569000996 (.d 33 (.d 34 0x57c1104d42c1350f04241c3c910026c1009b0984d02e0851700dc36d3e109504160770484d4483301402105629516055c5a815060b13 (.d 24 0x3e110e42c390f0541c0910008321d040903013090245c590e2e40211048bc2a38140205629160645a71060241ab5000915 0x9d90b13b21e25841c2418203480c00a21005a45c8708700210da7620103c40a1638242df018d22152660503fc0ac7091602762d49241815483469b000b95)) 0xa90b0a90f0b907111100440c89304009098100b819170110e06a109310086f0483f0184d0a8a814018158791600b16a4906019068a15)) (.d 31 0x29100503239099c02e090e8e4280917384042702a703e051189c080d018744835130244e29160945a59060644a09068915 (.d 24 0x1542c550f0e4400e0c88410200c0343a11090345c590e3a402420f81c4619048ec2a2d13b70503d160e45ad5060544a0d068916 0x1350b1350f1391004e0c811040170986c0c02c0b9050e82d170d90e2110088311815018bb0a86d13ac4140dd160d516b75060651282d068a16))) (.d 40 (.d 43 (.d 34 0xe2110e10b0e10f02107181100700c853098a40b8d90e8211702508809038790086d118410581d018710a8a1160b516b210602503071128a16 0x844310b0c43c150716440180c8341009098402e450e8245c510088c46190a8e05024158a4581916ae4180906b1400090d0916) 0x1190b1190f13907191100640c8e704009098100b829170510e211008ab0486b0188d0a91814048158c91600f16b9906029068af000a15) 0x9342c49a1e1c9100510640b410096130190804a05c5f43a0aa2e2290e1b88041240a17e23015048938542d44e8f0281a5160e48b58341819a25055068a97)))
  ⟨⟨⟨⟨⟨vb65,f⟩,⟨c5,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨a0,⟨h,M⟩⟩⟩⟩,⟨⟨⟨g6,⟨q,u⟩⟩,⟨F,⟨J,a9⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨b9,⟨j,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨b1,⟨a7,Q⟩⟩,⟨x,⟨d1,c2⟩⟩⟩,⟨⟨b4,⟨E,f2⟩⟩,⟨P,⟨e3,B⟩⟩⟩⟩,⟨⟨⟨f7,⟨old62,score62⟩⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug64,⟨plusaug98,pluscut0⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part13 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases f7 with f7|f7;exact tree72QaFlat_part11 vb65 I f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62;exact tree72QaFlat_part12 vb65 f c5 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 b4 E f2 P e3 B f7 old62 score62 plusaug26 plusaug29 plusaug30 plusaug64 plusaug98 pluscut0 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part14 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases E with E|E;exact tree72QaFlat_part6 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62;exact tree72QaFlat_part13 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part15 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -2+yy-g+rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yh (YG (YR (Y0 Xn8 (Y4 Xtn (Y1 Xap XbK))) (YX (YW XcI (YT Xb7 Xaj)) (YM Xoa (YQ XbV XaN)))) (Yy (YI (YD XaK (YC Xx Xcg)) (YO (YJ Xex XV) (YH XT XjA))) (Yi (Yw Xes (YF Xyk Xay)) (Yl (YB Xml XgS) (Yj XdP XaL))))) (Yq (Yv (Ym (Ys Xb4 (Yf Xao Xyq)) (Yt (Yo X5 XeS) (Yz (Yd (Ye (Yc Xa (Ya XAh Xe)) (Yc Xa (Ya (Yb XAh Xk) Xi)))) Xcw))) (Yx (Yk (Yd (Yc Xa (Ya Xpy Xi))) (Yg Xan Xdp)) (Yr (Yn (Yd (Ye (Yc Xa (Yb Xl0 Xe)) (Yc Xa (Ya Xnq Xe)))) XkZ) (Yp (Yd (Ye (Yc Xa (Yb Xfy XL)) (Yc Xa (Ya XfS XL)))) XfJ)))) (YN (YE (Yu Xlh XJz) (YL (YK X8 Xa3) (YP Xjm Xeg))) (YZ (YU (YS XbT XoG) (YV Xcj XxE)) (Y3 (Y2 XdL Xyd) (Y5 X3 Xm8)))))))
  (.d 53 (.d 25 (.d 39 (.d 40 (.d 45 (.d 47 0x28446380c8e43c1505024702108b243808139c40437038705011068241673030e05a48178406a291b1846e5d040914 0x2c106181118a90f105050411c01b08ac10e0401398101054140a50583b03081149c016870179411b0511b85504041070190d0a14) (.d 47 0x310624446300c83414091c03c22b90e0204e710108c0e55030e45864168b05e291b1146e41040241c390d0913 (.d 50 0xb90624446300c94414091c03c22b90e0204e71011141633030e45820168605e44190a46c41040241c390d0913 (.d 23 0x26a0c2b446070642705012130402e04850191c24a1c0604e3c808030585e292a458540b44e190f2361246e0c8384d0d0994 0x24106151118180c84905013098240b8311c00f08a410e030138f901059149511615016890190f11b0911b80f04031070a10d0a14)))) (.d 23 0x2390617d118760c84105023098440b89d0e8230a0191c1f50e018138790104e1401d05815148a9160791b0491b819071e1000810d0a15 0x2083d3d41876a2311a0c82782810c26108171d90e8208e13d43800e1b241010760a003c5236a2c1411b05d8dc1f41cabe001a50d0a94)) 0x441eac83141118e01909414088e00508b221c1c04e708080f038420d0a41605818511b0d2370e4540c800710d0993) (.d 33 (.d 39 ZA (.d 40 (.d 24 (.d 47 (.d 38 (.d 46 (.d 36 0x9088c200322a21e0311c097844844380221b035049da090a840424e070a8142440b8bb05e310350f11b2028dc024101322a0d1070a94 (.d 51 0x3162198602 (.d 51 0x620c3111868280c201238590e02060a04862020903818184452202e3819948d8646e120e190d0892 (.d 51 0x217a19b1b8603 (.d 51 0x9088c200322a21e0311c097844844380221b0350495080849c0e15028119029da8ad2205c808331881a8788d8024101322a0d1070a94 (.d 51 (.d 34 0x2112198602 (.d 52 0x1c084311180a2006c2606840091c0b21c1241202060d012012020940e2d088341303a150e458260bca81a240350a46c328dc09070996 0x6021154021888c090f0321303c20048e0590e09209010306409011010b8220105018098190a8722c0405c020bc2a1a260350a46c0e8dc09070998)) (.d 51 0x18194564333040684 0x2172198602))))))) ZB) (.d 45 (.d 50 (.d 36 (.d 37 ZC 0x1704a31118e43c0d0506c20091c00c22590e0103071011440e1c140e05a141796064f01a8a46c2d1b8241c95000914) 0x201098830c4461a0a3510058482470b21c040c2c091a4042826070304814442a1a293816948d8446e0e0809070895) 0x1b907b34830b4446140192310f0458280f44003e120791c29487003c369b2021181401e098234526582d0ca17a210c89646c44a37105070a95) ZD)) (.d 45 ZE (.d 38 (.d 50 0x68109844619051a440170804470b10e1e04e0c0c34404430387416350a8145231159a05ef0193606a511b0e45411070915 (.d 34 0x73042329078fe418301118088320650f039c260811c1604380210497904e0c90110c0440321407304c0e70a82a452e41158d005e2811b070454081070b16 (.d 48 0x3162180602 (.d 48 0x410a506191187050510051c2d0e020c1901030a8914981684179c180619151b091b8507090d0813 (.d 48 0x50426223250f068282c264e10091c2c871104e4c1849012e088485028260b0a9c8b1a05a302f7218040c8206a523609070897 0xc109d06191187050d100b08051c2d0e020c39010211070a9d161c1684179e180219151b091b8507110d0815))))) ZD))) 0x288d43882720c0684) (.d 38 (.d 46 (.d 52 (.d 45 0x1c109d0799118a0c8f09990e851c0708ad0e0d0484138c141c130f0a9c16a41a151b0d1b8704050715000815 0x1b04281078a41879118d8323709a343a151c374383d048c40446141b04c370a814528d163305ab41a1946c3d1b8541c190d0916) (.d 45 0x15c109e5078b50083906181118d20c8af098c50e8411c0c308ac10e055048c9010621415c130af0a9c0169441705a1a1411b0c11b86904041070650d0a18 0x1060854541e572014211191906441c260ea102e50e8588e1e443836209589010b90a08304c20e154d11627a0b51105c2b8340f81a9b88d88446e1620e2c50d0a98)) ZB) (.d 45 (.d 49 (.d 23 (.d 37 0x27094381082a0f424181888c440c81a0a184400e84c600b8da1d05428048e0590e06c280a04c1c0b47c18852360646e04838c5000996 ZF) (.d 37 0x212b1020ba130604 ZF)) 0x2df02109390785dc8304ec44605120a212110000f84014542406923824190e006686d09040400b6070a281301ee8142df42a2ac02d05f01888348d814c46e16820e2509000c96) ZD)))) (.d 39 ZA (.d 40 (.d 24 (.d 38 (.d 45 (.d 46 0x8710b08701083d10612311180a90501c90980cf0801a11c22c10e00990d8b3813866c0c09c101026b0383901303910f84390a8179148a301682781708211b04491b8791070c17 0x3a161c1082830d4461a13051c328700c3620270a0c04808340e3026190f8d8182c0a1e151816920b8546c1e0819070896) (.d 23 (.d 34 (.d 47 (.d 51 0x3162198602 (.d 51 0x390b07021244186488c250503a130e02e0c8e1790e03027060301781c3c1105e060240a1c8a42816950331e46c208dc19070995 (.d 51 0x217a19b1b8603 (.d 51 0xaf10b0af0108e290614511184a00c8579098211080af00b81911c006508a7110e00110d808d04888b0384b81101f7030a09028e201987d11b0569150231070c15 (.d 51 0x2112198602 (.d 51 0x18194564333040684 (.d 49 0x20c8c2640b8c289018c0e2110c0c8169062419870b ZG))))))) 0x1d9060c2230a0322682871099c0171c428088e0b10e382030404e0181d40110a20b00c0c1c8a4f1158d02f1446c1c8a811070995) ZH) (.d 34 (.d 51 0x3162198602 (.d 51 0x1b2160d810938830d244613a0a04b0984a05c1a470c521c1901387e060224040760710a1101d8183140a0da151011496c0cc8246c0ea37069070a96 (.d 51 0x120f0c26205c9019027284488ac4198788 (.d 51 0x3885870109320c344461406439098e017044701c845910e00a090404e1b81c2a110d2050e42a020b488198a23600c101c8a811070996 (.d 51 0x2112198602 (.d 51 0x18194564333040684 0x1d0b0e08494186a230a0c8884c802e0a38650e0480c3c0e10220f030c8143c2a0a2c3416a20cc546c1a2a05070895)))))) ZH))) (.d 45 (.d 49 (.d 47 (.d 36 (.d 37 (.d 50 ZC ZI) 0x13e128c1118440c8e10f031050651003f08033090211c1610e289010bb0387014064130e0168a4178a8189001a8a11b1051b82107309000a16) 0x390b0e04231061a446140c834141d1003c24091c324389c122a40423038704c55030742a38168b05e30188a46c451b8cc1009070917) ZE) 0xf41879118c43c1f0502c20151c37438140c184041f0386050250681c0a2f14a305a14189946c371b80c1c03000914) (.d 49 (.d 23 0x208584010aa20c2244614064550506a20014261e05c0d1c20a1c1c4041a09843058061502c522a8b0bc168b8310f46c128dc0d070996 0x810b080109b106111118140c86d050871005a0b817090191c2090e1590108613049058410a815148a9161b416840188791b0491b819070a16) ZG))) 0x288d43882720c0684) (.d 47 (.d 50 (.d 45 (.d 49 0x1a50b0d20857741861a230d20c8188288743a07a385dd0e00786cd240421c28191068698546205a1442f1e0188320c84b46c292374c5000a95 0x210b08042110790418511183414030802470990e104040f038441a09030442a0d148e05a041782062291b0746e2d000915) 0x1d0b0e084b4186a230a0c828741470ca1c39010681c085026060f0a828b0805a102f151b108dc1c101a2a05070895) ZI) (.d 49 (.d 37 (.d 23 0x2e2128622160c404204283d031060b62230a80320d0828189098620170a343a0388e0af10e028c2806f41606e0bc21c1884623607f46e0c48a8071070b95 0xb6128a90b0a81085907a29061391183c0c83b098740b8a90e8191c2590e0581386901054140550a81916044178791b04d1b84915019070a16) 0x22128aa16150428a8309d1183c1908414168740d1c25a1c2a4040b0a01905856150b458100c43d1b072370545406838dd000995) 0xd42c3410ad418651185032170502470c10e1a4040906864161b0a80c520a1782062291b0ac6e1d150141c0b000914)))))) 0x306311b0e21a8604)
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨⟨c5,d6⟩,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨⟨a0,h⟩,⟨M,g6⟩⟩⟩⟩,⟨⟨⟨u,⟨F,a9⟩⟩,⟨⟨c0,b6⟩,⟨a4,b9⟩⟩⟩,⟨⟨j,⟨D,b1⟩⟩,⟨⟨e1,Q⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨c2,⟨b4,W⟩⟩,⟨⟨g8,a2⟩,⟨E,f2⟩⟩⟩,⟨⟨P,⟨e3,B⟩⟩,⟨⟨g2,d9⟩,⟨f7,old62⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug64⟩,⟨plusaug98,plusboost63⟩⟩⟩,⟨⟨⟨pluscut0,plusintO2⟩,⟨plusone62,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree72QaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z):
 0≤8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w:=by
 by_contra! bad62
 rcases P with P|P;exact tree72QaFlat_part14 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 e1 Q x d1 h1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62;exact tree72QaFlat_part15 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M g6 u F a9 c0 b6 a4 b9 j D b1 e1 Q x d1 c2 b4 W g8 a2 E f2 P e3 B g2 d9 f7 old62 score62 plusaug26 plusaug29 plusaug30 plusaug64 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusred plusv1 pluszs bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72QaFlat (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0):
 0≤8*k-7*l+2*s-2*a+3*d-3*(a%2)+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w:=by
 have old62:=row_c r pr
 simp only[grade] at old62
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
 refine tree72QaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

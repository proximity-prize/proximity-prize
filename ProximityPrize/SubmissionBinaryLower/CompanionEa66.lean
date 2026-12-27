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
private theorem tree66ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (j0:0≤ -H+e)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (v9:0≤ 1+4*R-e+π₀)
 (b9:0≤ 1+4*T+π₀)
 (d8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (C:0≤ -xr∨0≤ -yr)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (w0:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (U:0≤ 2-rD)
 (q1:0≤ -g∨0≤ -1+g)
 (t3:0≤ -4-R+T+rA∨0≤ R-T-rA)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (u3:0≤ -2*k+xr+rD∨0≤ -4+2*k-xr-rD)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug103:0≤ -(k)+(-2)∨0≤ (k)-(0))
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug49:0≤ rD)
 (plusaug98:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusintI:0≤ -i∨0≤ i-1)
 (pluspar13:0≤ (-4)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(-2))
 (pluspar14:0≤ (-2)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(0))
 (pluspar15:0≤ (0)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(2))
 (pluspar20:0≤ (0)-(k+R+o-2*d-z)∨0≤ (k+R+o-2*d-z)-(2))
 (pluspar52:0≤ -s∨0≤ (4)-(R+s-g)∨0≤ (R+s-g)-(6)):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf w))))) (.branch 22 (.branch 18 (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m))) (.branch 20 (.branch 19 (.leaf π₀) (.leaf xr)) (.branch 21 (.leaf yr) (.leaf uu)))) (.branch 26 (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))) (.branch 28 (.branch 27 (.leaf rD) (.leaf rE)) (.branch 29 (.leaf rF) (.leaf rG))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_104)) (.branch 5 (.branch 4 row68_167 row68_7) (.branch 6 row68_9 row68_306))) (.branch 11 (.branch 9 (.branch 8 row68_8 row68_4) (.branch 10 row68_18 row68_5)) (.branch 13 (.branch 12 row68_115 row68_109) (.branch 14 row68_105 row68_2)))) (.branch 22 (.branch 18 (.branch 16 row68_3 (.branch 17 row68_33 row68_65)) (.branch 20 (.branch 19 row68_0 row68_35) (.branch 21 row68_1 row68_281))) (.branch 26 (.branch 24 (.branch 23 row68_342 row68_520) (.branch 25 row68_116 row68_190)) (.branch 28 (.branch 27 row68_224 row68_191) (.branch 29 row68_521 row68_129))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 row68_130 (.branch 32 row68_151 row68_307)) (.branch 35 (.branch 34 row68_226 row68_60) (.branch 36 row68_447 row68_448))) (.branch 41 (.branch 39 (.branch 38 row68_283 row68_124) (.branch 40 row68_524 row68_192)) (.branch 43 (.branch 42 row68_308 row68_610) (.branch 44 row68_142 row68_117)))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 row68_615 row68_452) (.branch 48 row68_301 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.neg (.num 2)))) (.le (.num 0) (.sub (.var 0) (.num 0))))))) (.branch 51 (.branch 50 row68_807 row68_267) (.branch 52 row68_12 row68_68))) (.branch 57 (.branch 55 (.branch 54 row68_78 row68_495) (.branch 56 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.neg (.num 2)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 0))))))) (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.add (.var 0) (.var 10)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 10)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 2)))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.num 4) (.sub (.add (.var 10) (.var 2)) (.var 15)))) (.le (.num 0) (.sub (.sub (.add (.var 10) (.var 2)) (.var 15)) (.num 6)))))) (.leaf (.lt (.add (.add (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 9 (.var 7))) (.mulL 1 (.var 11))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 42 (.step 26 (.step 23 (.step 58 (.step 44 (.sum 17 15 0x1d1e080e82058382a1d130e884e0341619080b84854341eda0d53058e8102404) (.sum 15 12 0x28f0a16082a144c288480d0619141e18355050a047400)) (.sum 14 13 0xc7841d08543130c4240d1c1e3068c165048c0e3023c00)) (.step 58 (.sum 17 15 0x151e080e850542a261510940680c3218170d0a8283d341a360b11040a8106404) (.sum 14 13 0xc7841d08543130c4240d1c1e3068c165048c0e3023c00))) (.step 26 (.step 23 (.step 58 (.step 44 (.step 53 (.sum 17 15 0x1d1e080e8e06a102c1c150e89874421619080b84854341eda0d53058e8102404) (.step 32 (.step 50 (.step 28 (.sum 16 12 0x206a8064285808382034102e142a2424241a5412240c7404) (.sum 19 16 0x468f0101d2603214058058940f11010200143a140701f098a2110d41e68824050325a0207402)) (.step 50 (.step 28 (.sum 15 15 0x91e1035206410b081512262442107180d1817342ac8499068a093404) (.sum 21 18 0x3648f0454669b83207d1281488832038f101a0130c8138607402e3a215789090c88450941a52a093a9020e880814402)) (.step 54 (.step 28 (.sum 15 16 0x18f021d3036186a30b021506260c421070a0d0c171c2a5848d0696091c0c) (.sum 20 16 0x704780b074e606c3f0643e0580844a0b4440704003c3a1f8380303417c26034242c41ea441216402)) (.step 28 (.step 43 (.step 56 (.sum 16 15 0x447840708054844c4442283880341c32602e642a8424dc1a4414640a6404) (.sum 15 13 0x247840e181b10352056488420e301a2c32c8491079e0d1416)) (.sum 15 16 0x38f081b042b18543898710841c3034405c90a9a121c1e883430486052404)) (.sum 17 21 0xbc7810362819170a8bc4c0a222f1088080243a281c0c0d05860482e26150d091183d0c1a0a090302898082402))))) (.step 28 (.step 50 (.sum 16 12 0x206a8064285808382034102e142a2424241a5412240c7404) (.step 50 (.sum 15 15 0x91e1035206410b081512262442107180d1817342ac8499068a093404) (.sum 18 21 0x16c785019008585a1516c4c091116c4250100a43e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402))) (.step 50 (.sum 19 16 0x468f0101d2603214058058940f11010200143e120701f098a2110d41e68824050325a0207402) (.step 50 (.sum 21 18 0x3648f0454669b83207d1281488832038f101a0130c8138607402e3a215789090c88450941a52a093a9020e880814402) (.sum 18 21 0x16c785019008585a1516c4c091116c4220100443e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402)))))) (.sum 13 15 0x31e10b0854626310a06882e615509183d41aa0a3032811400)) (.sum 16 14 0x1c78407418541c4c1c4230340c3234245c1e0c1a44120c0e1c08bc00)) (.step 58 (.step 53 (.sum 17 15 0x151e080e8a06a282a15130a8840c3218170d0a8283d341a360b11040a8106404) (.step 44 (.sum 17 16 0x2a3c041d060d40858282a15130a884d03416190e0b87854d424220f43068a8107404) (.sum 14 16 0x51e0858415144c510a03430c882e30aa424507ac1a505140c9021400))) (.sum 16 14 0x1c78407418541c4c1c4230340c3234245c1e0c1a44120c0e1c08bc00))) (.step 23 (.sum 13 13 0xc78c2a713188503441730aa844c1ee0d3059819408) (.sum 14 14 0x51e3054d13144280d0c3220b8c2a908941ed068c165032408)))) (.step 50 (.step 57 (.step 26 (.sum 13 12 0x63c21ca0c885462740d3850c1a60b3041811404) (.step 26 (.step 44 (.sum 15 14 0xa3c107280c8216082a144e406830c9a14242438345058a044404) (.sum 15 13 0x347820e4616182a344ec06870cba146424483c706a20a3408)) (.step 44 (.sum 14 13 0xc7821cb06421608543139034b0a14223048c0e3023404) (.step 23 (.sum 15 14 0xe3c107230b06150e273034305c70b0a143422183cd06a20a1c08) (.step 32 (.step 41 (.step 43 (.step 47 (.sum 17 15 0x91e040e47864502f2016100ac20541227100d0505c2c2c22116905048112400) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.sum 18 17 0xa478281c9f864a8178205409138844210100243a500d0a82e2b0b14422b90506410490206400) (.step 59 (.sum 13 12 0x63c41d90e505e42c215189dc28a0d3041811404) (.step 59 (.sum 16 15 0x247840762072e05e585810564052244230401c3a4428e41a640ce4088404) (.sum 16 15 0x2c78087628729064105e2c4210400c3a5834ac286422141a1c104c08a404)))))) (.sum 16 15 0x2c7818726064185608540c4e244210400c3a50349c285422141e4c086404)) (.sum 15 11 0x91e042c40524884410061d4034c8509078a084408)) (.step 47 (.sum 20 19 0x7e4782c072d18642a05e0744a02446014441c4420e0400743eb60340a82e0ac2cd4428c44223841e7e408b240402402) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.sum 17 18 0x1c8f09072f43278178488c144472211c100787c70343c171f0b0784ce422f20a3902108082402) (.step 41 (.step 27 (.sum 19 18 0x1da3c1c072b00c87c178382c01c4a0788899108182001c3e4006c9c0d34a140a4223e834ed023ba0207402) (.step 49 (.step 59 (.sum 13 12 0x63c41d90e505e42c215189dc28a0d3041811404) (.step 59 (.sum 15 13 0x147820ec41c8831405e30b0510861d103468511069a044404) (.sum 16 15 0x2c780876287290641062105e2c420c3a5834ac286422141a1c104c08a404))) (.sum 15 10 0x832106210bd014861e0836283830492060c04))) (.step 27 (.sum 19 18 0x1da3c1c072b00c87c178382c01c4a0788899108182001c3e4006c9c0d34a140a4223e834ed023ba0207402) (.sum 18 18 0x3d1e0a072a0190405e281482448291081040030f82036640d2d42803098241a19040f408c10108402))))))))))) (.step 26 (.sum 14 12 0x31e10722150c4e40d1c1e3068c165048c0e3023c00) (.step 26 (.sum 15 13 0x147840e44150a27203418649091a0f141a182c9048a046400) (.step 32 (.sum 17 14 0x58f08072042a0313848841040061d140d0a844ac1e42090703898116c00) (.step 27 (.sum 18 14 0x2b1e150720e1503c4e051180c441d10870361c0d19c1e67048ac080500b9c00) (.sum 19 18 0x5a3c1e072020a8051380a230a44204080050f80c1b1203401860210892a0f224120881c0d030720452400)))))) (.step 50 (.step 53 (.sum 13 11 0x31e20d486442a313a850c1a60b3039810c00) (.step 26 (.sum 12 2 0x86a834) (.step 26 (.sum 14 11 0x14784191054513a03430ca428909141a3059408) (.step 32 (.step 44 (.step 54 (.sum 13 7 0x61b10d485841a30a1845412) (.step 55 (.sum 15 12 0x18f061bb233085810a8313881a3c28284450706080c08) (.sum 17 14 0x58f0806eb4362a19010a80c4e122104100187450342a1121048381c4c08))) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.step 58 (.sum 15 11 0x51e083a18582884410061d20346850908a20a3408) (.step 56 (.step 54 (.sum 13 5 0x870c3630a1838c14) (.sum 17 13 0x8478403b181d300d8e064242c21108a0802c3a401a410a068212408)) (.sum 19 13 0x84780c0ec481c0d03209858108841c1001e1d0a0340884405040b20448400))) (.step 54 (.sum 16 12 0x2c780876186c28642c4210400c3a5834842864221c0e4c08) (.step 55 (.sum 16 13 0x2c780876186e646610642c4210400c3a58349c2864221c104c08) (.sum 17 13 0x24783037481b100c8085812210410018744034221115048281c4408)))))) (.step 23 (.step 28 (.sum 20 18 0x8c4783ec66620640a44a044441e0400f43e0f038960342582e25c2c05426b44224b41a3641200c0e5040808402) (.sum 20 16 0x8c4783ec66620640a44a044440f038960342582e25c2c05426b44224b41a3641200c0e5040808402)) (.step 54 (.step 44 (.sum 13 7 0x61b10d485841a30a1845412) (.step 49 (.step 47 (.sum 19 19 0xb51e0603624064200bc04160162500c441488414100161f410340805c110b1da144642216824b5020620301402) (.step 47 (.sum 18 18 0x491e0e064781798058051281446111082040050f9a0341e0b87c2c7108a24141504124081f0129c00) (.step 47 (.sum 20 18 0x984786e064180629a05e0244a244467c442260401343e0c43ab60342682e26c2c9842811426dc422c840873c06) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 14 14 0x51e10764191062c1798585108c3a40d2428d06b408d013400) (.sum 16 12 0x2c780876186c286410622c420c3a5834842864221c0e4c08)))))) (.step 47 (.sum 19 19 0xb51e0603624064200bc04160162500c441488414100161f410340805c110b1da144642216824b5020620301402) (.step 47 (.sum 18 18 0x491e0e064781798058051281446111082040050f9a0341e0b87c2c7108a24141504124081f0129c00) (.step 47 (.step 43 (.sum 15 15 0x111e1032605e40ac911a2212040287c80d0c171c2c284d108a2044c06) (.step 27 (.sum 21 17 0xdc4780d0361a0190060c41585803225035111108840c0400321f0070f0ec06c900348c214099089ac8101a402) (.sum 19 19 0xa91e0983207062390bc441580a250144638884081000a1f03c3c1306d280d04c1709c2c808500b050e20402c00))) (.step 27 (.sum 21 17 0xdc4780d0361a0190060c41585803225035111108840c0400321f0070f0ec06c900348c214099089ac8101a402) (.step 41 (.sum 15 10 0x836106220bd014861e083628383068a09240c) (.sum 18 18 0x3d1e0a06c28190205e281482448291081040030f82036640d2342803098241219038f408190108402)))))))) (.step 41 (.step 49 (.step 48 (.step 28 (.sum 19 15 0x8d1e2323311064320c00b1281e22140401487c280e03e131442220824090382a0507402) (.sum 19 13 0x234788c8cc44190c83002c4a07888280e03e131442220824090382a0507402)) (.step 55 (.step 44 (.sum 14 6 0x41bb466218085850a141c) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 15 11 0x51e083b106e20c46160a210c3a2068d0a220a3408) (.sum 16 13 0x2c780876186e6466106410622c420c3a58349c2864221c104c08)))) (.sum 17 13 0x24783037481b100c8106204300910818744034221119048281c4408))) (.step 55 (.step 47 (.sum 20 20 0x834782706e9f46641064020622e05e07c4a01c441a4420f04007c3e0143cbb0340b82e0bc2cce428ca4227f40822c0603402) (.step 47 (.sum 25 20 0x53223c19701ba24c0c53be85e05f225003711812b8885f204017ca1f224d0f08e006859a43208ee180acc0b8566858a624220ed6085fa102856680812b402) (.step 47 (.sum 15 8 0x40dd119902f082e1858907220a1c06) (.sum 13 7 0x21bb8cc85e6143071834c04)))) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 17 16 0x1a3c041d920dda06c60320d10820800c3e301a030c8184c4422060c25048281c3408) (.step 27 (.sum 19 15 0x471e0343b1d06ea50d88a190103101c4423884050f0781b0b834068447b0486e0403402) (.sum 19 16 0x148f0081d890377586c300c56014852210c43c1c06c580d01c1703c2c248241903932051fc04)))))) (.step 44 (.sum 18 15 0x124786b198f8641c162005205128444208100143e780d224280308134121f0392408) (.step 58 (.sum 21 16 0x81a3c1c01d39e8cc450640082c5301482589407c441c0200710fa280691442804e13039042068100f402) (.step 55 (.step 47 (.sum 15 13 0x247840e881b9032205e80a4910a01a082e185990a12041c06) (.step 47 (.sum 17 15 0x91e040e8406e54362817900b040521221100d0505c2c2c820a0904048102c04) (.step 47 (.sum 15 8 0x40dd119902f082e1858907220a1c06) (.sum 13 7 0x21bb8cc85e6143071834c04)))) (.sum 18 15 0xa4783c1ba806c58190a05205110a442141002c3e140d02c2641048240e290202402))))))))))) (.step 57 (.step 48 (.step 26 (.sum 14 11 0x14782181054513a03490a141e7069c165039408) (.step 26 (.step 43 (.step 55 (.sum 14 13 0x147841bb466415144e80d0c32d0a24245068c165051408) (.step 53 (.sum 14 11 0x147881a8860415144e90a141e7069c165039408) (.sum 15 14 0xa3c206e80d4818102b1054289d80d0e196424683cd068e0b1408))) (.step 23 (.sum 14 14 0x51e0856415144e80d082e30aa428909141e5068c125020c04) (.sum 14 16 0x51e24664181056415144e80d082e30aa428909141e90694125021404))) (.sum 14 11 0xc7871990642180854313903490a0c1e3038c08))) (.step 53 (.sum 13 9 0xc7843941a90c085462770a1820c08) (.step 32 (.step 26 (.sum 12 2 0x86a834) (.step 26 (.step 44 (.sum 14 12 0x51e10728180858415144e4100c3a80d34289093408) (.sum 15 12 0x28f041c8c2c1054289c410061d20346850909220a3408)) (.step 58 (.sum 15 12 0x38f021d183210603884410061d3034985050786083c08) (.sum 15 12 0x58f021d28322c42208030ea81a7c28683c3048e074c08)))) (.step 26 (.sum 12 2 0x86a834) (.step 26 (.sum 19 19 0x1c31e1983214860470a88f1382e2504c4466080670fb301a0a4308e851990900e105441e3c8348104b860409402) (.step 23 (.sum 15 13 0x1c7820d501904301854389d00d0c171c2c28507079a0d1c08) (.step 44 (.step 58 (.sum 20 16 0x4647820074894666e064038580544a0a0400543e6e034034326e4281741e00c1a02c180940e46408) (.sum 13 11 0x31e10e906442c310a069c28a0f704981cc08)) (.step 47 (.sum 20 17 0x68478e00643605e0a0580444a30442180400c43ec80340d82e0dc2cc2428084260a4206641e6840828c06) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.step 27 (.sum 16 19 0xf4788064805e0c4a14460c44844210400c3e6036d034202e242cd428841e1414f40864061402) (.sum 20 17 0x984787c0649a05e0244a244467c442260401343e0c036b60342982e29c2c8c428114265641e9840858c06)) (.step 45 (.step 46 (.sum 17 19 0x391e328cc505e2c2e1e168f0b0d4500a2508100287c143cb01a590a1683c4c1a060c1504148105404) (.step 54 (.sum 20 20 0x3147817072b906c380640705e0705c1505a070580e45003c4a0244604c441c0400e43e0e43c174280ac260741a0740c09402) (.step 55 (.sum 13 7 0x21bb8cc85e6143071834c04) (.step 58 (.sum 18 17 0xe478481d1106e98190405e10160144a241004c3e740d0c4280f098442039078441a390204404) (.sum 20 18 0x180742c06c460641e05e1b85c4085a1d0582545004444500402843e2e43c284260c41e1e418b840a1e40408402))))) (.step 54 (.step 27 (.sum 18 18 0x3d1e08072801b08064041780c4a051180c44211081040030f86036340d1d42805068f408050101402) (.sum 18 18 0x3d1e0a072a01b0a064101782448291081040030f82036640d2d42803098241a19040f408210108402)) (.step 27 (.sum 17 15 0x411e140d8346810320c16810b014448221070e9406cc034e2142107ac8102402) (.step 46 (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 15 12 0x38f021d8c36085c10b4710861d2834885070786073c08) (.sum 16 13 0x2c7808761c662064105c14502c420c3a583484282c1e1c0e4c08))) (.step 55 (.sum 13 7 0x21bb8cc85e6143071834c04) (.sum 18 15 0x2478181ba606c1d1a0405e1c1700858091083c3c100d8403425048140e31028c404)))))))))))))))) (.step 26 (.sum 14 12 0x31e10722150c4e40d1c1e3068c165048c0e3023c00) (.step 26 (.sum 15 13 0x147840e44150a27203418649091a0f141a182c9048a046400) (.step 32 (.sum 17 14 0x58f08072042a0313848841040061d140d0a844ac1e42090703898116c00) (.sum 18 15 0xe478541c8e0640911814443910870400f0f870340f099e41e79048e4080900b4400))))))))
  ⟨⟨⟨⟨⟨e5,⟨c3,M⟩⟩,⟨⟨b1,n⟩,⟨Q,j0⟩⟩⟩,⟨⟨⟨P,h⟩,⟨g0,k2⟩⟩,⟨⟨e8,a3⟩,⟨E,K⟩⟩⟩⟩,⟨⟨⟨a6,⟨q,b6⟩⟩,⟨⟨y,f⟩,⟨D,v9⟩⟩⟩,⟨⟨⟨b9,d8⟩,⟨G,b3⟩⟩,⟨⟨rowX63,e6⟩,⟨t,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a4,⟨a7,C⟩⟩,⟨⟨S,c8⟩,⟨W,w0⟩⟩⟩,⟨⟨⟨j,c4⟩,⟨h6,U⟩⟩,⟨⟨q1,t3⟩,⟨c2,b8⟩⟩⟩⟩,⟨⟨⟨⟨u3,p9⟩,⟨plusadv12,plusaug103⟩⟩,⟨⟨plusaug110,plusaug2⟩,⟨plusaug26,plusaug49⟩⟩⟩,⟨⟨⟨plusaug98,plusintI⟩,⟨pluspar13,pluspar14⟩⟩,⟨⟨pluspar15,pluspar20⟩,⟨pluspar52,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree66ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf r32;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

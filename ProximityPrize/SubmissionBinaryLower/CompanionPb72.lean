import ProximityPrize.SubmissionBinaryLower.CompanionPb71
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 320000000 in
private theorem tree72pb {k l s a d o z i b yy R H T v g e m pi xr yr uu zz rA:ℤ}
 (h72a6:0≤ i)
 (h72I:0≤ -i+e)
 (h72w:0≤ H)
 (h72h4:0≤ a-z)
 (h72h8:0≤ 1-z)
 (h72b0:0≤ m)
 (h72b3:0≤ 2*o+4*g-m)
 (h72x:0≤ k+2*i-m)
 (h72V:0≤ -2*d+o)
 (h72c7:0≤ 1+2*d-o)
 (h72h:0≤ -a-2*d+3*o+i)
 (h72Q:0≤ g)
 (h72c4:0≤ s)
 (h72f0:0≤ yy)
 (h72M:0≤ -l+2*s-o)
 (h72h6:0≤ -d+o-z+i)
 (h72b7:0≤ 1+4*R-e+pi)
 (h72rowX63:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi)
 (h72b9:0≤ -2*l+4*i+3*m)
 (h72N:0≤ -k+2*a+4*R-4*H+2*xr)
 (h72f1:0≤ k-2*a-4*R+4*H-2*xr)
 (h72B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h72d6:0≤ xr-yr∨0≤ xr)
 (h72p:0≤ -xr∨0≤ -yr)
 (h72j:0≤ 1-R-T+v)
 (h72e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h72L:0≤ 1-rA)
 (h72a9:0≤ -R-T+v+rA)
 (h72a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (h72G:0≤ -i∨0≤ -1+i)
 (h72a0:0≤ -H∨0≤ -1+H)
 (h72plusaug26:0≤ 1-i)
 (h72plusaug29:0≤ 1-b)
 (h72plusaug30:0≤ -b∨0≤ i-1)
 (h72plusaug37:0≤ k+2*i-2∨0≤ -m)
 (h72plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (h72plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (h72plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (h72pluspbc12:0≤ o-2*d-1∨0≤ a+R-rA-2∨0≤ -a-R+rA)
 (h72pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (h72pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (h72x72cho:0≤ -b∨0≤ -a∨0≤ a-2∨0≤ k∨0≤ R)
 (h72x72q3:0≤ yr-uu∨0≤ yr-zz)
 (h72x72V:0≤ a-o+2*R-T-2*g+uu)
 (h72x72W:0≤ a-o-yy+R-g+zz)
 (h72x72ha:0≤ z)
 (h72x72hc:0≤ 1-H-i)
 (h72x72aodd:0≤ -a∨0≤ a-2∨0≤ z-1)
 (h72x72eq:0≤ -s∨0≤ l-2*s+o)
 (h72x72T:0≤ pi+1+4*T)
 (h72cp72cut0:0≤ (-1)-d∨0≤ d-(0))
 (h72cp72cut1:0≤ (0)-s∨0≤ s-(1))
 (h72cp72cut2:0≤ (-1)-R∨0≤ R-(0))
 (h72cp72cut3:0≤ (0)-d∨0≤ d-(1))
 : 0≤12*k+5*s+4*a-21*d+31*o+52*i-5*b+19*H-31*T+31*v:=by
 by_contra! h72goal
 exact IntSum67.M71.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf pi) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 5 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.mulL (2) (.var 5)) (.mulL (4) (.var 14))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL (2) (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL (2) (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL (2) (.var 4))) (.mulL (3) (.var 5))) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.var 9))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL (2) (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL (4) (.var 10))) (.var 15)) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL (3) (.var 7))) (.mulL (2) (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL (4) (.var 7)) (.var 15)) (.mulL (4) (.var 16))) (.var 17)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL (4) (.var 7))) (.mulL (3) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL (2) (.var 3))) (.mulL (4) (.var 10))) (.mulL (4) (.var 11))) (.mulL (2) (.var 18)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL (2) (.var 3))) (.mulL (4) (.var 10))) (.mulL (4) (.var 11))) (.mulL (2) (.var 18))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL (2) (.var 3))) (.var 5)) (.mulL (4) (.var 10))) (.mulL (2) (.var 14))) (.mulL (2) (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL (15) (.var 0)) (.mulL (20) (.var 2))) (.mulL (3) (.var 3))) (.mulL (6) (.var 4))) (.mulL (2) (.var 5))) (.var 6)) (.mulL (50) (.var 7))) (.mulL (2) (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 37 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL (2) (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 18) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))))) (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 5) (.mulL (2) (.var 4))) (.num 1))) (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 10)) (.var 22)) (.num 2))) (.le (.num 0) (.add (.sub (.neg (.var 3)) (.var 10)) (.var 22))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 3) (.var 10)) (.num 1))) (.le (.num 0) (.sub (.num 0) (.add (.var 3) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL (2) (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL (3) (.var 7))) (.mulL (2) (.var 12))) (.mulL (2) (.var 13))) (.mulL (2) (.var 5))) (.mulL (4) (.var 4)))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.var 0)) (.le (.num 0) (.var 10))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL (2) (.var 10))) (.var 12)) (.mulL (2) (.var 14))) (.var 20)))))) (.branch 46 (.branch 45 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 47 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 11)) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.sub (.var 1) (.mulL (2) (.var 2))) (.var 5))))) (.branch 50 (.leaf (.le (.num 0) (.add (.add (.var 17) (.num 1)) (.mulL (4) (.var 12))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.add (.sub (.add (.add (.mulL (12) (.var 0)) (.mulL (5) (.var 2))) (.mulL (4) (.var 3))) (.mulL (21) (.var 4))) (.mulL (31) (.var 5))) (.mulL (52) (.var 7))) (.mulL (5) (.var 8))) (.mulL (19) (.var 11))) (.mulL (31) (.var 12))) (.mulL (31) (.var 13))) (.num 0))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1)))))))))))
  (.step 28 (.step 23 (.step 53 (.step 47 (.sum 15 8 0x82d4857901f212e201440988074004) (.step 175 (.step 35 (.step 17 (.sum 22 16 0x2019028040150040120000a0060a40342904e0a900a0280085d0262f4038f8030028488ba1460280820c004) (.sum 22 16 0x2019028040150040120000a0060a40342904e0ae00a02800862026308038f8030014888c414601408220004)) (.step 33 (.step 17 (.step 29 (.step 36 (.step 37 (.sum 13 2 0x26bd14a) (.step 165 (.sum 22 16 0x60190fc0100d8000780187b00d1ec1383704b8c70021b80998e00eba00c0c71222a4d287814231c08380004) (.sum 16 11 0xc16a613a412e10022026200e1122544a514810208004))) (.sum 22 17 0x180643f0040360001e0061ec0347b04e0dc12e31c0086e02663803ae803031c488a92482a41687814231c08380004)) (.step 54 (.sum 21 16 0x3f0b60181909e6bc1203e0f00c2e80d1742704c12e1b801098098dc01cba0301b8910785086e0410a004) (.sum 20 16 0xa926c070649e010230183b0343b1382412e33002120266600ed9030331223a23a2314233020cd004))) (.sum 23 16 0x500c8570d78d200805a000190030cd00d19a09c27812e31c0044f00998e0074d803018e444320508638107e8004)) (.step 34 (.step 17 (.sum 22 16 0x2019028040150040280182900d0a41382e84b80a0021740981400e3e00c00a1222a4510122420280820c004) (.sum 22 16 0x2019028040150040280182900d0a41383104b80a0021880981400e3e00c0052222b85101224201408220004)) (.step 17 (.sum 20 16 0x80648335e280405401028018a4034a41388d0023a00ef80308d12226028e02444c246122428d020) (.sum 21 16 0x4032440d7850080540101400c2900d1482711a0021d0073e00c11a44426028fd122130918244848d020))))) (.step 54 (.step 41 (.sum 20 15 0x2a16c020640845e0a1520603e0a0183e0343e1383e12e3700a1f0263700e3e030a200408006) (.step 169 (.sum 13 3 0x517a6a5006) (.step 297 (.sum 16 11 0x816c2552203e40344138212e100a1026100e40124004) (.step 425 (.sum 16 10 0x816c245e175240344138212e1026401240042006) (.sum 13 2 0x22d5852))))) (.step 36 (.step 17 (.step 33 (.step 37 (.sum 19 15 0x1ec9b258b503064ba0203c06100971a0022004cd003ae8181a1225c2943c508d01079004) (.step 165 (.sum 22 16 0x60190fc0100d8000780187b00d1ec1383704b8c70021b80998e00eba00c0c71222a4d287814231c08380004) (.sum 13 2 0x28bd44a))) (.step 37 (.sum 21 15 0x7b09b0180c83c040ba0080f00603825c4f0020701327803ae80604f1221d8a52589089e0411c004) (.step 165 (.sum 22 16 0x60190780403f0040780187b00d1ec1383704b8c70021b80998e00eba00c0c71222a4d283624231c08380004) (.sum 13 2 0x28bd44a)))) (.step 29 (.sum 23 16 0x2b82d4040190280200a8010114274140060a401a14813831025c3080086201318400e3e006018488830810440004) (.sum 22 16 0xcd09b0140641901026c0101900609812e2780084c0264f003a6c0301200204f2223e88e84814813c082ac004))) (.step 17 (.sum 22 17 0x180642a5178780403f0040360001e0061ec0347b04e0dc12e31c0086e02663803ae803031c488a924831c08380004) (.sum 23 17 0x280642b88bc320100d200805a000190030cd00d19a09c27812e31c0044f00998e0074d803018e444570920638107e8004)))))) (.step 33 (.step 54 (.sum 19 15 0x545b03135010640a0307c0d0f89c1c12e3401438098d0071f0300e0b41450a580207006) (.sum 18 13 0x2926c5c9a810647c041800014060412e38028202638039f03014509b004)) (.sum 19 14 0x33935020641408054040500c290345227060028c0073e03070484c4169300231006))) (.step 33 (.step 53 (.step 54 (.sum 23 17 0xe816c0a82d40a0190c800803c0003480392b00d25609c27602a9b00601a4092761170200320400b42205089d8062f8004) (.sum 18 16 0x489b0206478040c00014072e034b84e1b02a6003be03048058b024d88b8a142240326004)) (.sum 19 17 0x2d26a040c854040c0000501c860690c4e0a8151800e7c060a805840122a22e420b428509300221006)) (.step 54 (.sum 23 17 0x19016c0500c82201009e0081a401ca000694004e13b0154d80300d20493b08b81001903c2420e80b44ec0317c002054006) (.sum 21 17 0x1a26c050320881011c0206901c8b01a4584e126055360301500b0540924c45c08032121210201687e018be004)))) (.step 52 (.step 22 (.step 35 (.step 29 (.step 51 (.sum 15 6 0x20b3113a2028c04882d1006) (.step 30 (.step 33 (.sum 23 16 0x4222d1524998148322f80008c4028684070d0815342016342050d084b0028194f70366f22793dc8e00282d0c3142) (.sum 13 2 0x2275242)) (.sum 20 16 0x4064140400e0000a0182e0140501c4a00a1a0260502a4a00e7c030040120a0160a12c3e146b423c))) (.sum 21 17 0x114168040320a0101420289e01c278052780a9f00604d012300144f04b3ce4747c1467402e1141689e01845006)) (.step 53 (.step 23 (.step 30 (.sum 20 16 0xac16aa216804064140400e000c20145b01c5612e5b02a98012b601630028b612c7c0367413c7c238) (.sum 20 16 0x4064140400e0000a0182e0140501c3e12e4a00a1a0260502a4a00e7c030040120a0160a12cb423c)) (.step 29 (.step 33 (.step 30 (.sum 21 15 0x4a05aa3c2d00406407000308051320389902a3e01826004a6402c30028991171d04f0c048c14142) (.sum 19 15 0x1a05aaf0b4040641c00188051c80e3000a72054c003be01838012e402dc88ba611e14142)) (.sum 13 2 0x2275242)) (.sum 21 15 0x4a05aa3c2d0040640a020308051320389902a3e01826004a6402c30028991172088e8c048c7405c))) (.step 29 (.step 30 (.step 33 (.step 51 (.sum 15 6 0x20b3113a2028c04882d1006) (.sum 19 13 0x3026ab64cc04191a808310000a0300c05060141f0363a2787c8e0c12305142)) (.sum 13 2 0x2275242)) (.sum 20 13 0x7126a0a064220403d13ad2018b5014710303401208032c5036c5238be23c0805a)) (.sum 20 14 0x9d26a020640a0400a018150143d03018028010368d23a01238302463a05c4c05a4c006)))) (.step 29 (.step 30 (.step 33 (.step 17 (.step 54 (.step 51 (.sum 15 6 0x20b3113a2028c04882d1006) (.step 34 (.sum 17 11 0x145b020c81000280c6c0526025f036f91c30510a2853004) (.step 53 (.sum 19 16 0x882d4f499818320c13a1e030f8051a8013512248051208b2e81b5713cba471a891078a135020) (.sum 20 14 0x4c26a7a26606064520001e0187c0143500a3500e130282622cba036ba2381e14226004)))) (.sum 20 16 0x7f26c09064340002d0189e0142b0025600e540302b122160282c22cc3036c32382d1422b02053004)) (.step 51 (.sum 15 6 0x20b3113a2028c04882d1006) (.step 53 (.step 36 (.step 37 (.sum 19 15 0x905a9e93303064080003c061f00a120024801c2488ae81b5d238262943c508481039004) (.step 165 (.step 34 (.sum 19 12 0x7a4cc0c190b0000f0187c0284c022e81b5d238482884c52078a139004) (.sum 20 16 0x3d26603064160000f0183e0144800224222240284822c5d0365713c5d238902443534a0f14224020)) (.step 23 (.sum 17 11 0x505a94274812e100110098801c122242252052020410004) (.sum 16 11 0xc16a61684266213a2014301c302a6016622e444a4148)))) (.step 54 (.sum 15 6 0x20b6113a2028c048924105a) (.sum 20 16 0x4726c050641d000190186f014180023000e170120c2220c0281822c9b0369b238191420c0202f004))) (.sum 19 13 0x3026ab64cc04191a808310000a0300c05060141822c3e06c744f0f91c05142)))) (.sum 13 2 0x2275242)) (.step 33 (.step 23 (.step 17 (.sum 21 16 0x40320480005003054014330971fc0281400433026498073d00c014244040360211c5908f0502840a020) (.sum 21 16 0x403204800050030540143809721002814004380264c0073d00c00a444040360211c5e08f05028405020)) (.sum 19 16 0x80c838000500c620140a038c002828153000e28060e0048500b0a22ed006da08e2611e14142)) (.sum 13 2 0x2275242))) (.step 51 (.step 53 (.step 23 (.sum 16 10 0x416a8166403e2014212e100a1026100e60124004) (.sum 16 11 0x816a4168c166403e4014201c100a202aa012422e100c)) (.sum 20 14 0xc026a040641404014018670143d012300286022c7c036dd23a7c2387405c5b05a5b006)) (.step 41 (.step 54 (.step 17 (.step 34 (.sum 17 11 0x145b020c85152280c6c0526025f036091d7c8e182893004) (.sum 19 16 0x7a4cc0c19078a90f0187c0284c00888071312226050988b2e81b2923aba47054910982e13020)) (.step 34 (.sum 17 11 0x145b020c85152280c6c0526025f036091d7c8e182893004) (.sum 20 16 0x7a266060641e1521e0187c014260023500e13222130282622cba0362c23aba238172441302026004))) (.step 17 (.sum 17 16 0x593604190a2a45018b80a10009001c70122091100a10459f036291d7c8e080403004) (.sum 20 16 0x4726c0506419152190186f014180023000e170120c2220c0281822c9b0361d23a9b2380c0202f004))) (.step 169 (.sum 19 12 0xce4cc04190d9a9050407c0201406060050c00e3e06c708e8f91c13004) (.step 297 (.step 54 (.step 39 (.step 36 (.step 37 (.sum 13 2 0x2aa514a) (.step 165 (.step 17 (.step 34 (.sum 19 12 0x7a4cc0c19078200f0187c0284c022e81b1623aba4709051098a439004) (.sum 19 16 0x7a4cc0c19078200f0187c0289000920912402890459740db691d5d2389048844d2ab82e24020)) (.step 34 (.sum 19 12 0x7a4cc0c19078200f0187c0284c022e81b1623aba4709051098a439004) (.sum 20 16 0x7a266060641e0401e0187c014260023500e13222130282622cba0362c23aba238172441302026004))) (.sum 21 15 0x3d0998180c83c0401e00c3e0050ae0145700e1c8141c88b2e806cca23aba11c2f9129c829cbe148))) (.step 17 (.step 34 (.sum 17 11 0x145b020c85040280c6c0526025f036091d7c8e182893004) (.sum 21 16 0x20b6030190780803c0183e00a3b400ae8060ed122480144808b2ec475da2446f924570171be0b4ed020)) (.step 34 (.sum 17 11 0x145b020c85040280c6c0526025f036091d7c8e182893004) (.sum 20 16 0x7a266060641e0401e0187c014260023500e13222130282622cba0362c23aba238172441302026004)))) (.step 23 (.sum 15 8 0x4aa480f9097100a204c403a1274004) (.sum 16 10 0x616842668552203e2014301c302a6016622ec24e))) (.step 17 (.sum 17 16 0x593604190a0805018b80a10009001c70122091100a10459f036291d7c8e080403004) (.sum 20 16 0x4726c0506419040190186f014180023000e170120c2220c0281822c9b0361d23a9b2380c0202f004))) (.step 425 (.step 17 (.step 54 (.sum 17 11 0x145b020c8c75228201406360293012f81b648ebe4713004) (.sum 17 16 0x593604190a0805018b80a10009001c70122091100a10459f036291d7c8e080403004)) (.sum 20 15 0x80644c7522804028018c40140a0021400e140307001205222e4036aa23ae42380502098004)) (.sum 20 14 0x7a266060644c8521e0401e0187c0143500a3500e130282622cba0365223aba23826004)))))))) (.step 35 (.step 51 (.sum 24 13 0x7582687f616603c06408e0406dd03e39f0141d102674403043701204f0323a214604f05abb8004) (.step 17 (.step 33 (.step 22 (.step 53 (.step 54 (.step 29 (.sum 18 13 0x2416c505a9413a280503026080a8300e70048401604090412c28518c004) (.step 36 (.sum 21 17 0x106266050323b0050320383f02a1c807088020fc02c130241f8141f84b26c06c9c23a9b11c0885207c0b832142) (.step 34 (.sum 20 12 0x1416c14268040642e0141f0267c0300e0120423a3e1464f14414142c8004) (.sum 19 19 0x30998203230014140387c00850152600ef806050058f8910a02828258588e8c12221248420b450508f81024004)))) (.sum 22 16 0x5e09b0140642a0040780003980503201c2f00a8cf00e9b00c178016114090210285e04b136146190508f8004)) (.sum 24 14 0x41126a78a26805206427103e44101409c02668103004c03236d03636d23813814604c05a102142886004)) (.sum 13 2 0x2459146)) (.step 53 (.step 22 (.step 36 (.step 37 (.sum 21 16 0xb0133040190a0081580141400e1f80a88401c2b0243f0143f04b3e006df02382c0a5600909900b83f00c) (.step 165 (.step 38 (.sum 23 17 0x4b62660140c80c81000c80e03f02a07201c4380203f00b01302407e0501f84b09b01b136238310484b10530870a403e05c) (.step 166 (.sum 19 13 0x14268080c85010008082901460014c003a18047c036f86991c90a18a44c004) (.sum 15 9 0x203e80684028813100e428c8d2a2264004))) (.sum 18 14 0xf05a84266800f8201424098602a24038c0160c090c12c78519c44a705224004))) (.step 34 (.sum 20 16 0xc2660406414040300140a01c150260a02a7c030140161412c3e1464514402248162420205aa0004) (.sum 21 17 0x74266040320a01011c0281401c4f0153e00c27802c45024300144f04b19e4887c14619124398909d00b83205a))) (.sum 13 2 0x2459146)) (.sum 20 13 0x9326a69268b526605064110409b010930300403208036082383c2420405a5f004))) (.step 53 (.step 22 (.step 36 (.step 37 (.sum 17 10 0x282d4a03e100110098801c122240a32052820410004) (.step 165 (.step 34 (.sum 19 12 0x1e4d0f499818320f0402c000f805098045d036ba4709051098a439004) (.sum 19 14 0xa1340406428080040404800290147c004c003be0181f22298488e4d28f8104c004)) (.sum 17 11 0x505a9407c20022013100382444814642252052020410004))) (.sum 22 19 0x140641901005f0003fc0503201c228008240260c80a91400e9b00c02d012190058452221904b0ac14628c920a305a1140820c004)) (.sum 13 2 0x2459146)) (.sum 20 13 0x8b26ad2268342660a064220402303e9b0148b03008032ab036ab2380805abe004)))) (.step 17 (.step 29 (.step 30 (.step 33 (.step 34 (.sum 19 16 0x284d0101904800670140a00428039e809051220a051f00dbe11c0a2464228850508281038004) (.step 51 (.sum 15 6 0x20b3113a2028c04882d1006) (.sum 23 17 0x26c2687ec4cc0e01902900047a014342004684488d0814011032d9006c9704f36411c34224468448c0441687b0a11a1020))) (.sum 13 2 0x2275242)) (.sum 23 16 0xa004d01a0190de0201af13aee202854c0095300754c03057602454c4881301974c036e98471ee08f01302d153020)) (.step 54 (.step 37 (.step 51 (.step 53 (.step 23 (.sum 22 14 0x3305a86e268840598020644f40f8ab0141984b83302663c048050320f80d83e238014168f2004) (.sum 25 17 0x9d816a9f80b300a019011008094803e4c200a06900704ec05517801203481213b08b80400644d803626c11c00801682760182f8004)) (.sum 20 14 0xc026a142680406414040670143d012300287c036dd23a7c238602467405c5b05a5b006)) (.sum 19 12 0x1e4d0f499818320f0407c0289002920075d0362c475748e098a539004)) (.step 165 (.step 36 (.step 34 (.sum 19 12 0x284d010190a020670140a010f404be01b0923af8470c051028a44c004) (.sum 19 16 0x284d010190a0206701460004f4049809130028f806df48ebe11c60244c048cacd2ba02e30020)) (.step 34 (.sum 19 16 0x284d010190a020670140a00428039e809051220a051f00d8491d7c2381448c84510281038004) (.sum 21 16 0x20b60f09a0180c83c0403e00a258008ae01d740304b0910e40a034474d524439123220921100b496020))) (.step 51 (.step 53 (.step 23 (.sum 22 14 0x3305a86e268840598020644f40f8ab0141984b83302663c048050320f80d83e238014168f2004) (.sum 25 17 0x9d816a9f80b300a019011008094803e4c200a06900704ec05517801203481213b08b80400644d803626c11c00801682760182f8004)) (.sum 24 14 0x8e826a6e02680780641e4040b810145e701223a02803a032e8803618b23ae882384742462d905a29f006)) (.step 47 (.sum 19 16 0x1e4d0f499818320715e1e080f805060011800e18244300a2e81b1623aba47060918601009004) (.step 175 (.step 39 (.step 36 (.sum 20 14 0xf2683d266030640f0403e014240285d036b523a5d238482465b44a9014e5b1485705c) (.step 34 (.sum 17 11 0x145b0a4d0106428206c0526025f036091d7c8e182893004) (.sum 21 16 0x20b60f09a0180c83c0403e00a258008ae01d740304b0910e40a034474d524439123220921100b496020))) (.sum 19 15 0x3c9a1e93303064466bc3c100701f3e014240049003890915d036ba47120938901039004)) (.sum 13 2 0x28bd44a)))))) (.sum 17 16 0x5936149a020c85040b80a10009001c70122091100a3e06c523af91c2091880403004))) (.step 54 (.step 23 (.step 36 (.step 51 (.step 53 (.sum 22 14 0x3305a86e268840598020644f40f8ab0141984b83302663c048050320f80d83e238014168f2004) (.sum 23 14 0x11a13526226804c0c8250101cf00a1d001211a0500540ca4d01b49a23823448c2301684f002077006)) (.step 29 (.step 33 (.step 34 (.sum 22 13 0x416c0f09a00c0640680007c0142e84b85d0265d00c00e0083b45100e1480f050a58004) (.sum 20 16 0x1e2687a266060642c0007c014260023500e1322213028ba036ba23817244262461e1421302026004)) (.sum 13 2 0x2275242)) (.sum 21 17 0x4b2689893303c1909608136014240012400382e01024222120147440d8dc475d12382412305c520480408d004))) (.step 34 (.sum 20 12 0x1416c142680406414040040002e0143e12e1f0267c0300e0124f144c8004) (.sum 20 16 0x2416c14268040641404032014640021d00e7c0301a0123222213028ab24426246682486805a32020))) (.step 29 (.step 33 (.step 34 (.sum 17 11 0x145b0a4d0106408006c0526025f036f91c30510a2853004) (.sum 25 17 0x9e226804703213e44e9aca0282a6002340809054c8882a605005b03289901b44c88e0a984882a624602d82d08405082a604053e004)) (.sum 13 2 0x2275242)) (.step 51 (.step 53 (.sum 25 17 0x9d816a9f80b300a019011008094803e4c200a06900704ec05517801203481213b08b80400644d803626c11c00801682760182f8004) (.sum 20 14 0xc026a142680406414040670143d012300287c036dd23a7c238602467405c5b05a5b006)) (.sum 21 19 0x328998140c8320407400a0640704c0041902a260070680486402c13222160140c88ba6c06c6223a9b11c160918260400e004)))) (.sum 20 16 0x4726c1926805064190401d0006f014180023000e170120c2220c0289b0369b238182460c0202f004))))))
  ⟨⟨⟨⟨⟨h72a6,⟨h72I,h72w⟩⟩,⟨h72h4,⟨h72h8,h72b0⟩⟩⟩,⟨⟨h72b3,⟨h72x,h72V⟩⟩,⟨⟨h72c7,h72h⟩,⟨h72Q,h72c4⟩⟩⟩⟩,⟨⟨⟨h72f0,⟨h72M,h72h6⟩⟩,⟨⟨h72b7,h72rowX63⟩,⟨h72b9,h72N⟩⟩⟩,⟨⟨h72f1,⟨h72B,h72d6⟩⟩,⟨⟨h72p,h72j⟩,⟨h72e4,h72L⟩⟩⟩⟩⟩,⟨⟨⟨⟨h72a9,⟨h72a2,h72G⟩⟩,⟨⟨h72a0,h72plusaug26⟩,⟨h72plusaug29,h72plusaug30⟩⟩⟩,⟨⟨h72plusaug37,⟨h72plusaug43,h72plusaug90⟩⟩,⟨⟨h72plusparA2,h72pluspbc12⟩,⟨h72pluspbc49,h72pluspbc8⟩⟩⟩⟩,⟨⟨⟨h72x72cho,⟨h72x72q3,h72x72V⟩⟩,⟨⟨h72x72W,h72x72ha⟩,⟨h72x72hc,h72x72aodd⟩⟩⟩,⟨⟨h72x72eq,⟨h72x72T,h72goal⟩⟩,⟨⟨h72cp72cut0,h72cp72cut1⟩,⟨h72cp72cut2,h72cp72cut3⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pb (r:Cell .pb o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤12*k+5*s+4*a-21*d+31*o+52*i-5*b+19*H-31*T+31*v:=by
 have previous72:=r71pb r pr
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
 refine tree72pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (pi:=pi) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
 ·clear * - r40 r11 r0 r3 r9 r32;omega
 ·clear * - tw;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r47;omega
 ·clear * - r24;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
variable {i b v k r e w g a z u n D d χ : ℤ}
namespace F74A0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.var 14)))) (.leaf (.le (.num 0) (.var 9))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 18))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 18)))))) (.branch 6 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 12))) (.var 16)))) (.leaf (.le (.num 0) (.var 4)))) (.branch 10 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.var 14) (.var 15)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 18))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 14 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 2)) (.var 13)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13))))) (.branch 17 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 2) (.mulL (-2) (.var 3))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 16))) (.neg (.var 17))) (.var 19)) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 16)) (.var 17)) (.neg (.var 19))) (.neg (.var 22)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 6)) (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 6))) (.neg (.var 12))) (.neg (.var 17)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (-8) (.var 6))) (.mulL (2) (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 6))) (.mulL (-2) (.var 12))) (.neg (.var 17))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 6))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17))))) (.leaf (.le (.num 0) (.var 20)))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.mulL (-2) (.var 20))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 21)))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.branch 32 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 20)))))) (.branch 35 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 8)) (.var 10)) (.var 12)) (.neg (.var 13))) (.var 16)) (.var 19)) (.mulL (-4) (.var 20))) (.var 21)) (.neg (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 10)) (.var 13)) (.neg (.var 17)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 36 (.leaf (.le (.num 0) (.neg (.var 13)))) (.leaf (.le (.num 0) (.var 13)))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 15)) (.var 19))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 16))) (.le (.num 0) (.neg (.var 19)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 14))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.var 14)) (.neg (.var 18)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1600) (.var 6)) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17)))))) (.branch 44 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 5))) (.mulL (13) (.var 9))) (.mulL (-78) (.var 10))) (.neg (.var 11))) (.mulL (85) (.var 12))) (.mulL (101) (.var 13))) (.mulL (-389) (.var 14))) (.mulL (-201) (.var 15))) (.mulL (-86) (.var 16))) (.mulL (573) (.var 18))) (.mulL (68) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))))))) (.branch 52 (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 1)))) (.le (.num 0) (.var 1)))) (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 19)))) (.le (.num 0) (.add (.num 1) (.var 19)))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num 5) (.var 0)) (.neg (.var 10))) (.neg (.var 14))) (.neg (.var 16)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 6)) (.neg (.var 0))) (.var 10)) (.var 14)) (.var 16)))))))) (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 3)))) (.le (.num 0) (.var 3)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 1)) (.mulL (-2) (.var 14))) (.neg (.var 15))) (.mulL (2) (.var 18)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 14)) (.var 15)) (.mulL (-2) (.var 18))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 20)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 19)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 19)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 44 (.step 45 (.step 46 (.step 41 (.step 47 (.sum 22 17 0x14185e1281499405cbc016002056008150f484c328118b00442701004e0380080c9ec02e1780a85e01a47a05904804) (.step 48 (.sum 20 17 0xf48606705e12852bc0580085600854328462c0442704013838008327b02e1782a1781a0a816040048f800) (.step 49 (.sum 21 17 0x86862094292f0160010ac008543e0260ca118580882704009c1c0020c8f605c1782a0bc0d47a0200d0054b000) (.step 50 (.sum 16 11 0x1064186238608058102e102a101a0816100a18080804) (.step 51 (.sum 14 6 0x8199864410103e20e1800) (.step 53 (.sum 13 5 0x106a4312059008800) (.step 54 (.sum 21 18 0x450d88686a04833122180100a5100580042b0021506508c2c044114200120f0010648582e11015088068b401006802) (.sum 19 15 0xbc1b104352a052010ac0215194232c0444e080ac0e004196382e4402d56020dc0246000)))))))) (.sum 22 17 0x1418520de16a340580061580185419c13097846210110750400ea0e0390324e60b84682a11a068868161cc01154000)) (.sum 21 17 0x11d05c5e02c002158010a8328461602209c10027070008323d81705e0a82f0340a8163380a04a031e901004004)) (.step 41 (.step 48 (.sum 22 17 0x1418600e41480185a8d0160018560061506704c25e118840441d41003a8385ca0b84682a11a068868161cc01012800) (.step 49 (.sum 21 17 0x8686209829002169780b0008560042a1f01306508c2c0441382004e0e0f705c1782a0bc0d47a0200d0054b000) (.step 53 (.sum 13 5 0x106a4312059008800) (.step 51 (.sum 16 13 0x2066186a18624860c0581040103e0838182e182a181a180a1808) (.step 54 (.sum 21 18 0x450d80906643435122180110a40085a8802c002158010a8328461602208a100090788602e11015088068b401006802) (.sum 19 15 0xbc1b104352a852010b402158042a32846580889c101581c6402e4402d56020dc0246000)))))) (.sum 22 17 0x14185200616a340580061580185419c13097846210110750400ea0e17282e11a0a84681a21a0583900c1cc01154000))) (.step 53 (.sum 14 6 0x61a884c20590082012000) (.step 39 (.step 33 (.step 41 (.step 40 (.step 47 (.step 55 (.sum 15 13 0x506e10bc4140829084280b02121020283c107420b04140818) (.step 52 (.sum 24 21 0x9c006804285005205202704210484e00085600085401b84802c04402703a09c03600083006482e4e002602702002701e027018006816057814004012057800) (.sum 29 20 0x8358034013801b801a00bc08f805208240270c90016000100ac080004a028ac2300b0011004e007c00080340004018019200a07b60048064802200f6c0e001a005801f002402f0000))) (.step 55 (.sum 23 19 0x112c1b8758280f40520c908447a1399202c0008560010a80c8120160221e804044b0781920e81581c0008300c905019206003401091000) (.sum 21 15 0x1381b8c90bc220501582947a138010ac00854194230b01104e07c00830324170ac0480d004bc000))) (.step 40 (.step 52 (.sum 25 21 0x1da006803cc28048a1480ed08415604e00102b000815006b09402304805802200961000ed0741b483600101806480b9da004c07682003b40f01da06019202c0af004) (.sum 30 22 0xdf5c01a010500500ab60148027004214520138da40058000a0158264804a041ae1180dc004402700100027003a000a00d0002803200f400b81b48028189c009018d802200c4e0700270018008400580008004)) (.step 55 (.sum 22 19 0x36906e1da1411e8521da1095604e008158020540d6128538462c0111da0406d20f07683a0080c98e02e1da068c90162bc01079800) (.step 47 (.step 52 (.sum 26 22 0xb2801a007985e00841b80b285006121480b284202e2138002856000a15002484a01a21200dc04400420f80b283a0b280d800283207c60b965002602ca0800b281e04e0058117804) (.sum 30 23 0x3e970068037801780ea006e0138014031b8052013801083dc804e3ed00160002805609fe01280fab84603700110075003e013800e81380036000a00d0002803007da00a0987002406a2008804c381c01bc005804e8004)) (.sum 21 20 0x3002f1141b8090a0340520242147a138480b0008560042a0ac1285c08c2c0441141f0120e82406c00830300170120a00d00491000))))) (.step 52 (.sum 25 21 0x1da006803b42105581380040ac00205401ac25008c12016008802584003b41d06d20d800406418e02e76801301da0800ed03c07681806480b047a03015e008079800) (.step 55 (.step 40 (.sum 23 19 0x3ac1422583706484223d09cc901600042b0008540640900b0110f402022583c0c90740ac0e0004180648280c90303d003003401091000) (.step 40 (.sum 12 3 0x850852806) (.step 45 (.sum 22 19 0x11e85a1da1436906e55814876842008158020540d6128538462c0111da0406d20f07683a4820c86f82e1da068c90162bc011cf800) (.step 57 (.sum 24 20 0x22987200105a11e050a9006e11e04223b04e6400580010560010540b904805804447804054803c11e03a0c802805601a00081623b00c00c802177000) (.step 58 (.sum 14 6 0x41d08726148816e018804) (.sum 23 18 0xda43a00285a04e0a009c10a8a4270028560050a82c01286ac230dc04413808009c0e8fa01702701a04202c3ee030004022b9800)))))) (.step 47 (.sum 29 20 0x86802f013801ba0d600d00d10052192002c000201580a2b08c02c0044013801f000200d0001006006480281ed80120192008803db038086801608f8008023e0038399000c0800004) (.step 45 (.sum 21 16 0x1082d1921789c0dd1e84e0042b00215044094328461602209c0f8430644282e090080240380d0049a000) (.step 40 (.sum 21 16 0x10c28002168c90bc4e06e8f427002158010a80084a194230b01104e07c6402e2a8080aa0380d004bb800) (.step 40 (.sum 12 3 0x850852806) (.step 56 (.sum 21 19 0xbc1c0090a00085a3242f1141b8090851e84e0042b0021504d0942e0461602208a0f80907412036320170120680d00495800) (.step 59 (.sum 21 18 0x2200ec008700042d21a1789c0dd1e84e0042b0021506508c2c0441381f2180b8440542201a090080240380d004bc000) (.sum 29 21 0x3200076000402d0002017809c00dd04b006808f40270002015810c0094050d8460160022009c00f8001006806400281e580120190008803cb038012001000480070216003000d00040360000)))))))))) (.step 52 (.sum 24 20 0x9c006802704210484e00085600085400b84c03284602c04402703200083003d82e02702a4e002602702002701e00681607301400801000400e030800) (.step 56 (.sum 29 19 0x35201c20d600d0027004208f40271170016000100ac086804a03c2c2300b001100010068027803003240140f6c00900c9004401ed81c00900080024003800d00040358000) (.step 47 (.step 55 (.step 41 (.sum 12 2 0x852870) (.sum 18 18 0x8148206e0617a006810160084604100103c020e0082c020a1002402088081c02058080c100180804)) (.step 45 (.sum 20 16 0xc705a9c06e1b85ec90707404e5c86a010560105465046580444e03ec803244016ac0105600e37004) (.step 41 (.sum 12 2 0x852870) (.sum 29 21 0xcf8052000402d013801b821700bc000807082580340c80016000100ac050d8460160022009c00f8001006806400281e580120190008803cb038086001608f0008023c0038392000c07f8004)))) (.sum 21 17 0x8685e0083809c10a3d09c280580042b002150b308c2c04413c190de0b8440542201a090080240380d004bc000))))) (.step 33 (.step 55 (.sum 23 20 0xa9a0dc23e1088b027b240580010ac0021502e82402c04447c080a9a0f047c1d0008320020581920a01580d08f81823c01847a020034011da800) (.step 41 (.step 52 (.sum 24 21 0x9c006805105202704204904f00404e06486a00085600085401b84802c04402703a09c03600083206382e4e002602702002701e027018055808006802048800) (.sum 29 19 0x41ac01a011f00a404e006e0434027823e013864800b00008056028ac2300b0011004e007c00080340004018019200a07b60048064802200f6c0e047a002000d00041da8000)) (.step 52 (.sum 24 21 0x9c006805585202704204904f00404e06486a00085600085401b84802c04402703a09c03600083206382e4e002602702002701e02701805100c006802048800) (.sum 29 20 0x81580340472014809c00dc085804f0474027000401a863800b000080560282c2300b0011004e007c00080340004019018e00a07760048063802200eec0e0236003000d00041d68000)))) (.step 41 (.step 52 (.sum 24 19 0x9c006800305202704200404e05806a00085600085401484c03284602c04402783203c82e02702a4e002602702002701e00f816030808009004) (.sum 25 18 0x32400d00dd852013821021a13c11f09c45c05800042b000215017c08c02c044013c1801920a192004806482203240e047a02000d0041da800)) (.step 52 (.sum 24 19 0x9c006803085202704200404e05806a00085600085401484c03284602c04402783203c82e02702a4e002602702002701e00f81600300c009004) (.sum 29 20 0x8358034047a014810d009e07c004e192002c000201580a2b08c02c00440138020004e00e0001006800080320008016019200a07b60048064802200f6c0e023a003000d00041c70000)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= 1+(-e) := by clear * - eu;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (-32)*(g/32)+g := by clear * - gd;omega
 have f15 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f16 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f17 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f18 : 0 <= (g/32)+(-2)*(((g-z)/32)/2)+(-(z/32)) := by clear * - gd zd;omega
 have f19 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f20 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f21 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f22 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f23 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f24 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f25 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f26 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f27 : 0 <= xx := by clear * - xn;omega
 have f28 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f29 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f30 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f31 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f32 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f33 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f34 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f35 : 0 <= (-g) := by clear * - g0;omega
 have f36 : 0 <= g := by clear * - g0;omega
 have f37 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f38 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f39 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f40 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f41 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f42 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f43 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f44 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f46 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f47 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f48 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f49 : (0 <= (-2)+(-w) \/ 0 <= 1+w) := by clear * - ii;omega
 have f50 : (0 <= 7+(-r) \/ 0 <= (-8)+r) := by clear * - ii;omega
 have f51 : (0 <= 5+(χ/2)+(-χ)+(-i)+(-r) \/ 0 <= (-6)+(-(χ/2))+χ+i+r) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-(((g-z)/32)/2)) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v \/ 0 <= (2)*i+k+(-2)*v) := by clear * - ii;omega
 have f54 : (0 <= 4+(-xx) \/ 0 <= (-5)+xx) := by clear * - ii;omega
 have f55 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f56 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f57 : (0 <= 2+(-w) \/ 0 <= (-3)+w) := by clear * - ii;omega
 have f58 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ii;omega
 have f59 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf (uhd i v r w g)) (.branch 7 (.leaf ((e+u)/8)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
end F74A0
namespace F74A1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 13))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 17))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 13))) (.neg (.var 17))))) (.leaf (.le (.num 0) (.var 11)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 11)) (.neg (.var 15)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 11))) (.var 15)))) (.branch 9 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.var 15))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 13) (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.mulL (3) (.var 13))) (.mulL (2) (.var 14))) (.mulL (-4) (.var 17))) (.neg (.var 18)))))) (.branch 13 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 21))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 12))))) (.branch 16 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 6)) (.var 21)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 6)) (.neg (.var 21))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 14) (.neg (.var 15))) (.neg (.var 16))) (.var 18)) (.var 21))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 14)) (.var 15)) (.var 16)) (.neg (.var 18))) (.neg (.var 21))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 1))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 5)) (.var 11)) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 5))) (.neg (.var 11))) (.neg (.var 16)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (-8) (.var 5))) (.mulL (2) (.var 11))) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 5))) (.mulL (-2) (.var 11))) (.neg (.var 16))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 6))) (.var 10)) (.mulL (200) (.var 11))) (.mulL (200) (.var 16))))) (.leaf (.le (.num 0) (.var 19)))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 15)) (.mulL (-2) (.var 19))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 20)))))))))) (.branch 44 (.branch 36 (.branch 32 (.branch 30 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 9))))) (.branch 31 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 9)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.var 19)))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 7)) (.var 9)) (.var 11)) (.neg (.var 12))) (.var 15)) (.var 18)) (.mulL (-4) (.var 19))) (.var 20)) (.neg (.var 21)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 9)) (.var 12)) (.neg (.var 16)))))) (.leaf (.le (.num 0) (.neg (.var 12))))) (.branch 35 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 15)) (.neg (.var 18)))))))) (.branch 40 (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 14)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 15))) (.le (.num 0) (.neg (.var 18))))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1600) (.var 5)) (.var 10)) (.mulL (200) (.var 11))) (.mulL (200) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 9))) (.neg (.var 10))) (.mulL (520) (.var 11))) (.mulL (241) (.var 12))) (.mulL (-948) (.var 13))) (.mulL (-341) (.var 14))) (.mulL (-661) (.var 15))) (.mulL (1211) (.var 17))) (.mulL (325) (.var 18))) (.mulL (129) (.var 21))))))) (.branch 42 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 15))))))))) (.branch 51 (.branch 47 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))) (.branch 49 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13)))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 5)))))))) (.branch 55 (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 3)))) (.le (.num 0) (.add (.num 1) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 0)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-2) (.var 13))) (.neg (.var 14))) (.mulL (2) (.var 17))) (.var 18))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 13)) (.var 14)) (.mulL (-2) (.var 17))) (.neg (.var 18)))))) (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 9))))))) (.branch 57 (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 5)))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 14)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 32 (.step 40 (.step 41 (.sum 26 18 0xc5c0148046840000a13800284c13f612021404204680f8046838034e0b88f582c02340a062e02614c8068046818090a0582c9806090a008046800) (.step 37 (.step 42 (.sum 24 18 0x89105421104a0e084000104e00104c17b0460108423f503e44883a0e083803983608d03003b02c05f81a0e08180aa81625b80a0aa802) (.step 43 (.step 44 (.sum 23 15 0x5341604682a25d84aaa80a43ac1400042700084c29a08c1e21082341e04682e1550485400405400708d000) (.step 46 (.step 47 (.sum 22 17 0x7985e2341608d05450e128ec0521781400084e0021307884211a0f04683007609046816b400416800e11a00906800) (.step 48 (.sum 16 11 0x1860185e805c10581056102c1026101a081620040802) (.sum 22 17 0x8d0606701708d058234150a184a0341400084e0021307884211a0f0468301440b0338261bc05a2e01045c0386f002))) (.sum 23 16 0xaa80b82341512ec250eb05000109c002130a682307884208d07811a0c0468150aa8242a00202a00386000508d000))) (.sum 22 15 0x1fa8564681521104a2041400104e0041309a8463c41088d03c2340c03b02c2aa0597b00a2aa0091a000))) (.step 42 (.sum 24 19 0xd830541e184b0ec05216804000084e00084c0ef8445a003e6c183a16803804683001d82410a01a16801804681624300a14380604680224a000) (.sum 22 15 0x11a05426a12e9504a2041400104e004130f10422340f08d0300ec0b0aa8165ec02a110062aa00bc5800)))) (.step 37 (.step 49 (.sum 17 3 0x4018810a00820) (.step 50 (.sum 26 18 0x208019214006206be128046840000213800084c011a120032042011a0e011a034011a0c012182c041009810a01e011a06002b816044405002b802) (.step 51 (.sum 28 21 0xa350066108804a0468040000804e093c046019a844046803811a00340008032046803001d802c9750022006001e04ba81c046801805540160e08010070400e093c00a05540020468000) (.step 52 (.step 44 (.sum 30 21 0x933985804a6c1a2b89006641e40190948c04a07d56100002804e1a3921180652842025360e81f558381f5580d00028032028ac0c00bdd02e083c809015c482007d560600a2b016028ac0080cba800) (.step 43 (.step 53 (.sum 13 5 0x106a42b211902c802) (.step 54 (.step 48 (.step 55 (.step 56 (.sum 18 17 0x4070081b81060021a81856c0188104004110103a040e04034020b00826060781018020281004) (.sum 28 20 0x55400700bdb06e01858600a2b0568b5006625d804a0a55840000804e1f2584602cd84405ed83a0a5583829560340008032046803008d002a0aa8024045a8200a5581820d580a)) (.sum 13 3 0x41b90d883c)) (.step 56 (.step 57 (.sum 33 19 0x10879e1c91db310d5993b00664036e03204036e1284cbb10800045a84e0017142606cd681084cbb107099762034000bc0190997620c0201b70480cc9d820132ec40c4ec57c0413b15f01c1bc0f006) (.sum 25 18 0x3270e47480700ed03077801884bb094046840000427000213006408404683808d01a011a0c020d0580e902607780f011a06006c02001b00e)) (.sum 28 20 0x25d4070046806005ed86a8b5006619fd04a0468040000804e0d5d0460320042046803811a00340008032046803002e282a04ba824045a82004680180f3b010079d80e0d5d00a))) (.sum 35 17 0x265d886c0b53710d4132ec4162546e80330116a006412895509400116a138000094260419328420008900640997620c006f03c160022d402404a8dd0405b04040405b04040704cbb1000))) (.step 53 (.step 56 (.sum 26 18 0x20801c01e486a8500188046840000213800084c00c810804683804680d004683004860b0104026042807804681807260580ff8040726008046800) (.sum 29 20 0x25d40380253615a2d400cc33fa04a046802000040138414f08c0640042046801c08d000d0002006408d003002e2815025d4090116a04008d001802f6c0b0a7d40280bdb00408d0000)) (.sum 21 17 0xaa86a62c2b30018a1109446840004270021307d08c320422341c4680d08d0601d82c0300f11a0620801446800)))) (.sum 28 19 0x8d00688b50066029406415d804a000804e025584808d00460788042046803c00080320468030018582c0052824045a820040001618550100c2a80e0400002067a800))))) (.step 42 (.sum 25 18 0x31700a832f84b10a0280a5410000209c00104c0d202229500f98b807429503804681800ec0b052a0300aa81620800508440181550043c5800) (.step 46 (.sum 22 16 0x8101708d0544281280084e0021300d0481e21084683c11a0c05e02c1020986f0161f4028a18061bc00921800) (.step 49 (.sum 25 16 0xeb0031155017011a0a814d04b0fa825000213800109807884202341e011a0c011a0540aa82407581005a00284bb00c437800) (.step 48 (.step 50 (.sum 26 18 0x20801900178608500188046840000213800084c0286120032042011a0e011a034011a0c012182c041009810a01e011a060086816010e018086802) (.step 58 (.sum 13 4 0x83a212901880a) (.sum 23 18 0x21403a0600642730962341000082700104c0c80842340e11a01a08d03005e0580300904680c0a481642801c8a4018524013ef800))) (.sum 28 20 0x3c58060a350062127804b208004a08d0040001004e01e584208d00382340034001003208d003003b002c8b5002200c001e045a81c08d00180aa8016208000a21100060aa8002))))))) (.step 53 (.sum 22 15 0x24106a11a1000084e002131040462fc108788300520b846826018069990162800287b80666400908800) (.step 58 (.step 37 (.step 45 (.step 42 (.sum 13 4 0x82a216907c83a) (.step 44 (.step 41 (.sum 24 17 0xb1005208d05402f07400084e00084c12e84807884204683c04683017f82c16202612181a06f01601780c08d0080a180606f002) (.step 49 (.sum 25 15 0x7580188aa80a41f505804682a097612800109c00084c0a682301e210808d07804682e05541203ac08015002408d000) (.step 52 (.sum 25 16 0xe903477801881400b025d84a097c20000213800109808d0480d402103a40e81da06008902e097c1303bc07829a02801b012) (.step 50 (.sum 28 18 0x1dac06411a006813fa8584bb004a001004e11a0048223a8460ab584208d003c001003208d0030076582c03b58268b50022045a820045a81c07658140360012) (.step 51 (.sum 28 17 0xa3500660a0005825d804a0468040000804e08d00480e90046073584200080320640030029002804680269750022006001e04ba81c064001401b0012) (.sum 28 17 0x8b50066029406408d00680c2a85825d804a000804e08d0048134a8460788042046803c00080320468030018582c0052824045a820018581401b0012)))))) (.step 49 (.step 41 (.sum 24 15 0xa5405208d05808d05424284a00084e00084c0a804807884204683c04683016802c14a82610a01a14d01401b006) (.step 47 (.sum 24 17 0x3305e0ec052bc006208d05808d05414384a08d06a00084e00084c07884204683c04683001d82405e0202d001016800e0c0000) (.sum 23 17 0x8d05e8c00c410c1602902a0cd84a1900d40761000042700084c09408c2581081481e06403003b04c08c080e30080e300e))) (.sum 22 16 0x30018864058442128a686a11a1000084e0021304a8482fc108788300520b84682601807a0801041003842800)))) (.sum 21 17 0x11405a6ac251021000109c0084c5c8210180f91a06c7583008c17102098c402c270147d0081f40384601462002)) (.sum 13 4 0x42541d101880a)) (.sum 22 17 0x20e0741021000084e0021300d0482e41080603e00c0d8758300460b8408261bc0590700e19c020a18061bc0091e800))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= e := by clear * - en;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f15 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f16 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f17 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f18 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f19 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f20 : 0 <= 1+D := by clear * - lo;omega
 have f21 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f22 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f23 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f24 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f25 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f26 : 0 <= xx := by clear * - xn;omega
 have f27 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f28 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f29 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f30 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f31 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f32 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f33 : 0 <= (-g) := by clear * - g0;omega
 have f34 : 0 <= g := by clear * - g0;omega
 have f35 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f36 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f37 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f38 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f39 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f40 : (0 <= (-z) \/ 0 <= (-1)+z) := by clear * - ii;omega
 have f41 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f43 : (0 <= 1+(-r) \/ 0 <= (-2)+r) := by clear * - ii;omega
 have f44 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f45 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f46 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f48 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f49 : (0 <= (-(z/32)) \/ 0 <= (-1)+(z/32)) := by clear * - ii;omega
 have f50 : (0 <= 3+(-((e+u)/8)) \/ 0 <= (-4)+((e+u)/8)) := by clear * - ii;omega
 have f51 : (0 <= (-2)+(-(((g-z)/32)/2)) \/ 0 <= 1+(((g-z)/32)/2)) := by clear * - ii;omega
 have f52 : (0 <= 15+(-(χ/2)) \/ 0 <= (-16)+(χ/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v+w \/ 0 <= (2)*i+k+(-2)*v+(-w)) := by clear * - ii;omega
 have f54 : (0 <= 29+(-χ) \/ 0 <= (-30)+χ) := by clear * - ii;omega
 have f55 : (0 <= 14+(-(χ/2)) \/ 0 <= (-15)+(χ/2)) := by clear * - ii;omega
 have f56 : (0 <= 4+(-((e+u)/8)) \/ 0 <= (-5)+((e+u)/8)) := by clear * - ii;omega
 have f57 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f58 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (z/32)) (.leaf a))) (.branch 9 (.leaf b) (.branch 10 (.leaf χ) (.leaf d))))) (.branch 16 (.branch 13 (.branch 12 (.leaf e) (.leaf g)) (.branch 14 (.leaf i) (.branch 15 (.leaf k) (.leaf r)))) (.branch 19 (.branch 17 (.leaf u) (.branch 18 (.leaf v) (.leaf w))) (.branch 20 (.leaf xx) (.branch 21 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
end F74A1
namespace F74T0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 15))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 15)))) (.leaf (.le (.num 0) (.var 10))))) (.branch 4 (.leaf (.le (.num 0) (.var 20))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 15))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.var 13)) (.neg (.var 18))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.neg (.var 13))) (.var 18)))) (.leaf (.le (.num 0) (.var 6))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.var 15) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 10)) (.mulL (3) (.var 15))) (.mulL (2) (.var 16))) (.mulL (-4) (.var 20))) (.neg (.var 21)))))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 23))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 14))))) (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 8)) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 8)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 16) (.neg (.var 18))) (.neg (.var 19))) (.var 21)) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 16)) (.var 18)) (.var 19)) (.neg (.var 21))) (.neg (.var 23)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 18)) (.mulL (-2) (.var 22))))) (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 11)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 11)))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 11)) (.var 22)))) (.leaf (.le (.num 0) (.var 7))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 14)))) (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 26 (.leaf (.le (.num 0) (.neg (.var 23)))) (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 15)))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 20))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 7) (.mulL (-2) (.var 15))) (.mulL (-2) (.var 18))) (.mulL (4) (.var 20))) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (-2) (.var 14))) (.var 17)) (.var 18)) (.var 21))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 14)) (.var 15)) (.mulL (2) (.var 17))) (.var 18))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 14))) (.var 15)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 2)) (.var 18)))))) (.branch 33 (.leaf (.le (.num 0) (.neg (.var 19)))) (.leaf (.le (.num 0) (.var 19)))))) (.branch 37 (.branch 35 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 4)) (.var 13)) (.var 17)))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 13))) (.neg (.var 17))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-2) (.var 5))))))) (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.mulL (2) (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 1)) (.neg (.var 17)))))) (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 8))) (.var 12)) (.mulL (200) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 7))) (.mulL (13) (.var 10))) (.mulL (-78) (.var 11))) (.neg (.var 12))) (.mulL (85) (.var 13))) (.mulL (101) (.var 14))) (.mulL (-389) (.var 15))) (.mulL (-201) (.var 16))) (.mulL (-86) (.var 18))) (.mulL (573) (.var 20))) (.mulL (68) (.var 21))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 4))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 11)))) (.le (.num 0) (.add (.num 2) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 21)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 29 (.sum 28 23 0x65003a0010050001004e001004c320004a064004605f804004ac0388b50030065002e00d402c04e002a027002405f80228b5001e045a81c0a52818065001609440140b9000a1170008087400414dc000) (.step 31 (.step 41 (.step 42 (.step 43 (.sum 16 15 0xe0563054803e204030380834702a702638242022201810141010080e1004) (.step 44 (.sum 19 15 0x1001600c2a0083e0407480128202301040030700e0d8041a0402e0204404060040a00804) (.step 45 (.sum 27 21 0x3cb005a64000b013801580b702a11d803e00100a0002013810e020000803c085c07009c00a010e011640001e02750380c800681ab40c043201423a002023a00381e500207e6000) (.sum 28 21 0x8b5005a320005804e00561900052096803e019003a0008050000804e0320046000803c02c002c0270028045a81c045a818022001402080120230010011800e04b000a01b80040228000)))) (.step 44 (.sum 29 22 0x21e000b017c003e05d001d00040140002009c001004c5cc002505cc011804a00800580038022801b004400d116a006010f002e0270015009c009004a00448b5001e022d40e01aaa0600ee002806a0004) (.step 43 (.step 45 (.step 46 (.sum 14 11 0x185c210883420c882020510102039008c018804) (.step 47 (.sum 27 21 0x8805e79600b45c8015990002c0e0803e00100a00020138094020000803c058007038000a85c801307000240250045900007809d40e032001a04c50300ee00504740050350004) (.sum 27 21 0x100005e16500b8f2c016990002c1ce803e00100a00020138270020000803c058007009c00a809c01204e0022c80003c04ea07019000d061a8180840020084003836c0050068002))) (.sum 28 20 0x8b5005a02c005408e803e019003a0008050000804e190004a03200460020042000803c027002a01380240020020045a81c043a818024001401a801205c800a01d800400f0000)) (.step 45 (.step 48 (.sum 29 21 0x10b80605b0802d03a801592c000b008400540a0c01f00060140003009c0208042000c01e01d400a004100412c0001e01d7c0e02580068034f03008680140a00008028000380e600080b28000) (.step 49 (.sum 27 21 0xb280620b100c0f2c016827002b320005839d007c0020140004027064804200100780b000e0286c1902700280c90041900007809d40e032001a39c002039c00380340011138000) (.sum 27 21 0x67806279600b4138015990002c056803e00100a000201382bc020000803c058007009c00a02bc011640001e02750380c8006835940c05e00140ac00200ac003831c0050578004))) (.sum 28 21 0x8b5005a04e0056320005802c00541900052096803e019003a0008050000804e0320046000803c0270028045a81c045a818022001402080120230010011800e04b000a01b80040228000))))) (.sum 29 23 0x116a0148704007c01e583a001002800080138c80009403cb0460250020000800f0160007009c002a02700120128008a2d4003c08b501c045a80d035540601dc00282a750100a9d40702a6a0281a80008131a800)) (.step 45 (.step 50 (.sum 13 4 0x83220f901880a) (.step 49 (.step 44 (.sum 30 22 0xbac00160165006206a000e8001005000040138001004c69e0012834f004603240108058003808c800d808358320cc2a0b804e002a009c00900c9002022d40078045a81c0116a06816b0008003400081c40000) (.step 51 (.sum 27 22 0xd40033328005816500c4fac0168004028000804e001009801001200040220648042058007014560c8e780150e780240c90041940007809940e032801a11e001473a00200340011fb0000) (.sum 27 22 0x138033328005816500c473c0191f5802d0008050001009c002013002002400080440c900840b000e02c401b05158320c90041940007809940e032801a1cf001c5d8002003400128a0000))) (.step 44 (.sum 29 22 0x21e000b00ba003a0008028000401380020098b98004a0b98023009401000b0007005600360aa5417013800a804e0048025002245a800f0116a07008b503406aa81803b800a05ac00200d4000815a0000) (.step 52 (.step 51 (.sum 27 22 0xd400330b2806865000b0fac0168004028000804e001009801001200040220648042058007014560c8e780150e780240c90041940007809940e032801a11e001473a00200340011fb0000) (.step 53 (.step 48 (.sum 27 20 0x1fe00c009c019990002c0e0006479600b40020140004027012804000100780b000e070401b0128022c80003c04ea07019000d026281807700281c000381a80020678000) (.step 54 (.sum 28 22 0x1ce806c058806002700660b2806832800581cf00648b5005a0008050000804e000804c00400480008044064804202c00380648032013282e06480208b5001e045a81a0e7800e00680021140000) (.sum 14 6 0xe1b106a21888146020804))) (.sum 27 21 0xe7806a04e00ccca001601a80313eb005a00100a000201380040260040048001008820c010016001c0830022ca0003c04ca07019400d096281811e001473a00200340012e28000))) (.sum 30 22 0xe7901a15e0005800fe0191a8d005a000700e80038050000e0138003804c0bac01001340038044400a808880240bac008abc0001e0226607015e001a0dd260602d54014007f00383c5c00a054200202a7c004))))) (.sum 29 20 0xd0f802d006d00f809780740018050000c02700060130960009409600460104021021000b00ea005403a802401040100343e070160f030086801408ac005050600200e6000816f4000))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= i+k := by clear * - ki;omega
 have f10 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f11 : 0 <= a := by clear * - an;omega
 have f12 : 0 <= z := by clear * - zn;omega
 have f13 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f14 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f15 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f16 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f17 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f18 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f19 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f20 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f21 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f22 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f23 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f24 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f25 : 0 <= (-z) := by clear * - zz;omega
 have f26 : 0 <= e+(-i) := by clear * - ge no;omega
 have f27 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f28 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f29 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f30 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f31 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f32 : 0 <= (-u) := by clear * - un;omega
 have f33 : 0 <= u := by clear * - un;omega
 have f34 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f35 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f36 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f37 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f38 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f39 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f40 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f41 : (0 <= 5+(-((n+e)/8)) \/ 0 <= (-6)+((n+e)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-(uhd i v r w g)) \/ 0 <= (-1)+(uhd i v r w g)) := by clear * - ii;omega
 have f43 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f44 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f45 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f49 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f50 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f51 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f52 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ii;omega
 have f53 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ii;omega
 have f54 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2))))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf (uhd i v r w g)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf n)))) (.branch 21 (.branch 19 (.leaf r) (.branch 20 (.leaf u) (.leaf v))) (.branch 22 (.leaf w) (.branch 23 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
end F74T0
namespace F74T1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 19))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 19))))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.var 12)) (.neg (.var 17)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.neg (.var 12))) (.var 17)))) (.branch 8 (.leaf (.le (.num 0) (.add (.neg (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 19))) (.neg (.var 20))))))) (.branch 10 (.leaf (.le (.num 0) (.var 8))) (.branch 11 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 17))) (.neg (.var 18))) (.var 20)) (.var 22)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 17)) (.var 18)) (.neg (.var 20))) (.neg (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 17)) (.mulL (-2) (.var 21)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.branch 20 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 21)))))) (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 13)))) (.branch 23 (.leaf (.le (.num 0) (.neg (.var 22)))) (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 14)))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 19))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.mulL (-2) (.var 13))) (.var 16)) (.var 17)) (.var 20))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 13)) (.var 14)) (.mulL (2) (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 13))) (.var 14)) (.var 17)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 2)) (.var 17))))) (.branch 29 (.leaf (.le (.num 0) (.neg (.var 18)))) (.leaf (.le (.num 0) (.var 18)))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 4)) (.var 12)) (.var 16)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 12))) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-2) (.var 5))))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.mulL (2) (.var 5))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 1)) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 10))) (.neg (.var 11))) (.mulL (520) (.var 12))) (.mulL (241) (.var 13))) (.mulL (-948) (.var 14))) (.mulL (-341) (.var 15))) (.mulL (-661) (.var 17))) (.mulL (1211) (.var 19))) (.mulL (325) (.var 20))) (.mulL (129) (.var 22))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 2) (.var 10))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 16))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 25 (.sum 29 22 0x5a6006400300480018023069c01112c0008412c003e18b801c0e8fe0a834e00500d3802218b8010687c00701a1f0340d0f8161327c0a0b4c00487160020101800e3214004016200180a7000838b0002) (.step 27 (.step 37 (.sum 14 10 0x612883a20b882c20788102039006c010802) (.step 38 (.sum 30 21 0x2de0004c028400d81e7803200040120001004602340111a1000420d0800f8067003801c800b8323a82a023400a00468022019c00808b5001c0116a068045a81600aea0500de0010028800180de0002) (.step 39 (.sum 29 21 0x533504e45a80260678012895c006c0ab583200100240008011823400881e5804201e581f056000e0c9aa050326a8220ac001045a80070116a03408b5016070a80a04c80040ac6a0101320002) (.step 40 (.step 41 (.step 42 (.sum 28 20 0x5c100544c80050640004c29a004a4bb00362e0803200100480010046145003808d00345a2a82a08d0028046802214500208b5001c045a81a045a816109a814264000a5340008) (.step 43 (.step 44 (.step 45 (.step 46 (.step 47 (.sum 13 4 0x82f2161050824) (.sum 28 19 0x11a005e121b05c013f85a7960052640004c15da03600100480010046059b03808d003408d0026059b020c80001c027501a06400160d758101ae500e0d758020a0f800)) (.sum 27 18 0x23402e14d005a08d00b0f2c014990002625d80360010090002011855401d04680341aeb05811a00a055400f640001c02750340c80058d740071938000)) (.sum 14 11 0x185a615a05040e1020405081040290088010802)) (.sum 13 6 0x20b08568282089014808)) (.sum 29 19 0x6db015808d00a956b00521900026053401284bb006c00080480004023011a011014500700468028011a011028a0081e200038032d81803c400b00bca050109801c0e34008))) (.sum 28 19 0x8b500520a180360190032000804800080461900042032003e03380380468034046802802340220338020045a81a038a81406f0010094400e0a1c00806f000200a4000)) (.sum 29 21 0x761505008d002722d4013050c006c0ab583200100240008011823400881e5804201e581f033800e019c004116a001c045a80d022d40580aea0281bc00101d8540606caa0203780004188a800))))) (.step 40 (.sum 13 4 0x82820d9014808) (.step 38 (.sum 30 21 0x2de0004c079e00c800100480004011808d004468400108342003e019c00e00508030008600b8323a82a023400a00468022019c00808b5001c0116a068045a81600aea0500de001003ca00180de0002) (.step 39 (.sum 29 21 0x647504e45a802602ad60c80040090002004608d002207960108079607c0ce00383b0a8140ec2a08819c004116a001c045a80d022d40580aea0281bc00102b1a8040a180018378000405e0000) (.step 41 (.sum 29 21 0x156b005202340271e20013045c00a000080480004023011a01104680080046803c019c01c028600c007fb0580338020788000e00cb60600f1002c06f001008b800604e400200de000408d0000) (.sum 28 19 0x8b50052046804e1b5805003c40320008048000804604680441900042032003e03380380a180300338020045a81a038a81406f00100dac00c0fcc00806f0002050c000)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-e)+r := by clear * - er rn en eu;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f13 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f14 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f16 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f17 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f18 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f19 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f20 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f21 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f22 : 0 <= (-z) := by clear * - zz;omega
 have f23 : 0 <= e+(-i) := by clear * - ge no;omega
 have f24 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f25 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f26 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f27 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f28 : 0 <= (-u) := by clear * - un;omega
 have f29 : 0 <= u := by clear * - un;omega
 have f30 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f31 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f32 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f33 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f34 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f35 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f36 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f37 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f38 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f39 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f40 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f41 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f42 : (0 <= 31+(-n) \/ 0 <= (-32)+n) := by clear * - ii;omega
 have f43 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f44 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f45 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f46 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f47 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((n+e)/8))))) (.branch 8 (.branch 6 (.leaf (((n+e)/8)/2)) (.branch 7 (.leaf ((r-e)/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf n)))) (.branch 20 (.branch 18 (.leaf r) (.branch 19 (.leaf u) (.leaf v))) (.branch 21 (.leaf w) (.branch 22 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
end F74T1
namespace F74L0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 15))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 15)))) (.leaf (.le (.num 0) (.var 10))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 19))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 15))) (.neg (.var 19)))))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 13)) (.neg (.var 17)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 13))) (.var 17)))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 10)) (.mulL (3) (.var 15))) (.mulL (2) (.var 16))) (.mulL (-4) (.var 19))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.var 9))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 14)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 8)) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 8)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 16) (.neg (.var 17))) (.neg (.var 18))) (.var 20)) (.var 23)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 16)) (.var 17)) (.var 18)) (.neg (.var 20))) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 1)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 6)) (.var 13)) (.var 18)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 6))) (.neg (.var 13))) (.neg (.var 18)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 6))) (.mulL (-2) (.var 13))) (.neg (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 6))) (.mulL (-4458) (.var 8))) (.var 12)) (.mulL (200) (.var 13))) (.mulL (200) (.var 18)))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 17)) (.mulL (-2) (.var 21))))) (.branch 23 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 22))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 11))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 11)) (.var 21)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 7)) (.var 21))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.alt (.le (.num 0) (.add (.neg (.var 14)) (.var 21))) (.alt (.le (.num 0) (.add (.mulL (2) (.var 7)) (.neg (.var 21)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 11))) (.neg (.var 21)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 1)) (.var 9)) (.neg (.var 13))) (.mulL (2) (.var 14))) (.neg (.var 17))) (.neg (.var 18))) (.neg (.var 20))) (.mulL (4) (.var 21))) (.neg (.var 22))) (.var 23))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 9) (.neg (.var 11))) (.neg (.var 13))) (.var 14)) (.neg (.var 17))) (.neg (.var 20))) (.mulL (4) (.var 21))) (.neg (.var 22))) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 9)) (.var 11)) (.var 13)) (.neg (.var 14))) (.var 17)) (.var 20)) (.mulL (-4) (.var 21))) (.var 22)) (.neg (.var 23)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 11)) (.var 14)) (.neg (.var 18)))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 14))))) (.branch 34 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))) (.leaf (.le (.num 0) (.neg (.var 23))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 15))))) (.branch 37 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 5) (.mulL (-2) (.var 15))) (.mulL (-2) (.var 17))) (.mulL (4) (.var 19))) (.var 20)))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.add (.add (.add (.var 9) (.mulL (2) (.var 14))) (.neg (.var 17))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.mulL (-2) (.var 14))) (.var 17)) (.var 20))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 13))) (.mulL (4) (.var 14))) (.mulL (5) (.var 15))) (.mulL (4) (.var 17))) (.mulL (-5) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 5))) (.mulL (13) (.var 10))) (.mulL (-78) (.var 11))) (.neg (.var 12))) (.mulL (85) (.var 13))) (.mulL (101) (.var 14))) (.mulL (-389) (.var 15))) (.mulL (-201) (.var 16))) (.mulL (-86) (.var 17))) (.mulL (573) (.var 19))) (.mulL (68) (.var 20))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 21))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 6))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.num 15) (.var 0)) (.neg (.var 11))) (.neg (.var 13))) (.neg (.var 14))) (.mulL (2) (.var 21)))) (.le (.num 0) (.add (.add (.add (.add (.add (.neg (.num 16)) (.neg (.var 0))) (.var 11)) (.var 13)) (.var 14)) (.mulL (-2) (.var 21))))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 17)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 17))))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 1)))) (.le (.num 0) (.var 1)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 1) (.var 0)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 29 (.step 30 (.sum 29 21 0xea003c075001d000c0148266009c08d804ad0f8021013401000f5007c0030028076801305ac00901d4003da1f001a0687c0c06ebe05026600241a280100090005098c00202f700083258000) (.sum 29 20 0x75001e000c0148266009c08d804ad0f8021013401000f5007c0030028076801305ac00901d4003da1f001a0687c0c06ebe05026600241a280100090005098c00202f700083258000)) (.step 42 (.sum 14 9 0x285420e884e2120844210083420b0806) (.step 30 (.step 28 (.sum 12 2 0x838854) (.step 28 (.sum 30 21 0xe980038061800f0005005200de0140186004c06e00128b974840061800b8440002a001400a000500260f8c0092b89001a0571206015c48160b8920501f680100aec0028a37000806d60010a070000) (.step 28 (.step 43 (.sum 13 3 0x4159070854) (.step 44 (.step 45 (.sum 16 14 0x505a8058184e30401024101e101418120810280c180a180838060804) (.step 46 (.step 47 (.step 48 (.sum 13 9 0x106041e213109084041920b9028806) (.step 49 (.sum 28 23 0xbf806204e00608b5005c1fc005813800560008052043804e02c004a086804804c284009c0036027003000080280a38024000802003f801e8b5001a045a81603f80140438012052001004b80040248000) (.step 50 (.step 51 (.sum 30 24 0x13ce81980f07862d0f8017047f905a12d60160750005603a800f0003005202b9e130108004a0ea000d80ea002e000c00a000300260baec090096b01ed0f800681a1f0160602c05003b881205e3604023fc80e0e1940102347802) (.sum 16 13 0x206628641062185e8058184e30401024101e1014181208100804)) (.step 52 (.sum 30 23 0x2ebb06808ff219343e005c12d60160750005603a800f0003005202b9e130108004a067181203a8003603a800b800300280bbac098096b01ed0f800681a1f0160602c05003b881205e3604035740080547601058bb800) (.step 53 (.sum 28 24 0xe6506a00080688b5005c1fc00584d1405609a283c0008052056a84c02c004a268a036073283009a282e00080280a3802403f801e8b5001a045a8160d9a81404380120520010085280a086800804b80040ab0000) (.step 55 (.sum 13 4 0x837219101880a) (.sum 27 21 0xe1006e09c00d400201a1f5802e094005800100a40b001282c4024027003200100501da009009400f650001a02650300ca005812d40a03b80100e1001c22000201a80020f00000))))))) (.sum 30 24 0x2062417b43e005c11fe41684b580581d4001580ea003c000c01480ae784c042001280f078460ea000d80ea002e000c00a000300260baec090096b01ed0f800681a1f0160602c05003b881205e3604023fc80e13ce8020151d804)) (.sum 30 22 0xae240170034805a05600160027003c000a014806ac04e037000f809c0034009c00b80028028000a009821c802400ac007815c481806b92050091c0120443004001a400e02cf0028155800803c100101efc000))) (.step 54 (.sum 33 23 0x4dd0c01b0711000b015f00056015f001e000240148045800a00157004c00f00c2200c6000f815f0006c02be002e00048014000240088001200400711001c272e800d009cba060185a002c01670012043a000505094002000ea000416810000) (.sum 33 21 0x12e31006c015f001e000b40148021700a00832004e07bc001f02be000d0057c005c002d00280016801308bec00930fa200340c3e88180166800b03bf2205015e0002411aa801007b580050783c00201ec3000828370000)))) (.step 54 (.sum 17 9 0x1006c041c020f050a8084c0417020581028080a) (.sum 33 21 0x12e31006c015f001e000b40148021700a00832004e07bc001f02be000d0057c005c002d00280016801308bec00930fa200340c3e88180166800b03bf2205015e0002411aa801007b580050783c00201ec3000828370000))))) (.sum 29 20 0x75001e000c0148266009c08d804a08efc2001ea00f800600500ed00260b5801203a8007b43e00340d0f8180687c0b06ebe05026600241a280100090005098c00202f700083258000))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f32 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f33 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f38 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f39 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f40 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f41 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f42 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f43 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f44 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= 15+(χ/2)+(-χ)+(-e)+(-g)+(2)*xx \/ 0 <= (-16)+(-(χ/2))+χ+e+g+(-2)*xx) := by clear * - ii;omega
 have f49 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f53 : (0 <= (-2)+(-(χ/2)) \/ 0 <= 1+(χ/2)) := by clear * - ii;omega
 have f54 : (0 <= 1+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f55 : (0 <= 11+(-((r-e)/2)) \/ 0 <= (-12)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((r-e)/2)) (.leaf (uhd i v r w g))))) (.branch 9 (.branch 7 (.leaf ((e+u)/8)) (.branch 8 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf r)))) (.branch 21 (.branch 19 (.leaf u) (.branch 20 (.leaf v) (.leaf w))) (.branch 22 (.leaf xx) (.branch 23 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
end F74L0
namespace F74L1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 18))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 18))))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 12)) (.neg (.var 16)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 12))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 18))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 16))) (.neg (.var 17))) (.var 19)) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 16)) (.var 17)) (.neg (.var 19))) (.neg (.var 22))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.num 1) (.var 1)))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 5)) (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 5))) (.neg (.var 12))) (.neg (.var 17)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 5))) (.mulL (-2) (.var 12))) (.neg (.var 17))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.mulL (-2) (.var 20))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.var 21))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 21)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 20)))) (.branch 28 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 6)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.alt (.le (.num 0) (.add (.neg (.var 13)) (.var 20))) (.alt (.le (.num 0) (.add (.mulL (2) (.var 6)) (.neg (.var 20)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 10))) (.neg (.var 20)))))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 1)) (.var 8)) (.neg (.var 12))) (.mulL (2) (.var 13))) (.neg (.var 16))) (.neg (.var 17))) (.neg (.var 19))) (.mulL (4) (.var 20))) (.neg (.var 21))) (.var 22))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 8) (.neg (.var 10))) (.neg (.var 12))) (.var 13)) (.neg (.var 16))) (.neg (.var 19))) (.mulL (4) (.var 20))) (.neg (.var 21))) (.var 22))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 8)) (.var 10)) (.var 12)) (.neg (.var 13))) (.var 16)) (.var 19)) (.mulL (-4) (.var 20))) (.var 21)) (.neg (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 10)) (.var 13)) (.neg (.var 17)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 13))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))) (.branch 34 (.leaf (.le (.num 0) (.neg (.var 22)))) (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 14))))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 13)) (.var 16))) (.le (.num 0) (.add (.add (.add (.var 14) (.mulL (2) (.var 16))) (.mulL (-4) (.var 18))) (.neg (.var 19))))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (2) (.var 13))) (.neg (.var 16))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (-2) (.var 13))) (.var 16)) (.var 19)))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 12))) (.mulL (4) (.var 13))) (.mulL (5) (.var 14))) (.mulL (4) (.var 16))) (.mulL (-5) (.var 19))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 10))) (.neg (.var 11))) (.mulL (520) (.var 12))) (.mulL (241) (.var 13))) (.mulL (-948) (.var 14))) (.mulL (-341) (.var 15))) (.mulL (-661) (.var 16))) (.mulL (1211) (.var 18))) (.mulL (325) (.var 19))) (.mulL (129) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 20)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 20))))))) (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 2) (.var 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 43) (.neg (.var 17)))) (.le (.num 0) (.add (.neg (.num 44)) (.var 17)))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 5))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 16)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 36 (.sum 30 18 0x247a01200050050026a0138128b842ae2401001ff803e0b0400d0160802a001400a02c10026049c0092b89001a05712060354800e18c80020a5500060d520008e768000) (.step 30 (.step 29 (.sum 31 20 0x9ea007413d400f0115e02400090050022b809c2666013272e8020016e003e0012005027a80098171001104f5001e9cba003409cba06016f74090999801010f2001c18ca002043c800100508000) (.step 28 (.sum 14 9 0x283820e884c211884220f883420b0804) (.step 41 (.sum 14 9 0x285220e884c211884220f883420b0804) (.step 28 (.sum 30 20 0x602260e0128b83c0014014009a804e04a2e12911d283e066120d0128b82e29fc00a800500280b0400981270024ae24006815c481805712050354800e1d6ae020a5500060d5200085580000) (.step 28 (.step 42 (.step 43 (.step 44 (.sum 13 3 0x4161070852) (.sum 18 12 0x10162005604150083c021282036020c0082e400680816020500808)) (.sum 32 20 0xc5910056027a803c0b9fa048001680500416e04e1003404c09ea0034027a802e001680280c648026052f80246120001a093588180309001400598812127dc0100efc400e1b9c40080efc4002064b4000)) (.step 44 (.sum 13 3 0x4161070852) (.step 45 (.step 46 (.step 47 (.sum 16 14 0x505e805c184c303e1024101e10121810080e280a1808180638040802) (.step 43 (.step 48 (.step 49 (.sum 30 24 0x1e4818808d0060e2ac015827ec05e016401704680058023400f0000805002340128068384208d000d80468030023400b80008028011a0098028a024002c807a0b0001a02ff60581058014025d803813f600c025d8008013e000) (.step 50 (.step 51 (.step 52 (.sum 28 21 0x25d806819380628b50056036005e748005c2340058046803c0008050013a83e11a0036046802e0008028046802610680240e9001e8b5001a045a8140ef0012046801001b000c1da0000) (.sum 16 13 0x306818662864805c184c1046303e1024101e10121810080e0802)) (.sum 28 22 0x88200663420062f68005c2f8005805c005405f003c0010050049004c01300448b5004017c003602e003205f002e001002808d002622800241ed001e8b5001a045a818210a8120a800104bb0006)) (.sum 30 22 0x45c019270b0056067001702340058011a00f00008050011a012803fd842046800d8046802e000200a0046802601440090033801e5f800068079581602fc005006f000e034200200a1800601bc000812e8000))) (.sum 28 21 0x8d00608b50056161005e2e4005c000805003d804c04f8046048283e04680320008028046802607a002405c801e8b5001a045a81401c001203d8010083800e0b0800c083800204f8000)) (.sum 28 20 0x8b50056161005e2e4005c08d0054000805003d804c04f8046002803e04680320008028046802607a002405c801e045a818061a81203d8010083800e0b0800c083800204f8000))) (.sum 15 4 0x80b821684110808)) (.step 46 (.sum 15 5 0x405c10b421184120804) (.step 43 (.sum 32 21 0xc7a100560ffc005c069c005800d3803c01c6204800018050007ea04e007b404a04a38842034e003600d3802e0001802800d3802200d3802001ff801c70e0001a02b60816038700140058401004e1c008014ec000) (.sum 31 19 0x11cf4015827a802a02532048000900a0034581381d96026027a80320009005009ea0098084c0120390001a04acd03000720050008f40903b2c01005fe801c141b002017fa00101424000)))))) (.step 43 (.sum 18 10 0x8015808380a148083c02128082e400680816020500808) (.sum 32 20 0xc5910056027a803c0b9fa048001680500416e04e1003404c09ea0034027a802e001680280c648026052f80246120001a093588180309001400598812127dc0100efc400e1b9c40080efc4002064b4000))))))) (.sum 31 19 0x13d400f0115e02400090050022b809c266601301f0741f000900280e10004c0b88008027a800f4e5d001a04e5d03009cba05016f74090999801010f2001c2452002043c800100508000)))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f11 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f32 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f33 : 0 <= (-z) := by clear * - zz;omega
 have f34 : 0 <= e+(-i) := by clear * - ge no;omega
 have f35 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f36 : (0 <= (-g)+r \/ 0 <= i+(2)*r+(-4)*v+(-w)) := by clear * - wv;omega
 have f37 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f38 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f39 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f40 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f41 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f42 : (0 <= (-3)+(-(χ/2)) \/ 0 <= 2+(χ/2)) := by clear * - ii;omega
 have f43 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f44 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f45 : (0 <= 43+(-u) \/ 0 <= (-44)+u) := by clear * - ii;omega
 have f46 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f48 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f49 : (0 <= 21+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f52 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
end F74L1
namespace F74B0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 11))) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 9))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.mulL (3) (.var 11))) (.mulL (2) (.var 12))) (.mulL (-4) (.var 15))) (.neg (.var 16))))) (.leaf (.le (.num 0) (.var 18)))) (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 5)) (.neg (.var 18))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 1))) (.mulL (2) (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 9))) (.neg (.var 14))))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 0)) (.mulL (8) (.var 4))) (.mulL (-2) (.var 9))) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 2)) (.mulL (-1600) (.var 4))) (.mulL (-4458) (.var 5))) (.var 8)) (.mulL (200) (.var 9))) (.mulL (200) (.var 14)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.var 11) (.var 13)) (.mulL (-2) (.var 17))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 7)) (.var 17)))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-2) (.var 11))) (.mulL (-2) (.var 13))) (.mulL (4) (.var 15))) (.var 16))))) (.branch 17 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 13)))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 11) (.var 13)) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 0))) (.mulL (-88) (.var 3))) (.mulL (13) (.var 6))) (.mulL (-78) (.var 7))) (.neg (.var 8))) (.mulL (85) (.var 9))) (.mulL (101) (.var 10))) (.mulL (-389) (.var 11))) (.mulL (-201) (.var 12))) (.mulL (-86) (.var 13))) (.mulL (573) (.var 15))) (.mulL (68) (.var 16))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.sum 28 19 0x1002403780220a78020058001e8b5001c042801a04e00180270016001001400100120c700108b5000e045a80c045a80a0648008054000620b000405780022b40000)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= z := by clear * - zn;omega
 have f6 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f7 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f10 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f11 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f12 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f13 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f14 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f15 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f16 : 0 <= (-g)+r := by clear * - gr;omega
 have f17 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f18 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf (uhd i v r w g)))) (.branch 6 (.branch 5 (.leaf ((e+u)/8)) (.leaf (z/32))) (.branch 7 (.leaf b) (.branch 8 (.leaf χ) (.leaf d))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf u) (.leaf v)) (.branch 17 (.leaf w) (.branch 18 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩
end F74B0
namespace F74B1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.var 5)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 8))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 5)) (.mulL (3) (.var 10))) (.mulL (2) (.var 11))) (.mulL (-4) (.var 14))) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 4)) (.neg (.var 17)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 1))) (.mulL (2) (.var 2))) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 1) (.var 0)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 3))) (.neg (.var 8))) (.neg (.var 13))))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 2)) (.mulL (-1600) (.var 3))) (.mulL (-4458) (.var 4))) (.var 7)) (.mulL (200) (.var 8))) (.mulL (200) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 16)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 6)) (.var 16)))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 9)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))) (.leaf (.le (.num 0) (.neg (.var 17))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.var 12)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 0))) (.mulL (-141) (.var 6))) (.neg (.var 7))) (.mulL (520) (.var 8))) (.mulL (241) (.var 9))) (.mulL (-948) (.var 10))) (.mulL (-341) (.var 11))) (.mulL (-661) (.var 12))) (.mulL (1211) (.var 14))) (.mulL (325) (.var 15))) (.mulL (129) (.var 17))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.sum 28 18 0x1002209a80201b4001e03b581c8b5001a0c3001808d0016046801400100120c8001008d000e8b5000c045a80a0aa8008208000621100040aa80022e48000)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f6 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f7 : 0 <= 1+D := by clear * - lo;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f10 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f11 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f12 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f13 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f14 : 0 <= (-z) := by clear * - zz;omega
 have f15 : 0 <= (-g)+r := by clear * - gr;omega
 have f16 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f17 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf ((e+u)/8)))) (.branch 6 (.branch 5 (.leaf (z/32)) (.leaf b)) (.branch 7 (.leaf χ) (.branch 8 (.leaf d) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf u) (.leaf v)) (.branch 16 (.leaf w) (.branch 17 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩
end F74B1
theorem uCD4 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g /\
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact ⟨F74A0.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl,
          F74A1.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl⟩
 have gp:0<g:=by omega
 have help1:=F74T1.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 have help0:=F74T0.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g<=r+i \/ a+2*g<=w+r
   · by_cases wi:w<=r+i
     · exact ⟨F74B0.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away,
          F74B1.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away⟩
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr)⟩
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact ⟨help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv,
          help1 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv⟩
 · exact ⟨help0 kn lg vr un np nv0,
          help1 kn lg vr un np nv0⟩
 · exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va)⟩
end ProximityPrize.SubmissionBinaryLower.T60

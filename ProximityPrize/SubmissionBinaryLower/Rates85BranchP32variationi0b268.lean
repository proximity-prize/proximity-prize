import ProximityPrize.SubmissionBinaryLower.GCell75
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psiex169a0n0sbH
open GCell73
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def w2:Int:=0x220fdb12150c9edd32531cda70bde01ff2
def wd:Int:=0x37039fe9bc531505940ff194aab9d9df2da28dde
def we:Int:=0x5abb49b4f58f89927fedb4f7da961a1ddc633fbc0
def wf:Int:=0xd7310e4f0d8ae5607896973487ecfcaf779bc25d
def wg:Int:=0x11fc936cf3aa48d995bb4eacefff48fcd87a5fbc
def wk:Int:=0x2341ba0b16f784b11de89e0cc726c2e284692e0f4
def wr:Int:=0x4329a9315afd2dbd836f98ffc1ef475043d90c68
def wx:Int:=0x3476ae9756ac2fbe7bc69d219717f39a08226e0e0
def wA:Int:=0x3a1176da36c24390f5b6da3839f9aa508d0c51c0
def wE:Int:=0x12257524311cb51d4cc92431921e05392c13d98c0
def wP:Int:=-0x1db32138b8e6f3d9cc1d16a4d2b45513d7252eae3
def w0c:Int:=0x1d08bb6d1b6121c87adb6d1c1cfcd528468628e0
def w0l:Int:=0x3746d0e5a0e038e38cfa6b91511b3a29cbeb892d8
def w0r:Int:=0x66286ca51660cc0f6986e402a9f88b698f5bf0ce0
def w0H:Int:=0x331436528b306607b4c3720154fc45b4c7adf8670
def w0I:Int:=0x2755e57c3deba777f4d87c1832e8df7f774615100
def w0J:Int:=0xd20c91b18c0884686ee2109642f141a90dc58fe0
def w0K:Int:=0x4bad4599ac7b030e2e5cab7f50c946c20abcbe120
def w0R:Int:=0x25f7cd3a7d4d9d51e6d0465c59be5f6ee787ac2b0
def w0Z:Int:=0x178e966705b111b5b955f576ace92c5786d6a4850
def w1S:Int:=0x35f5ba46dafeda8cc131ec06cffddaf6896f1f34
def w2i:Int:=0x27625b514a4198d394ca631c2c8d3c4fb2950afa0
def w2j:Int:=0x4a42b782df87078c80628ebf7dfa69e13faf5f430
def w2k:Int:=0xe845db68db090e43d6db68e0e7e6a9423431470
def w2l:Int:=0x41df6c3baa7bee3e7f4c343412d48dc75ac48b470
def w2m:Int:=-0x13f51e1beda7ea64ef7387ba39fb17358a8ca28cc
def w2B:Int:=0x7bae6ae65a80fa0da0e2f82c0665886e28b36b590
def w2C:Int:=0x3ad5ba878e8c4fbe309716f2d87636eeb125e5bb0
def w2D:Int:=0x4a357357031a2fa1c6ee94e73709b842186ba6cf0
def w36:Int:=0x168ef78e2d8656416048bd5c061abe9ebef2c03fd
def w37:Int:=0x1402151f5b4a1ddc62663bebd9f0d30bb7dbba900
def w38:Int:=0x237478cf54af50aef2f34966897adff41077b68e8
def w3B:Int:=0x6e8da1cb41c071c719f4d722a236745397d7125b0
def w3C:Int:=0x95effd1c8c020a9aaebf3a3ecec3b0a34a6c1d550
def w3D:Int:=0x26b64f3c24818260a3cf3c257bfbc6e05e08368
def w3E:Int:=0x12fbe69d3ea6cea8f368232e2cdf2fb773c3d6158
def w3F:Int:=0x5458856a1c955295ac0a7c13d37ca8eeb16d56490
def w4O:Int:=0x4d6c9e78490304c1479e784af7f78dc0bc106d0
def w4P:Int:=0xc18f8c2cb6878be3330c2cbb6beae261d6291080
def w4Q:Int:=0x60c7c6165b43c5f19986165db5f57130eb148840
def w4R:Int:=0x25dd44e2c473ed7c73e852abcbdcfc3099003b430
def w4S:Int:=0xe9969b49238424207de4a75cb3af7696f2232cb0
def w4T:Int:=0xc97cfb9410f789388a4ecaff45cdd5f0cb8b2538
def w4U:Int:=0x69c52e2144e68e1359b9da26557448a78d3b8a2dc
def w4V:Int:=0xae34648ea446cab2e1248ea8adecfef1a724f540
def w4W:Int:=0x285932aed28a0b02169c3c59d97c6f60e66d34717
def w4X:Int:=0xa50adfbd34f93f10bc2fd4be002d8d9d88e7a99a
def w4Y:Int:=0x11031dd1ee0ae9cb77fc91ee78fc24e599529bf340
def w5U:Int:=0x4895d490c472d475332490c6487814e4b04f66300
def w5V:Int:=0x8dc4a32abfb046f4e7e36ac3458a88cea85b1395c0
def w5W:Int:=0x287ac6ae9dc03dda9d8d920eb7c893b2db111a980
def w5X:Int:=0x94431a2a70edd78361813c4599415ba6bb0c24420
def w5Y:Int:=0x18d84afe8d1629460781b98f83b4c2bda286af790
def w5Z:Int:=0x923baf85f38e812ba4911e1732cfc03272391d5bc
def w60:Int:=0xb655b1df8b66909d89c94fb599696158e5d4b2b0
def w61:Int:=0xc293b490cfaa8abe0b9607b53529641f879595a0
def w62:Int:=0x578f02f0842889cd61a8998cdebd94002039be030
def w63:Int:=0x7012b839c78e1d1e3ad6e79302e6b472b16be2120
def w64:Int:=0x2f49c06744c0ec53f0a8578d94181fda51a99447c
def w65:Int:=0x4b3afcc89bf73e0437f8ad35eb6225a6b2f940774
def w66:Int:=0xa1e44a28d82dd36383681806ea84f8f20587733c
def w67:Int:=0x6aef86df7cb9176d17f4054e7936f1f35be49f08c
def w68:Int:=0x32a9e0aaa5d99ef3225f39a5b97f483abefbaf0b1
def w69:Int:=0x327484e6874b77ce5b5fd2164c10e8dabc82ab214
def w6a:Int:=0x50ca07d79e961257643861e47563d495b4dc64c2c
def w6b:Int:=0xcaa782aa97667bcc897ce696e5fd20eafbeebc2c4
def w6c:Int:=0x1144da29e00f21e104e982e5ccb5405c62c46fd73c
def w8a:Int:=0xb88cbd93aa9e2d835373f06c2f57eeafc7587b0e0
def w8b:Int:=0xed0fe2000da04e9d6f2c7491c0143f1a0ac9df060
def w8c:Int:=0x1d9a3e928da4d06b43b6f908957c2ef841f2f48a8
def w8d:Int:=0x57c63e5c77e37bcc618d6e4b0787f4e8281f4f1a0
def w8e:Int:=0x4e0777b539950acaca2db53b8de77cdc3d888dda0
def w8f:Int:=0x10449483f2073c5dc45651f2707de9aec103cb87020
def w8g:Int:=0x6ef7dbb5ef60a46aebbb3c6be165bb31768750da80
def w8h:Int:=0x5ec0a3fdcdb9349c006128c257382bc0c3daabc8fc
def w8i:Int:=0x8cfef536b8eec04feca5c64a46105eadf5dc87c5a0
def w8j:Int:=0x13749e65687139f45f9bf2673ce19ccb552818349f0
def w8k:Int:=0x3ebf5f3482ec1c9309823465fcb445ae674168d360
def w8l:Int:=0xb47ff6b4a4886aed513beb2f59330fa7b65751578
def w8m:Int:=0x1457729dacd720cc4ddbc4aba884140c9fcf1053f50
def w8n:Int:=0x24253d674746548734414b65d2d4ce71791729a59f
def w8o:Int:=0x93d9bdc42a1f487efdead93f8ad37987caa4dd44a
def w8p:Int:=0x3056cc34ced9a3c8c2676370c4fe142785c8e1494
def w8q:Int:=0xf3d7561653f1c1b9b7ced65a1b736630404abb4940
def w8r:Int:=-0x58e423da897b09e7faf2bef3bf53a741e83dda3a21
def w8s:Int:=0x3493bf716928b698d0be54da6e8741d8f873aba00
def w8t:Int:=0xb048a23772d59775958b163fe3c1ce6c960de64c4
def w8u:Int:=0x1065168f4b15ceeb86ae111a7f377c20228ac26460
def w8v:Int:=0x14fd04df6c6f1e4b3912dfcfec9ac6491533d3e08
def w8w:Int:=0x433f5478b43b67ae25af0f406a7a0ef6d560acbd1
def w8x:Int:=0x113121f90ad9f691be44fb7e755a1415be42cc556
def w8y:Int:=0x59eee120c2536c3feca88960affc6cf03a63deac
def w8z:Int:=0x1c5a87088cbcdafdc7fa488d744ee82954df03eac0
def w8A:Int:=0x590e66c2da7b567b32afb6fea513c5214d0346a90
def w8B:Int:=0x2950dd30a31eab4c070cdfc7e05072fa3f3a8ff20
def w8C:Int:=0x2afdc022be32de63544addc115d2c7f6ce9a89050
def w8D:Int:=0x23327eeb0ebac53390cf19709900b30f2faba37a0
def w8E:Int:=0x52ef7474f3534b804d1386c658087c0c1c5e484a0
def w8F:Int:=0x12cfdaefcea2872e9e0acdba47d58524bcb2df5a3
def w8G:Int:=0x3dd735732d407d06d0717c160332c4371459b5ac8
def w8H:Int:=0xbc0935907a7d6e5b4a2df5997b7964b817864afc
def w8I:Int:=0x142978ee0e231d6b286e65502d998d39248a9e2cb4
def w8J:Int:=0x172b224985aa97f31aa23c082537bd890b33e68d8
def w8K:Int:=0x65eb9280ea729eca3b5b566b3e084fd85a544c55c
def wa0:Int:=0x6ff82fe20eb46d48c7eef3e27505513462e4712a0
def wa1:Int:=0x97e431981459fbbc70dca9e91ce0f64bc3dce95e0
def wa2:Int:=0x7da29f61e2d8eb2f630067d65482ce16a22437620
def wa3:Int:=0x172e81305456a184cb9f1cbe28fe242c780166dc0
def wa4:Int:=0x50f58d5d3b807bb53b1b241d6f912765b62235300
def wa5:Int:=0x5dd2babddd97b82b7b25cfb0e2e74bfb36d0979e0
def wa6:Int:=0x21c7f0d441c6c9b1e2d4fcb0c631d62e649e44ab0
def wa7:Int:=0x114c457e49699c55d1ee75508eca6f86630fb3bc0
def wa8:Int:=0x157ee0115f196f31aa256ee08ae963fb674d44828
def wa9:Int:=0x17a625c005e670f46e7cf597c93ee61ca35afb65a0
def waa:Int:=-0x947fa61b9c82c340fc9171381d85a96333b9e966f
def wab:Int:=0x25215bc16fc383c64031475fbefd34f09fd7afa18
def wac:Int:=0xf6cc164da0c4a0d7d15c5259720f54319ee0426ac
def wad:Int:=0x1d623a0597cec402e980d2efe4d8af331daef56d8
def wae:Int:=0x5e25764295ecc45a34c1e226fb77ae8cc4542508b
def waf:Int:=0x7de807faa9a7fdf3181f26ba8ffafee9eb589e24
def wag:Int:=0x27b1f03f2b6ecc3017f7ff2c6fa1ab6d106b6be240
def wah:Int:=0x10123d903979a16332e38156f05f57afdc3833d8a0
def wai:Int:=-0x4fd4786fb69fa993bdce1ee8e7ec5cd62a328a33
def waj:Int:=0xd006f05077164ca34ced743fd9e2315cda20c1a20
def wak:Int:=-0x6d45500d4e7621e688566b0d5cc031af9b0498ec
def wal:Int:=0x760f65cda6fb801baa036e2a5582e3da16ec87f5
def wam:Int:=0x8e29a4363e17cb00245c6bd61d5ae8fa8d0f78700
def wan:Int:=0x54d01e888b66a26cfe701c5b6beea605e3989c2b0
def wao:Int:=0x1e29d7d90993f2a45d3aec6080e37bf819cf72a40
def wap:Int:=0xb58bff87885963d3b926cef249e8254a3fa4836a0
def waq:Int:=0x5b45265c2c1c5f643b749b181f19bb7a74e9a17a0
def war:Int:=0x37b70ea310dc32e58fb326bd42985db225611aef0
def was:Int:=-0x342a89d81418690c6063ba25f52afb74f30a7a948
def wat:Int:=0x18bd6d5559f254fe1e706efe7162f7c14248d9f88
def wau:Int:=0x163adcae2f9c8974f9366e8e9e3258a4a33786c16
def wav:Int:=0x12ed6ee54414348651a7987c479cb69bb7235738
def waw:Int:=0x1d5b566e4717b2457d1eb83b15eb53e4b1ffc3c9a
def wax:Int:=0x4fe61fccc8d0ad7c4b0704f62ee7fbff42096db96
def way:Int:=0x171b58290f947d78fea7e4e6812c9fb55622aa446
def waz:Int:=0x38978a1df0d426e995249d152592a4c2d84c3e720
def waA:Int:=-0x36a9a8b371370187f8709a6561d084e6f6e6be50
def wdS:Int:=0x4f2595aebc8e8e7b22cbd72cb37ce33d52cfe4890
def wdT:Int:=0x7081d646ca1862e8dc1246ccf053b9fc1147de640
def wdU:Int:=0x2fbd8992375cab2f2ba2d736c4c352270dc8b6b70
def wdV:Int:=0x135b279e1240c13051e79e12bdfde3702f041b40
def wdW:Int:=0x1a4192363181108d0ddc4212c85e283521b8b1fc0
def wdX:Int:=-0x85ca32b6919e84207f000aefb7ea37ccb3a1a967
def wdY:Int:=-0x5dcd3e642945b9b3d2ae6fe811c27592342845110
def wdZ:Int:=-0x2fd8965cea03a8f718e63ad664d25a4d0339083a3
def we0:Int:=0x7f9aab921f5e81dd5dfacc61a91922299b6edc490
def we1:Int:=0x14a86e98518f55a603866fe3f028397d1f9d47f90
def we2:Int:=0x4465f82a88ec00d52f29471ab4eb8ba42d65feb00
def we3:Int:=0x1b382fb649ab0fabf32db64a5b2d07d5c21dc6520
def we4:Int:=0x3c7cdbcdf90a5bb6fff3cdfa91b966be92ecd5280
def we5:Int:=0x8398aec30db41c72b89e337c5bb6ce9cd05c6f60
def we6:Int:=0x15aef811765e50f3afa439e50f732808473bb3a30
def we7:Int:=0x1d653e4114d21514051f381c45891dac807244c40
def we8:Int:=0x2197d8d42a81e7efdd5631ac41a8122184afd58a8
def we9:Int:=0x1558cba4b6e7dd573d1bd7b1bc9477ff262baee33bc
def wea:Int:=0x1fc3dbb5a17a40e854f14123567b807e42ecd8a27a0
def web:Int:=0x47c44eeb042007cca927f54a1fa6211a62441d04510
def wec:Int:=0x28aa3970e2174ab1be9491a2da6be02d99146a82f8
def wed:Int:=0x4c98dcdff7708ab5c598ac52471549c6279901eb890
def wee:Int:=0x824ab3a9dd3318e169032d8cce4c7cfe3d6b4eae4f
def wef:Int:=0x214f31d285064dba60a5a745035e86ea20a16be56a
def weg:Int:=0xae3ed42f7881a1bbda868a2b54f9131171217f6d4
def weh:Int:=0x36ef65a090ade84bb374ec921158e1d014701796d40
def wei:Int:=-0x14f039d558b0a3c36c653b68c4bb0c4697aee2b02b1
def wej:Int:=0x571a3247522365597092475456f67f78d3927aa0
def wek:Int:=0x2b8d1923a911b2acb84923aa2b7b3fbc69c93d50
def wel:Int:=0x244aea4862396a3a99924863243c0a725827b3180
def wem:Int:=0x1ca5672902a91bcfe84d006a61cf7e580b95756c64
def wen:Int:=0x2aa06ddaf66be6cac4915fab4ac375ed269bf96b60
def weo:Int:=0x3691d97819edb529facaac4fcd9269f137205a148
def wep:Int:=0xaed7dba03b00da5e61fa5adaae708d4e912e8deb9
def weq:Int:=0x2cb2f1ede9038114884cf448cab70105551413446
def wer:Int:=0xe9d37c885fa5b30c9a82fec82ff6b4d6fe36dc8c
def wes:Int:=0x49b82be307849fc707f123096199f5384310a3c8c0
def wet:Int:=-0x18218afe163ba620f5d7a265eb3285201ece35ed87
def weu:Int:=0x181195f64264593270c6f9b10ab14f51a3f71e112
def wev:Int:=0x41a41810af0a438e37695fbc90505511a227b2e608
def wew:Int:=0x11462147c24611c71c0e419d6958822d0fb99ade38
def wex:Int:=0x13a75b9ebb88b6696a4d99fccbb00cd0c4d11f62
def wey:Int:=0x85ca32b6919e84207f000aefb7ea37ccb3a1a967
def wez:Int:=0x39cefeaab0050bcf2196c3f7f390faa6cdeee0120
def weA:Int:=0x526450ee943d6173e9ed0c69855f634637fc8a400
def weB:Int:=0x933d014d60320bc35a38eda2b34eb4c5af8a0fde0
def weC:Int:=0x1967a3ff77f4fd8f6b7fff78995d3a833db563c40
def weD:Int:=-0x4a357357031a2fa1c6ee94e73709b842186ba6cf0
def weE:Int:=0xbb9122bb6e44d0b53ab68ddffb34b50504cd81e0
def weF:Int:=0x1a0e723ece754355e40055c34bce0f425ee6a3f30
def weG:Int:=0x49f97b4262707d2376c5575ce083d38fe6171dce0
def weH:Int:=0x2fbef49db200ff8aed84cd972e6199f3a0660b5b0
def weI:Int:=0x39238c7bd4a8dffcca547855405f84a51ff612310
def weJ:Int:=0x14bb5b2eeade03deca139e7f642cfd50f789103a0
def weK:Int:=0x23307fd741524bf55f8eb92f29a6e2187bf83cef0
def weL:Int:=0x220d798c5ccaeeafcdd7a15638a82e78851ea59a0
def weM:Int:=-0x2341ba0b16f784b11de89e0cc726c2e284692e0f4
def weN:Int:=0x41c17f8fef8b7256ca9f2a1572ac11c9b69f1ca14
def weO:Int:=0x13d258164c30e8349a07222ac7a05a35bb73d29f0
def weP:Int:=0x51ccc86fa49ec67eab2d1fa6b42c78da6dffc8b25
def weQ:Int:=0x10e34ae38c9ddfa660ca688c932a6d68ea53e503b
def weR:Int:=0x306a2c1277c1947f3aaa85ea1022b4a3651126406
def weS:Int:=0x3849fd8d1695c3a72fb9ba85b92606da6db858245
def weT:Int:=0x1adf20494f4f9bc8176e2f0c4ceaeb6315256546d
def weU:Int:=0xf2b2de43ebb46fe3429e8ffedd49e99f0e6d094c
def weV:Int:=0x1114e0f63f488e034f52d4bff80ea24e001f449fe
abbrev C56:List FQ.C:=[_c [r24,r1o] [1,1],_c [rbC,roo] [1,1],_c [rwW,roo] [1,1],_c [rol,rom] [1,1]]
theorem QA:ucx.ucv 1 C56=true:=by decide +kernel
abbrev C57:List FQ.C:=[_c [r5U,r5V] [1,1],_c [r5L,r5M] [1,1],_c [r9V,rcx] [1,1]]
theorem QK:ucx.ucv 3 C57=true:=by decide +kernel
abbrev C58:List FQ.C:=[_c [r2,rqP,rqQ,rqR,rqS] [4,4,4,4,1],_c [r44,r0w,r54,rhG,r9q,rjt,rhH] [-6,-6,10,2,12,10,1]]
theorem QW:ucx.ucv 6 C58=true:=by decide +kernel
abbrev C59:List FQ.C:=[_c [r24,ra,rwb,rwc,rpm,r48,r6a,rwd] [17,2,2,1,-62,62,22,-4]]
theorem Q06:ucx.ucv 7 C59=true:=by decide +kernel
abbrev C60:List FQ.C:=[_c [r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM] [5,-1,2,6,14,2,1,1,2],_c [r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL] [14,5,6,1,2,2,1,-1,2],_c [r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy] [2,-6,14,6,10,2,6,12,1]]
theorem QY:ucx.ucv 8 C60=true:=by decide +kernel
abbrev C61:List FQ.C:=[_c [r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr] [6,14,10,6,-6,10,2,12,2,1],_c [rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD] [6,-6,14,16,6,2,2,12,6,1]]
theorem Q03:ucx.ucv 9 C61=true:=by decide +kernel
abbrev C62:List FQ.C:=[_c [r3r,r0F,rx,r6,rc,r1,rl,r2,r5,rP,rg,ro,rh,rF,r0] [1,-0x2e36b0521f28faf1fd4fc9cd02593f6aac455488c,0x1f680c1c8531e34bf728fff5eeb9911645072dd20,w2i,wdS,wk,wx,wdT,wA,wr,wdU,wf,wd,wg,we],_c [r3r,r1e,ru,rk,rc,r1,rl,ri,re,r0d,rb,rs,r06,r6t,r0,r9G] [1,wdV,wa0,wa0,w0R,wk,wx,0xd893975c7d752e93105d28a23e79a04d53b36e80,0x239ede333c7953c7a897216c73aa9503039ade9e0,0x23992b970cfe751e58bc2e6dd950860516cf978d0,0x18d620da05b14eeca2a4738c20dde0b3424898198,wf,wd,wg,0x41e528daefde3aa5dd49416bb9b8396a9a1aa7a28,0x17a6a4d75332b77ab284b53ef754fe00c873e62a3],_c [r3r,rr,r4,r0n,rk,r1,rl,r2,r5,r0b,r9,rs,rS,r1T,r0,r6X] [1,0x571fe4e3819e4402c06d3a52f1508e76c05dc1b10,0x1f6308a9e60f999dea5e40733eb5a78cee6372ea0,w3B,w3C,wk,wx,wa1,wA,w2i,0x2395a33cfbbf6c79c2953a033ad49c01f2a103b08,wf,wd,wg,we,w36],_c [r3r,r4,rcy,rr,r1,rl,rd,r2,r5,r9,rs,r06,r1T,rj,r0,rfo] [1,w0H,w2B,w8a,wk,w0I,w0J,wa2,wA,w0l,wf,wd,wg,wdW,we,wdX],_c [r3r,rU,rcy,rr,r1,rl,r0I,r2,r5,rd,rs,r06,r1T,rj,r0,rfo] [1,w3B,w2B,w8a,wk,w0I,wr,wa2,wA,w0J,wf,wd,wg,wdW,we,wdX],_c [r3r,rj,r0n,r9,r1,rl,r2,r0b,r5,rr,rs,r06,r1T,r0d,r0,r9r] [1,w3C,w3B,wr,wk,wx,0x1f4347b8857f121c21d6faa4e1d45a87970cc090,w2i,wA,w8b,wf,wd,wg,0x3ec61153cc1f333bd4bc80e67d6b4f19dcc6e5d40,we,w36],_c [r3r,r0J,rk,r2,r1,rl,r0n,r5,ri,r9,rs,rS,r1T,r0w,r0,r6X] [1,w2i,w3C,wa1,wk,wx,w3B,wA,w0r,wr,wf,wd,wg,wdY,we,w36],_c [r3r,rd,rk,r2,r1,ra,r5,ri,r9,r2O,rs,r06,r1T,r0w,r0,r6X] [1,0x4af7fe8e4601054d575f9d1f6761d851a5360eaa8,w3C,0x8162e1a12505262d9543a9eb4c97119426c948c18,wk,0x16814ff6ef54d58edb98fffdd049e4b79d13a09c8,wA,w0r,wr,0xb985a05987c177147154744209984ca53d0d21058,wf,wd,wg,-0x13ae881faacc69d4206981e2d562f5e3963d669c70,we,w36],_c [r3r,r0J,rk,ri7,r2,r1,rl,r5,ri,r9,r0w,rs,r06,r1T,r0,r6X] [1,w2i,w3C,w3B,0x10671d363561a6d838ad1810bbf176a9f5bb3fbb90,wk,wx,wA,w0r,wr,-0xcc5ae02f6b062b7aeca3470ab3f8e9e5cbff576c0,wf,wd,wg,we,w36],_c [r3r,r9,rk,r0n,r2,r1,rl,r0J,r5,ri,rs,r06,r1T,r0w,r0,r9r] [1,wr,w3C,w3B,wa1,wk,wx,w2i,wA,w0r,wf,wd,wg,wdY,we,w36]]
theorem Qz:ucx.ucv 15 C62=true:=by decide +kernel
abbrev C63:List FQ.C:=[_c [r3r,r7U,ru,rc,r7V,rk,r1,rl,rb,re,r0I,r4I,rg,rs,r06,rQ,rt] [1,wA,0xe7fc6706add49344c9488558a50781726383023a0,0x3f1f3f37671320404bbfd672baac58fa4787e77b0,0xc93b8fe74e2c1773277c80b3076fcc5b0001da80,0x44ab48c0f3d2353d16363f9a81f9526fd6d05c4e0,wk,wx,we,0x24945eaa8f6de539a7252beb671b324228d5f7de0,w8c,0x591bc25bc39f3a61a515c2661a708737c13bbe40,0x44b0fb5d234d13e6661132991c53616dc39ba35f0,wf,wd,wg,wdZ],_c [r3r,r7,rd,r0A,re,r1,ra,r8L,r5,r4,r9,rs,r06,rQ,r5o,r0,rt] [1,0x19fca0818822ff69d4f280ab3991dec1e6058d45b60,0xbd52586dd643a36e43899d5afb50ecf2fd01284f0,0x460bb3241cb8d232e4c650bbe1d030c7aee36d4b40,0x17f46701d0d7912ab95386aa5f64af4d341c5283800,wk,0x88dba9d67f9773afc7c300396438f958f4deba410,0x4f6ab2f5e578f2dc8fb2445fcebc6bd1e38a2f2090,wA,w0H,w0l,wf,wd,wg,w3C,we,-0x2166f45ee4a904dacf9d6a9c29b66e9ef4f91b826f],_c [r3r,rag,rc,r7,r6,r1,rl,ru,r8,r9,rs,r06,rQ,r26,r0,rt] [1,w0c,w0H,0x85fb8cc770da74007f693572719128105d2cf000,0x59c90c37e8434a0453973624b0b86851ecb438280,wk,wx,0x3a7a0df288aa8d7f0dea0620e888f354ce57ec1a0,wa3,wr,wf,wd,wg,wE,we,wP],_c [r3r,r7J,r6,re,r1,rl,ru,r3,r8,r4,r9,rs,r06,rQ,r0A,r0,rt] [1,w0c,we0,wE,wk,wx,we1,we2,w0R,w0H,w0l,wf,wd,wg,wE,we,wP],_c [r3r,r0A,re,r7,r1,rl,rc,r6,r74,rP,rg,rs,r06,rQ,r3,r0,rt] [1,wE,wE,wa4,wk,wx,w2j,w0K,w0c,wr,w0R,wf,wd,wg,0x36705f6c93561f57e65b6c94b65a0fab843b8ca40,we,wP],_c [r3r,rgt,re,r7,rc,r6,r1,rl,r3,r68,r4,r9,rs,r06,rQ,r0,rt] [1,w0c,wE,0x3ed018390a63c697ee51ffebdd73222c8a0e5ba40,0x2f0a87cc95dbf7e08d34d87522cd620b7d9198f10,wa5,wk,wx,0x51a88f22dd012f03d98922df11871781465952f60,we3,0x409ae85f5546e27278e998c322ee3a94a1c5f760,0x83c49190b044102ffc5931c2e4dd81e4e59f03c8,wf,wd,wg,we,wP],_c [r3r,r7k,r7,rc,r0A,r1,rl,r3,r6,rP,rg,rs,r06,rQ,re,r0,rt] [1,w4O,wa4,w2j,w4P,wk,wx,we4,w0K,wr,w0R,wf,wd,wg,wE,we,wP],_c [r3r,r7l,r7,rc,r0A,r1,rl,r3,r6,rP,rg,rs,r06,rQ,re,r0,rt] [1,w3D,0x69277ee2d2516d31a17ca9b4dd0e83b1f0e757400,w2j,w4Q,wk,wx,w5U,w8d,wr,w0R,wf,wd,wg,wE,we,wP],_c [r3r,r3K,r8,r7,r5o,r1,rl,rc,r6,rP,rg,rs,r06,rQ,r26,r0,rt] [43,w8e,w8f,w8g,w5U,w8h,w8i,w8j,w8k,w8l,w8m,w8n,w8o,w8p,w5V,w8q,w8r],_c [r3r,r7J,ru,r0A,r8,r9,r1,rl,re,r4,r6,rs,r06,rQ,r3,r0,rt] [1,w0c,we1,wE,w0R,w0l,wk,wx,wE,w0H,we0,wf,wd,wg,we2,we,wP],_c [r3r,r3K,r6,r7,r8,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [43,w8e,w8k,w8g,w8f,w8h,w8i,w8j,w5U,w8l,w8m,w8n,w8o,w8p,w5V,w8q,w8r],_c [r3r,r0A,r74,re,r3,r1,rl,r7,r6,rc,r9,rs,r06,rQ,r8,r0,rt] [1,wE,w0c,wE,0x1f41de3c3eff7dd31abc4fd68d5beb7f0c3a25c80,wk,wx,0x22988afc92d338aba3dceaa11d94df0cc61f67780,w0K,w0H,wr,wf,wd,wg,wa3,we,wP],_c [r3r,r3K,r6N,r3,r8,r1,rl,rc,r6,r4,r9,rs,r06,rQ,r0,rt] [1,w2k,w2k,0x127ef60701dd0ec49c0023926318fd46f42f686f0,0x318d8140b64e986943f2242780d7964f711b075e0,wk,wx,0x2adaab665a55244089398ec98f40d8cafaa831710,w0K,we5,0xc6c257f468b14a303c0dcc7c1da615ed14357bc8,wf,wd,wg,we,wP],_c [r3r,r6,r8,r7,r5o,r1,rl,rc,r3K,rP,rg,rs,r06,rQ,r26,r0,rt] [43,w8k,w8f,w8g,w5U,w8h,w8i,w8j,w8e,w8l,w8m,w8n,w8o,w8p,w5V,w8q,w8r],_c [r3r,r7k,r3,r6,r8,r1,rl,rc,r0A,r4,r9,rs,r06,rQ,re,r0,rt] [1,w4O,w37,w0K,w5W,wk,wx,wa6,w4P,wa7,wa8,wf,wd,wg,wE,we,wP],_c [r3r,r6,r7,r3K,r8,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [43,w8k,w8g,w8e,w8f,w8h,w8i,w8j,w5U,w8l,w8m,w8n,w8o,w8p,w5V,w8q,w8r],_c [r3r,r7l,r3,r0A,r8,r1,rl,rc,r6,r4,r9,rs,r06,rQ,re,r0,rt] [1,w3D,w37,w4Q,w8s,wk,wx,we6,w8d,we7,we8,wf,wd,wg,wE,we,wP],_c [r3r,r3K,r7I,rk,r5o,r1,rl,re,r68,rc,rP,rg,rs,r06,rQ,r0,rt] [5,0x912ba92188e5a8ea6649218c90f029c9609ecc60,0x27af94a2283d66efbd9a2a7c11ac994449a4c72420,0x17c4e84c3d9656ed607559fc0215baafe316bd8ad0,0x1f931c595f8b8992219d2ed6f195efb0c017456c0,w8t,w8u,0xdc1f8e0e5a192a9522e3b2ca8bddf99edbb5d90d0,0xc52d44ae8159adeb3dbb5bd83e4e9acde29cfc3d0,0x12470ab97085177d400d27a270995cb729467d4b20,w8v,0x201d2e35c7e0b6c47fdcc0a0e81b5143319c4d9d0,w8w,w8x,w8y,w8z,-0xd3a5dece5b99d6653fcbcee600b188c4b3e8743ef],_c [r3r,rah,r7,rk,rc,r1,rl,r6,r68,r4,r9,rs,r06,rQ,r8,r0,rt] [1,w0c,0x1a852df0a82a5c5d54bfb788b93717ba31e6a88c0,wE,0x1ce512a864bf42c3406bb44390af5cd2517dbf650,wk,wx,wa5,we3,0x162f23aa267123447457bdbdc44ce8e2763039020,0x1a61be3d3c20f6204c8eb74dc06bdd577a6dc9c88,wf,wd,wg,wE,we,wP],_c [r3r,r5d,r6y,r7,r26,r1,rl,rP,rc,r5o,rg,rs,r06,rQ,r8,r0,rt] [175,0x109a2e436b4ff77760eb236a75d3fc4356475c0f64,0x33ec9dc2a676ea0ab10dc2bc1fcd97331ee59e1bc,0x45c8fadd764f57025ce9c4b092c796f63c3440cc38,0x531bf078d042b700443d3691690dc6072d7f9c012d8,0x1819ee2d94b333b51372040abc237f38d883e67c6cc,0x23dd2159743fb4a3369cc569f6495f864b8f893b920,0x2de97aa8bd3312448cd94996d59291bfde615f7b18,0x553c73bf8adb6abb4d518998aefb303117c699ee044,0x1ee3501e2cdc3790b45041e3d542f31811a2878dc0,0x5ee615e523c447af7fe4b420b11326dd0ac12e4fd38,0x931a88c80a41f2ccf26ef15ce8eb00bbf2c379dd93,0x259b7a50c7bccb5ed036e624a0b50bef90321efac2,0xc4ba8c77a9167ccbd5b0ac8380f82e4d7fba77184,0x7bd4224d91da80335a8d27abdd1a1c0b3d233ee740c,0x3e060762b3dd1f0b25737eb56e6c9bda69a7d891840,-0x1829ddb98c0167a3f911eab726b1a48b9246bbdacad],_c [r3r,r0A,r7J,r3,r1,rl,r4,r8,r7,r9,r6,rs,r06,rQ,re,r0,rt] [1,wE,w0c,w8A,wk,wx,w0H,w0R,w8B,w0l,w5X,wf,wd,wg,wE,we,wP],_c [r3r,r5d,r26,r5o,rhI,r3,r1,rl,rc,rP,rg,rs,r06,rQ,r8,r0,rt] [155,0x7d7ebe6905d83926130468cbf9688b5cce82d1a6c,0x37fe689b3ffaf914614867dc648b04532f2feb63838,wa9,0x9bc5d947f364be20132948345f68c5995cb0da534,0x32b0c35375c39d5c8dfe8e1b416e56a174f9ea6374,we9,wea,web,wec,wed,wee,wef,weg,0x5e6597a95773bcaa1ed421cdb902d853c47d5a12140,weh,wei],_c [r3r,r6,re,r0A,r3,r1,rl,rc,r74,rP,r7,rs,r06,rQ,r8,r0,rt] [1,w0K,wE,wE,w38,wk,wx,w0l,w0c,wr,w8C,wf,wd,wg,w3E,we,wP],_c [r3r,r5d,r6N,r3,ru,r1,rl,rc,re,r6,rP,rg,rs,r06,rQ,r0,rt] [11,wej,0xe845db68db090e43d6db68e0e7e6a94234314700,0x14f042393788fc38720b3cdb1a56c87eafd9965fc0,0x2333a02ec067d41a33830b1e41b617aa3083d2a960,0x183d2fe79fca2b39c48feca8c8eaa5fbbb084faa7c,0x241198080b9660d2f5188c0717e07779e597aba9a0,0x330dde29f9acd5309843c223a69c28cadbc8917e10,0x912ba92188e5a8ea6649218c90f029c9609ecc600,0x19e63a3cfebb188e32c13ce20ee34b97cce7dcc900,0x2e2ca451ee8e0f724a5cb92fd55481072ea538878,0x1a1a5d1836255c284eaf305f7db2e19c3f2d465d90,0x93f1b9d6594f7db252e787f41d72edb8a23b159ff,0x25d27df0b1791e73d5caf616355fc5c96f5fc188a,0xc5da55ae785121596f0c616e4ff822dd4d421d14,0x3e60c2ac68d2ae94b7f36c6a664731f487843bd140,-0x146b26d6ff1ec7a5bc53ff9150dbfa7da3e99017c1],_c [r3r,r5d,r6q,r7,r8,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [305,0x18db09b87e686d5dd92cd87b3892ad9b663ac90dac,0x19f64ee1533b75055886e15e0fe6cb998f72cf0de,0xd0c8b6b8410c65fc770477474b247f6b30e7788038,0xba075a6d5bbc7c256d0ca21d8ea5da06604229ac7e4,0x2a014ea7365ce51704a2244d39452e2fdfc14fe02b4,0x3e8166024e4324e1f177a1350503893a83b1051eae0,0x93be3bd6ca266204ac721f2b0d4533925cf47d1f14c,0x2d7d00e8820f7041cb85181c8f7cc8fa6b2413c138,0x5004a293cd67a37ec997f548b60e13f6a0d597c7e8,0xa3c5b9ea6af67c7b22f78a05d747868d2201bd5fbe8,0x10061720c2f227b47efab6a2595f1590d0d809290cd,0x418b5185795efc0ba566fed21f676c92e55eab057e,0x156deba4ce4de0cb3b6428bc09ef25f53de9cc0efc,0x7d7ddcdf24ea7619f6fcfc1d0461a74956dd9c62738,0x6c1922d0989002e78a6a349b4b6cd51d93923eeefc0,-0x29120ab1a48d168eb59f4afdf0f8727bf0b7cf15ae3],_c [r3r,r7k,ru,r3,re,r1,rl,rc,r0A,r6,rP,rg,rs,r06,rQ,r0,rt] [1,w4O,w5W,w37,wE,wk,wx,w2j,w4P,w8D,wr,w0R,wf,wd,wg,we,wP],_c [r3r,r5d,r6r,rP,rg,r1,rl,r7,r5o,rc,r8,rs,r06,rQ,r26,r0,rt] [2015,0xaa1d89c4cf3bc19cf7d5a4bca462c7ae8057a9dbe8,0x4de2eca3f9b25f100994a41a2fb462ccae586d29a,0x210a4eabb7b2ecb06ad8b6545177a6250c60968a698,0x44e058f15121529bf793716b0bd4a51915aed2475280,0x11582575d49c63d6e1a69f406938a17f4f037e18a08c,0x19cf2283933354bcc50404ecb6445866966070040320,0x6a4257b5815e1e84707656832135928158280b7f330,0x1336feac04cb3bc699c5878b53831af744b9ec42920,0x3da192dc9f64f74a6cf42a0052c0a7797a9897ef7b68,0x4df0c45986a48be806185e60961434fa031bc7382708,0x69dcb1fa03b9843725529502679e258e91e72feda03,0x1b10587b0c151f276e8697e812bccd9e3a8327aa662,0x8d930c6691e95368a18d5043350a5f7e2beb3788c4,0x34b882725a6636b24bee5e9c7f9defae1383a3617770,0x2ca28292758d4cbd81cf0036ae183779109b132a8c40,-0x11032efd580f850ec81240451fd7f9f95b3e182f22fd],_c [r3r,r7l,ru,re,r1,rl,rc,r0A,r6,rP,rg,rs,r06,rQ,r3,r0,rt] [1,w3D,w8s,wE,wk,wx,w2j,w4Q,w8D,wr,w0R,wf,wd,wg,w37,we,wP],_c [r3r,r4A,r6y,r7,r26,r1,rl,rg,rc,r5o,rP,rs,r06,rQ,r8,r0,rt] [895,0x639d159483dfcccc4582d47ec2f7e99405ac285c58,0x1e471adeed8c84fa0024df6866003a3c8e2e08ac8,0x7dc62589205135b6e9407b214994ce73468b98d80d0,0x1ac4e16edf99cad8ec1673fdc94fdcbcf316946cae00,0x7b42c96cc54b58e73790408eac408355ecebb80750c,0xb76aec631803faeaf2bb5f586f3cbca782705ec2f20,0x23a6d121b1fa3d52bc530cbfceaf73aebcd860b0f5c0,0x1de771d605d41d1796c77e40f8009cdce06af7a1dc08,0x8afee887c9defa0b2b6928813fad45ec4f5b61fde0,0xeacea6838d1b22e98e8327e627038a519d33d25f98,0x2f0548106605897ec45967aa0a735876973298c8323,0xc055ac122966767e80a3bd96c0dfc0b3408b4dfb22,0x3ee20769e7e054b0b279d80e9b0d802bf8d3d4b244,0x26a06e4e3bda5c3635dbf2634d37294b094c22c96068,0x13d34c6afa680d1f72d400bae8532c54e657efbd2440,-0x79351e3647ab4dc7d606d73a649a1e2de7166a72b5d],_c [r3r,r0A,r7J,r3,r7,r1,rl,r4,r8,r6,r9,rs,r06,rQ,re,r0,rt] [1,wE,w0c,w8A,w8B,wk,wx,w0H,w0R,w5X,w0l,wf,wd,wg,wE,we,wP],_c [r3r,r4A,r6W,r8,rx,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [155,0x10f2ce41154b8caf2d0cc1132e17be837512453c08,0xa17b39fa4842c5355619fcd775568beda0f58398,0x694ffe0af294cb9464271d11676033ffc06b3c734f8,0xb0ef5783857b46735a896905892fea73f72270e4c8,we9,wea,web,wa9,wec,wed,wee,wef,weg,0x4910d104f9394a2a5f85cd9873bd4934ca7ed8a2880,weh,wei],_c [r3r,r74,r8,r0A,r3,r1,rl,rc,re,rP,r7,rs,r06,rQ,r6,r0,rt] [1,w0c,w3E,wE,w38,wk,wx,w0l,wE,wr,w8C,wf,wd,wg,w0K,we,wP]]
theorem Q6:ucx.ucv 16 C63=true:=by decide +kernel
abbrev C64:List FQ.C:=[_c [r3r,r4A,r6N,r3,r1,rl,rc,re,r6,rP,rg,rs,r06,rQ,ru,r0,rt] [5,wek,0x659e8ffddfd3f63dadfffde26574ea0cf6d58f10,0x80c5b86b6b8ab411a592fa3f13b8fcd51d14bd430,w8t,w8u,0x1734d958e5da325be81ecc9bd75e411663e6cdc4f0,we,0xaffc7a9749a5da01d40b7f32fd037f4bee5a31620,w8v,0xbdd702247284129982115fcdc0b7dd2a85a65cd70,w8w,w8x,w8y,0x125212b1e0a50bed793b18f417180fc9c23b8c4b40,w8z,waa],_c [r3r,r4A,r6q,r7,r8,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [65,0x71a02c6ff8b8cf63e0cd02334bc319a1d355e03e8,0xb88cd48bc04c4f186266d7d1aaac0da1dc864d4,0x925cbbe4d4fa29e4979f90a379f800093c15a9cd10,0x2c13f198518fbff2477f95f19b296af9a2cf5d924d8,0x8f3b03cd0d4d8b0f89810213e90d77b839eb4b1df4,0xd5222546d01b81f5d6d6de5875d14da1c10bdf18e0,0x22ab6a102862ab4a215a21519cb25203183f4e1eab8,0x9e364fda2001bc66938b14b98537eb8e112f06570,0x110d93f5881a489d1e5f55d8f03dc11b613a1c2668,0x2944de0bb51379b0b51d18036e34d07cf6f100943c0,0x36a374a21270443d7e9e3c6456832c288d5e8c599d,0xdf7eb9a58d118566a980c56bf593051aa9646055e,0x491216ea9de3c7f3f048ef9e8efd18832f7124ebc,0x1e906bd7f9b892e544b3e39705f4cbf8d302c146d20,0x17098db6f25971ee327b5af2ee801ca194f5332ebc0,-0x8c6e80f1b32a76319fa78e94c8a397125c2cee6e83],_c [r3r,r0A,r7k,r3,r1,rl,rc,re,r6,rP,rg,rs,r06,rQ,ru,r0,rt] [1,w4P,w4O,w37,wk,wx,w2j,wE,w8D,wr,w0R,wf,wd,wg,w5W,we,wP],_c [r3r,r4A,r6r,r7,r8,r1,rl,rc,r5o,rP,rg,rs,r06,rQ,r26,r0,rt] [775,0x550ec4e2679de0ce7bead25e523163d7402bd4edf4,0x3c8e35bddb1909f40049bed0cc0074791c5c1159,0x6e6320301536772a77eaf9847269477cc03339d5dd8,0x20ea93177cc034454c5190566868b59849f39549d1d4,0x6abbfa37928752b4318b3678aee657fbbeda6a702ac,0x9ed34a8c27634489a8b645b0b06982774ea03b2c620,0x19e071aaf1f3b629489bd4734d77349424b6e2e0083c,0x763ebcc01d8034c62870cbf6ee3a7e8f30c6e8fc20,0xcb531f346a747578b8e6d82e441b60e3fd66148ed8,0x1ed5f708fea692cb753e6571fd5d3b85b8630436f8a8,0x28b75825151ff7c670d0fe3c0077e70f7331889678b,0xa68bf91c991f84a3e33c445910d8a292a3271b7b12,0x3673a24ed5a8828ab44a0b2d8a8dd5f5735a77d224,0x16d541518de1e72d3dd9d03fa42b26e07f47a3b2ca80,0x112acfc22d365897a81489eda56bc6910663075f2240,-0x68b1212abb7332d11dfa290bd7a73d60f66a6d70d75],_c [r3r,r0A,r7l,r3,r1,rl,rc,re,r6,rP,rg,rs,r06,rQ,ru,r0,rt] [1,w4Q,w3D,w37,wk,wx,w2j,wE,w8D,wr,w0R,wf,wd,wg,w8s,we,wP],_c [r3r,r7U,ru,rk,r7V,r8,r1,rl,rb,re,rc,r6,rs,r06,rQ,r0I,rt] [1,wA,0xc0122d325ff415ab7bee8fe5b536c84805a174a68,0x41e26aae15b53b6a090d91875125ce3618c67e5c0,wE,wab,wk,wx,we,0x275d3cbd6d8adf0cb44dd9fe97eeb67be6dfd5d00,wab,0x1cc6c188d56c964d18b73d262c82a84365ba15cb8,wf,wd,wg,w8c,wdZ],_c [r3r,r5c,r0A,rk,rc,re,r1,rl,r8L,rP,rg,rs,r06,rQ,r2,r0,rt] [1,wdV,wa5,0x45a0c93846c6c6af14c44a197569efaefc0b758e0,w2j,0x12e9a9c207cb78d559a30cf94eb57ba88f5faaf20,wk,wx,wa0,wr,w0R,wf,wd,wg,0x221a138dbb3c202c880bea7e0dc55bac072f93dc0,we,-0x33a4b0cfd6dfd2cce48072379496524de12d0274b],_c [r3r,rjG,rP,r6,r1,rl,r8,r0A,r74,rc,rg,rs,r06,rQ,r3,r0,rt] [1,w2k,wr,w2i,wk,wx,0xd4296f854152e2eaa5fdbc45c9b8bdd18f354460,wel,w2k,wdS,wdU,wf,wd,wg,0x170853500e243c0bef326c9ec7a07e953f345ed20,we,wP],_c [r3r,r7k,re,rP,r1,rl,r3,r6,r7,rc,rg,rs,r06,rQ,r0A,r0,rt] [1,w4O,wE,wr,wk,wx,we4,w0K,wa4,w2j,w0R,wf,wd,wg,w4P,we,wP],_c [r3r,r7l,re,r0A,r6,r7,r1,rl,r3,rP,r8,rs,r06,rQ,rc,r0,rt] [1,w3D,wE,w4Q,w8d,0x432fb1a85503cfdfbaac635883502443095fab150,wk,wx,0x3599edf385cc05cc3fbc6d981b98e52d3c8b901a8,wr,w3E,wf,wd,wg,w0l,we,wP],_c [r3r,r9,r3,r6,r1,rl,rc,r6y,r8,r7,rs,r06,rQ,r26,r0,rt] [1,wr,0x8c229d1565abbc82e77328fffa100ad614b13f100,w5X,wk,wx,w0H,w0c,wa3,0x7d53d4b18862c23e23ca9f98f82af92aa282a7340,wf,wd,wg,wE,we,wP],_c [r3r,r7J,r7,r8,r3,r1,rl,r6,r0A,r4,r9,rs,r06,rQ,re,r0,rt] [1,w0c,w8B,w0R,w8A,wk,wx,w5X,wE,w0H,w0l,wf,wd,wg,wE,we,wP],_c [r3r,r6W,r3,r8,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [1,w0c,w38,w0l,wk,wx,w0l,w0K,wr,w5Y,wf,wd,wg,wE,we,wP],_c [r3r,r0A,r74,r6,r3,r1,rl,rc,re,r4,r9,rs,r06,rQ,r8,r0,rt] [1,wE,w0c,w0K,0xdf598bdf595e17d48cdda85fe917bf8a92a720c0,wk,wx,wa6,wE,wa7,wa8,wf,wd,wg,w5W,we,wP],_c [r3r,r3K,r6N,r3,r6,r1,rl,rc,rP,r7,rs,r06,rQ,r8,r0,rt] [1,w2k,w2k,0x1eeb1b86486823679fc1005a24f35ea5c572c02b8,w0K,wk,wx,w0l,wr,w5Y,wf,wd,wg,wab,we,wP],_c [r3r,r6q,r8,r3,r6,r1,rl,rc,r3K,rP,r7,rs,r06,rQ,r26,r0,rt] [13,wA,0x2aa4db160c92979538f252dfdfa25e9ad02ce44378,0x19f8c7dacd21f54191663dfb90df25255e7e2a55e8,0x38f36b43cfdcc5343279024b0d1c082f5db4640ba0,wem,wen,0x2ce989ba92b62e38e28b776611e61f41f5af5f74f8,w0c,weo,0xb1d025cba13a6fa3fb4d4abd1f3db9d7e0381cc50,wep,weq,wer,0xc79c088e1c3bc8424ca48e21474a3974e4da59040,wes,wet],_c [r3r,r7k,r6,r3,re,r1,rl,rc,r0A,r4,r9,rs,r06,rQ,r8,r0,rt] [1,w4O,w0K,w37,wE,wk,wx,wa6,w4P,wa7,wa8,wf,wd,wg,w5W,we,wP],_c [r3r,r6r,r3,r3K,r8,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [7,w2k,0xef1c9319383cda39fe426fb4f94d1d0fdd3c111f8,w0c,0x15ea4cbff03e823fe4146a89613828cb23b490d268,wac,0x16f3ec6235eb54e35626e4beb21a7a93638f102620,0x182efb64766218e38dad8f0f937be97249370c03e8,0x211bce733b75d15634488b07b3580ef4e4b29327e0,wad,0xadea0cf5db9b20ea348c12ec99f1532f71aecc4f0,wae,weu,waf,we,wag,-0xcfe5e88d0e50aaf494cb9e81c2ee538ae20446c35],_c [r3r,r7l,r3,r0A,r6,r1,rl,rc,re,r4,r9,rs,r06,rQ,r8,r0,rt] [1,w3D,w37,w4Q,w8d,wk,wx,we6,wE,we7,we8,wf,wd,wg,w8s,we,wP],_c [r3r,r3K,r0j,rk,r6,r1,rl,r2,r4I,ri,r9,rs,r06,rQ,r9T,r0,rt] [1,w0c,0xdb6e60a4686cb076e6abb04c0eea93aaa04e2ba30,0x89c5d1818b6b81730d228d6cfd637c2959f4d8ad0,0x3177108e8082e98fb381ab9085131dd5a6d57e20,wk,wx,0xd25ba6124fde55e840471e3345db910e0a443edd0,0x4869f1c321e2e0b7ef69927fbf51619c9b0cd1c8,0x58948f50800641ececa3188ab619491c324989788,wr,wf,wd,wg,0x3af6fe88c5744d63655205bcb24f25c54dec59c08,we,wP],_c [r3r,r3K,r6,r2,rc,r1,rl,r7I,r6y,r7,r9,rs,r06,rQ,r3,r0,rt] [5,0x1a38d2301bc5916b9be65749f67bcc8bc04c9878,0x2623367e3a9c95e76dc0678ea2ddbcb86e5bdbaf20,0x418e0d78456deb8d05bfda38e8357f5d60bf7d2c0,0xff650f9cb7f1fe2687d13a06a8ed5c87e665da030,w8t,w8u,0x7b82507118467f5902cda2144eb0d9cc8cc2fe520,0x76f2d6f16d20177eca62ca429a745d3da05233e8,0x18d31f852b6ed12c91ed5a235ac1ba00e59ef0dea0,w8v,w8w,w8x,w8y,0x1efd1275323632e75d348430e0ca9082a991fd4268,w8z,waa],_c [r3r,r6W,r7I,rP,r8,r1,rl,r3,rc,r7,rs,r06,rQ,r6,r0,rt] [1,w0c,wE,wr,w3E,wk,wx,w38,w0l,w5Y,wf,wd,wg,w0K,we,wP],_c [r3r,r3K,r6N,r3,r8,r1,rl,rc,r6,r7,r9,rs,r06,rQ,r0,rt] [1,w2k,w2k,0x1ab880f332b8508bc78a06ca28d46a30c1352f650,0x2953f654857356a2186840efbb1c2965a41540680,wk,wx,w0H,w0K,0x107315d861b6838e5713c66f8b76d9d39a0b8dec0,wr,wf,wd,wg,we,wP],_c [r3r,r6q,r7I,r7,rc,r2,r1,rl,r3K,rP,rg,rs,r06,rQ,r6,r0,rt] [29,wek,0x4ada83354a966b18dcbdb54c7abbd58bd5d1e16180,0x171de2326d454e60e006eae3a6ca93d2ddd6c65d40,0xb3f69177afec8277e8a97d3701a0ecf7319f7c8770,0x575443be2c5a279d0187fe2e8f307923241f86f1c0,0x3fe7213419a0a08106359e7728f6413a8ffea37ba4,0x5f171c724d1816894057fccce1db69872ebe677960,wel,0x79bb82a974eae2e77e3a454f8f81b1417af9667c8,0x9f8c6daef8ac36b6f247347f3d3f2716e00927c9f0,0x18608e9ef488bbfbeda90f20f365d89fe08ca50489,0x63b691d7a556961a1c5ce5dd7570dae482b6a1226,0x2099cb3579a4a40a5f637e9972feb44a485dcd84c,0x2e6ec471930f6bf7341a41dee7d6b621d712d8c4a0,0xa4737597fd14295987ded8013c300f561f73e384c0,-0x35d4ac36cf2299fac1f4b90abde6da33f5f3649bb7],_c [r3r,r6r,r7I,r2,r3,r68,r1,rl,r8,rc,r9,rs,r06,rQ,r6,r0,rt] [1,w3D,0x1a5f001061f7f6e47853076957d97222f919a0820,we5,0x1d14cfb173d8786b08cace04a2ffd5a84de5a7560,0xa2941d77e21dd42af5d5301be3d0d87f5342bff0,wk,wx,0xd053f58d634c4421c41c9bc6ac116a482cd3add0,w0H,wr,wf,wd,wg,0x4373baad7b9fc14702d2c8478b0dd9d83db6f71c0,we,wP],_c [r3r,ru,r9,r3,r1,rl,r6y,r8,r4,r6,rs,r06,rQ,r26,r0,rt] [1,0xb95b4063900fb175d21ddcb271936e089935b330,w0l,0x4d78b2bca17a5b63d58dd9337dfa8e40c36feb760,wk,wx,w0c,w2j,w0H,0x88ad662437ecdc6c045f5e7a722824c63178c90f0,wf,wd,wg,wE,we,wP],_c [r3r,r0A,r7J,r8,r7,r3,r1,rl,re,r6,r4,r9,rs,r06,rQ,r0,rt] [1,wE,w0c,w0R,w8B,w8A,wk,wx,wE,w5X,w0H,w0l,wf,wd,wg,we,wP],_c [r3r,r26,r6W,r8,r6,r1,rl,rc,rP,r7,rs,r06,rQ,r3,r0,rt] [1,wE,w0c,w0l,w0K,wk,wx,w0l,wr,w5Y,wf,wd,wg,w38,we,wP],_c [r3r,re,r74,r8,r0A,r6,r1,rl,rc,rP,r7,rs,r06,rQ,r3,r0,rt] [1,wE,w0c,w3E,wE,w0K,wk,wx,w0l,wr,w8C,wf,wd,wg,w38,we,wP],_c [r3r,r5d,r6q,r3,r8,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [25,w0c,0x7422edb46d848721eb6db47073f354a11a18a380,0x349022764ca571c4c79cb50877fb4d1c6ad7f340c8,0x5419f7c2453ac23fe2ae238cdc76ca3a291d8b2598,0x3716b2b153e2bf54bebb76f3f72c9081eee457f7d4,0x51f970cc776d0a99a16655847c156ca0acb5cbf5e0,0x565ea666cb5e58e38c4748130eba8ae14ea0065718,0x6d2c022e04f1da37820c39de252b7bf29abcfc3620,0x68f1185d1e2b97781d5e5f0f9f05df6d6a0323628,0x14ac80098b55eb601ef18dbeabac6b0f21de98a110,0x1503ca65b85290666bc6b4c4214624ad22ae35fb15,0x55f5a9dd3641d0d8b758e9784ac2646cb74dfdaae,0x1c1aa65a3cba11d3f9f4aaee36fee20b123f3595c,0x1b382fb649ab0fabf32db64a5b2d07d5c21dc65200,w5V,-0x2e67e3e8a0e8dd044eed73618939c4ef002a18f02b],_c [r3r,r5d,r6r,r7,r9,r1,rl,r3,r6,rc,r8,rs,r06,rQ,r26,r0,rt] [13,w0c,w0c,0xd5d81bfcf644ae3a6c0113aa15090fbed29634fc0,weo,wem,wen,0x1b19078c57ca473644ebdc42f88d7fd496111b17a0,0x3d7cc88cdc23f27b85ab4b5771a3897da8b95a6ea0,0x29806c23111752e642decca1150cf8a2e23d59d3b0,0x2e0df8ad8e3172e7d89efda4dc7b8539e39ee9e4c0,wep,weq,wer,0xd9c17db24d587d5f996db252d9683eae10ee32900,wes,wet],_c [r3r,r6W,r8,r3,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [1,w0c,w0l,w38,wk,wx,w0l,w0K,wr,w5Y,wf,wd,wg,wE,we,wP]]
theorem Q8:ucx.ucv 16 C64=true:=by decide +kernel
abbrev C65:List FQ.C:=[_c [r3r,r74,r8,r0A,r3,r1,rl,rc,r6,rP,r7,rs,r06,rQ,re,r0,rt] [1,w0c,w3E,wE,w38,wk,wx,w0l,w0K,wr,w8C,wf,wd,wg,wE,we,wP],_c [r3r,r4A,r6q,r3,r8,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [19,w0c,wej,0x274475288ce3b3832c817982046d3920e4ab0ecb58,wev,0x29de0ced2b45ed9253843baf2c7e076cfd3ce6b21c,0x3e4cef53b6ec78b232fbda97e36c7146e9a8e2b0a0,wev,0x530fb6b8ea674fb5da429e149923c210fc38b020e0,0x4fc178ea9c0ca6510c1485afb64c24af5091bebb8,0xfe4c13322b4c92d2f5331353ed023564ff10d36b0,0xff8a40fde014f0628f32d38e61696c105e08f6ce7,0x41544de58fa2a8f69fd2eee08abcb2b906310877a,0x155bef11615a368261ce6d6d5cff26ac411151af4,0x158c7b1afa521712cb2edafadd83a633e457925640,0x6bbe6786e39a735df7ea46e653923f0375b5dbaf40,-0x2344b7735b924192a2628ae3ba3625078f7c276ed9],_c [r3r,r4A,r6r,r3,r8,r1,rl,rc,r6,rP,r7,rs,r06,rQ,r26,r0,rt] [5,w2k,0xae34648ea446cab2e1248ea8adecfef1a724f54,0xb5cfb955b3b3c0b211f2b80d13ede1129d5b872b8,wew,w8t,w8u,wew,wa9,w8v,0x7c3976f8c16ece5e25889fcd9287cdb42ca16d5d0,w8w,w8x,w8y,we,w8z,waa],_c [r3r,r1e,ru,rk,r7V,r8M,r1,rl,r6,re,rc,rb,rs,r06,r5T,r0,r4m] [1,0xcce0913d3bdd9b7d923156924c3347fed6910ca,0x616bfee3008d50f52002a853fd1bd474aa5eb949e,0x565ddb59b7106a59d43701b5ca88cd3f3ba917a2c,wex,wex,wk,wx,0x24397bbd8f1aa51c57bcb50789b74bd3d830442e,0x1a02ae94841dba8f132eb509868bacacca34dfeb0,0x3c14144d10476a887e679398bee46dd9c4f2ef794,0xf02730aa7ecf3b7ed7da68dbb05da4adfe008688,wf,wd,wg,0x4bb8d6aa4da295da92700e6a1f903fd2fc8337538,-0x16035d34c391fd9c9453931491065244b80d238cb],_c [r3r,rr,r0n,rk,r1,rl,rb,r0b,r5,r2,r4I,rs,rS,r1T,r7U,r0,r6X] [85,0x1ced96ff8a098c94e9e4445d8a1fbf4d6ddf214fc50,0x1f25a536f57efcd41536fa5dfeaadc3f73814084a30,0x3064d6aa18a733489a6baa12ba5aab8e243b9b98540,0xbb4d2c5aea02f0eceee3c7a3e1fdeb535f6ec4b104,0x116b67f83fc72bda3f18f22c272af3e224b36e8aa60,0x39c3da1bd338a3e2092bb4ba58f9ec56bb63372e98,0x1dc1ccd693a98297539d2619de5e8e276006f65fbe0,0xed5180ed4b692dfe9430f3443e5520c8080f6aeb0,0x25ec29140e409472c310ce0543e7f2ee78bbbe30290,0x163d86061d57a3cc199d444204c4e18137a4a24e50,0x477349c03f7f1e29080a00347121afe642b6b788e1,0x124434189b8795fada294b365cafb5571a26f91ab6,0x5f8dcf32ce78a303eb7311f6bafc33bf3e0a1c96c,0x472b4679f77ed8f3852a740675a93803e54207610,0x1a83f1d758551e6f83e731caa60437e67e76c0b6828,0x77d7832351d9aa3b4f826df8e06e14ab56699d5301],_c [r3r,r3,r0n,r0b,r1,rl,rb,rjg,r9,rk,r7U,rs,r06,r1T,r63,rr,r6X] [1,0xb6cecada5a8624b42359bd5062d38b6c8d5bc8e0,w0R,wah,wk,wx,we,wE,w8c,0x8f3774a6008db7c8a42bb1e242d2e420e72e00570,wA,wf,wd,wg,0xf2159ea5d35caf7d354378c0b2f36f0d07b9c75c0,0x5dd86d5a0d1296d4cb00c2af7d415af9239bdeaf0,w36],_c [r5p,rd,r6Y,rf,r2,re,r1,rl,r1c,r5,ri,r9,rS,r23,rdj,r0,r0H] [1,w0J,wey,w0Z,w3F,w2C,wk,w0I,w2B,wA,w0r,wr,wf,wd,wg,we,w5Z],_c [r5p,rd,rf9,re,r2,r1,rl,rf,r2i,r5,ri,r9,rS,r23,rdj,r0,r0H] [1,w0J,w2B,w2C,w3F,wk,w0I,w0Z,0x357a9247c42694c4c8817b6707b420ba491f9b161,wA,w0r,wr,wf,wd,wg,we,w5Z],_c [r5p,rd,rt,re,r2,r1,rl,rf,r1c,r5,ri,r9,rS,rF,r6I,r0,r0H] [1,w0J,wai,w2C,w3F,wk,w0I,w0Z,w2B,wA,w0r,wr,wf,wd,wg,we,w5Z],_c [r5p,rd,rt,re,r2,r33,rf,rl,r08,r5,ri,r9,rS,r23,r6I,r0,r4M] [1,w0J,wai,w2C,waj,w2B,w0Z,w0I,wk,wA,w0r,wr,wf,wd,wg,we,wez],_c [r5p,r5,rd,rf,rj,r7m,r33,rl,r08,r2,ri,r9,rh,r23,r9Z,r0,raS] [1,wA,w0J,weA,0x106bbdcde8743ef0f0052fae4e53c47e33705a90,wez,w2l,w0I,wk,waj,w0r,wr,wf,wd,wg,we,wey],_c [r5p,rao,rq,rwX,rd,r08,r0Q,rlY,raR,r5,r0d,r9,rf,ra,r7,r0,r7n] [1,wf,-0xb00fe131ae23399a487c7082d75848636f06d0b4c,wd,0xa93b8c30d93bd77bdff709d2018c4548755687260,wk,w2l,0x1d45049414171eda00b1aba59d8179389ad6e8a780,0x117c92dfc1afc4942f9ebe0f4a3c2b99c0d2d99810,wA,w0r,wr,0x12f57c46320ad5af8b341d66b50abe5f394043e060,0x74c4dd99828fa7bd64306cb06a7451ae6d3419180,0x2e736132677fc6a4ac3f1892196c8bbfb5e947b980,we,wg],_c [r5p,rd,rq,rwX,r0Q,rl,r2,rf,r5,ri,r9,r08,rao,raR,r0w,r0,r7n] [1,w0J,w2m,wd,w2l,w0I,0x110dfa0af430af6f2bd39557907d182dc51ae47400,weB,wA,w0r,wr,wk,wf,w2B,-0x40d8b05ecbf4aa4f704be1392def517f778d859e0,we,wg],_c [r5p,r2z,rq,r3,rr,r0Q,rl,r2,r5,r1n,r9,rfq,r08,rop,r8,r0,r7n] [1,w2i,wak,w0Z,w8b,w2l,wx,0x3d6d9ff43ee7fce1274ed4cb9b5774474999e5fd0,wA,w0H,wr,wd,wk,wf,0x3b796b78b6900bbf653165214d3a2e9ed02919f40,we,wg],_c [r5p,r0j,rf,r2,r0Q,rl,rd,r5,ri,r9,rfq,r08,rop,rq,rj,r0,r7n] [1,w2B,weA,waj,w2l,w0I,w0J,wA,w0r,wr,wd,wk,wf,w2m,w2C,we,wg],_c [r5p,r08,r8O,r5,r2,r0Q,rl,rr,r3,rU,r9,rS,rF,r0N,rd,r0,r5k] [1,wk,w2B,wA,wa2,w2l,w0I,w8a,weB,w0r,wr,wf,wd,wg,w0J,we,wai]]
theorem Qu:ucx.ucv 16 C65=true:=by decide +kernel
abbrev C66:List FQ.C:=[_c [r5p,rd,r2i,rf,r3,r2,r1,rl,r01,r9X,r5,rP,rg,rS,r23,rdj,r0,r0H] [1,w4R,0x4019ab86cbfca58ee8d18223858508e38d7d68c1,w60,w61,w62,wk,w4S,w2D,w2D,wA,wr,w63,wf,wd,wg,we,w64],_c [r5p,r2i,rrx,rf,rd,r2,r1,rl,r3,r01,r5,rP,rg,rS,r23,rdj,r0,r0H] [1,w36,w2D,w60,w4R,w62,wk,w4S,w61,w2D,wA,wr,w63,wf,wd,wg,we,w64],_c [r5p,rd,rt,rf,r3,r2,r1,rl,r01,r9X,r5,rP,rg,rS,rF,r6I,r0,r0H] [1,w4R,wal,w60,w61,w62,wk,w4S,w2D,w2D,wA,wr,w63,wf,wd,wg,we,w64],_c [r5p,r1q,r20,rf,rj,r7m,r33,rl,r01,r08,r2,ri,r9,rS,r23,r9Z,r0,r9G] [1,w8E,wA,wam,wan,wao,w2l,wx,wA,wk,wap,waq,wr,wf,wd,wg,we,0x162f36943c5274d76a1dec7ab4d562d42549d14d7],_c [r5p,r1q,r20,rf,r01,rj,r7m,r33,rl,r9,r08,ri,r2,rS,r23,r3E,r0,rgu] [1,w8E,wA,wam,wA,wan,wao,w2l,wx,wr,wk,waq,wap,wf,wd,wg,we,w8F],_c [r5p,r1q,r20,rf,r01,rj,r7m,r33,rl,ri,r08,r2,r9,rS,r23,r6I,r0,r52] [1,w8E,wA,wam,wA,wan,wao,w2l,wx,waq,wk,wap,wr,wf,wd,wg,we,w8F],_c [r5p,rd,rq,re,r2,r4b,r1,rl,rf,r5,ri,r9,rrc,r3X,rgA,r8P,r0,r0H] [1,w0J,w2m,w2C,w3F,w8G,wk,w0I,w0Z,wA,w0r,wr,0x3064248e3c67ceb0c8e812a2bab3f46c1cdff986b,wd,wg,wf,we,w5Z],_c [r5p,rd,rq,re,r2,r4b,r1,rl,rf,r5,ri,r9,rgB,rrd,r0H,rev,r0,rao] [1,w0J,w2m,w2C,w3F,w8G,wk,w0I,w0Z,wA,w0r,wr,wg,0x3a66fb74917b4bb677307cfcb8872699217f8ccea,w5Z,wd,we,wf],_c [r5p,rd,rq,rj,r8P,rgw,r1,rl,roq,r5,r4,r9,r0H,r4b,rev,re,r0,r7n] [1,w0J,w2m,0xa2f25ba82d450cef5c3b6a9fd08c0800b9f2a2920,wf,0x8a3463973a1dacb2fa6fc394aec2f0fa4a6a74345,wk,w0I,0xba80f20f32f61ea5159160167d75345840c947170,wA,w0H,w0l,0x2073d93a4597abe75cfb3de442dba28e2f3cbab89c,0x9b17ae7ac6bb8c595b3a2c2141ed5e6334be59380,wd,w8a,we,wg],_c [r5p,rq,rf,r8P,rgw,r1,r7,rd,re,r5,rCo,r0H,r4b,rev,r0d,r9,r0,r7n] [1,-0x3b4b03982b9391dce44c03d26ce3f6b501d2b79cc,w0Z,wf,0x409edd4dbf98711c6a135195897cc68de5a8db30d,wk,0x58d854567e7b75a29c5a0492e6e8e82402214c590,wx,0x5c7ee5922bb9f39063160f279db42c7e658acea20,wA,0x7601b074b9c2f667de89744898ba9e7e65d23f300,0xe0e77a7e6f65d01b8e42164798a17f3160c5477bc,0x518228314c3650c2caddba221ca733f6cffcc0348,wd,w0r,wr,we,wg],_c [r5p,ror,rq,r3,rr,rgw,r1,rl,r2,r5,r4,r9,r0H,r4b,rev,r8P,r0,r7n] [1,w2i,wak,w0Z,w8b,0x266386021442593d2c300304bdf0ccc0e197a429d,wk,wx,0x29568fccd29989f556e7d2c67aaa81f82c05d7030,wA,w0H,w0l,0x77fa1d4fc20d709e96b4dc046a7197fd50806b5fc,w0l,wd,wf,we,wg],_c [r5p,rd,rq,re,r4b,r0Q,rl,r2,rf,r5,ri,r9,rfq,r08,rbh,rrI,r0,r7n] [1,w0J,w2m,w2C,w8G,w2l,w0I,w3F,w0Z,wA,w0r,wr,wd,wk,wf,w8G,we,wg],_c [r5p,r5W,r16,r9,r7,r2P,rd,r1,ra,r01,r0H,rf,r5,rh,r23,rjN,r0,r4m] [3,0x11dcc23d35864a3d439a0ab3af93bd42cd39539640,-0x117c92dfc1afc4942f9ebe0f4a3c2b99c0d2d99810,w4T,0x1754a6433c1700a1adfe858b6f3ffac174eda310f0,0xb1a0c157049b7d339064fcf1f9ca2e327dd1a8b30,0xe3e9769670b73d30a5f93c8160e2163d52d5fbf10,w4U,0x46856ad06cb2adf532a5651c9b9a3b6f3a6eb1c70,w0r,0x1002ee923f19e39b71c394b26b993813a7cd206ff4,0x46abc335111335212c01e06406bb85069483ed8f0,w4V,w4W,w4X,w1S,w4Y,0x4f4bb70da0fce262d500c6e6eeae1b8ea836fe91f],_c [r5p,r0H,r5,rP,r01,rep,r1,ra,r69,req,r83,r16,rg,rS,r23,r2j,r0,r7] [1,0x7ea2735dca929ca19c2b5216dadf958f6da733d7c,wA,wr,0x3ecb14c66b417ce9e18740692d6f38a3336aa0bc0,0x8860ea570ee89a9103c4bc6f4412f64b7d875680,wk,0x31b6c1805ed6e5fefa8b0663c2e48158dddd3da80,0xdfdaff1659686b2de40766e15e8cd620e6e95cb5,0x4aa54e72e0729c94747ec73959e766d0f9d67a600,0x3316b80bdac18adebb28d1c2acfe3a7972ffd5db0,-0x71e1ccd2460307c89cb0122bda6d731ca66a76970,0x4dd39c88000404f68aa0ea18e61735960268cfd90,wf,wd,wg,we,0x1e1612f5c8a759c75efe12e22153e36ef4a019220],_c [r5p,rdN,ri,r01,r2,r08,r16,rl,r69,r5,r0Q,r9,rS,r23,r2j,rd,r0,rf] [7,0x21d897a727dbf82d234b96316471a2385c72453590,0x837cc52e710b97a0f00551100861f267b789e3140,0xc28a111c63ddfeee50e3a3ab89cdf47e66a890da0,0x5b0309233419c18771a7e2dbef52f5989f6e54b6e0,wac,-0xc28a111c63ddfeee50e3a3ab89cdf47e66a890da0,0xd2809606e57ce9f8419f8370366ecafccb5d0dd20,-0x2809c8179eb8508eae43ce94e7fbfddf6af59a75,weC,0x4807d368e1a785d8d94e26157033f776ae0ead3d0,wad,wae,weu,waf,0x9cbe301c7938643d20cec87aeb38de396d93f4900,wag,0x2c26f9743a596feca46131955017a59ea7702d2fc0],_c [r5p,r01,r16,rl,rd,r3,r2,r1,rf,r5,r0H,rP,rg,rh,r3X,r1i,r0,r86] [1,w2D,weD,w4S,w4R,w61,w62,wk,w60,wA,w64,wr,w63,wf,wd,wg,we,wal],_c [r5p,r2,r16,r5,rU,r08,r0Q,rl,rr,ros,rcz,r5k,r9,rS,rF,r0N,r0,r83] [1,wdT,-0x13b12da8a520cc69ca65318e16469e27d94a857d0,wA,w0r,wk,0x1a7d10ea603a556aea81d117e6475177a82f804d0,0xd1453460c6a96eae6fc3a056a8ab74a558d63140,0x9e4b2b5d791d1cf64597ae5966f9c67aa59fc9120,0x2b3fc40faad1de1f83bb2704c32fca7f60212a020,0x861c38324771837cd34acc994f1fa0ab1eadb6e00,-0x1b515403539d8879a2159ac357300c6be6c1263b,wr,wf,wd,wg,we,0x13b12da8a520cc69ca65318e16469e27d94a857d0],_c [r5p,r16,r2,rd,r9c,rr,r1,rl,r5,r0H,r0I,r0d,rS,rF,r0N,r3,r0,r5k] [1,weD,0x4c29a7d28b7220c3890c04918526fdea91dc72d80,w4R,w2D,0x559ace74fbd098ab9f8b29e290a04e57a6c8f1fa0,wk,w4S,wA,w64,wr,w3B,wf,wd,wg,w0Z,we,wal],_c [r5p,r16,r20,r0w,ri,r08,r2,r0Q,rl,r8O,rf,r9,rS,rF,r0N,r0r,r0,r5k] [1,w8E,wA,-0x9a3065784c942b4439ba00ac5e361523c18a09e80,w0r,wk,0x1487a36248e1546a5d429f457a0df0523ef8d031a0,0xe7be55259122853f197341c0c2e585df93811bdb0,wx,0x105e82cfe9ab677e376ae2e2143c901d7ad508e7f0,0x12117dad343d3add23f5f913b7451c8d43cf7f8200,wr,wf,wd,wg,0x4f4e5d074fe727473db81922d468e167138d832e0,we,-0x12cfdaefcea2872e9e0acdba47d58524bcb2df5a3],_c [r5p,r20,r7,r4f,rf,r16,r0Q,rl,rj,r08,rH,r01,r9,rS,r23,r8v,r0,r52] [1,wA,weE,weF,weG,weH,weI,wx,weJ,wk,weK,weL,wr,wf,wd,wg,we,w8F],_c [r5p,r8u,r20,rf,r4f,r7,r16,r0Q,rl,rj,r08,rH,r01,r9,rS,r23,r6I,r0] [1,w8F,wA,weG,weF,weE,weH,weI,wx,weJ,wk,weK,weL,wr,wf,wd,wg,we],_c [r5p,r01,r16,r3,r0f,rH,r4f,rl,r2,rd,r5,rP,rg,rS,r23,r1i,r0,r4Y] [1,war,was,wat,weM,wau,wav,waw,wax,way,wA,wr,waz,wf,wd,wg,we,-0x2b31032dceb9f0fbd5e52636e96896c979193fb00],_c [r5p,r01,r1Y,r3,rH,r4f,r16,rl,r2,rd,r5,rP,rg,rS,r23,r1i,r0,r5C] [1,war,w8H,wat,wau,wav,was,waw,wax,way,wA,wr,waz,wf,wd,wg,we,-0x1f706fd4c7121a16214246dd51b1007df7a0db004],_c [r5p,r01,r16,r3,rH,rbi,r4f,rl,r2,rd,r5,rP,rg,rS,r23,r1i,r0,rer] [1,war,was,wat,wau,wk,wav,waw,wax,way,wA,wr,waz,wf,wd,wg,we,0x7ef4922b7c26c4ab7fc882a2241d3e6f4b011a0c]]
theorem Qn:ucx.ucv 17 C66=true:=by decide +kernel
abbrev C67:List FQ.C:=[_c [r5p,rq,rx,rd,r2,r6P,r1,rl,rf,r01,r5,rP,rg,raV,r8,rgA,r61,r0,r0H] [3,w65,w66,w67,w8I,w68,w4U,w69,w6a,w6b,w4V,w4T,w6c,w4X,w8J,w1S,w4W,w4Y,w8K],_c [r5p,rq,rx,rd,r2,r6P,r1,rl,rf,r01,r5,rP,rg,rgB,r61,r0H,raV,r0,r8] [3,w65,w66,w67,w8I,w68,w4U,w69,w6a,w6b,w4V,w4T,w6c,w1S,w4W,w8K,w4X,w4Y,w8J],_c [r5p,rq,rx,rd,r2,r8,r1,rl,rf,r01,r5,rP,rg,r0H,r6P,raV,r61,r0,r7n] [3,w65,w66,w67,w8I,w8J,w4U,w69,w6a,w6b,w4V,w4T,w6c,w8K,w68,w4X,w4W,w4Y,w1S],_c [r5p,r3n,rq,rj,roq,re,rdh,r1,rl,rCp,r61,r0I,r01,r0H,rT,raV,rb,r0d,r7n] [1,wA,weN,0x1d1572a3ce108fbca877528ed5ffe9e1eaf45b9dc0,0x1fb0b35c817d6c29d8d9442959f05cfaf623037ed0,0xdaea6cdbdc839980226350602df639e0deb6057a0,0xff9e369dbdf450515967dbec6937aa263a880d085,wk,wx,wah,wf,0x506986917d8ecb8a1ab6f7f9c836a3febd5dbc128,wE,0x3dce4dfbe68d54cef4b943fa3178d0d92b4420ed9c,0x1108181814a922ff7ba324478fc62178f24dbf20c0,wd,we,weO,wg],_c [r5p,r14,rq,rr,rb,rf,rdh,r1,rl,r01,r2,r0I,r08,rT,raV,ror,r0d,r61,r7n] [1,wA,weN,0xb1366150a5b5d2ad1c4436b7eeef08502bcb87690,we,0x29b40b8b36cdc6d3061f19a83f073190b2ea7e110,0x2189bb9b208ef02929dbaa199b4c24e896ff111d,0xa102e39501f4c654e545884a0a83116744acd0f0,wx,wE,0x9ba06fe8cdda253d902b7d350229c86d8f3fbb440,w8c,0x19318bd1c6d8384bcf944588267e91cc101e61004,w3E,wd,wah,weO,wf,wg],_c [r5p,rq,rx,rd,r2,r6P,r1,rl,rf,r01,r5,rP,rg,r8,r0H,raV,r61,r0,r7n] [3,w65,w66,w67,w8I,w68,w4U,w69,w6a,w6b,w4V,w4T,w6c,w8J,w8K,w4X,w4W,w4Y,w1S],_c [r5p,rd,rq,r2,r4b,rf,rl,r0f,r5,ri,r9,rgC,r0Z,rev,r8P,r1n,rT,r0,r4M] [1,w0J,w2m,weP,weQ,w0Z,w0I,weM,wA,weR,wr,wg,weS,wd,wf,weT,w1S,we,weU],_c [r5p,rd,r1Y,re,r2,r4b,rq,rl,rf,r5,ri,r9,rgC,rrI,rev,r8P,rT,r0,r5C] [1,w0J,w8H,w2C,w3F,0x3a77d9cebf908f5e045e5d559632e687abc2c3b94,w2m,w0I,w0Z,wA,w0r,wr,wg,0x29948eeb32f2afb7a393f4c90308791ec16edeb59,wd,wf,w1S,we,waA],_c [r5p,r2z,r2v,r3,rr,r1Y,rev,rl,r8,r2,r5,r9,rgG,rq,r1n,rgC,rT,r0,r5C] [1,w2i,wf,w0Z,w8b,w8H,wd,wx,0x34bab42fdb30306dcd0b27a0733a733ffefb360d8,0x36aee8ab6388218f8f28974ac157b8e8786c02168,wA,wr,wd,wak,w0H,wg,w1S,we,waA],_c [r5p,rd,r2v,ri,r1Y,rev,rl,r2,rf,r5,r0w,r9,rgG,rq,r0Z,rgC,rT,r0,r5C] [1,w0J,wf,w0r,w8H,wd,w0I,0x8e727e800d2a219384301fcc276c3f0f57ccf8008,w0Z,wA,-0xaf09acb36fb5edb9e0e25e638055632ffde5292a0,wr,wd,w2m,0x74efb39d7f211ebc08bcbaab2c65cd0f578587728,wg,w1S,we,waA],_c [r5p,rd,rq,r2,rbi,r4b,rl,rf,r5,ri,r9,rgC,r0Z,rev,r8P,r1n,rT,r0,r08] [1,w0J,w2m,weP,weU,weQ,w0I,w0Z,wA,weR,wr,wg,weS,wd,wf,weT,w1S,we,0x14168c26d83c3db2e9beb50cd952244893825d7a8]]
theorem Qw:ucx.ucv 18 C67=true:=by decide +kernel
abbrev C68:List FQ.C:=[_c [r5p,rq,r3,rd,r2,r6P,r01,rl,rf,r08,r5,rP,rg,rlO,r3X,raV,r61,rjL,r0,r4M] [1,0x1d83d97369bee006ea80db8a9560b8f685bb21fd4,w61,w4R,w62,0xf2e013153169e3fa5a8867960c290611d83f7c08,w2D,w4S,w60,wk,wA,wr,w63,wg,0x1b549b239874166bb21e2133267dd07cccfed433,0x1baf04c623defe99e1f1d061843c096260a3b9ab,wf,w1S,we,0x528b7a725bb871050e90f59a5b3ee2bcd612c2570],_c [r5p,r08,rq,r4b,rx,r10,rd,rl,rfr,rf,rP,rg,rCq,r2,r8,r5,rp,r7z,r0,r4M] [3,w4U,w65,0xa1e12ed490fc8fa64395c4146ff990e39c4d5d9c,w66,w68,w67,w69,w4X,w6a,w4T,w6c,w1S,0x12e5b6906501244bdbe739c804b99a175d5203717c,0x2eefc6ef38b05fe522f838597388b6c97aa3ada0,w4V,w6b,w4W,w4Y,0xf8290c57539850c725faa196af7afcb8cea32dea8],_c [r5p,r08,rq,r4b,r3,r10,rd,rl,rfr,rf,rP,rg,rev,r2,r7z,rlO,rp,r5,r0,r4M] [7,wac,0xc0f0a49617fe14fa9076f0308266267f419e83d34,weV,0x254c8f81100f7576ad5ce945c3e5eef364937e1cc,0x7cbdacc198d80f26eabbde5b09196b5c444c9c20b,0x10237bb6a790e78cc3ed2ba65c96b7134fbc1e9c84,0x6d070ab8e5a6d569239b9185583c38013d2f1899c,0x6fcb500031bcb2f217424f112a2ad03a3d7d9714,0x7f998d5017c8068163fcccf8f67a47714b4b01864,wad,0x2d304ac845ddd99614b1c8a51fdb3da0a0cb5d10b4,weV,0x2803dafb7358fdb095dba540d3dacdc7dae9306480,wae,waf,0x1f2f6b30663603c9baaef796c2465ad7111327082c,weC,wag,0x25d24f4441a7f2d8f1814d86ba53603a6a78224940]]
theorem QX:ucx.ucv 19 C68=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psiex169a0n0sbH
end
open ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psiex169a0n0sbH
open ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.GPrice73
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
private theorem a8 {k r w a G i xT H:ℤ}
  (m:(G=H->4*(k-r+w)=H->0<=xT)/\(k-r+w<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w)):
  0<=4*(k-r+w)\/a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem kGN:JRulesB72 .z .skip 32 ⟨0xcc5ae02f6b062b7aeca3470ab3f8e9e5cbff576c0,0x97e431981459fbbc70dca9e91ce0f64bc3dce95e0,-0xed0fe2000da04e9d6f2c7491c0143f1a0ac9df060,0x2e36b0521f28faf1fd4fc9cd02593f6aac455488c,0x67b94cca6cd90fa8b16f7071cc6a71389e26c8cc4,-0x95effd1c8c020a9aaebf3a3ecec3b0a34a6c1d550,0x6d45500d4e7621e688566b0d5cc031af9b0498ec,0,0x2341ba0b16f784b11de89e0cc726c2e284692e0f4,0xad7e938391b31c5068152fb57bacdcfad142c1da0,0x3a1176da36c24390f5b6da3839f9aa508d0c51c0,0x4329a9315afd2dbd836f98ffc1ef475043d90c68,-0x65212646c17372ef9d34d240d9fb50a9df2db9564,0,0xd7310e4f0d8ae5607896973487ecfcaf779bc25d,0x37039fe9bc531505940ff194aab9d9df2da28dde,0x11fc936cf3aa48d995bb4eacefff48fcd87a5fbc⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u1:=h.q.hv.1
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.2
  have u7:=h.limit
  have u9:=hz.hw
  have v3:=h.q.hi
  have v5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t:0<=max (T-2) 0:=le_max_right _ _
  have v6:T-2<=max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,d0,d5⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·exact p15 Qz 0 j re erz ezr n h.bi v3 v5 u2 un l d0 d5 t
  ·rcases h.noGPay with a7|⟨a7,a3⟩|a7
   ·rcases h.ucJ with ⟨o,a4⟩|⟨o,a4⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩
    ·exact p16 Q6 0 a4 u9 ezr az ez n h.bi v6 u3 o av un s x l j
    ·exact p16 Q6 1 u1 h.so u7 u3 n h.b0 a4 v5 o ut s x l a7 t j
    ·rcases h.ucM with m|m|m|m|⟨m,b7⟩|m|m|m;exact vd1 QA 0 m o;exact vd3 QK 0 m a4;exact p16 Q6 2 c0 ezr u1 erz n h.bi u9 u0 ut s x l m t j;exact p16 Q6 3 m erz u3 n h.bi u9 d u0 o ut s x l u7 t j;exact p16 Q6 4 u7 u3 u1 n h.bi ezr erz b7 u2 un s x l d t j;exact p16 Q6 5 m u3 u1 ezr erz n h.bi d b2 o ut s x l t j;exact p16 Q6 6 m u1 ezr u7 n h.bi d erz u2 un s x l u3 t j;exact p16 Q6 7 m u1 ezr u7 n h.bi d erz u2 un s x l u3 t j
    ·rcases h.zero66 with m|m|m|m
     ·exact vd1 QA 0 m o
     ·exact vd3 QK 1 a4 m
     ·rcases h.vCases with y|⟨y,b9,c4,c6,d9,g1⟩
      ·rcases h.ufO o a4 with ⟨b1,alignedPay⟩|⟨⟨b1,b4⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with a9|a9;exact p16 Q6 8 c0 u0 u1 a7 n h.bi ezr erz u2 un s x l a9 t j;exact p16 Q6 9 a9 u9 u7 u0 ut n h.bi u3 o erz s x l d t j;rcases alignedPay with a9|⟨a9,c7⟩;exact p16 Q6 10 c0 erz u1 u0 n h.bi ezr a7 u2 un s x l a9 t j;exact p16 Q6 11 u7 c7 u3 d n h.bi u1 erz ezr ut s x l u0 t j;exact p16 Q6 12 c0 b1 d u0 n h.bi ezr erz o ut s x l t j;rcases alignedPay with a9|a9;exact p16 Q6 13 erz u0 u1 a7 n h.bi ezr c0 u2 un s x l a9 t j;exact p16 Q6 14 a9 d erz u0 n h.bi ezr u7 o ut s x l u3 t j;rcases alignedPay with a9|a9;exact p16 Q6 15 erz u1 c0 u0 n h.bi ezr a7 u2 un s x l a9 t j;exact p16 Q6 16 a9 d u7 u0 n h.bi ezr erz o ut s x l u3 t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact vd7 Q06 0 vr d a7 b2 y u3 vw j
     ·exact p16 Q6 17 c0 m ez a7 n h.bi u3 b2 ezr u2 un s x l t j
    ·exact p16 Q6 18 c0 u1 ez ezr n h.bi erz b2 o ut s x l u0 t j
    ·rcases h.ufO o a4 with ⟨m,alignedPay⟩|⟨⟨m,b7⟩,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q6 19 c0 m u1 y n h.bi u2 ezr a7 un s x l u0 t j;exact p16 Q6 20 u7 y d n h.bi o u0 u1 ut erz s x l u3 t j;rcases alignedPay with y|⟨y,b9⟩;exact p16 Q6 21 c0 y a7 m d n h.bi ezr u2 un s x l u0 t j;exact p16 Q6 22 erz u3 u7 d n h.bi ezr b9 u2 u1 s x l u0 t j;exact p16 Q6 23 c0 m d u9 n h.bi ezr u3 erz u2 un s x l t j;rcases alignedPay with y|y;exact p16 Q6 24 c0 m u1 u0 n h.bi ezr a7 u2 un s x l y t j;exact p16 Q6 25 y u9 d u3 n h.bi ezr u7 erz u2 un s x l t j;rcases alignedPay with y|y;exact p16 Q6 26 c0 m u2 un n h.bi u1 a7 ezr u0 s x l y t j;exact p16 Q6 27 y u9 u3 n h.bi ezr u7 erz u2 un s x l d t j
    ·rcases h.ufO o a4 with ⟨m,alignedPay⟩|⟨⟨m,b7⟩,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q6 28 c0 m u1 y n h.bi un ezr a7 u2 s x l u0 t j;exact p16 Q6 29 u7 y d u1 n h.bi o u0 erz ut s x l u3 t j;rcases alignedPay with y|⟨y,b9⟩;exact p16 Q6 30 c0 b7 u0 re n h.bi ezr a7 u2 un s x l y t j;exact p16 Q6 31 b9 u0 u7 d n h.bi ezr u3 u2 u1 s x l erz t j;exact p16 Q8 0 c0 m d n h.bi ezr u3 erz u2 un s x l u9 t j;rcases alignedPay with y|y;exact p16 Q8 1 c0 m u1 u0 n h.bi ezr a7 u2 un s x l y t j;exact p16 Q8 2 u7 y d n h.bi ezr u3 erz u2 un s x l u9 t j;rcases alignedPay with y|y;exact p16 Q8 3 c0 m u1 u0 n h.bi ezr a7 u2 un s x l y t j;exact p16 Q8 4 u7 y d n h.bi ezr u3 erz u2 un s x l u9 t j
   ·exact p16 Q6 0 a3 u9 ezr az ez n h.bi v6 u3 a7 av un s x l j
   ·rcases h.ucJ with ⟨o,a4⟩|⟨o,a4⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩|⟨o,a4,b2,c0⟩
    ·exact p16 Q8 5 a4 u9 ez az u0 n h.bi v6 u3 ezr erz s x l o j
    ·exact p16 Q8 6 a7 u7 ez ezr u3 n h.bi a4 u2 un s x l v3 t j
    ·rcases h.ucM with m|m|m|m|⟨m,b7⟩|m|m|m;exact vd1 QA 0 m o;exact vd3 QK 1 a4 m;exact p16 Q6 2 c0 ezr u1 erz n h.bi u9 u0 ut s x l m t j;exact p16 Q6 3 m erz u3 n h.bi u9 d u0 o ut s x l u7 t j;exact p16 Q8 7 m u2 erz n h.bi u0 u7 b7 ezr un s x l d t j;exact p16 Q6 5 m u3 u1 ezr erz n h.bi d b2 o ut s x l t j;exact p16 Q8 8 m u3 u2 n h.bi d erz u1 ezr un s x l u7 t j;exact p16 Q8 9 m u3 u7 erz u1 n h.bi d u2 u0 s x l ezr t j
    ·rcases h.zero66 with m|m|m|m
     ·exact vd1 QA 0 m o
     ·exact vd3 QK 1 a4 m
     ·rcases h.vCases with y|⟨y,b9,c4,c6,d9,g1⟩
      ·rcases h.ufO o a4 with ⟨b1,alignedPay⟩|⟨⟨b1,b4⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with a9|a9;exact p16 Q8 10 ut d erz n h.bi ezr b1 u0 u1 s x l a9 t j;exact p16 Q8 11 a9 u1 u0 d n h.bi erz u7 o ut s x l u3 t j;rcases alignedPay with a9|⟨a9,c7⟩;exact p16 Q8 12 b4 d u0 n h.bi ezr erz u2 u1 s x l a9 t j;exact p16 Q8 13 u7 c7 erz d n h.bi ezr u3 o ut s x l u0 t j;exact p16 Q8 14 c0 b1 d erz n h.bi ezr u2 u1 s x l u0 t j;rcases alignedPay with a9|a9;exact p16 Q8 15 b1 u0 d erz n h.bi ezr c0 u2 u1 s x l a9 t j;exact p16 Q8 16 a9 erz d u3 n h.bi ezr u7 o ut s x l u0 t j;rcases alignedPay with a9|a9;exact p16 Q8 17 b1 d c0 u0 n h.bi ezr erz u2 u1 s x l a9 t j;exact p16 Q8 18 a9 d u7 erz n h.bi ezr u3 o ut s x l u0 t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact p16 Q8 19 c0 vr ez erz n h.bi v3 av uv ut s x l b9 t j
     ·rcases h.zero67 with y|y|y|⟨y,b9⟩|y|y|y;exact vd1 QA 0 y o;exact vd3 QK 0 y a4;exact p16 Q8 20 c0 erz v3 ezr n h.bi m y u1 ut s x l d t j;exact p16 Q8 21 b9 m u2 u0 n h.bi d ezr u1 s x l erz t j;exact p16 Q8 22 c0 y d u0 n h.bi ezr erz u1 ut s x l t j;exact p16 Q8 23 y m u1 ezr v3 n h.bi c0 u2 un s x l erz t j;exact p16 Q8 24 y m v3 d b2 n h.bi u0 ezr ut s x l erz t j
    ·exact p16 Q6 18 c0 u1 ez ezr n h.bi erz b2 o ut s x l u0 t j
    ·rcases h.ufO o a4 with ⟨m,alignedPay⟩|⟨⟨m,b7⟩,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q8 25 u9 ut d n h.bi m u0 o erz s x l y t j;exact p16 Q8 26 u7 y u0 u1 d n h.bi u3 erz o ut s x l t j;rcases alignedPay with y|⟨y,b9⟩;exact p16 Q8 27 y b7 u0 erz n h.bi ezr u2 u1 s x l d t j;exact p16 Q8 28 u3 b9 u0 u7 erz n h.bi ezr u2 u1 s x l d t j;exact p16 Q6 23 c0 m d u9 n h.bi ezr u3 erz u2 un s x l t j;rcases alignedPay with y|y;exact p16 Q8 29 c0 m d u0 n h.bi ezr erz u2 u1 s x l y t j;exact p16 Q6 25 y u9 d u3 n h.bi ezr u7 erz u2 un s x l t j;rcases alignedPay with y|y;exact p16 Q8 30 c0 m u1 ut n h.bi d erz ezr u0 s x l y t j;exact p16 Q6 27 y u9 u3 n h.bi ezr u7 erz u2 un s x l d t j
    ·rcases h.ufO o a4 with ⟨m,alignedPay⟩|⟨⟨m,b7⟩,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩|⟨m,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q8 25 u9 ut d n h.bi m u0 o erz s x l y t j;exact p16 Q8 26 u7 y u0 u1 d n h.bi u3 erz o ut s x l t j;rcases alignedPay with y|⟨y,b9⟩;exact p16 Q8 31 b7 u0 d n h.bi ezr erz u2 u1 s x l y t j;exact p16 Qu 0 b9 u0 u7 d n h.bi ezr erz u2 u1 s x l u3 t j;exact p16 Q8 0 c0 m d n h.bi ezr u3 erz u2 un s x l u9 t j;rcases alignedPay with y|y;exact p16 Qu 1 c0 m d u0 n h.bi ezr erz u2 u1 s x l y t j;exact p16 Q8 2 u7 y d n h.bi ezr u3 erz u2 un s x l u9 t j;rcases alignedPay with y|y;exact p16 Qu 2 c0 m d u0 n h.bi ezr erz u2 u1 s x l y t j;exact p16 Q8 4 u7 y d n h.bi ezr u3 erz u2 un s x l u9 t j
  ·exact p16 Qu 3 rb u9 ez az h.pay.floor n h.bi erz u3 ezr v6 s x l t j
  ·exact p15 Qz 1 rb u9 ez ezr n h.bi uv u3 um v6 s x l t j
  ·rcases h.vCases with a7|⟨a7,a3,b8,c2,d3,g5⟩
   ·have jetCostZ:=ums (by decide) j jetCost
    try simp only[urn,ujE] at jetCostZ
    rcases jetCostZ with ⟨o,a4,b2⟩|⟨o,a4,b2⟩|⟨o,a4⟩;rcases h.fix with m|⟨m,b7,c3⟩;exact p15 Qz 2 a7 m kwz ez n h.bi v3 v5 uk ut s a4 l t j;exact p16 Qu 4 a7 kwz ez n h.bi v6 uk v5 v3 av s a4 l c3 t j;rcases h.fix with m|⟨m,b7,c3⟩;obtain y|y:=h.byR74 3;exact vd6 QW 0 u1 kwz ez y j;exact p15 Qz 3 m y a7 n h.bi h.so v3 v5 ut s x l h.q.he.2 t o;rcases h.uCases with y|⟨y,b9,c4,c6,d9⟩;obtain b1|b1:=h.byR74 3;exact vd6 QW 0 u1 kwz ez b1 j;exact p15 Qz 4 y b1 a7 n h.bi m v3 v5 h.so s x l h.q.he.2 t o;exact p16 Qu 5 d kwz uk n h.bi v6 c4 ut ez c3 s x l y a7 j;exact p15 Qz 5 h.q.he.2 kwz ut n h.bi v3 uk v5 a7 s x l um t o
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a7
    have jetCostZ:=ums (by decide) j jetCost
    try simp only[urn,ujE] at jetCostZ
    rcases jetCostZ with ⟨o,a4,b2⟩|⟨o,a4,b2⟩|⟨o,a4⟩;exact p15 Qz 6 kz ez v3 n h.bi kwz v5 uv ut s a4 l a7 t j;rcases h.neg hz with m|⟨m,b7⟩;exact p15 Qz 7 h.so ez v3 n h.b0 v5 uv ut m s x l a7 t j;exact p15 Qz 8 kz ez b7 v3 n h.bi v5 uv ut a7 s x l t j;exact p15 Qz 9 ut ez kwz v3 n h.bi kz v5 uv s x l a7 t o
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.hL
  have y:=h.q.hX
  have o:=h.pay.pos
  have u0:=h.q.hc
  have u1:=h.q.hv.2
  have u2:=h.q.he.2
  have u3:=h.pay.pole.1
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,aj,lf⟩:=h.outside hg hw hf
  have n:0<=max (T-2) 0:=le_max_right _ _
  have u6:T-2<=max (T-2) 0:=le_max_left _ _
  simp only[urn,ujE] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,m⟩|⟨j,m⟩|⟨j,m,d⟩|⟨j,m,d⟩|⟨j,m⟩;rcases a8 more with l|l|l;rcases hf with x|x;exact p16 Qu 6 h.so l ie s u1 u0 h.bi x o uv ut t y m n hg;exact p17 Qn 0 h.so j ie h.q.he.1 s u0 h.bi av x o u3 un t y m n hg;exact p17 Qn 1 j l ie h.so s u0 h.bi h.q.he.1 av o u3 un t y m n hg;exact p16 Qu 7 h.so l u1 s u0 h.bi ie j o uv ut t y m n hg;rcases h.far1 hg more j with l|l;rcases hf with x|x;exact p16 Qu 8 h.so j u1 s u0 h.bi ie x o uv ut t l m n hg;exact p17 Qn 2 h.so j ie h.q.he.1 s u0 h.bi av x o u3 un t l m n hg;exact p16 Qu 9 h.so j u1 s gr ie h.bi cm o uv ut t y m n l;rcases id hp with l|⟨l,a3⟩|l;exact vd3 QK 2 l j;exact p16 Qu 10 o h.so ie u2 aj gr h.bi cm s uv ut a3 y d n j;exact p17 Qn 3 hw u5 ie u2 aj gr h.bi av cm s uv ut t y d n l;exact p17 Qn 4 hw u5 ie av u2 aj gr h.bi ut cm uv s t y d n j;exact p17 Qn 5 hw u5 ie av u2 aj gr h.bi uv cm s ut t y m n j
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have s:=h.q.hi
  have u0:=h.q.hc
  have u4:=h.q.hr
  have u5:=h.pay.pole.1
  have u6:=h.q.hv.2
  have u7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=u4;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have l:0<=max (T-2) 0:=le_max_right _ _
  have u8:T-2<=max (T-2) 0:=le_max_left _ _
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   have jlz:L<0\/(2*32<=L/\L<4*32)\/6*32<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   simp only[urn,ujE,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·exact p18 Qw 0 hk re h.so s j u0 h.bi ie av n u5 un xmu u4 wax1 lmu l hg
    ·have o:=j
     exact p17 Qn 6 h.so hk u6 s j u0 h.bi ie n uv ut wax0 hX wax1 lmu l hg
   ·rcases nu with j|j
    ·exact p18 Qw 1 hk re h.so s j u0 h.bi ie av n u5 un wax3 lmu hg xmu l u4
    ·have o:=j
     exact p17 Qn 7 h.so hk u6 s j u0 h.bi ie n uv ut wax3 wax0 hg xmu l wax1
   ·rcases nu with j|j
    ·exact p18 Qw 2 hk re h.so s u4 u0 h.bi ie av n u5 un hg j xmu lmu l wax3
    ·have o:=j
     obtain x|x:=h.byR74 7
     ·rcases h.cash67 with m|⟨m,b9⟩;exact p17 Qn 8 h.so hk h.q.he.2 lmu wax0 u0 h.bi x n m ut hg j xmu u6 l wax3;obtain d|d:=step53 k 4;exact p17 Qn 9 hk ie lmu wax0 u0 h.q.hv.1 h.so u6 n d hg j xmu um ut l wax3;exact p18 Qw 3 b9 hk h.q.he.2 x u6 wax0 u0 h.bi d lmu m av hg j xmu u8 um wax3
     ·obtain m|m:=step53 k 5
      ·exact p16 Qu 11 wax1 hk wax2 h.so cm g0x0 m x n um ut ie h.b0 h.q.hv.1 l wax3
      ·rcases h.vCases with d|⟨d,b4,c1,b6,d8,e6⟩
       ·rcases h.fix with a9|⟨a9,c7,e2⟩;exact p17 Qn 10 m hk u7 d wax0 u0 h.bi s n a9 ut hg j xmu lmu l wax3;exact p18 Qw 4 e2 hk d u8 ie wax0 u0 h.bi av s a9 cm j xmu m um lmu wax3
       ·have vr:=hv d
        exact p16 Qu 12 h.so hk wax2 g0x0 h.bi s ie n uv ut cm wax1 x d l wax3
   ·rcases nu with j|j
    ·exact p18 Qw 5 hk re h.so s j u0 h.bi ie av n u5 un u4 hg xmu lmu l wax2
    ·have o:=j
     rcases h.vCases with x|⟨x,b7,c3,c9,d1,d7⟩
     ·rcases jlz with m|⟨m,b9⟩|m;exact vd1 QA 1 m wax0;exact vd1 QA 2 b9 wax0;exact p16 Qu 13 h.q.hK hk u7 x g0x0 h.bi s n ur ut wax1 cm m u4 l wax2
     ·have vr:=hv x
      rcases uca nuq with m|⟨m,b9⟩
      ·exact p17 Qn 11 h.so hk u6 j g0x0 h.bi s ie n uv ut wax1 cm wax0 m l wax2
      ·obtain ⟨d,b4⟩:=And.intro m b9
       rcases jlz with a9|⟨a9,c7⟩|a9;exact vd1 QA 1 a9 wax0;exact vd1 QA 2 c7 wax0;exact p16 Qu 14 vr ie s g0x0 h.bi h.so n uv ut wax1 cm a9 hk h.q.he.2 l wax2
  ·obtain ⟨N,am,ai,ab,al,ak,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=ak (by omega)
   simp only[urn,ujE] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=am
   ·rcases nu with o|o;exact p19 QX 0 hk u7 h.so s j av h.bi ie cm n u5 un y hX ab ai o l g0x0;exact p19 QX 1 cm hk o re j h.so h.bi ab ie u5 un y s u4 n av ai l g0x0
   ·rcases nu with o|o
    ·exact p19 QX 2 cm hk j u7 o h.so h.bi xmu ie u5 un ab s lmu y av n l g0x0
    ·rcases h.bucket hg with x|⟨x,b7⟩|⟨x,b7⟩|⟨x,b7⟩
     ·exact vd1 QA 3 x g0x0
     ·exact p18 Qw 6 h.so hk s j ie h.bi b7 n uv ut y rv ab ai ur o l g0x0
     ·rcases uca al with m|⟨m,b9⟩
      ·exact p18 Qw 7 h.so b7 u6 s j hk h.bi ie n uv ut y m ab ai o l x
      ·rcases h.vCases with d|⟨d,b4,c1,b6,d8,e6⟩
       ·exact p18 Qw 8 h.q.hK m u7 d b7 ab h.bi u4 s n ut b9 hk ur y o l x
       ·have vr:=hv d
        exact p18 Qw 9 h.so m uv b7 ab h.bi s ie n d ut b9 hk rv y o l x
     ·exact p18 Qw 10 h.so hk s b7 j h.bi ie n uv ut y rv ab ai ur o l cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hL
  have s:=h.pay.pos
  have t:=h.q.hv.1
  have o:=h.q.hi
  have u0:=h.q.hX
  have u1:=h.q.ha
  have u2:=h.q.he.1
  have u3:=h.pay.pole.1
  have u5:=high.w2
  have u6:=h.q.hv.2
  have u7:=h.q.he.2
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have l:0<=max (T-2) 0:=le_max_right _ _
  have v3:T-2<=max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz:L<0\/(2*32<=L/\L<4*32)\/6*32<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,urn,ujE] at extraJ
   have extra:=mainY g0x0
   simp only[Main,ubq,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 QY 0 hw j h.b0 u6 t h.so u1 wax0 hg
   ·exact vd8 QY 1 t hw u6 u1 h.so h.b0 wax0 j hg
   ·exact p17 Qn 12 hw j ut t u1 h.so h.q.hc h.b0 av hg ie s wax1 u0 wax2 l wax0
   ·obtain x|x:=h.byR74 14;obtain m|m:=step53 r 28;exact vd8 QY 2 h.so j t u1 m h.b0 u6 hg wax0;exact p17 Qn 13 hg s u3 av m h.q.hc h.b0 wax0 x la j un n u0 wax1 l t;exact p17 Qn 14 x uv av o cm j h.bi wax0 s g0x0 ut n u0 wax1 h.so l ie
   ·exact p17 Qn 15 av j h.bi h.so u2 o h.q.hc ie s hg u3 un wax1 wax2 wax3 l wax0
   ·obtain x|x:=step53 r 22;obtain m|m:=h.byR74 10;exact vd9 Q03 0 u6 t m u1 j u7 h.b0 hg h.so wax0;exact vd9 Q03 1 ie j t x u1 h.so h.b0 hg m wax0;rcases h.vCases with m|⟨m,a4,b2,c0,d4,g2⟩;rcases h.uCases with d|⟨d,b7,c3,c9,d1⟩;obtain a6|a6:=h.byR74 11;exact p17 Qn 16 o j s d cm g0x0 h.bi m a6 x wax0 ut n wax1 wax2 l la;exact p16 Qu 15 cm a6 s o g0x0 h.bi m u2 d ut n wax1 wax2 h.so l wax0;exact p17 Qn 17 j o h.so c3 m h.q.hc h.bi s hg b7 um n wax1 wax2 u2 l wax0;obtain d|d:=h.byR74 11;exact vd6 QW 1 j a4 u7 c0 hg d wax0;exact p17 Qn 18 j v2 m uv cm o g0x0 h.bi d ie ut n wax1 wax2 a4 l wax0
   ·clear*- wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first|contradiction|omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact p17 Qn 19 v2 t lm ie j g0x0 h.bi u7 cm u5 av ut n u0 y7 l wax0
    ·exact p17 Qn 20 ge8 v2 ie lm t j g0x0 h.bi u7 cm u5 av ut n u0 wax1 l
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   exact p17 Qn 21 av j u2 g0x1 u5 lm h.bi o h.so s u3 un n u0 y l g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   exact p17 Qn 22 av g0x1 u2 u5 lm j h.bi o h.so s u3 un n u0 y l g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   exact p17 Qn 23 av j u2 u5 g0x1 lm h.bi o h.so s u3 un n u0 y l g0x0
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

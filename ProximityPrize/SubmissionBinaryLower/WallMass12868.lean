import ProximityPrize.SubmissionBinaryLower.G5ZGlobal35_NoGap
import ProximityPrize.SubmissionBinaryLower.G5ZGlobal34_H32
import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.QuarticRange68
import ProximityPrize.SubmissionBinaryLower.TransferF73
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.Layer74
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
def m012:Table:=[(0,0,elt 0x195e21cf8624d15b),(0,1,elt 0x458af1df1086f84),(0,2,elt 0x77a14a55dceb53d4),(0,3,elt 0x23bba78c919126e6),(1,0,elt 0xfaf339687dc28aa8),(1,2,elt 0x8822b15b07e54684),(2,0,elt 0x297121a60ec1eeab),(3,0,elt 0xe3571dff58b6058a),(4,0,elt 0x80efae422df1e1a7),(4,1,elt 0x1751f6ed35bc4e0),(5,0,elt 0xbdc1e23a49c93851),(6,0,elt 0xdfd141a7bfa7b74),(7,0,elt 0xf3556536e79dc951)]
private def wm012:Table:=[(0,0,elt 0x688d8f182273e021),(0,1,elt 0x31e854d7cef595bc),(0,2,elt 0xf1b3ef6359043911),(0,3,elt 0xe5e19f617c3c946),(0,4,elt 0xa6fe82deab6e6ee1),(0,5,elt 0xba759bdf7c00babd),(0,6,elt 0x8cada3dbadb8f651),(0,7,elt 0x367a263ee918a1ed),(0,8,elt 0xcae5af360f400f79),(0,9,elt 0x1108f45e5d2d3095),(1,0,elt 0x9ac7a70636760b95),(1,1,elt 0x69c4fcd8d6ee7d44),(1,2,elt 0x9f1f077ce2a75589),(1,3,elt 0xd3a47aa90162a0ef),(1,4,elt 0x7831eb9740727e91),(1,5,elt 0xde86ea7e88a1bb3b),(1,6,elt 0x37d8c55df44834d5),(1,7,elt 0xab31ef6b4e821882),(1,8,elt 0x88cd8f44014ffcfb),(2,0,elt 0x4f94324020639356),(2,1,elt 0xfcce88dde0789cdb),(2,2,elt 0x448e1a93a4d16fde),(2,3,elt 0x7db96c9262cc8d35),(2,4,elt 0xe4d9dd74e4a442d8),(2,5,elt 0x6cab174fcbd9789e),(2,6,elt 0xa1f29137befc3c36),(2,7,elt 0xfd3f6ea60f94b707),(3,0,elt 0x4d6a41c29434854),(3,1,elt 0x40b439f82167b6b5),(3,2,elt 0x84fef965a326d20a),(3,3,elt 0x74e74625ea54b552),(3,4,elt 0xdcb12f1159f59ec5),(3,5,elt 0x9e99ebac18111e8d),(3,6,elt 0x8c79615ecff7940e),(4,0,elt 0x42aefeb96ac081ed),(4,1,elt 0x23e9d0d454be70c5),(4,2,elt 0x5266c8c4bf7d0a42),(4,3,elt 0x7a25e1f5684f0931),(4,4,elt 0x536c54d4584a2963),(4,5,elt 0x68864ba3a9168aa5),(4,6,elt 0xeef1db85de1f0d85),(5,0,elt 0xed664f55fa2968d4),(5,1,elt 0xb0874bb35adf4027),(5,2,elt 0xbc516ab28025ad8),(5,3,elt 0xea67757618a32ba),(5,4,elt 0xece3bf04324b20a5),(5,5,elt 0x3eebcd0a2e5a321a),(6,0,elt 0xb1500522312c5212),(6,1,elt 0x5fc172643fbab18),(6,2,elt 0xccf728a06a5fdb),(6,3,elt 0xe67a2cfc46a366db),(6,4,elt 0xa02d16b5514aab74),(7,0,elt 0x4dd9f90d375afc37),(7,1,elt 0x47bcced95f34f910),(7,2,elt 0x2bc06528bfd2c08d),(7,3,elt 0xdb32ca7e0f63d1e4),(8,0,elt 0x85f26a1832d24c20),(8,1,elt 0x96e44ffbe1c37f1a),(8,2,elt 0xf7922f149060bb41),(9,0,elt 0x68bf23bd42d0df86),(9,1,elt 0x424a9839ea6fdb1b),(10,0,elt 0x19635881d4f038e3)]
private def pm012:Table:=[(0,0,elt 0x65e3cc2c3c456764),(0,1,elt 0xa3d89121dfe2dd94),(0,2,elt 0x5684c82523c6b8cf),(0,3,elt 0xe2c1f75878144d04),(0,4,elt 0x42c6fadf7288437),(0,5,elt 0x7d40e293b957e02c),(0,6,elt 0x4b29b38cac6f6db),(0,7,elt 0x806fe53cc5d0f0e7),(0,8,elt 0x8fa02fbe0c35d1b2),(0,9,elt 0xd05d762eee36aebe),(0,10,elt 0xc3a996133f21d7bc),(0,11,elt 0x218fbafcbad127a5),(0,12,elt 0xfccf18f8a54ef6b7),(1,0,elt 0x56f7deae8575358d),(1,1,elt 0x3cf8806ff86c1d0b),(1,2,elt 0x7bd416ce7fb31c5a),(1,3,elt 0x8d8bb490b3d96ce3),(1,4,elt 0xba6ad346352941b4),(1,5,elt 0x7c610c9c8bcc3409),(1,6,elt 0xb524733b50409704),(1,7,elt 0x2c6c07916913fa27),(1,8,elt 0x4af11c02c805acc7),(1,9,elt 0x1540e81952aaa8fc),(1,10,elt 0xb460cd7e6e4b0bfc),(1,11,elt 0xf7952825c90a4c5d),(2,0,elt 0x3e85a24a2b7b23be),(2,1,elt 0x759b0f92fa68bee9),(2,2,elt 0x6bcf16ea62f7dcdc),(2,3,elt 0x347288006763bbd1),(2,4,elt 0xea2e87bb9afffcb7),(2,5,elt 0x461589f71f37b519),(2,6,elt 0xd83ce0379637d1d1),(2,7,elt 0xe70b1f383abaf775),(2,8,elt 0xb4923da35902e479),(2,9,elt 0xa84dd3e4d51cfb4b),(2,10,elt 0x74d446438f5b85f1),(3,0,elt 0xaf15e3bb662967d5),(3,1,elt 0xeb3d1a1fe7fdc0df),(3,2,elt 0xed3b7aeaa931d0b0),(3,3,elt 0xbe1c87772fba9283),(3,4,elt 0x4786f79b2220abe7),(3,5,elt 0x885a05a507f2994e),(3,6,elt 0x10febdeb68e7126a),(3,7,elt 0x7b28d45c70ae380),(3,8,elt 0x7d2fe557cea6ef4d),(3,9,elt 0x35baff6659283cad),(4,0,elt 0x1f0e750f50329a22),(4,1,elt 0x1bcc5863f46f0575),(4,2,elt 0xcb6a5b8820c20fbe),(4,3,elt 0x893ce4696adb288f),(4,4,elt 0x669f660ae2f895b4),(4,5,elt 0xd3b9c3185d7e4c4),(4,6,elt 0x8f0c5cc2c6ce4533),(4,7,elt 0xf6e196cf84f60ed7),(4,8,elt 0x760fe80474eb9fd2),(4,9,elt 0xc7b2bbe49edd2095),(4,10,elt 0x39d1628f393c2f26),(5,0,elt 0x5e7b36bf2a0b98ab),(5,1,elt 0xdc31bf11a2cfc64),(5,2,elt 0xa3d170ddb9574c32),(5,3,elt 0xe432a51b64a74151),(5,4,elt 0x1d855cc595ebd99e),(5,5,elt 0xf5180c893b17796b),(5,6,elt 0xfba299b59b10501b),(5,7,elt 0x7569f9f9ecbe9b22),(5,8,elt 0xdf358538317582a6),(5,9,elt 0x6baaa072c5a2d0d1),(6,0,elt 0x71377e337136cacb),(6,1,elt 0x9ae8dd61eb75f05c),(6,2,elt 0xc765ba8405d30332),(6,3,elt 0x14872ed55abe7594),(6,4,elt 0xfcaf637fe61649ce),(6,5,elt 0x9bbe4b747f9ca029),(6,6,elt 0x4dad715fca903e33),(6,7,elt 0xde8f7fe5afe63f90),(6,8,elt 0xf752e15653d8fa21),(6,9,elt 0x57b1132e7e02a0d2),(7,0,elt 0x8acfbf5561812ebc),(7,1,elt 0x383d1a44bf961311),(7,2,elt 0x832ccf0934ff322b),(7,3,elt 0xae9823b597f85b75),(7,4,elt 0xdc926ec1a417d9e6),(7,5,elt 0x342943b87c1e4396),(7,6,elt 0xfef385100a94e575),(7,7,elt 0xd670ecc4ce8430bd),(7,8,elt 0x37a7db0a336010e9),(7,9,elt 0x46fedb03bb1e1ae3),(8,0,elt 0xc01f8575bce2ef93),(8,1,elt 0x2ce264756d450902),(8,2,elt 0xba6acd1de4d31bf3),(8,3,elt 0x838b7cf8a364c184),(8,4,elt 0x65deddba33aa310b),(8,5,elt 0x809842ed41502307),(8,6,elt 0x3f4c5ae383383e3f),(8,7,elt 0xc772406121ab47c7),(8,8,elt 0x4f725e0754220ba5),(9,0,elt 0xbe6ce0f58b81999),(9,1,elt 0xc3a72f3fdfeef2db),(9,2,elt 0x9086550e2b7ceb5b),(9,3,elt 0xc1ffe75d19317fb2),(9,4,elt 0x5282ddfbe7b1426b),(9,5,elt 0x15a4b5ddc1fa4b7c),(9,6,elt 0xe05eca14beacc591),(9,7,elt 0xce13d217acc4fdab),(10,0,elt 0x4b74d99d311360ea),(10,1,elt 0x606af42413bc11e0),(10,2,elt 0x52cf40ba530f96f0),(10,3,elt 0xb02d97792ac2bb6),(10,4,elt 0x1010125e4999e4e5),(10,5,elt 0x4ae8ef5e2c71bd70),(10,6,elt 0xf618cb1f13468202),(11,0,elt 0xe3c7be5f4d5fdfb6),(11,1,elt 0x95097737b30aef4a),(11,2,elt 0x553036397d6b9337),(11,3,elt 0xe9644be4e86fbbea),(11,4,elt 0xc109df91a1949cd1),(11,5,elt 0xdeafba3624cfc560),(11,6,elt 0x9144f9182e10da98),(12,0,elt 0xa5b55fff6c6d1540),(12,1,elt 0xda05a0f38f2372ea),(12,2,elt 0xfbf328919649938e),(12,3,elt 0xeed2874f34f1c965),(12,4,elt 0x9a3b77af58b1bf5b),(12,5,elt 0x1296fd061c7a5405),(13,0,elt 0x5090b53e555c6d37),(13,1,elt 0xd26c141a46d47ccd),(13,2,elt 0xb4267cab796331bf),(13,3,elt 0x69c24b50247d35a8),(13,4,elt 0x28b71ca7e12a4390),(14,0,elt 0x1757a24b01aa6c75),(14,1,elt 0x4ee3650162a20e5d),(14,2,elt 0x337662e951c846a2),(14,3,elt 0xf8c310fb4667a167),(15,0,elt 0x93cf71fff95e6db1),(15,1,elt 0xb1fb45c2640cfa18),(15,2,elt 0x62a2b15111b6b613),(16,0,elt 0x768ecac6771e39be),(16,1,elt 0xf0b14326159cb87b),(17,0,elt 0x5438767e8b2fe83e)]
private theorem eqm012:times wm012 m012=pm012:=by decide +kernel
def m013:Table:=[(0,0,elt 0xdc92249174c39623),(0,1,elt 0x2bcd7322e7fd4117),(0,4,elt 0x80efae422df1e1a7),(0,5,elt 0x1751f6ed35bc4e0),(1,0,elt 0x916b4890137384f8),(1,4,elt 0xbdc1e23a49c93851),(2,0,elt 0xd205ac403aa086d5),(2,4,elt 0xdfd141a7bfa7b74),(3,0,elt 0xfee320768bed856e),(3,4,elt 0xf3556536e79dc951),(8,0,elt 0xdc503e98ef0e6714),(8,1,elt 0xa278c73c12b227ad),(9,0,elt 0xf7b85048b5ac7c14),(10,0,elt 0xbbee2edf95e74d09),(11,0,elt 0x513315a5ed60ce5e)]
private def wm013:Table:=[(0,0,elt 0xfed15a6852087bf5),(0,1,elt 0x8d3ef71168f88403),(0,2,elt 0x834ce18b0d98f8eb),(0,3,elt 0x1889095071e13b03),(0,4,elt 0xbee5bb795218aa9c),(0,5,elt 0x6b39b35adfcee622),(0,6,elt 0xb28733f372b1634f),(1,0,elt 0x661308510131d4ae),(1,1,elt 0x461e5a6abe7b211d),(1,2,elt 0xf0f210936c8692c0),(1,3,elt 0xbd8169503d3595f1),(1,4,elt 0xd49f08b7ddea73b8),(1,5,elt 0xfe2fa6651b2faf3a),(2,0,elt 0x21aed0dd256a30d5),(2,1,elt 0x62a5a0a65a828c54),(2,2,elt 0xeab0b04ad3a09edf),(2,3,elt 0xb2696cd6951d641a),(2,4,elt 0x304cdfc1aff7d31a),(3,0,elt 0xe17a69f00e7652e0),(3,1,elt 0x9afb578326d0c9a7),(3,2,elt 0xe45ee66a8680d3ad),(3,3,elt 0x2bbb0eb9d627352),(4,0,elt 0xe560b714b54c1b0b),(4,1,elt 0x57490d13168883a1),(4,2,elt 0x965e86c9cd50983c),(5,0,elt 0xf6e3b8a0a5a73963),(5,1,elt 0xd1c694ceffb23e22),(6,0,elt 0xd03a1e974c51d157)]
private def pm013:Table:=[(0,0,elt 0xc9494de27bd183f3),(0,1,elt 0x1c264cb2926ecbdc),(0,2,elt 0x739ff06df0a01bab),(0,3,elt 0xf1abd9efa175ccc),(0,4,elt 0x750ef7014a7dec13),(0,5,elt 0x75b286766d3de4e4),(0,6,elt 0xc1811f55c1f58f3e),(0,7,elt 0x7be43b640066dac0),(0,8,elt 0xec3444e50747b660),(0,9,elt 0xe1906e17736caaf5),(0,10,elt 0x82d82ac7c393eec7),(0,11,elt 0x5d316422944a9b72),(1,0,elt 0xe7ccf2111e58fa6d),(1,1,elt 0x630d4272bdfd15de),(1,2,elt 0x83885dfe467eb9ae),(1,3,elt 0xe6d67f287b27b83e),(1,4,elt 0x18d30cbcadc446aa),(1,5,elt 0x535697ac34ac2192),(1,6,elt 0xdd73a28a85b7e5b),(1,7,elt 0x556858ad1fb33ee4),(1,8,elt 0x4442f3c534d3337c),(1,9,elt 0xee1488a32a218aff),(1,10,elt 0x1cee0cec7e91afe9),(2,0,elt 0x75688c44a29dc216),(2,1,elt 0x5966d0f79121b071),(2,2,elt 0x5bc95bf23822f8d9),(2,3,elt 0x46bb0cdbc25683a3),(2,4,elt 0xe9a086babe60c34e),(2,5,elt 0xda6bf199e014c592),(2,6,elt 0x13751895ed22cd01),(2,7,elt 0x92e6d40cb6deb498),(2,8,elt 0x68491d0d67cceae0),(2,9,elt 0x59fb6a48b593747d),(2,10,elt 0x5f1bc912bfe09669),(3,0,elt 0x8f59650277c79133),(3,1,elt 0x9674832b4dd906cf),(3,2,elt 0x130307f623396b3b),(3,3,elt 0xb5b3d2c1e91f3097),(3,4,elt 0xe18bea9e036ae2b9),(3,5,elt 0xc222cd9463b2bd6c),(3,6,elt 0x6958d2d93b056e9),(3,7,elt 0x9f595bab45d61616),(3,8,elt 0xd3c32bd9f986d4d9),(3,9,elt 0xc3626d438a1432bd),(3,10,elt 0x1ababb18b71c8de7),(4,0,elt 0x2fc87bfd1601b1c2),(4,1,elt 0x6172118dbb01cae9),(4,2,elt 0x1f5311c0bd8a3072),(4,3,elt 0x72c5c575168c5a8e),(4,4,elt 0x4c7a65ce2ed03e5a),(4,5,elt 0x795fc8a64e721afa),(4,6,elt 0xee4e550d6427fd8c),(4,7,elt 0x331a0c566190d698),(4,8,elt 0x5929a4a1914d3dae),(4,9,elt 0x90376d5be39a7790),(5,0,elt 0x383982393ac62933),(5,1,elt 0x68783e4e2715b36a),(5,2,elt 0x61729dbdee3e3ddd),(5,3,elt 0x4cc92340169f52d3),(5,4,elt 0xbfb7a2b13fa115e1),(5,5,elt 0x2005f9261a59bab5),(5,6,elt 0xa3367641f2e98c5f),(5,7,elt 0x7426c079f85f1ad0),(5,8,elt 0x950b72e17aa43571),(6,0,elt 0x4f64eecf404f802e),(6,1,elt 0x4bebf61bf2bdb34f),(6,2,elt 0xcbe7fcd02a5e6034),(6,3,elt 0x4cdf9fb961664a62),(6,4,elt 0xbb93b7c806cc4b05),(6,5,elt 0x5df099ed12111d6d),(6,6,elt 0x41d76843cb151d2),(6,7,elt 0xc1a4989e1b232ab3),(7,0,elt 0x29f0dcb04980fa2),(7,1,elt 0xbc69fd53e41a0656),(7,2,elt 0x836806706f5594fd),(7,4,elt 0xd92b25d031f524da),(7,5,elt 0x3cbf07f2092ee1d2),(7,6,elt 0xa82e3c304a030d7d),(8,0,elt 0x3bbb0849dab275d5),(8,1,elt 0xc38dad2b46ec33a5),(8,2,elt 0x904a10e8e2e2754f),(8,3,elt 0x9f99c868c7b9d399),(8,4,elt 0xe5134e7ef8616bde),(8,5,elt 0x35fc46ea14f86168),(8,6,elt 0x58c92ace4a0c44ed),(8,7,elt 0x7180aae848f34d59),(9,0,elt 0xf50c033f94a37e7e),(9,1,elt 0x66bafa49269158e8),(9,2,elt 0xcdcb1de37eb1b38c),(9,3,elt 0x2fa29ffcd92bce89),(9,4,elt 0x92065722e0fa5494),(9,5,elt 0xa79510c876b3387b),(9,6,elt 0xf2a8598546412fa),(10,0,elt 0x269c45d7fcd11f00),(10,1,elt 0xf24e6b0cff230b35),(10,2,elt 0x7ed8c49a7c57f808),(10,3,elt 0x1ccd66570a38606),(10,4,elt 0x4b17a2d63ac35e8c),(10,5,elt 0xcffc48ef79a4d42d),(10,6,elt 0xbb05af23518ec01a),(11,0,elt 0x730f3f4e321102b5),(11,1,elt 0x991885bab8d2f3c8),(11,2,elt 0xf734cefe68e519d1),(11,3,elt 0x7c28600600ec4e63),(11,4,elt 0x5e61db666d43688e),(11,5,elt 0xd65efdb1b97d9388),(11,6,elt 0x9144f9182e10da98),(12,0,elt 0x502f4628baec18e7),(12,1,elt 0xc354750d43a17d6c),(12,2,elt 0xe381ad6186654669),(12,3,elt 0x8c764f3b9622692e),(12,4,elt 0xb686cbf6b9a12d11),(12,5,elt 0x1296fd061c7a5405),(13,0,elt 0xd3dff01beb06c1d0),(13,1,elt 0xa18ddd8e257d505e),(13,2,elt 0x6fac887f904a2484),(13,3,elt 0x7182ca9e0a277fd8),(13,4,elt 0x2cd420d8dbbac491),(14,0,elt 0x1757a24b01aa6c75),(14,1,elt 0x4ee3650162a20e5d),(14,2,elt 0xdee9fcbcd1ecfe86),(14,3,elt 0x87e7c220f1fd419e),(15,0,elt 0x93cf71fff95e6db1),(15,1,elt 0xb1fb45c2640cfa18),(15,2,elt 0x62a2b15111b6b613),(16,0,elt 0x768ecac6771e39be),(16,1,elt 0xf0b14326159cb87b),(17,0,elt 0x5438767e8b2fe83e)]
private theorem eqm013:times wm013 m013=pm013:=by decide +kernel
def m023:Table:=[(0,0,elt 0x1ab4a80e7de4a2cb),(0,2,elt 0xd205ac403aa086d5),(0,4,elt 0xc0e0f178819a1e4),(0,6,elt 0xdfd141a7bfa7b74),(1,0,elt 0x8b742916164ca119),(1,2,elt 0xfee320768bed856e),(1,4,elt 0x970a3f55fb47db21),(1,6,elt 0xf3556536e79dc951),(4,0,elt 0x58dca97878357920),(5,0,elt 0x2b2def5db505194d),(8,0,elt 0xda70b3197801f914),(8,2,elt 0xbbee2edf95e74d09),(9,0,elt 0xfa62df3df9632354),(9,2,elt 0x513315a5ed60ce5e),(12,0,elt 0xc9869aab6958eae2),(13,0,elt 0x9d33c943cb0d9c85)]
private def wm023:Table:=[(0,0,elt 0x78838e0126c979c3),(0,1,elt 0x67331c4f040e3442),(0,3,elt 0xd2648fe62041f365),(0,4,elt 0xc65bc20dc48d3a01),(1,2,elt 0x30b9641e5b450871),(1,3,elt 0xce9deffd0c6976de)]
private def pm023:Table:=[(0,0,elt 0xc37a941ef1c3db95),(0,1,elt 0x3dacb4240c91f9c8),(0,2,elt 0x71d14754a6ca6093),(0,3,elt 0xa425ad9081d43018),(0,4,elt 0x156e72a4c99f2c18),(0,5,elt 0x80759d01718ece73),(0,6,elt 0x308bb9fe9db527b3),(0,7,elt 0x46f86e6249bfd9ec),(0,8,elt 0x3cae4cff26226c2d),(0,9,elt 0xf6c05c6d9f0be744),(0,10,elt 0x2e8851815d43b98c),(1,0,elt 0x6c616f13e8c54210),(1,1,elt 0xca8c4f99b62bbbe1),(1,2,elt 0xf08fc3726306da67),(1,3,elt 0x9c986acb01138b19),(1,4,elt 0xb8f3b33290a149e4),(1,5,elt 0x659bda2650ffc6ee),(1,6,elt 0xba4009355cda1c39),(1,7,elt 0x2ff1c47066949f2c),(1,8,elt 0xcfb6cacb7d128143),(1,9,elt 0x80caa18e69c71dfe),(1,10,elt 0xc025ecaf5ecf8e68),(2,2,elt 0x7cdc8e6dc098242c),(2,3,elt 0x68a5fd21117fc5e7),(2,4,elt 0xff6ee1bb41a5aa89),(2,5,elt 0xe911b1f2ce8c2651),(2,6,elt 0xafe070658fc89a9e),(2,7,elt 0xe9bac1d0468aff03),(2,8,elt 0xf09bdd1f64fe1148),(2,9,elt 0x60bf35c1462f4615),(4,0,elt 0x71bd338d3b24ff44),(4,1,elt 0xac2ee7228579bb45),(4,3,elt 0xb242895a0263b206),(4,4,elt 0xc33220133231bf87),(5,0,elt 0x84ab9c6b174176a4),(5,1,elt 0xa158218a1cc9e764),(5,2,elt 0xf14035a779f7dbab),(5,3,elt 0x315e5cf6f5db1e02),(5,4,elt 0x5d2cf50ff2889e5b),(6,2,elt 0x25e9e41253e55959),(6,3,elt 0x92842e4134aa352e),(8,0,elt 0x48b175fdcc4b49eb),(8,1,elt 0xb96403099039f2b1),(8,2,elt 0x6f2f25d89ece90c8),(8,3,elt 0x2b7a56e903773ea7),(8,4,elt 0x4c65b7879ba07c09),(8,5,elt 0x1d99bf8bbece144d),(8,6,elt 0xfe0b92b07d8deb0d),(9,0,elt 0x6b5e430f4c6b701d),(9,1,elt 0xdfafde64a19c0289),(9,2,elt 0x6131544710c0d03d),(9,3,elt 0x8213cd77a36aa0f4),(9,4,elt 0x4a26e7e229c646a),(9,5,elt 0x300857aca2a792bc),(9,6,elt 0x163756cabd914c54),(10,2,elt 0x2109610399148817),(10,3,elt 0x39d5c58dfad20523),(10,4,elt 0x8228395145ad8c),(10,5,elt 0x3e874f3401f8276d),(12,0,elt 0xb4b4eeed0ec04a36),(12,1,elt 0x5f4a56c0078b236e),(12,3,elt 0x4f1d7bc72a96f8e),(12,4,elt 0x2cbdbc59e110924a),(13,0,elt 0xcffdd37c684eddf4),(13,1,elt 0x73e1c99463a92c93),(13,2,elt 0xdb8af4d4e929153b),(13,3,elt 0x184081ce2e5a4a70),(13,4,elt 0x4633c7f3a908701),(14,2,elt 0xed9f9e558024b824),(14,3,elt 0x7f24d2dbb79ae0f9)]
private theorem eqm023:times wm023 m023=pm023:=by decide +kernel
def m235r:Table:=[(0,0,elt 0xa3a5271cfb00bee2),(0,1,elt 0xe1f26f2d53527f13),(0,2,elt 0x67fa1d604732a670),(0,3,elt 0x642075982833dfac),(0,8,elt 0xf97167930fc0361c),(0,9,elt 0xed4ef85d15637f61),(0,10,elt 0x2aac706db43654a2),(0,11,elt 0x89f411361ab32a8f),(2,0,elt 0xa10393724c38ce3a),(2,8,elt 0x7bb86eb434215896),(4,0,elt 0x71b8b7d71171ece7),(4,1,elt 0x451779602fc3ef38),(4,8,elt 0xa40967d8b1f155bb),(4,9,elt 0xfc96c9bbf82973e6),(6,0,elt 0x6dd8e15475dee3e),(6,8,elt 0x36a607babaf7850a)]
private def wm235r:Table:=[(0,0,elt 0x3e8a8b2e6be2be80),(0,1,elt 0x13b51ed68fb193b8),(0,2,elt 0xfa4ca92935d9dc01),(1,0,elt 0x171bd3317eb123e8),(1,1,elt 0x3eb590ef72f1952d)]
private def pm235r:Table:=[(0,0,elt 0x9aa63485c1cb363a),(0,1,elt 0x44240514f881542c),(0,2,elt 0x3be90e3997c8efa3),(0,3,elt 0x42c5cb8d6284d12d),(0,4,elt 0xe17b659e7bce90e9),(0,5,elt 0x80ba7311c98d585e),(0,8,elt 0x26e5bd17b7b5121),(0,9,elt 0x14518182b57b0286),(0,10,elt 0x8f125e971268b516),(0,11,elt 0xb50427c61ef00ae1),(0,12,elt 0xc05fc0fcb9db2ab5),(0,13,elt 0x7447fc6da770337a),(1,0,elt 0x202e5cb987681169),(1,1,elt 0xa28ae1a48a76989d),(1,2,elt 0xb52b4e5576fddec0),(1,3,elt 0xcba5e7d2a12a06ac),(1,4,elt 0x7884040c7348ea05),(1,8,elt 0x119ca356c10ad83e),(1,9,elt 0x371fef4633b115e8),(1,10,elt 0x5a6127c5d82607f0),(1,11,elt 0x74bb1507d6614d20),(1,12,elt 0xd729c0bb0da6482e),(2,0,elt 0x792f32cacc83825c),(2,1,elt 0xaf8c517c2dd71144),(2,2,elt 0x98a1ac8204d7aefb),(2,8,elt 0xd65ddbc2b6938529),(2,9,elt 0x41d56f3544462c22),(2,10,elt 0x6434398a685f18b8),(3,0,elt 0x354f832ea56f76d2),(3,1,elt 0xbacc8aeb58f7cc68),(3,8,elt 0x8d1a6e5cdbdd0e75),(3,9,elt 0xb9c22ea293e7836d),(4,0,elt 0xc4fdf1eace7c97e7),(4,1,elt 0xa1a35a4c6042e419),(4,2,elt 0x4ab4c4b84c5b598a),(4,3,elt 0x2bed0f0e4f726750),(4,8,elt 0xcb6c5c1f7e5447fe),(4,9,elt 0x7493df9dfd8cb724),(4,10,elt 0xda3c9d922d45f9c1),(4,11,elt 0x1f071b7a3ffb2094),(5,0,elt 0x3d78cf65de342d43),(5,1,elt 0xe91ce7e3611890ed),(5,2,elt 0xbb2fab4bb83d80e1),(5,8,elt 0xb29959991c61eb6),(5,9,elt 0xb3adac6f4cf7f4eb),(5,10,elt 0x3a70d4b05087a54a),(6,0,elt 0x8a0d0e3a2aa22ff6),(6,1,elt 0xfb6c0b33063b6aa6),(6,2,elt 0xf9e19b4e36524b62),(6,8,elt 0x4ff351a9ab7c112),(6,9,elt 0x5d94d7e92208782d),(6,10,elt 0x38ad3121ac4ccc42),(7,0,elt 0xaf9dde0d98db77eb),(7,1,elt 0x8168fa3c394ce908),(7,8,elt 0xb3f453475dfabcc6),(7,9,elt 0x9592d5de989adb1b)]
private theorem uCAf:times wm235r m235r=pm235r:=by decide +kernel
def m245r:Table:=[(0,0,elt 0xf6b3ed4632d18bc4),(0,1,elt 0xd1ead93b6ee0ef74),(0,4,elt 0x71b8b7d71171ece7),(0,5,elt 0x451779602fc3ef38),(0,8,elt 0x64f9f5a714e70b3c),(0,9,elt 0xf59d88cb9e852728),(0,12,elt 0xa40967d8b1f155bb),(0,13,elt 0xfc96c9bbf82973e6),(2,0,elt 0x233b8a61172cfc4d),(2,4,elt 0x6dd8e15475dee3e),(2,8,elt 0xbc0993ade07291da),(2,12,elt 0x36a607babaf7850a),(8,0,elt 0xecfd4f0fd71f25c2),(8,1,elt 0x6a49e24b87cfec77),(10,0,elt 0xfb3bac26fddbcece)]
private def wm245r:Table:=[(0,0,elt 0xb6c5dbab5fa02de6),(0,1,elt 0xb7c83d5c455db342),(0,2,elt 0x26557b0110a590ce),(0,3,elt 0x9f1951c33123cd62),(1,0,elt 0xf3d5ba2be19dd23e),(1,1,elt 0x1372e443fb04bb96),(1,2,elt 0x4b11a29c9f921594),(2,0,elt 0xc99b868715e7ef86),(2,1,elt 0x2474d923ed127609),(3,0,elt 0x296cc71ea7276585)]
private def pm245r:Table:=[(0,0,elt 0xa4da6144318ee1ec),(0,1,elt 0xd2be94058dbde2b0),(0,2,elt 0xe23dfdd06e6e6dd9),(0,3,elt 0x290a10f2542a26d3),(0,4,elt 0x66e99c0e3c2bfa0b),(0,5,elt 0x9da1d61eeed004d0),(0,6,elt 0x1ec674227d7065b9),(0,7,elt 0xf3f76119fdca1f0f),(0,8,elt 0xc22791982fd9638c),(0,9,elt 0xd34324197e4622c6),(0,10,elt 0xc2c6a5e61889582a),(0,11,elt 0x4baf585ab6b57e2d),(0,12,elt 0x89bbf549c66320e),(0,13,elt 0xdd99c385c80adbea),(0,14,elt 0xc54922bdac142a45),(0,15,elt 0xcefc65996c2ecf2d),(0,16,elt 0x41fb8aa663dfb2c0),(1,0,elt 0xcf6817105e770c3a),(1,1,elt 0xb0e7c788e9d32376),(1,2,elt 0xbb250f69d464e8b0),(1,3,elt 0xabfaf50bdf6da509),(1,4,elt 0xf0c0057f3aec1225),(1,5,elt 0x837dba6ffb2e54ea),(1,6,elt 0x34e9555d83fc5afd),(1,7,elt 0xc59ebb97666e7b83),(1,8,elt 0x1427e6eeda9d9730),(1,9,elt 0xfcd129851f2f9f6f),(1,10,elt 0x533549b3fa6d1dd7),(1,11,elt 0x89565c8e7b315a3e),(1,12,elt 0x59468760b04d96b3),(1,13,elt 0x2ecf56ee06ed1fa4),(1,14,elt 0xad41f8ca43b45bf1),(1,15,elt 0x63f032a731364dd),(2,0,elt 0x7b21eac4df962311),(2,1,elt 0xbbbee1ccf535aca5),(2,2,elt 0x3546af2f3909d008),(2,3,elt 0x7988a784c4c3923b),(2,4,elt 0x617cf3a9dc57d552),(2,5,elt 0xedd5a9265fd16edb),(2,6,elt 0x647e1444c2e0719),(2,7,elt 0x8bb06acf92d09592),(2,8,elt 0xf600d0584278ccd8),(2,9,elt 0x564a8390e996f35a),(2,10,elt 0x13e7f2af8e5481e5),(2,11,elt 0xe98e5ff69f4b6b8f),(2,12,elt 0x72b9b23265ba2bed),(2,13,elt 0x7f05be8b8a89957d),(2,14,elt 0x70c3a875f6c791b2),(2,15,elt 0xa0dfa2864ae7857),(3,0,elt 0x899a919f3668015c),(3,1,elt 0xa7e070421e63c35e),(3,2,elt 0xca0d8ffd96698e6a),(3,4,elt 0x6f3205e365a9920c),(3,5,elt 0x1e2adce4c7ba87b9),(3,6,elt 0x8fdeddc58cf29e56),(3,8,elt 0xd2f9677f38eced73),(3,9,elt 0x64ca74591ca41f46),(3,10,elt 0x2e07aed4a5779ac8),(3,12,elt 0x416bd4107d26f2b2),(3,13,elt 0x6eb9566b579cc66c),(3,14,elt 0x8eccc9aba9420c51),(4,0,elt 0x3233990fd2129479),(4,1,elt 0x7d6b3feba02897c7),(4,4,elt 0xec0d23a451e2bce6),(4,5,elt 0x588111cdc149f70d),(4,8,elt 0xd0b075f16cba6c67),(4,9,elt 0x9da2171b0936273),(4,12,elt 0x3d9c7912f5c25d99),(4,13,elt 0x37e8a21f4b29cee7),(5,0,elt 0x4335ca3d1d3cb18c),(5,4,elt 0x45a44f9831568403),(5,8,elt 0x75022d75a151082),(5,12,elt 0x8e87722898f31cea),(8,0,elt 0x3208a953a12d0d1e),(8,1,elt 0xca959d2d88e44ab),(8,2,elt 0x811de5de1e739855),(8,3,elt 0x287bf6929b10a656),(8,4,elt 0x9824b45a944d289d),(9,0,elt 0x446e31039f3b26c1),(9,1,elt 0x7fc27adb3d7b72a3),(9,2,elt 0xa4a25b972da829b3),(9,3,elt 0x5a3235f4d60bbb7d),(10,0,elt 0xcaff5644b3c3f29e),(10,1,elt 0xd40894cdb2038d13),(10,2,elt 0x3dd70687c7eee5d8),(10,3,elt 0x7b2b6c7317bfbd62),(11,0,elt 0x7a819dd867ec5807),(11,1,elt 0xc72fdbdccc5842af),(11,2,elt 0x7b080a6f870182eb),(12,0,elt 0xa75aa842385c12b1),(12,1,elt 0xce135844b2584998),(13,0,elt 0x4cb29659d6147113)]
private theorem uCAg:times wm245r m245r=pm245r:=by decide +kernel
def m345rr:Table:=[(0,0,elt 0x98d07c465bbb661b),(0,1,elt 0x3293f25eedd549cd),(0,2,elt 0xb38cf99e9a002c88),(0,3,elt 0xf66ff1ad00f788b6),(0,4,elt 0x752bc729b6fa7d76),(0,5,elt 0xa18a437846f0c2c8),(0,6,elt 0xd590509f0f0b1523),(0,7,elt 0x34f55481851449b5),(2,0,elt 0xe1a37148e568f40a),(2,4,elt 0xcbd92403860eacbb),(4,0,elt 0x7b6d729057290982),(4,1,elt 0x52a35968cd0cc167),(6,0,elt 0x37f26f550cde1669)]
private def uD1t:Table:=[(0,0,elt 0x5ae14f59caf92a8d),(0,1,elt 0x9a636f1a637fb2f6),(0,2,elt 0xf4eecd8a01530850),(0,3,elt 0x2371b9945ba03aa7),(0,4,elt 0xc3c3ca49271512cd),(0,5,elt 0x62db3ed65415bc51),(0,6,elt 0x49b29cbd5b7ef8a3),(0,7,elt 0x4eccc8537f37caad),(0,8,elt 0x388ad7a63fdb53e1),(0,9,elt 0xf400a0a82a8b795f),(1,0,elt 0x4b7f8b3ef805f24),(1,1,elt 0x1daa0b2964473e04),(1,2,elt 0x70f3edcd56808b8d),(1,3,elt 0xcf6fa2aae85b6d58),(1,4,elt 0x78e72abaaf2961fa),(1,5,elt 0x6538980229b79654),(1,6,elt 0x8dd4f569754c5499),(1,7,elt 0x43c5a85cefbcad63),(1,8,elt 0x6542075495e5cf04),(2,0,elt 0xc49cb82e4381b274),(2,1,elt 0x1648b3182d9625d4),(2,2,elt 0x2ff0a1e6d3270a6e),(2,3,elt 0xcf4c5bc55b0156f2),(2,4,elt 0xb24c75da01b9c724),(2,5,elt 0x496b20548f70e0ea),(2,6,elt 0x4aadb76cd67a720f),(2,7,elt 0x9a8f603285b15b6a),(2,8,elt 0xfcdf65c29e272f50),(3,0,elt 0xc0a3310ba6af13c6),(3,1,elt 0xd79a11a06b55e32b),(3,2,elt 0xfd4e31e62440553c),(3,3,elt 0x8b0242d6b08ac45f),(3,4,elt 0xe2d2c15aab61841b),(3,5,elt 0x7d7d7b8918696612),(3,6,elt 0xe18aea0c6074b95b),(3,7,elt 0x58fd1c7aa2b22e0d),(4,0,elt 0xa98082e54d490693),(4,1,elt 0xef6be83abe08e933),(4,2,elt 0xc89939e7b4227d01),(4,3,elt 0x8fe6fac9d6161ede),(4,4,elt 0x42b3a2e95a9ec5be),(4,5,elt 0x3662211b05a8fa63),(4,6,elt 0xd8dadafa1471f48a),(5,0,elt 0xd9e78b3f16785a45),(5,1,elt 0x199c310df82f3f10),(5,2,elt 0x4a997e46a5c3c8dc),(5,3,elt 0x7dae065960d42ad4),(5,4,elt 0x754357a4a4358564),(5,5,elt 0xfb306519a66f4413),(6,0,elt 0xc6740974a99554c7),(6,1,elt 0x210516181c255aa),(6,2,elt 0x81f73029b35708cf),(6,3,elt 0x2a0eed37b488f312)]
private def uBBC:Table:=[(0,0,elt 0x51ac40114612e8d5),(0,1,elt 0x14c8f8a63421591c),(0,2,elt 0x8d1e8cf58c0a418d),(0,3,elt 0x22313c293579d62e),(0,4,elt 0xe3de1398332f2ede),(0,5,elt 0x959c5ceb82b99635),(0,6,elt 0xeb7e49b1ebf63bef),(0,7,elt 0x4e84d12371c3ecc4),(0,8,elt 0x9f73eded79f23952),(0,9,elt 8974006831858511),(0,10,elt 0x222d1624ab106dcb),(0,11,elt 0x8215a14286dec81b),(0,12,elt 0x340b675080f3ee0c),(0,13,elt 0xa9de3fe86f7ae890),(0,14,elt 0xc54922bdac142a45),(0,15,elt 0xcefc65996c2ecf2d),(0,16,elt 0x41fb8aa663dfb2c0),(1,0,elt 0x321c0805aaf790a3),(1,1,elt 0x8714aba8901f08df),(1,2,elt 0x6ddc97ef85249e3),(1,3,elt 0x979ab3aab7aafc61),(1,4,elt 0x920e6dbb41e8b6da),(1,5,elt 0xc9d1fb7914b1879f),(1,6,elt 0x365a157b273daf9b),(1,7,elt 0x936b20db765a206c),(1,8,elt 0xc4be60b49a5351f6),(1,9,elt 0xb05007f73dd2b57a),(1,10,elt 0x61ff434b6c5e305a),(1,11,elt 0xa7861ac645a5b43),(1,12,elt 0x8e6f47dbbdebde9d),(1,13,elt 0x2ecf56ee06ed1fa4),(1,14,elt 0xad41f8ca43b45bf1),(1,15,elt 0x63f032a731364dd),(2,0,elt 0x49e3f6009af340e5),(2,1,elt 0x38cf6fd5b3abb379),(2,2,elt 0xe13dc0d8a7937eda),(2,3,elt 0x63e4de7e70896fae),(2,4,elt 0x9d9c1313b96d4022),(2,5,elt 0x98ba60ba6e7e3801),(2,6,elt 0x62ee6983b8f38157),(2,7,elt 0x17e7602b583e297c),(2,8,elt 0xc1df62baedb5620),(2,9,elt 0x869660c88b70165b),(2,10,elt 0x5c1c4474d6b08ac5),(2,11,elt 0xe98e5ff69f4b6b8f),(2,12,elt 0x72b9b23265ba2bed),(2,13,elt 0x7f05be8b8a89957d),(2,14,elt 0x70c3a875f6c791b2),(2,15,elt 0xa0dfa2864ae7857),(3,0,elt 0x9c99940882e98168),(3,1,elt 0x6065639decb0c926),(3,2,elt 0x3435f2e11c6135e1),(3,3,elt 0xbaf55b6c6a5a214),(3,4,elt 0xc93f18e644e3db52),(3,5,elt 0x545214d5a3faa39b),(3,6,elt 0x99b5ed0377a5dad5),(3,7,elt 0x98ebd6ee82dcf596),(3,8,elt 0xf10fc7add411d892),(3,9,elt 0x2bd0c8de5c7f923b),(3,10,elt 0x34bd15cc126b172f),(3,12,elt 0x416bd4107d26f2b2),(3,13,elt 0x6eb9566b579cc66c),(3,14,elt 0x8eccc9aba9420c51),(4,0,elt 0xb7b5559a6179d73a),(4,1,elt 0xa58cb6b0a7d0707),(4,2,elt 0x9e8d8ef0d1136646),(4,3,elt 0x6256a7483146a757),(4,4,elt 0x5da0073affba88f),(4,5,elt 0x2ce5455a0aec0933),(4,6,elt 0x614209cfa2e9b8bf),(4,7,elt 0xc5fb9a99e566d84f),(4,8,elt 0x34fa654bf74889e5),(4,9,elt 0x2acc285330588252),(4,10,elt 0xe3edff1d1479d6e7),(4,11,elt 0x1f071b7a3ffb2094),(4,12,elt 0x3d9c7912f5c25d99),(4,13,elt 0x37e8a21f4b29cee7),(5,0,elt 0x9ca42db5c4845bf3),(5,1,elt 0x2dffe3d640e83887),(5,2,elt 0x88cc738c96a32aa5),(5,3,elt 0x99a5daad87e30d80),(5,4,elt 0xbaba44e36994d627),(5,5,elt 0xd51df5af214ec3de),(5,6,elt 0x5894eff469f9dc44),(5,7,elt 94357339466990066),(5,8,elt 0x464740978002b9e3),(5,9,elt 0xd8070c1d8955243a),(5,10,elt 0x3a70d4b05087a54a),(5,12,elt 0x8e87722898f31cea),(6,0,elt 0xb45e9ec61bdb6513),(6,1,elt 0x2a6f20491ff329b5),(6,2,elt 0xd08a39084a3a713d),(6,3,elt 0xcadc9f2d0f720ad8),(6,4,elt 0x473cd4b7e0da02cb),(6,5,elt 0xc64ed2996d8dbd44),(6,6,elt 0x49b007dbf6216fe1),(6,7,elt 0x1f2be77bb4c51523),(6,8,elt 0xf3add44cc96f3b33),(6,9,elt 0xa25c4c75c0ad8ff),(6,10,elt 0x38ad3121ac4ccc42),(7,0,elt 0x27cd6c93fdc256f5),(7,1,elt 0x53c1d2b62c0fc4f),(7,2,elt 0x44c9795baaa6d6),(7,3,elt 0xae9823b597f85b75),(7,4,elt 0x5b94b1195e2fd3c),(7,5,elt 0x896444a7530a244),(7,6,elt 0x56ddb9204097e808),(7,7,elt 0xd670ecc4ce8430bd),(7,8,elt 0x8453884d6e9aac2f),(7,9,elt 0xd36c0edd2384c1f8),(8,0,elt 0x811d51920b36deb3),(8,1,elt 0x5aa29385631e8cbd),(8,2,elt 0xc4121df3868c6621),(8,3,elt 0x1f1314ebfcba8aec),(8,4,elt 0x548c9019c4260e41),(8,5,elt 0xa8fdbb8ceb665622),(8,6,elt 0x998ee29db4b991df),(8,7,elt 0xb6f2ea8969580a9e),(8,8,elt 0x4f725e0754220ba5),(9,0,elt 0xd1dabf3c1f4b313b),(9,1,elt 0x57071c96598da19),(9,2,elt 0x98de473d68a5a159),(9,3,elt 0x367c8022b57baab2),(9,4,elt 0xc426e4a725d77295),(9,5,elt 0x8239f2b915eee1bb),(9,6,elt 0xf943194657599b3f),(9,7,elt 0xce13d217acc4fdab),(10,0,elt 0xa717ca0e7e018d74),(10,1,elt 0x462c0be55e9c97c6),(10,2,elt 0x30c9e3a471a20337),(10,3,elt 0x4830a6ec0f6215f1),(10,4,elt 0x5b8598b1221f17e5),(10,5,elt 0xbb93e885542d4e30),(10,6,elt 0x4d1d643c42c84218),(11,0,elt 0xea491cc918a28504),(11,1,elt 0xcb3e2951c7805e2d),(11,2,elt 0xd90cf2a8928f080d),(11,3,elt 0x954c2be2e883f589),(11,4,elt 0x9f6804f7ccd7f45f),(11,5,elt 0x8f147879db256e8),(12,0,elt 0xe6745f78e01d5520),(12,1,elt 0x8808db7a79516570),(12,2,elt 0x187285f0102cd5e7),(12,3,elt 0x66551fc8d07acfc5)]
private theorem uCAh:times uD1t m345rr=uBBC:=by decide +kernel
private theorem eqsum:(join uBBC (join pm245r (join pm235r (join pm023 (join pm013 (join pm012 []))))))=[(0,0,1)]:=by decide +kernel
theorem uAd6 (hm012:atPoint η x y m012=0)
 (hm013:atPoint η x y m013=0)
 (hm023:atPoint η x y m023=0)
 (hm235r:atPoint η x y m235r=0)
 (hm245r:atPoint η x y m245r=0)
 (hm345rr:atPoint η x y m345rr=0)
 : False:=by
 have t:=congrArg (atPoint η x y) eqsum
 rw[join_eq,<-uCAh,times_eq,hm345rr,mul_zero,zero_add,join_eq,<-uCAg,times_eq,hm245r,mul_zero,zero_add,join_eq,<-uCAf,times_eq,hm235r,mul_zero,zero_add,join_eq,<-eqm023,times_eq,hm023,mul_zero,zero_add,join_eq,<-eqm013,times_eq,hm013,mul_zero,zero_add,join_eq,<-eqm012,times_eq,hm012,mul_zero,zero_add,atPoint,atPoint,atPoint,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 atPoint η x y p.a*d+atPoint η x y p.b*e+atPoint η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem vanish (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0/\v=0/\w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem needed {u v w:F} (bad:¬(u=0/\v=0/\w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r) :
 atPoint η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr bad
def row0:Row:=⟨[(0,0,elt 0x3b57b1b89169f006),(1,0,elt 0xee9781f0fc6f6f8)],
 [(0,0,elt 0xa16c0cb7f31a441f),(1,0,elt 0x55f0c2ee4bb601e)],
 [(0,0,elt 0x5da9c963f3cfd290),(1,0,elt 0x4604a54f7c68fe53)]⟩
def row1:Row:=⟨[(0,0,elt 0xbf09caa0725b0f54),(0,1,elt 0xee9781f0fc6f6f8),(2,0,elt 0x7f484eab398e64e6)],
 [(0,0,elt 0x553c583e243e1bd7),(0,1,elt 0x55f0c2ee4bb601e),(2,0,elt 0x73b384c34ffb3dee)],
 [(0,0,elt 0x725204af484d875c),(0,1,elt 0x4604a54f7c68fe53),(2,0,elt 0x73bae23d2f978667)]⟩
def row2:Row:=⟨[(0,0,elt 0x3dee6715b2fe18d),(0,2,elt 0x7f484eab398e64e6),(4,0,elt 0x6d6275e193fdcc4a)],
 [(0,0,elt 0x948c15590dc32902),(0,2,elt 0x73b384c34ffb3dee),(4,0,elt 0x8a3ffa57c1e8952)],
 [(0,0,elt 0xbe47e64faee96bd6),(0,2,elt 0x73bae23d2f978667),(4,0,elt 0xace5aae0f10026d1)]⟩
def row3:Row:=⟨[(0,0,elt 0x2666d47d2e1de1f4),(0,4,elt 0x6d6275e193fdcc4a),(8,0,elt 0xf7c40732f4d426d6)],
 [(0,0,elt 0x4a690e019dbbed9),(0,4,elt 0x8a3ffa57c1e8952),(8,0,elt 0x6392b66713c5e648)],
 [(0,0,elt 0x1f94d1fe43b479c7),(0,4,elt 0xace5aae0f10026d1),(8,0,elt 0x21c8e89c19cece14)]⟩
def row4:Row:=⟨[(0,8,elt 0xf7c40732f4d426d6),(16,0,elt 0xb0229d679c8e4a85)],
 [(0,0,1),(0,8,elt 0x6392b66713c5e648),(16,0,elt 0xd0dc75ac22b50459)],
 [(0,0,elt 0x42f5ae8b514a0712),(0,8,elt 0x21c8e89c19cece14),(16,0,elt 0x235da84adbd5db52)]⟩
def row5:Row:=⟨[(0,16,elt 0xb0229d679c8e4a85)],
 [(0,16,elt 0xd0dc75ac22b50459)],
 [(0,0,1),(0,16,elt 0x235da84adbd5db52)]⟩
private theorem okm012:minor row0 row1 row2=m012:=by decide +kernel
private theorem okm013:minor row0 row1 row3=m013:=by decide +kernel
private theorem okm023:minor row0 row2 row3=m023:=by decide +kernel
private theorem uCcO:minor row2 row3 row5=(twice m235r):=by decide +kernel
private theorem uCcP:minor row2 row4 row5=(twice m245r):=by decide +kernel
private theorem uCcQ:minor row3 row4 row5=(twice (twice m345rr)):=by decide +kernel
theorem onlyZero (u v w:F)
 (h0:cond η x y u v w row0)
 (h1:cond η x y u v w row1)
 (h2:cond η x y u v w row2)
 (h3:cond η x y u v w row3)
 (h4:cond η x y u v w row4)
 (h5:cond η x y u v w row5)
 : u=0/\v=0/\w=0:=by
 by_contra nz
 apply uAd6 η x y
 ·have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t
  exact t
 ·have t:=needed η x y nz h0 h1 h3
  rw[okm013] at t
  exact t
 ·have t:=needed η x y nz h0 h2 h3
  rw[okm023] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h5
  rw[uCcO,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h4 h5
  rw[uCcP,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[uCcQ,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
noncomputable abbrev I:=Fin 5 ⊕ Fin 3
noncomputable def orb (q:F[X]):I->F[X]:=
 orbit 4 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0)+(if i=j+1 then y^(2^j) else 0)
theorem extract (q:F[X]) (dq:q.natDegree<=2) (i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i))=
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[<-pow_mul,<-pow_add]
 have co (n:ℕ):(q^(2^(9+j))).coeff (n*2^(9+j))=q.coeff n^(2^(9+j)):=by
  rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,<-Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)<=2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[<-pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet (q:F[X]) (dq:q.natDegree<=2) (j:Fin 3) (k:ℕ) (le:4<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base (q:F[X]) (dq:q.natDegree<=2) (v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=5):
 ∑ j,v j*η (dot 4 w (labels 4 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 4 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,<-ui0]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset:I->ℕ->F
 | .inl j,k => err x y k j.val
 | .inr _,_ => 0
def fixTerm (k:ℕ) (w:List BF64) (j:I):BF64:=
 dot 4 w (labels 4 2 low7 high7 j)+atIndex (labels 4 2 low7 high7 j) (9+k)
theorem late (q:F[X]) (dq:q.natDegree<=2) (v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=5) (k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X] => p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,<-Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,<-mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
   extract q dq,offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
   quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private theorem eqc0:labels 4 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private theorem eqc1:labels 4 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private theorem eqc2:labels 4 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private theorem eqc3:labels 4 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab,elt 0xac146d65da91909b]
private theorem eqc4:labels 4 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem eqc5:labels 4 2 low7 high7 (Sum.inr 0)=c5:=by decide +kernel
private def c6:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private theorem eqc6:labels 4 2 low7 high7 (Sum.inr 1)=c6:=by decide +kernel
private def c7:List BF64:=[0,0,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
private theorem eqc7:labels 4 2 low7 high7 (Sum.inr 2)=c7:=by decide +kernel
def d0:List BF64:=[elt 0x6832297f7d60019a,elt 0x9faab48ce769bd11,elt 0x7b8c6269b1fadabe,elt 0x1ba3a6eab7e94b23,elt 0xad1ef344b12cc854]
theorem uAbG:dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 0))=1:=by rw[eqc0];decide +kernel
theorem uAbH:dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide +kernel
theorem uAbI:dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide +kernel
theorem uAbJ:dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide +kernel
theorem uAbK:dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide +kernel
theorem uAbL:dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 0))=elt 0xee9781f0fc6f6f8:=by rw[eqc5];decide +kernel
theorem uAbM:dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 1))=elt 0x55f0c2ee4bb601e:=by rw[eqc6];decide +kernel
theorem uAbN:dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 2))=elt 0x4604a54f7c68fe53:=by rw[eqc7];decide +kernel
def d1:List BF64:=[elt 0x60d6a3b8be991c01,elt 0xa26a1dfe22d68d31,elt 0x58a5a73b58c49962,elt 0x8fc9a4c6b1229f6e,elt 0xd0c3071a8beb4053]
theorem uAbW:dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide +kernel
theorem uAbX:dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 1))=1:=by rw[eqc1];decide +kernel
theorem uAbY:dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide +kernel
theorem uAbZ:dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide +kernel
theorem uAba:dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide +kernel
theorem uAbb:dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 0))=elt 0x7f484eab398e64e6:=by rw[eqc5];decide +kernel
theorem uAbc:dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 1))=elt 0x73b384c34ffb3dee:=by rw[eqc6];decide +kernel
theorem uAbd:dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 2))=elt 0x73bae23d2f978667:=by rw[eqc7];decide +kernel
def d2:List BF64:=[elt 0x86711028afc37da,elt 0x9dde023456f361e2,elt 0xa0a7c0c7a055a37,elt 0x912bd56e0e7f4b89,elt 0xc43948407f47c065]
theorem uAbe:dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide +kernel
theorem uAbf:dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide +kernel
theorem uAbg:dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 2))=1:=by rw[eqc2];decide +kernel
theorem uAbh:dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide +kernel
theorem uAbi:dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide +kernel
theorem uAbj:dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 0))=elt 0x6d6275e193fdcc4a:=by rw[eqc5];decide +kernel
theorem uAbk:dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 1))=elt 0x8a3ffa57c1e8952:=by rw[eqc6];decide +kernel
theorem uAbl:dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 2))=elt 0xace5aae0f10026d1:=by rw[eqc7];decide +kernel
def d3:List BF64:=[elt 0xe6291d01d7f07400,elt 0x40827364d0400059,elt 0xe7e67e992582eeb1,elt 0xfc70333c63a5cda6,elt 0xc5eac63bc43723d1]
theorem uAbm:dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide +kernel
theorem uAbn:dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide +kernel
theorem uAbo:dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide +kernel
theorem uAbp:dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 3))=1:=by rw[eqc3];decide +kernel
theorem uAbq:dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide +kernel
theorem uAbr:dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 0))=elt 0xf7c40732f4d426d6:=by rw[eqc5];decide +kernel
theorem uAbs:dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 1))=elt 0x6392b66713c5e648:=by rw[eqc6];decide +kernel
theorem uAbt:dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 2))=elt 0x21c8e89c19cece14:=by rw[eqc7];decide +kernel
def d4:List BF64:=[elt 0x3d11d6a20be56478,elt 0x9893d4b8a1aebec1,elt 0xdf533043ce293268,elt 0xe8e7607bde8f07ba,elt 0xd126ff51c2ada2c0]
theorem uAbu:dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide +kernel
theorem uAbv:dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide +kernel
theorem uAbw:dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide +kernel
theorem uAbx:dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide +kernel
theorem uAby:dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 4))=1:=by rw[eqc4];decide +kernel
theorem uAbz:dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 0))=elt 0xb0229d679c8e4a85:=by rw[eqc5];decide +kernel
theorem uAb0:dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 1))=elt 0xd0dc75ac22b50459:=by rw[eqc6];decide +kernel
theorem uAb1:dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 2))=elt 0x235da84adbd5db52:=by rw[eqc7];decide +kernel
def d5:List BF64:=[elt 0xb5a72d4efd27031b,elt 0x58ec376f2305a8ae,elt 0x56e728c76f0bbe6a,elt 0x301daad8120ef3be,elt 0x1aa4c72b5e6781ca]
theorem uAb2:fixTerm 0 d5 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAb3:fixTerm 0 d5 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAb4:fixTerm 0 d5 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAb5:fixTerm 0 d5 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAb6:fixTerm 0 d5 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAb7:fixTerm 0 d5 (Sum.inr 0)=elt 0x3b57b1b89169f006:=by rw[fixTerm,eqc5];decide +kernel
theorem uAb8:fixTerm 0 d5 (Sum.inr 1)=elt 0xa16c0cb7f31a441f:=by rw[fixTerm,eqc6];decide +kernel
theorem uAb9:fixTerm 0 d5 (Sum.inr 2)=elt 0x5da9c963f3cfd290:=by rw[fixTerm,eqc7];decide +kernel
def d6:List BF64:=[elt 0x84378b500bea262e,elt 0xc79721a9aa6b2867,elt 0xb1cbe58d2c04a6b4,elt 0x2de50c49361445f7,elt 0xee7c036a0ba18d6e]
theorem uAcA:fixTerm 1 d6 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcB:fixTerm 1 d6 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcC:fixTerm 1 d6 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcD:fixTerm 1 d6 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcE:fixTerm 1 d6 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcF:fixTerm 1 d6 (Sum.inr 0)=elt 0xbf09caa0725b0f54:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcG:fixTerm 1 d6 (Sum.inr 1)=elt 0x553c583e243e1bd7:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcH:fixTerm 1 d6 (Sum.inr 2)=elt 0x725204af484d875c:=by rw[fixTerm,eqc7];decide +kernel
def d7:List BF64:=[elt 0x1de54302898fe187,elt 0xf56d098ba6a0087c,elt 0x923051ee07f79602,elt 0x8fe591b13cd31dd,elt 0x31e8108bad71d7a2]
theorem uAcI:fixTerm 2 d7 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcJ:fixTerm 2 d7 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcK:fixTerm 2 d7 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcL:fixTerm 2 d7 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcM:fixTerm 2 d7 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcN:fixTerm 2 d7 (Sum.inr 0)=elt 0x3dee6715b2fe18d:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcO:fixTerm 2 d7 (Sum.inr 1)=elt 0x948c15590dc32902:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcP:fixTerm 2 d7 (Sum.inr 2)=elt 0xbe47e64faee96bd6:=by rw[fixTerm,eqc7];decide +kernel
def d8:List BF64:=[elt 0x8d0c4287c98e44f7,elt 0x9e053d19ed6072db,elt 0xd03084a9ddc757a0,elt 0xb0b6d795f64f7d41,elt 0x792b2bc850eb3b8]
theorem uAcQ:fixTerm 3 d8 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcR:fixTerm 3 d8 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcS:fixTerm 3 d8 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcT:fixTerm 3 d8 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcU:fixTerm 3 d8 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcV:fixTerm 3 d8 (Sum.inr 0)=elt 0x2666d47d2e1de1f4:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcW:fixTerm 3 d8 (Sum.inr 1)=elt 0x4a690e019dbbed9:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcX:fixTerm 3 d8 (Sum.inr 2)=elt 0x1f94d1fe43b479c7:=by rw[fixTerm,eqc7];decide +kernel
def d9:List BF64:=[0,0,0,0,0]
theorem uAcY:fixTerm 4 d9 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcZ:fixTerm 4 d9 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAca:fixTerm 4 d9 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcb:fixTerm 4 d9 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcc:fixTerm 4 d9 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcd:fixTerm 4 d9 (Sum.inr 0)=0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAce:fixTerm 4 d9 (Sum.inr 1)=1:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcf:fixTerm 4 d9 (Sum.inr 2)=elt 0x42f5ae8b514a0712:=by rw[fixTerm,eqc7];decide +kernel
def d10:List BF64:=[0,0,0,0,0]
theorem uAbO:fixTerm 5 d10 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAbP:fixTerm 5 d10 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAbQ:fixTerm 5 d10 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAbR:fixTerm 5 d10 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAbS:fixTerm 5 d10 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAbT:fixTerm 5 d10 (Sum.inr 0)=0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAbU:fixTerm 5 d10 (Sum.inr 1)=0:=by rw[fixTerm,eqc6];decide +kernel
theorem uAbV:fixTerm 5 d10 (Sum.inr 2)=1:=by rw[fixTerm,eqc7];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
variable (q:F[X]) (dq:q.natDegree<=2) (v:I -> F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem uAB8:v (Sum.inl 0)=v (Sum.inr 0)*η (elt 0xee9781f0fc6f6f8)+v (Sum.inr 1)*η (elt 0x55f0c2ee4bb601e)+v (Sum.inr 2)*η (elt 0x4604a54f7c68fe53):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uAB9:v (Sum.inl 1)=v (Sum.inr 0)*η (elt 0x7f484eab398e64e6)+v (Sum.inr 1)*η (elt 0x73b384c34ffb3dee)+v (Sum.inr 2)*η (elt 0x73bae23d2f978667):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACA:v (Sum.inl 2)=v (Sum.inr 0)*η (elt 0x6d6275e193fdcc4a)+v (Sum.inr 1)*η (elt 0x8a3ffa57c1e8952)+v (Sum.inr 2)*η (elt 0xace5aae0f10026d1):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACB:v (Sum.inl 3)=v (Sum.inr 0)*η (elt 0xf7c40732f4d426d6)+v (Sum.inr 1)*η (elt 0x6392b66713c5e648)+v (Sum.inr 2)*η (elt 0x21c8e89c19cece14):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACC:v (Sum.inl 4)=v (Sum.inr 0)*η (elt 0xb0229d679c8e4a85)+v (Sum.inr 1)*η (elt 0xd0dc75ac22b50459)+v (Sum.inr 2)*η (elt 0x235da84adbd5db52):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem check0:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d5 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz] at h
 simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check1:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d6 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=(q.coeff 2^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz,uAB9 η q dq v hz] at h
 simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check2:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d7 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=(q.coeff 2^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB9 η q dq v hz,uACA η q dq v hz] at h
 simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check3:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d8 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=(q.coeff 2^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACA η q dq v hz,uACB η q dq v hz] at h
 simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check4:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d9 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=(q.coeff 2^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACB η q dq v hz,uACC η q dq v hz] at h
 simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check5:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d10 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=(q.coeff 2^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACC η q dq v hz] at h
 simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
theorem independent (ne:v≠0):False:=by
 have g:=onlyZero η _ _ _ _ _
  (check0 η q dq v hz)
  (check1 η q dq v hz)
  (check2 η q dq v hz)
  (check3 η q dq v hz)
  (check4 η q dq v hz)
  (check5 η q dq v hz)
 apply ne
 funext j
 obtain ⟨g0,g1,g2⟩:=g
 rcases j with j|j
 ·fin_cases j
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB8 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB9 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACA η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACB η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACC η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
theorem uDCV {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have top1:2^4*S.U.natDegree<=2^(7+7):=by omega
 have top2:2^2*S.J.natDegree<=2^(7+7):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low7+q^(2^9)
 let v:=linear η high7+q
 apply sparse_cut S (orbit 4 2 u v) 7 7
 ·rintro (i|i)
  ·exact ((ueW η low7).add ((u1C (dq.trans dp)).twist 9)).twist _
  ·exact ((ueW η high7).add (u1C (dq.trans dp))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=4 by omega))).trans top1
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=2 by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 ·simp
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAoE
open Polynomial ucw uoI ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem uAVm {a:F[X]} (ha:0<a.natDegree):a≠0:=by
 intro z;rw[z,natDegree_zero] at ha;omega
private theorem lead74 {a b c h:F[X]} (an:a≠0)
 (db:b.natDegree<=16) (dc:c.natDegree<=16) (dh:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have hn:h≠0:=uAVm (by omega)
 have d0:=natDegree_mul an (pow_ne_zero 2 hn)
 rw[natDegree_pow,dh] at d0
 have d1:(b*h).natDegree<=144:=natDegree_mul_le.trans (by omega)
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))]
 omega
private theorem uA85 {a b c A B D h w e p:F[X]}
 (cp:IsCoprime e p) (wn:w≠0)
 (lo:161<=e.natDegree) (hi:e.natDegree<=198) (cmp:p.natDegree<=e.natDegree)
 (da:a.natDegree<=16) (db:b.natDegree<=16) (dc:c.natDegree<=16)
 (dA:A.natDegree<=16) (dB:B.natDegree<=16) (dD:D.natDegree<=16)
 (dh:h.natDegree=128)
 (eq:a*h^2+b*h+c=w*e) (eq':A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have an:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
   (show b.natDegree+h.natDegree<=144 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at eq
  rw[eq,natDegree_mul wn en] at t;omega
 have sz:=lead74 an db dc dh
 rw[eq,natDegree_mul wn en] at sz
 have lead:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  ·simp [z]
  have v:=lead74 z dB dD dh
  rw[eq'] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree<=32:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*eq'-A*eq
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*eq'-(A*h+B)*eq
 have det:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have sz0:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree<=a.natDegree+48:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z
  rw[z,zero_mul] at det
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero det.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left wn
  have dv:e∣a:=cp.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv an
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have rel:p*U=e*V:=by
  apply mul_left_cancel₀ wn
  unfold U V
  linear_combination det-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul an hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have nz:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn nz
  have dn0:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at d0
  omega
 let X₀:=M*(a*h+b)^2+Q*a^2
 let X₁:=M*(A*h+B)^2+Q*A^2
 have two:(2:F[X])=0:=CharTwo.two_eq_zero
 have sq0:U^2=M*X₀:=by
  unfold U X₀
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N a,<-det];ring
 have sq1:V^2=M*X₁:=by
  unfold V X₁
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N A,<-det];ring
 have nz:X₀≠0:=by intro q;apply pow_ne_zero 2 un;rw[sq0,q,mul_zero]
 have cross:p^2*X₀=e^2*X₁:=by
  apply mul_left_cancel₀ mn
  rw[mul_left_comm,<-sq0,mul_left_comm M,<-sq1,<-mul_pow,<-mul_pow,rel]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow cp
 have div:e^2∣X₀:=pc.dvd_of_dvd_mul_left ⟨X₁,cross⟩
 have bound:=natDegree_le_of_dvd div nz
 rw[natDegree_pow] at bound
 have row:(a*h+b).natDegree<=144:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:X₀.natDegree<=320:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
theorem uAeP (i:ℕ) (p q:F[X]) :
 residue 128 i (p*q ^ 128)=residue 128 i p*q ^ 128:=by
 ext n
 rw [coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q ^ 128).coeff v=0
  ·rw [z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v (by simpa using z)
  norm_num at hk
  rw [coeff_residue,ite_eq_left (show u % 128=i by omega)]
 ·symm
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q ^ 128).coeff v=0
  ·rw [z,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v (by simpa using z)
  norm_num at hk
  rw [coeff_residue,ite_eq_right (show u % 128 ≠ i by omega),zero_mul]
private theorem uDH5 [PerfectRing F 2] (i:ℕ) (p:F[X]) :
 ∃ q:F[X],residue 128 i p=Polynomial.X ^ i*q ^ 128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw [residue_add,ea,eb,show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n % 128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp [coeff_residue,eq]
    ·simp [coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z ^ 128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X ^ (n / 128),?_⟩
   rw [h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,
    show i+n / 128*128=n by omega]
  ·refine ⟨0,?_⟩
   rw [zero_pow (by decide:(128:ℕ) ≠ 0),mul_zero]
   ext j
   by_cases k:n=j
   ·subst j;simp [coeff_residue,eq]
   ·simp [coeff_residue,coeff_monomial,k]
theorem u8h [PerfectRing F 2] (i:ℕ) (p:F[X]) :
 ∃ q:F[X],residue 128 i p=Polynomial.X ^ i*q ^ 128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=uDH5 i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp [zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw [e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem uBCP {A2 A1 C0 W p h a2 a1 c0 w:F[X]} {i:ℕ}
 (e:A2*(h ^ 2) ^ 128+A1*h ^ 128+C0=W*p ^ 128)
 (ea2:residue 128 i A2=Polynomial.X ^ i*a2 ^ 128)
 (ea1:residue 128 i A1=Polynomial.X ^ i*a1 ^ 128)
 (ec0:residue 128 i C0=Polynomial.X ^ i*c0 ^ 128)
 (ew:residue 128 i W=Polynomial.X ^ i*w ^ 128) :
 a2*h ^ 2+a1*h+c0=w*p:=by
 have sm:=congrArg (residue 128 i) e
 rw [residue_add,residue_add,uAeP,uAeP,uAeP,
  ea2,ea1,ec0,ew,mul_assoc,mul_assoc,mul_assoc,<- mul_add,<- mul_add] at sm
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) sm
 have r:a2*h ^ 2+a1*h+c0=w*p:=by
  have pe:(a2*h ^ 2+a1*h+c0) ^ (2 ^ 7)=(w*p) ^ (2 ^ 7):=by
   rw [add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow]
   exact s
  have z:(a2*h ^ 2+a1*h+c0-w*p) ^ (2 ^ 7)=0:=by
   rw [sub_pow_char_pow _ _ 7,pe,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 exact r
private theorem uDAV [PerfectRing F 2] (η : BF64 →+* F)
 {A2 A1 A0 B2 B1 B0 W p e U:F[X]}
 (dA2:A2.natDegree<=1980) (dA1:A1.natDegree<=1980) (dA0:A0.natDegree<=1980)
 (dB2:B2.natDegree<=1980) (dB1:B1.natDegree<=1980) (dB0:B0.natDegree<=1980)
 (lo:20608<=U.natDegree) (wn:W ≠ 0) (cp:IsCoprime e p)
 (hi:U.natDegree<=25408) (top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
 (e1:A2*(linear η high5) ^ 2+A1*linear η high5+A0=W*e ^ 128)
 (e2:B2*(linear η high5) ^ 2+B1*linear η high5+B0=W*U)
 (eu:U=linear η low5*e ^ 128+p ^ 128)
 : False:=by
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dh:h.natDegree=128:=udv η top52 7 (by decide) (by decide +kernel)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
 have hHi2:(linear η high5) ^ 2=y ^ 2+(h ^ 2) ^ 128:=by
  rw [ukN.split η,add_pow_char];ring
 let C0:=A0+A1*y+A2*y ^ 2
 let B2':=B2+l*A2
 let B1':=B1+l*A1
 let D0:=B0+l*A0+B1' * y+B2' * y ^ 2
 have dC0:C0.natDegree<=2108:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
  ·exact natDegree_mul_le.trans (by omega)
  ·exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
 have dB2' : B2'.natDegree<=2044:=
  (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dB1' : B1'.natDegree<=2044:=
  (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dD0:D0.natDegree<=2172:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  ·exact natDegree_mul_le.trans (by omega)
  ·exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
 have eq1:A2*(h ^ 2) ^ 128+A1*h ^ 128+C0=W*e ^ 128:=by
  rw [hHi2,ukN.split η] at e1
  unfold C0;change A2*(y ^ 2+(h ^ 2) ^ 128)+A1*(y+h ^ 128)+A0=W*e ^ 128 at e1
  linear_combination e1
 have eq2:B2' * (h ^ 2) ^ 128+B1' * h ^ 128+D0=W*p ^ 128:=by
  rw [hHi2,ukN.split η,eu] at e2
  change B2*(y ^ 2+(h ^ 2) ^ 128)+B1*(y+h ^ 128)+B0=W*(l*e ^ 128+p ^ 128) at e2
  unfold B2' B1' D0
  linear_combination e2+l*eq1+(l*W*e ^ 128)*h2F
 let i:=W.natDegree%128
 obtain ⟨a,ea,da⟩:=u8h i A2
 obtain ⟨b,eb,db⟩:=u8h i A1
 obtain ⟨c,ec,dc⟩:=u8h i C0
 obtain ⟨A,eA,dA⟩:=u8h i B2'
 obtain ⟨B,eB,dB⟩:=u8h i B1'
 obtain ⟨D,eD,dD⟩:=u8h i D0
 obtain ⟨w,ew,dw⟩:=u8h i W
 have nz:w≠0:=by
  intro z
  have topW:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
  have same:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  rw[ew,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero,coeff_zero] at same
  exact topW same.symm
 have u:=uBCP eq1 ea eb ec ew
 have v:=uBCP eq2 eA eB eD ew
 obtain ge|gp:=le_total p.natDegree e.natDegree
 ·exact uA85 cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) dh u v
 exact uA85 cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) dh v u
variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear
private theorem uAib [PerfectRing F 2] (f:Frame S 128 16384 Hi Lo p)
 (lo:20608<=S.U.natDegree) (de:S.e.natDegree<=198) (dp:p.natDegree<=198)
 (hi:S.U.natDegree<=25408)
 {A2 A1 A0 B2 B1 B0:F[X]}
 (dA2:A2.natDegree<=1980) (dA1:A1.natDegree<=1980) (dA0:A0.natDegree<=1980)
 (dB2:B2.natDegree<=1980) (dB1:B1.natDegree<=1980) (dB0:B0.natDegree<=1980)
 (eq:(A2*Hi ^ 2+A1*Hi+A0)*S.U=(B2*Hi ^ 2+B1*Hi+B0)*S.e ^ S.ℓ) :
 A2=0/\A1=0/\A0=0/\B2=0/\B1=0/\B0=0:=by
 have ex:S.e ^ S.ℓ ∣ A2*Hi ^ 2+A1*Hi+A0:=
  f.redU.symm.dvd_of_dvd_mul_right ⟨B2*Hi ^ 2+B1*Hi+B0,by rw [eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw [mul_comm (S.e ^ S.ℓ)] at hw
 have hx:B2*Hi ^ 2+B1*Hi+B0=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw [<- eq,hw];ring
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have nh:Hi ≠ 0:=by intro z;rw [z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 ·have low (a2 a1 a0:F[X]) (d2:a2.natDegree<=1980) (d1:a1.natDegree<=1980) (d0:a0.natDegree<=1980)
   (he:a2*Hi ^ 2+a1*Hi+a0=0):a2=0/\a1=0/\a0=0:=by
   have ha2:a2=0:=by
    by_contra nz
    have top:32768<=(a2*Hi ^ 2).natDegree:=by
     rw [natDegree_mul nz (pow_ne_zero 2 nh),natDegree_pow,dh];omega
    have rest:(a1*Hi+a0).natDegree<=18364:=
     (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
    have hlt:(a1*Hi+a0).natDegree < (a2*Hi ^ 2).natDegree:=by omega
    have d':=natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show a2*Hi ^ 2+(a1*Hi+a0)=0 by linear_combination he,natDegree_zero] at d'
    omega
   rw [ha2,zero_mul,zero_add] at he
   have ha1:a1=0:=by
    by_contra nz
    have hlt:a0.natDegree < (a1*Hi).natDegree:=by rw [natDegree_mul nz nh,dh];omega
    have d':=natDegree_add_eq_left_of_natDegree_lt hlt
    rw [he,natDegree_zero,natDegree_mul nz nh,dh] at d'
    omega
   rw [ha1,zero_mul,zero_add] at he
   exact ⟨ha2,ha1,he⟩
  rw [wn,zero_mul] at hw hx
  obtain ⟨a2,a1,a0⟩:=low A2 A1 A0 dA2 dA1 dA0 hw
  obtain ⟨b2,b1,b0⟩:=low B2 B1 B0 dB2 dB1 dB0 hx
  exact ⟨a2,a1,a0,b2,b1,b0⟩
 rw [f.len] at hw
 have cop:IsCoprime S.e p:=by
  obtain ⟨u,v,eq⟩:=f.red
  rw[f.ej] at eq
  refine ⟨u*Hi+v,u,?_⟩
  linear_combination eq
 exact False.elim (uDAV η dA2 dA1 dA0 dB2 dB1 dB0 lo wn cop hi f.top hw hx
  (by rw [f.eu,f.len]))
theorem uC8x [PerfectRing F 2] (f:Frame S 128 16384 Hi Lo p)
 (lo:20992<=S.U.natDegree) (hi:S.U.natDegree < 25088) :
 Cut S ((32768+S.U.natDegree+10*(S.U.natDegree / 128)) / 5):=by
 let c:=S.U.natDegree / 128
 have t:=f.top
 have cm:c<=195:=by unfold c;omega
 have dc:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have de:S.e.natDegree<=195:=by omega
 have dp:p.natDegree<=195:=by omega
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have ax:=f.u4e dh (by decide) c dc
 by_contra no
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Bool × Fin (10*c+1)):F[X]:=
  Hi ^ z.1.val*pick S.U (S.e ^ S.ℓ) z.2.1*Polynomial.X ^ z.2.2.val
 have pk (z):Packed S 2 S.ℓ (2*c+10*c) (B z):=by
  have p1:Packed S 2 0 (2*c) (Hi ^ z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
 have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ ?_
   ·rw [natDegree_pow,dh];have:=z.1.isLt;omega
   ·unfold pick;split
    ·exact le_rfl
    ·rw [natDegree_pow,f.len];omega
  ·rw [natDegree_X_pow];have:=z.2.2.isLt;omega
 have ind (w:Fin 3 × Bool × Fin (10*c+1)->F) (hn:w ≠ 0):(∑ z,C (w z)*B z) ≠ 0:=by
  let r (i:Fin 3) (j:Bool):F[X]:=row (fun t => w (i,j,t))
  have eq:(∑ z,C (w z)*B z)=
   (r 2 true*Hi ^ 2+r 1 true*Hi+r 0 true)*S.U +
   (r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ:=by
   rw [Fintype.sum_prod_type]
   simp only [Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
   have mk (i:Fin 3) (j:Bool) :
    (∑ t:Fin (10*c+1),C (w (i,j,t))*B (i,j,t))=
     r i j*Hi ^ i.val*pick S.U (S.e ^ S.ℓ) j:=by
    unfold r row
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    unfold B;ring
   simp only [mk,pick,ite_true,Bool.false_eq_true,ite_false,
    Fin.val_zero,Fin.val_one,Fin.val_two]
   ring
  intro z
  rw [eq] at z
  have rd (i:Fin 3) (j:Bool):(r i j).natDegree<=1980:=(row_deg _).trans (by omega)
  have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
  obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib η f (by omega) (by omega) (by omega) (by omega)
   (rd 2 true) (rd 1 true) (rd 0 true) (rd 2 false) (rd 1 false) (rd 0 false)
   (by linear_combination z-((r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ)*h2F)
  have zr : ∀ (i:Fin 3) (j:Bool),r i j=0:=by
   intro i j
   fin_cases i <;> cases j
   ·exact b0
   ·exact a0
   ·exact b1
   ·exact a1
   ·exact b2
   ·exact a2
  apply hn
  funext ⟨i,j,t⟩
  exact row_zero _ (zr i j) t
 have count:(2*c+10*c+1)*5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2*c+10*c) 5 _ pk top ind
  (by rw [f.len];decide) count
 exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
theorem uC8x75 [PerfectRing F 2] (f:Frame S 128 16384 Hi Lo p)
 (lo:20608<=S.U.natDegree) (hi:S.U.natDegree<=25408) :
 Cut S ((32768+S.U.natDegree+10*(S.U.natDegree / 128)) / 5):=by
 let c:=S.U.natDegree / 128
 have t:=f.top
 have cm:c<=198:=by unfold c;omega
 have dc:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have de:S.e.natDegree<=198:=by omega
 have dp:p.natDegree<=198:=by omega
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have ax:=f.u4e dh (by decide) c dc
 by_contra no
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Bool × Fin (10*c+1)):F[X]:=
  Hi ^ z.1.val*pick S.U (S.e ^ S.ℓ) z.2.1*Polynomial.X ^ z.2.2.val
 have pk (z):Packed S 2 S.ℓ (2*c+10*c) (B z):=by
  have p1:Packed S 2 0 (2*c) (Hi ^ z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
 have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ ?_
   ·rw [natDegree_pow,dh];have:=z.1.isLt;omega
   ·unfold pick;split
    ·exact le_rfl
    ·rw [natDegree_pow,f.len];omega
  ·rw [natDegree_X_pow];have:=z.2.2.isLt;omega
 have ind (w:Fin 3 × Bool × Fin (10*c+1)->F) (hn:w ≠ 0):(∑ z,C (w z)*B z) ≠ 0:=by
  let r (i:Fin 3) (j:Bool):F[X]:=row (fun t => w (i,j,t))
  have eq:(∑ z,C (w z)*B z)=
   (r 2 true*Hi ^ 2+r 1 true*Hi+r 0 true)*S.U +
   (r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ:=by
   rw [Fintype.sum_prod_type]
   simp only [Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
   have mk (i:Fin 3) (j:Bool) :
    (∑ t:Fin (10*c+1),C (w (i,j,t))*B (i,j,t))=
     r i j*Hi ^ i.val*pick S.U (S.e ^ S.ℓ) j:=by
    unfold r row
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    unfold B;ring
   simp only [mk,pick,ite_true,Bool.false_eq_true,ite_false,
    Fin.val_zero,Fin.val_one,Fin.val_two]
   ring
  intro z
  rw [eq] at z
  have rd (i:Fin 3) (j:Bool):(r i j).natDegree<=1980:=(row_deg _).trans (by omega)
  have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
  obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib η f lo de dp hi
   (rd 2 true) (rd 1 true) (rd 0 true) (rd 2 false) (rd 1 false) (rd 0 false)
   (by linear_combination z-((r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ)*h2F)
  have zr : ∀ (i:Fin 3) (j:Bool),r i j=0:=by
   intro i j
   fin_cases i <;> cases j
   ·exact b0
   ·exact a0
   ·exact b1
   ·exact a1
   ·exact b2
   ·exact a2
  apply hn
  funext ⟨i,j,t⟩
  exact row_zero _ (zr i j) t
 have count:(2*c+10*c+1)*5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2*c+10*c) 5 _ pk top ind
  (by rw [f.len];decide) count
 exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
private theorem lead74_hi {a b c h:F[X]} (an:a≠0)
 (db:b.natDegree<=17) (dc:c.natDegree<=17) (dh:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have hn:h≠0:=uAVm (by omega)
 have d0:=natDegree_mul an (pow_ne_zero 2 hn)
 rw[natDegree_pow,dh] at d0
 have d1:(b*h).natDegree<=145:=natDegree_mul_le.trans (by omega)
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))]
 omega
private theorem uA85_hi {a b c A B D h w e p:F[X]}
 (cp:IsCoprime e p) (wn:w≠0)
 (lo:163<=e.natDegree) (hi:e.natDegree<=204) (cmp:p.natDegree<=e.natDegree)
 (da:a.natDegree<=17) (db:b.natDegree<=17) (dc:c.natDegree<=17)
 (dA:A.natDegree<=17) (dB:B.natDegree<=17) (dD:D.natDegree<=17)
 (dh:h.natDegree=128)
 (eq:a*h^2+b*h+c=w*e) (eq':A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have an:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
   (show b.natDegree+h.natDegree<=145 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at eq
  rw[eq,natDegree_mul wn en] at t;omega
 have sz:=lead74_hi an db dc dh
 rw[eq,natDegree_mul wn en] at sz
 have lead:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  ·simp [z]
  have v:=lead74_hi z dB dD dh
  rw[eq'] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree<=34:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*eq'-A*eq
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*eq'-(A*h+B)*eq
 have det:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have sz0:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree<=a.natDegree+51:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z
  rw[z,zero_mul] at det
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero det.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left wn
  have dv:e∣a:=cp.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv an
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have rel:p*U=e*V:=by
  apply mul_left_cancel₀ wn
  unfold U V
  linear_combination det-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul an hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have nz:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn nz
  have dn0:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at d0
  omega
 let X₀:=M*(a*h+b)^2+Q*a^2
 let X₁:=M*(A*h+B)^2+Q*A^2
 have two:(2:F[X])=0:=CharTwo.two_eq_zero
 have sq0:U^2=M*X₀:=by
  unfold U X₀
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N a,<-det];ring
 have sq1:V^2=M*X₁:=by
  unfold V X₁
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N A,<-det];ring
 have nz:X₀≠0:=by intro q;apply pow_ne_zero 2 un;rw[sq0,q,mul_zero]
 have cross:p^2*X₀=e^2*X₁:=by
  apply mul_left_cancel₀ mn
  rw[mul_left_comm,<-sq0,mul_left_comm M,<-sq1,<-mul_pow,<-mul_pow,rel]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow cp
 have div:e^2∣X₀:=pc.dvd_of_dvd_mul_left ⟨X₁,cross⟩
 have bound:=natDegree_le_of_dvd div nz
 rw[natDegree_pow] at bound
 have row:(a*h+b).natDegree<=145:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:X₀.natDegree<=324:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
private theorem uDAV_hi [PerfectRing F 2] (η : BF64 →+* F)
 {A2 A1 A0 B2 B1 B0 W p e U:F[X]}
 (dA2:A2.natDegree<=2040) (dA1:A1.natDegree<=2040) (dA0:A0.natDegree<=2040)
 (dB2:B2.natDegree<=2040) (dB1:B1.natDegree<=2040) (dB0:B0.natDegree<=2040)
 (lo:20864<=U.natDegree) (wn:W ≠ 0) (cp:IsCoprime e p)
 (hi:U.natDegree<=26239) (top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
 (e1:A2*(linear η high5) ^ 2+A1*linear η high5+A0=W*e ^ 128)
 (e2:B2*(linear η high5) ^ 2+B1*linear η high5+B0=W*U)
 (eu:U=linear η low5*e ^ 128+p ^ 128)
 : False:=by
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dh:h.natDegree=128:=udv η top52 7 (by decide) (by decide +kernel)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
 have hHi2:(linear η high5) ^ 2=y ^ 2+(h ^ 2) ^ 128:=by
  rw [ukN.split η,add_pow_char];ring
 let C0:=A0+A1*y+A2*y ^ 2
 let B2':=B2+l*A2
 let B1':=B1+l*A1
 let D0:=B0+l*A0+B1' * y+B2' * y ^ 2
 have dC0:C0.natDegree<=2168:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
  ·exact natDegree_mul_le.trans (by omega)
  ·exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
 have dB2' : B2'.natDegree<=2104:=
  (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dB1' : B1'.natDegree<=2104:=
  (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dD0:D0.natDegree<=2232:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  ·exact natDegree_mul_le.trans (by omega)
  ·exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
 have eq1:A2*(h ^ 2) ^ 128+A1*h ^ 128+C0=W*e ^ 128:=by
  rw [hHi2,ukN.split η] at e1
  unfold C0;change A2*(y ^ 2+(h ^ 2) ^ 128)+A1*(y+h ^ 128)+A0=W*e ^ 128 at e1
  linear_combination e1
 have eq2:B2' * (h ^ 2) ^ 128+B1' * h ^ 128+D0=W*p ^ 128:=by
  rw [hHi2,ukN.split η,eu] at e2
  change B2*(y ^ 2+(h ^ 2) ^ 128)+B1*(y+h ^ 128)+B0=W*(l*e ^ 128+p ^ 128) at e2
  unfold B2' B1' D0
  linear_combination e2+l*eq1+(l*W*e ^ 128)*h2F
 let i:=W.natDegree%128
 obtain ⟨a,ea,da⟩:=u8h i A2
 obtain ⟨b,eb,db⟩:=u8h i A1
 obtain ⟨c,ec,dc⟩:=u8h i C0
 obtain ⟨A,eA,dA⟩:=u8h i B2'
 obtain ⟨B,eB,dB⟩:=u8h i B1'
 obtain ⟨D,eD,dD⟩:=u8h i D0
 obtain ⟨w,ew,dw⟩:=u8h i W
 have nz:w≠0:=by
  intro z
  have topW:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
  have same:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  rw[ew,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero,coeff_zero] at same
  exact topW same.symm
 have u:=uBCP eq1 ea eb ec ew
 have v:=uBCP eq2 eA eB eD ew
 obtain ge|gp:=le_total p.natDegree e.natDegree
 ·exact uA85_hi cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) dh u v
 exact uA85_hi cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) dh v u
private theorem uAib_hi [PerfectRing F 2] (f:Frame S 128 16384 Hi Lo p)
 (lo:20864<=S.U.natDegree) (de:S.e.natDegree<=204) (dp:p.natDegree<=204)
 (hi:S.U.natDegree<=26239)
 {A2 A1 A0 B2 B1 B0:F[X]}
 (dA2:A2.natDegree<=2040) (dA1:A1.natDegree<=2040) (dA0:A0.natDegree<=2040)
 (dB2:B2.natDegree<=2040) (dB1:B1.natDegree<=2040) (dB0:B0.natDegree<=2040)
 (eq:(A2*Hi ^ 2+A1*Hi+A0)*S.U=(B2*Hi ^ 2+B1*Hi+B0)*S.e ^ S.ℓ) :
 A2=0/\A1=0/\A0=0/\B2=0/\B1=0/\B0=0:=by
 have ex:S.e ^ S.ℓ ∣ A2*Hi ^ 2+A1*Hi+A0:=
  f.redU.symm.dvd_of_dvd_mul_right ⟨B2*Hi ^ 2+B1*Hi+B0,by rw [eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw [mul_comm (S.e ^ S.ℓ)] at hw
 have hx:B2*Hi ^ 2+B1*Hi+B0=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw [<- eq,hw];ring
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have nh:Hi ≠ 0:=by intro z;rw [z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 ·have low (a2 a1 a0:F[X]) (d2:a2.natDegree<=2040) (d1:a1.natDegree<=2040) (d0:a0.natDegree<=2040)
   (he:a2*Hi ^ 2+a1*Hi+a0=0):a2=0/\a1=0/\a0=0:=by
   have ha2:a2=0:=by
    by_contra nz
    have top:32768<=(a2*Hi ^ 2).natDegree:=by
     rw [natDegree_mul nz (pow_ne_zero 2 nh),natDegree_pow,dh];omega
    have rest:(a1*Hi+a0).natDegree<=18424:=
     (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
    have hlt:(a1*Hi+a0).natDegree < (a2*Hi ^ 2).natDegree:=by omega
    have d':=natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show a2*Hi ^ 2+(a1*Hi+a0)=0 by linear_combination he,natDegree_zero] at d'
    omega
   rw [ha2,zero_mul,zero_add] at he
   have ha1:a1=0:=by
    by_contra nz
    have hlt:a0.natDegree < (a1*Hi).natDegree:=by rw [natDegree_mul nz nh,dh];omega
    have d':=natDegree_add_eq_left_of_natDegree_lt hlt
    rw [he,natDegree_zero,natDegree_mul nz nh,dh] at d'
    omega
   rw [ha1,zero_mul,zero_add] at he
   exact ⟨ha2,ha1,he⟩
  rw [wn,zero_mul] at hw hx
  obtain ⟨a2,a1,a0⟩:=low A2 A1 A0 dA2 dA1 dA0 hw
  obtain ⟨b2,b1,b0⟩:=low B2 B1 B0 dB2 dB1 dB0 hx
  exact ⟨a2,a1,a0,b2,b1,b0⟩
 rw [f.len] at hw
 have cop:IsCoprime S.e p:=by
  obtain ⟨u,v,eq⟩:=f.red
  rw[f.ej] at eq
  refine ⟨u*Hi+v,u,?_⟩
  linear_combination eq
 exact False.elim (uDAV_hi η dA2 dA1 dA0 dB2 dB1 dB0 lo wn cop hi f.top hw hx
  (by rw [f.eu,f.len]))
theorem uC8x75_hi [PerfectRing F 2] (f:Frame S 128 16384 Hi Lo p)
 (lo:20864<=S.U.natDegree) (hi:S.U.natDegree<=26239) :
 Cut S ((32768+S.U.natDegree+10*(S.U.natDegree / 128)) / 5):=by
 let c:=S.U.natDegree / 128
 have t:=f.top
 have cm:c<=204:=by unfold c;omega
 have dc:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have de:S.e.natDegree<=204:=by omega
 have dp:p.natDegree<=204:=by omega
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have ax:=f.u4e dh (by decide) c dc
 by_contra no
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Bool × Fin (10*c+1)):F[X]:=
  Hi ^ z.1.val*pick S.U (S.e ^ S.ℓ) z.2.1*Polynomial.X ^ z.2.2.val
 have pk (z):Packed S 2 S.ℓ (2*c+10*c) (B z):=by
  have p1:Packed S 2 0 (2*c) (Hi ^ z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
 have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ ?_
   ·rw [natDegree_pow,dh];have:=z.1.isLt;omega
   ·unfold pick;split
    ·exact le_rfl
    ·rw [natDegree_pow,f.len];omega
  ·rw [natDegree_X_pow];have:=z.2.2.isLt;omega
 have ind (w:Fin 3 × Bool × Fin (10*c+1)->F) (hn:w ≠ 0):(∑ z,C (w z)*B z) ≠ 0:=by
  let r (i:Fin 3) (j:Bool):F[X]:=row (fun t => w (i,j,t))
  have eq:(∑ z,C (w z)*B z)=
   (r 2 true*Hi ^ 2+r 1 true*Hi+r 0 true)*S.U +
   (r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ:=by
   rw [Fintype.sum_prod_type]
   simp only [Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
   have mk (i:Fin 3) (j:Bool) :
    (∑ t:Fin (10*c+1),C (w (i,j,t))*B (i,j,t))=
     r i j*Hi ^ i.val*pick S.U (S.e ^ S.ℓ) j:=by
    unfold r row
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    unfold B;ring
   simp only [mk,pick,ite_true,Bool.false_eq_true,ite_false,
    Fin.val_zero,Fin.val_one,Fin.val_two]
   ring
  intro z
  rw [eq] at z
  have rd (i:Fin 3) (j:Bool):(r i j).natDegree<=2040:=(row_deg _).trans (by omega)
  have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
  obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib_hi η f lo de dp hi
   (rd 2 true) (rd 1 true) (rd 0 true) (rd 2 false) (rd 1 false) (rd 0 false)
   (by linear_combination z-((r 2 false*Hi ^ 2+r 1 false*Hi+r 0 false)*S.e ^ S.ℓ)*h2F)
  have zr : ∀ (i:Fin 3) (j:Bool),r i j=0:=by
   intro i j
   fin_cases i <;> cases j
   ·exact b0
   ·exact a0
   ·exact b1
   ·exact a1
   ·exact b2
   ·exact a2
  apply hn
  funext ⟨i,j,t⟩
  exact row_zero _ (zr i j) t
 have count:(2*c+10*c+1)*5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2*c+10*c) 5 _ pk top ind
  (by rw [f.len];decide) count
 exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.uAoE
end
section
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem uA2h (G U:K[X]) (sites:Finset L):Mass G U sites<=(U.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
private theorem fine64 (J U:K[X]) (j:ℕ) (jn:J≠0) (ys:U.Separable)
 (sites:Finset L):Mass (J^(2^j)) U sites<=(J.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((J.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split
  ·next pos =>
    have pos':0<((J ^ (2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J ^ (2^j)).map jK).eval x)=0:=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact (pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 g2Rank16:H=16->
  (17248<=y\/y<4500\/4096*m<=2097152+2131*y)/\
  (15232<=y\/448*m<=2097152+199*y)/\
  (36000<=y\/y<17248\/576*m<=2097152+265*y)
 joint64_35_coarse:H=64->4*z+8192<=y\/y=4*z+1024\/y=4*z+2048\/y=4*z+4096\/896*m<=1048576+263*y
 joint64_35:H=64->4*z+16640<=y\/
  (y=4*z+16384/\16640<=y)\/
  32768<=y\/
  896*m<=1048576+263*y\/
  (y=4*z+2048/\3840*m<=6291456+813*y)\/
  ((y=4*z+4096\/4*z+8192<=y)/\1408*m<=2097152+395*y)\/
  (y=4*z+8192/\12288<=y/\1792*m<=6291456+277*y)
 joint32_g5:H=32->y<=16384\/32768<=y\/4*z+32768<=y\/704*m<=2097152+203*y\/
  (y=4*z+1024/\46*m<=115711+15*y)\/(y=4*z+8192/\100*m<=45*y)\/
  (y=4*z+16384/\(m<=y-15616\/13*m<=6*y\/11*m<=81919+y))\/
  (y=4*z+24576/\(9*m<=73727+y\/7*m<=57343+y))
 joint32_g5_sharp:H=32->y<=16384\/32768<=y\/4*z+32768<=y\/704*m<=2097152+203*y\/
  (y=4*z+1024/\46*m<=115711+15*y)\/(y=4*z+8192/\100*m<=45*y)\/
  (y=4*z+16384/\(m<=y-15616\/24*m+2049<=11*y\/64*m+26625<=30*y\/61*m+63489<=30*y\/11*m<=81919+y))\/
  (y=4*z+24576/\((y<=29183/\9*m<=73727+y)\/(29184<=y/\7*m<=57343+y)))
 joint64_76:H=64->4*z+16384<=y\/1408*m<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint32_76:H=32->4*z+4096<=y\/704*m<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*m<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 joint256_76:H=256->(z=0\/1536<y\/m<=148)/\(z=0\/2560<y\/1023*m<=30783+93*y)/\(z=0\/3584<y\/1023*m<=30783+108*y)/\(z=0\/4608<y\/1023*m<=30783+123*y)
 direct:m<=y
 fine2048:2048<=H->2048*m<=524288+z
 fine512:512<=H->512*m<=524288+z
 fine256:256<=H->256*m<=524288+z
 fine:128<=H->128*m<=524288+z
 band66:H=32->y<=5504\/7424<y\/(5568<=y/\640*m<=2097152+261*y)
 uAho:H=32->y<=7040\/32768<=y\/(20*m<=11*y/\(y<=15744\/128*m<=24576+65*y))
 low6471:H=64->2304<y\/2*m<=y+8\/(768<=y/\256*m<=8768+129*y)
 ujm:H=64->y<=2304\/32768<=y\/(20*m<=11*y/\(y<=9344\/25*m<=13*y)/\2432<=y/\256*m<=9258+132*y)
 rev32:H=32->18624<=y->19200<=y\/3*m<=16834+y
 p32:H=32->(64<=y/\y<=12736/\1152*m<=8388608+164*y)\/(12800<=y/\y<=14016/\896*m<=6291456+149*y)\/
  (14080<=y/\y<=15104/\640*m<=4194304+138*y)\/(15168<=y/\y<=15744/\384*m<=2097152+131*y)\/
  (15808<=y/\y<=18560/\3*m<=16819+y)\/18624<=y
 p64:H=64->(128<=y/\y<=3072)\/(3200<=y/\y<=9344/\256*m<=8319+164*y)\/
  (9472<=y/\y<=10880/\3*m<=8319+y)\/11008<=y
 p128:H=128->(256<=y/\y<=768/\m<=278/\(y=256->m<=1))\/(1024<=y/\y<=3840/\2*m+160<=y)\/
  (4096<=y/\y<=6144/\2*m+z<=y+120)\/6400<=y
 p256:H=256->(y=512/\m<=1)\/(y=1024/\m<=64)\/(y=1536/\m<=172)\/
  (2048<=y/\y<=2560/\m<=266)\/(3072<=y/\y<=3584/\m<=698)\/(4096<=y/\y<=4608/\m<=698)\/5120<=y
 p512:H=512->(y=1024/\m<=1)\/(y=2048/\m<=128)\/(y=3072/\m<=205)\/
  (y=4096/\2*m+z<=2048)\/5120<=y
 p1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<=y
 pow:1024<H->2048<=H
 pair1671:H=16->(32767<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y))/\(13520<=y\/448*m<=2097152+199*y)
 joint16:H=16->31000<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y)
 uAA3:H=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*m<=17408+68*y
 medium68:H=32->y<=2432\/7040<y\/(2496<=y/\y<=7040/\4*m<=3*y)
 envelope64:H=64->y<=3072\/(y<=9344/\256*m<=9258+132*y)\/(9472<=y/\255*m<=12867+128*y)\/14336<=y
 uBOe:H=128->y<=512\/(y=768/\z=128/\m<=161)\/(y=1024/\z<=128/\m<=210)\/(y=1280/\z=256/\m<=249)\/(y=1536/\z<=256/\m<=316)\/(y=1792/\z=384/\m<=350)\/(y=2048/\z<=384/\m<=550/\4*m+z<=2200)\/(2304<=y/\2*m+1370<=y/\(y<=3840\/2*m+1460<=y))\/7936<=y
 middle128:H=128->y<=6144\/8192<=y\/(6400<=y/\2*m+2000<=y)
 envelope128:H=128->(y=512->m<=64)/\(y<=768\/4096<=y\/512*m<=28735+148*y\/(z=0/\((y=1536/\m<=532)\/(y=2048/\m<=834)\/(y=2560/\m<=560)\/(y=3072/\m<=1048)\/(y=3584/\m<=596))))/\(y<=3840\/5*m<=2*y+400\/8704<=y)
 pole256x73:H=256->y<=5120->z=0\/1024*m<=30783+139*y
 eleven73:2048<=H->4096<=H\/(y=4096/\m<=1)\/8192<=y
 tight32x74:H=32->y<=20928\/32768<=y\/(7552*m<=2097152+3771*y/\(25088<=y\/640*m<=4194304+138*y))
 upper16x74:H=16->36000<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y)
 narrow64x74:H=64->(y<=9856\/17280<=y\/(5*m<=17054+y/\1280*m<=4194304+266*y))/\
  (y<=12416\/14976<=y\/8*m<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/y=4*z+8192)
 triple64x73:H=64->3*m<=4550+y
 wedge73:H=128->y<=6144\/512*m<=28735+176*y\/8448<=y
 shape73:H=128->y<=4608\/12032<=y\/1000*m<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y)
 joint64:H=64->(y<=3072\/9344<y\/65280*m<=2097152+32868*y)/\(y<=8192\/9856<y\/4*m<=8496+y)/\(y<=8192\/12288<=y\/4*m<=8656+y)/\(y<=12287\/14976<y\/4*m<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\y=4*z+8192))
 joint32:H=32->(y<=8832\/15744<y\/128*m<=18946+67*y)/\(y<9536\/32768<=y\/7552*m<=2097152+3771*y)/\(y<20608\/25408<y\/640*m<=4194304+138*y)
 joint64v2:H=64->(y<=8192\/12288<=y\/128*m<=262144+33*y)/\(y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)))
 joint32v2:H=32->y<20608\/26239<y\/640*m<=4194304+138*y
 joint512v3:H=512->(y<=3072\/4096<y\/m<=267)/\(y<=3072\/4096<y\/0<z\/m<=256)
 joint128v3:H=128->(z=0\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/5120<y\/512*m<=28735+134*y)/\(y<=4096\/5632<y\/512*m<=28735+141*y)/\(y<=4096\/6144<y\/m<=2080)/\(z=0\/6400<y\/512*m<=28735+148*y)
 joint64v3:H=64->y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint32v4:H=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*m<=10373120+183*y)\/(21120<=y/\100*m<=245000+37*y)\/(y=4*z+16384/\m<=y-15360)\/(y=4*z+1024/\896*m<=6291456+149*y)
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uoB (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem joint64_75_v2 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
 (num:2^6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (y<=8192\/12288<=y\/128*m<=262144+33*y)/\
 (y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/
  (y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/
  (14080<y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/
  (14080<y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192))):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,w,a1,a2⟩:=Frame.uBPV75_hi f
 have val:=bound _ w
 constructor
 ·clear a2;unfold y m;omega
 ·clear a1;unfold y z m;omega
theorem joint32_75_v2 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 y<20608\/26239<y\/640*m<=4194304+138*y:=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 by_cases lo:S.U.natDegree<20608
 ·left;unfold y;omega
 by_cases hi:26239<S.U.natDegree
 ·right;left;unfold y;omega
 right;right
 by_cases mid:S.U.natDegree<=25408
 ·have u:=f.witness (uAoE.uC8x75 emb f (by omega) mid)
  have pay:=bound _ u
  unfold y m;omega
 have u:=f.witness (uAoE.uC8x75_hi emb f (by omega) (by omega))
 have pay:=bound _ u
 unfold y m;omega
theorem joint512_75 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^9)) (ed:B.den=e^(2^9))
 (num:2^9*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (y<=3072\/4096<y\/m<=267)/\(y<=3072\/4096<y\/0<z\/m<=256):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
  (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=512*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 constructor
 ·by_cases out:S.U.natDegree<=3072\/4096<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=3072\/4096<S.U.natDegree\/0<S.e.natDegree
  ·omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega
theorem joint128_75 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^7)) (ed:B.den=e^(2^7))
 (num:2^7*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (z=0\/4608<y\/512*m<=28735+127*y)/\
 (y<=4096\/4608<y\/512*m<=28735+127*y)/\
 (y<=4096\/5120<y\/512*m<=28735+134*y)/\
 (y<=4096\/5632<y\/512*m<=28735+141*y)/\
 (y<=4096\/6144<y\/m<=2080)/\
 (z=0\/6400<y\/512*m<=28735+148*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·by_cases out:S.e.natDegree=0\/4608<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.uARl_4608 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/4608<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_4608 emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/5120<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_5120 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/5632<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_5632 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/6144<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  by_cases d11:a.natDegree=11
  ·have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) d11))
   omega
  have v:=bound _ (f.witness (unL.uC87_6144 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.e.natDegree=0\/6400<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.uARl emb f (by omega) (by omega)))
  omega
theorem joint64_75_v3 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
 (num:2^6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/
 ((y=4*z+4096\/y=4*z+8192)/\1792*m<=6291456+277*y)\/
 (16128<y/\y=4*z+8192):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.uBPV75_v3
 have pay:=bound M wm
 omega
theorem joint32_75_v4 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 5)) (ed:B.den=e ^ (2 ^ 5))
 (num:2 ^ 5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 y<=16384\/32768<=y\/4*z+32768<=y\/
  (y<=21119/\1408*m<=10373120+183*y)\/
  (21120<=y/\100*m<=245000+37*y)\/
  (y=4*z+16384/\m<=y-15360)\/
  (y=4*z+1024/\896*m<=6291456+149*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,w,hM⟩:=f.uBPV75_32
 have pay:=bound M w
 rcases hM with h | h | h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·left;unfold y;omega
 ·right;left;unfold y;omega
 ·right;right;left;unfold y z;omega
 ·right;right;right;left;unfold y m;exact ⟨by omega,by omega⟩
 ·right;right;right;right;left;unfold y m;exact ⟨by omega,by omega⟩
 ·right;right;right;right;right;left;unfold y z m;exact ⟨by omega,by omega⟩
 ·right;right;right;right;right;right;unfold y z m;exact ⟨by omega,by omega⟩
theorem joint64_75 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
 (num:2^6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (y<=3072\/9344<y\/65280*m<=2097152+32868*y)/\
 (y<=8192\/9856<y\/4*m<=8496+y)/\
 (y<=8192\/12288<=y\/4*m<=8656+y)/\
 (y<=12287\/14976<y\/4*m<=8656+y\/
  ((y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/
  (14080<y/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/
  (14080<y/\y=4*z+8192)):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 constructor
 ·by_cases lo:S.U.natDegree<=3072
  ·left;unfold y;omega
  by_cases hi:9344<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
  let B0:=(9258+132*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
   (by omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(8192+100*c+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (100*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by unfold c;omega)
  have v:=bound _ u2
  unfold B1 c at v
  unfold y m;omega
 obtain ⟨M,w,a1,a2,a3⟩:=Frame.uBPV75 f
 have val:=bound _ w
 refine ⟨?_,?_,?_⟩
 ·clear a2 a3;unfold y m;omega
 ·clear a1 a3;unfold y m;omega
 ·clear a1 a2;unfold y z m;omega
theorem joint32_75 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (y<=8832\/15744<y\/128*m<=18946+67*y)/\
 (y<9536\/32768<=y\/7552*m<=2097152+3771*y)/\
 (y<20608\/25408<y\/640*m<=4194304+138*y):=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
 refine ⟨?_,?_,?_⟩
 ·by_cases lo:S.U.natDegree<=8832
  ·left;unfold y;omega
  by_cases hi:15744<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let M:=(16384+369+S.U.natDegree)/3
  have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(16687+84*S.U.natDegree)/121
  have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(18946+67*S.U.natDegree)/128
  have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v;unfold y m;omega
 ·by_cases lo:S.U.natDegree<9536
  ·left;unfold y;omega
  by_cases hi:32768<=S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  let B1:=(16384+59*c+29*S.U.natDegree)/59
  have finish {M0:ℕ} (w0:Witness S M0) (rm:M0+59*c<S.U.natDegree):7552*m<=2097152+3771*y:=by
   have u2:=f.ujm sep hd w0 c (59*c) 29 59 B1 dc rm (by unfold B1 c;omega) (by decide) (by decide)
    (by unfold B1 c;omega) (by omega)
   have v:=bound _ u2
   unfold B1 c at v;unfold y m;omega
  by_cases ub15744:S.U.natDegree<=15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd (f.witness cut) 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B0b:=(18946+67*S.U.natDegree)/128
   have u1b:=f.ujm sep hd u1 123 2562 67 128 B0b (by omega)
    (by unfold B0;omega) (by unfold B0b;omega) (by decide) (by decide)
    (by unfold B0b;omega) (by decide)
   exact finish u1b (by unfold B0b c;omega)
  by_cases ub18560:S.U.natDegree<=18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  exact finish u1 (by unfold B0 c;omega)
 ·by_cases lo:S.U.natDegree<20608
  ·left;unfold y;omega
  by_cases hi:25408<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  have u:=f.witness (uAoE.uC8x75 emb f (by omega) (by omega))
  have pay:=bound _ u
  unfold y m;omega
private def cert84_76:uk4.Certificate 6 4 high8:=
 ⟨[elt 0x768c084dac255966,elt 0x8d62931387a57e19,elt 0xa49e23b7d5c5a45f,elt 0xc969188ba4842623],
  [elt 0xb8bc24e44ff01bac,elt 0xa54014bd025e2a5b,elt 0x3947eed6e4a68d21,elt 0x1b059867c15a0925],
  by decide,by decide,by decide +kernel,by decide +kernel⟩
private theorem mapLinear35 (xs:List BF64) :
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
theorem Frame.grid35Witness {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p) :
 ∃ M:ℕ,Witness S M/\
  (256*S.e.natDegree+8192<=S.U.natDegree\/
   S.U.natDegree=256*S.e.natDegree+1024\/
   S.U.natDegree=256*S.e.natDegree+2048\/
   S.U.natDegree=256*S.e.natDegree+4096\/
   896*M<=1048576+263*S.U.natDegree):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have cop:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
  rw [<- Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) high6) (linear ((jK).comp emb) low6) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,cop,cr,add_linear _ _,add_linear _ _,
   ?_,?_,?_,?_⟩
  ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,mapLinear35]
  ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,mapLinear35]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192;rw [natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256 / 2) (256*(p.map jK).natDegree)
   rw [natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x => A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have top:=f.top
 have hd:(linear ((jK).comp emb) high6).natDegree=8192:=udv _ high6 13 unA.1 unA.2
 refine ⟨R.card,?_,?_⟩
 ·let Q:=∏ a ∈ R,(Polynomial.X-C a)
  have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
  refine ⟨1,by decide,Q,qn,by omega,?_⟩
  intro x hx hu
  have mem:x ∈ R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X-C a) mem)
 ·by_cases hi:256*S.e.natDegree+8192<=S.U.natDegree
  ·exact .inl hi
  by_cases b4:(p.map jK).natDegree=A.e.natDegree+4
  ·exact .inr (.inl (by omega))
  by_cases b8:(p.map jK).natDegree=A.e.natDegree+8
  ·exact .inr (.inr (.inl (by omega)))
  by_cases b16:(p.map jK).natDegree=A.e.natDegree+16
  ·exact .inr (.inr (.inr (.inl (by omega))))
  have ind:=uvA.uAz7_76_35 ((jK).comp emb) raw.en (p:=p.map jK)
   (by omega) b4 b8 b16
  have pay:=uvA.uBCD76_35 raw rt hd ind
  exact .inr (.inr (.inr (.inr (by omega))))
theorem grid35Project {M U eDeg:ℕ} {m y z:ℤ}
 (dy:U=y.toNat) (yn:0<=y) (dz:z=64*(eDeg:ℤ)) (pay:m<=(M:ℤ))
 (h:256*eDeg+8192<=U\/U=256*eDeg+1024\/U=256*eDeg+2048\/
  U=256*eDeg+4096\/896*M<=1048576+263*U) :
 4*z+8192<=y\/y=4*z+1024\/y=4*z+2048\/y=4*z+4096\/
  896*m<=1048576+263*y:=by
 omega
theorem joint64_35_coarse (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 6)) (ed:B.den=e ^ (2 ^ 6))
 (num:2 ^ 6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 4*z+8192<=y\/y=4*z+1024\/y=4*z+2048\/y=4*z+4096\/
  896*m<=1048576+263*y:=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.grid35Witness
 exact grid35Project (eDeg:=S.e.natDegree) (by unfold y;omega)
  (by unfold y;omega) (by unfold z;omega) (bound M wm) hb
theorem joint64_35 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 6)) (ed:B.den=e ^ (2 ^ 6))
 (num:2 ^ 6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 4*z+16640<=y\/
 (y=4*z+16384/\16640<=y)\/
 32768<=y\/
 896*m<=1048576+263*y\/
 (y=4*z+2048/\3840*m<=6291456+813*y)\/
 ((y=4*z+4096\/4*z+8192<=y)/\1408*m<=2097152+395*y)\/
 (y=4*z+8192/\12288<=y/\1792*m<=6291456+277*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=ucG.uvA.uBPV76_64_35 f
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | ⟨h₁,h₂⟩ | h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
 ·exact .inl (by omega)
 ·exact .inr (.inl ⟨by omega,by omega⟩)
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl (by omega))))
 ·exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
theorem joint32_g5 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 5)) (ed:B.den=e ^ (2 ^ 5))
 (num:2 ^ 5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 y<=16384\/32768<=y\/4*z+32768<=y\/704*m<=2097152+203*y\/
 (y=4*z+1024/\46*m<=115711+15*y)\/(y=4*z+8192/\100*m<=45*y)\/
 (y=4*z+16384/\(m<=y-15616\/13*m<=6*y\/11*m<=81919+y))\/
 (y=4*z+24576/\(9*m<=73727+y\/7*m<=57343+y)):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=ucG.Frame.uBPV75_32_g5 f
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl (by omega))))
 ·exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))))
theorem joint32_g5_sharp (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 5)) (ed:B.den=e ^ (2 ^ 5))
 (num:2 ^ 5*J.natDegree=524288+B.den.natDegree) (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let m:ℤ:=Mass (A.secondG B) U sites
 y<=16384\/32768<=y\/4*z+32768<=y\/704*m<=2097152+203*y\/
 (y=4*z+1024/\46*m<=115711+15*y)\/(y=4*z+8192/\100*m<=45*y)\/
 (y=4*z+16384/\(m<=y-15616\/24*m+2049<=11*y\/64*m+26625<=30*y\/61*m+63489<=30*y\/11*m<=81919+y))\/
 (y=4*z+24576/\((y<=29183/\9*m<=73727+y)\/(29184<=y/\7*m<=57343+y))):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=ucG.Frame.uBPV75_32_g5_sharp f
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h2 | h2 | h2 | h2 | h2⟩ | ⟨h₁,⟨h2,h3⟩ | ⟨h2,h3⟩⟩
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl (by omega))))
 ·exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,.inl (by omega)⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,.inr (.inl (by omega))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,.inr (.inr (.inl (by omega)))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,.inr (.inr (.inr (.inl (by omega))))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,.inr (.inr (.inr (.inr (by omega))))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,.inl ⟨by omega,by omega⟩⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,.inr ⟨by omega,by omega⟩⟩))))))
theorem joint64_76 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 6)) (ed:B.den=e ^ (2 ^ 6))
 (num:2 ^ 6*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 4*z+16384<=y\/
 1408*m<=2097152+395*y\/
 ((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*m<=6291456+277*y)\/
 (16128 < y/\y=4*z+8192):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.uBPV76_64
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
 ·left;omega
 ·right;left;omega
 ·right;right;left;exact ⟨by rcases h1 with h1 | h1 <;> [left;right] <;> omega,by omega,by omega⟩
 ·right;right;right;exact ⟨by omega,by omega⟩
theorem joint32_76 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 5)) (ed:B.den=e ^ (2 ^ 5))
 (num:2 ^ 5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 4*z+4096<=y\/
 704*m<=2097152+203*y\/
 (y=4*z+1024/\(32768 < y\/896*m<=6291456+149*y))\/
 y=4*z+2048\/
 (z=0/\(y=512\/y=1024)):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.uBPV76_32
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | ⟨h1,h2⟩ | h | ⟨h1,h2⟩
 ·left;omega
 ·right;left;omega
 ·right;right;left;exact ⟨by omega,by rcases h2 with h2 | h2 <;> [left;right] <;> omega⟩
 ·right;right;right;left;omega
 ·right;right;right;right;exact ⟨by omega,by rcases h2 with h2 | h2 <;> [left;right] <;> omega⟩
theorem joint256_76 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (J e:K[X]) (jn:J ≠ 0) (en:e ≠ 0)
 (gd:A.secondG B=J ^ (2 ^ 8)) (ed:B.den=e ^ (2 ^ 8))
 (num:2 ^ 8*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) :
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=(U.natDegree:ℤ)
 let z:ℤ:=(B.den.natDegree:ℤ)
 let m:ℤ:=Mass (A.secondG B) U sites
 (z=0\/1536 < y\/m<=148)/\
 (z=0\/2560 < y\/1023*m<=30783+93*y)/\
 (z=0\/3584 < y\/1023*m<=30783+108*y)/\
 (z=0\/4608 < y\/1023*m<=30783+123*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
  (by decide) (udv emb low8 9 (by decide) (by decide +kernel)) split8
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=256*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have top:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
 have hd:(linear emb high8).natDegree=2048:=udv emb high8 11 uAS1.1 uAS1.2
 refine ⟨?_,?_,?_,?_⟩
 ·by_cases out:S.e.natDegree=0\/1536 < S.U.natDegree
  ·unfold y z;omega
  have ep:0 < S.e.natDegree:=by omega
  have v:=bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 1 79 1024 ((30783+79*S.U.natDegree) / 1024)
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
  unfold y z m;omega
 ·by_cases out:S.e.natDegree=0\/2560 < S.U.natDegree
  ·unfold y z;omega
  have ep:0 < S.e.natDegree:=by omega
  have v:=bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 2 93 1023 ((30783+93*S.U.natDegree) / 1023)
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
  unfold y z m;omega
 ·by_cases out:S.e.natDegree=0\/3584 < S.U.natDegree
  ·unfold y z;omega
  have ep:0 < S.e.natDegree:=by omega
  have v:=bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 3 108 1023 ((30783+108*S.U.natDegree) / 1023)
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
  unfold y z m;omega
 ·by_cases out:S.e.natDegree=0\/4608 < S.U.natDegree
  ·unfold y z;omega
  have ep:0 < S.e.natDegree:=by omega
  have v:=bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 4 123 1023 ((30783+123*S.U.natDegree) / 1023)
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
  unfold y z m;omega
theorem usJ (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
 (num:2^j*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
  (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,uA2h _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro hh
  have hp:j=4:=uoB _ 4 hh
  subst j
  refine ⟨pair76 A B 4 J e jn en gd ed num sites (by decide),uCRK A B J e jn en gd ed num sites,?_⟩
  rcases uA2fStrict A B J e jn en gd ed num sites with hi|low
  ·exact .inl hi
  ·exact .inr low.2
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_35_coarse A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_35 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_g5 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_g5_sharp A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_76 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_76 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  exact joint256_76 A B J e jn en gd ed num sites
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:2048<=(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:512<=(2^j:ℕ):=by exact_mod_cast large
  have c:512*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:256<=(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:128<=(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=5504
  ·left;omega
  right
  by_cases tl:7424<S.U.natDegree
  ·left;omega
  right
  refine ⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.uAu3 (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
   (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=7040
  ·left;omega
  right
  by_cases sm2:S.U.natDegree<=8384
  ·right
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.uAu3 (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
    (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.ujm sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=bound B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree<=8384:=sm2
  by_cases far:32768<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  by_cases ub8832:S.U.natDegree<=8832
  ·let M:=(16384+207+S.U.natDegree)/3
   have cut:=f.u1E hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.ujm sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub15744:S.U.natDegree<=15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree<=18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd u0 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  by_cases hi:S.U.natDegree<=2304
  ·obtain ⟨M,q,w⟩:=u57.uCY9 f sep hi
   have l:=bound M q
   omega
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2304
  ·left;omega
  right
  by_cases far:32768<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases mid69:S.U.natDegree<=2560
  ·obtain ⟨B0,u1,pay69⟩:=f.uDQF hd sep (by omega) mid69
   have v:=bound _ u1
   omega
  by_cases ub3072:S.U.natDegree<=3072
  ·have u0:=f.witness (unL.uAea emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree<=10880
  ·have u0:=f.witness (unL.uBCC emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh lo
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  let M:=(16834+S.U.natDegree)/3
  have cut:=f.u1E hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness cut)
  unfold M at v
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree<=12736
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.u8T hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree<=14016
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.u8T hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree<=15104
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.u8T hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree<=15744
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.u8T hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree<=18560
  ·left
   have v:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree<=3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree<=9344
  ·left
   have v:=bound _ (f.witness (unL.uAHQ emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree<=10880
  ·left
   have v:=bound _ (f.witness (unL.uBCC emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree<=768
  ·left
   have v:=bound _ (f.witness (unL.uC85 emb f (by omega)))
   have v1:S.U.natDegree=256->Mass (A.secondG B) U sites<=1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (uCOU _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree<=3840
  ·left
   have v:=bound _ (f.witness (unL.uC86 emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree<=6144
  ·left
   have v:=bound _ (f.witness (unL.uC87 emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree<=512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uA0A _))
   omega
  right
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.witness (utN.uDCW emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree<=1536
  ·left
   have v:=bound _ (f.witness (uk4.uApJ emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree<=2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uApJ emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (utN.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree<=3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (u1Z.cut83 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree<=4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   ·have v:=bound _ (f.witness (utN.rank84 emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (u1Z.cut84 emb f (by omega) (by omega) miss))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uA0B _))
   omega
  right
  by_cases l2048:S.U.natDegree<=2048
  ·left
   have v:=bound _ (f.witness (utN.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree<=3072
  ·left
   have v:=bound _ (f.witness (uk4.uApK emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree<=4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact ⟨uA2e A B J e jn en gd ed num sites,uCRJ A B J e jn en gd ed num sites⟩
 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uCRL A B J e jn en gd ed num sites
 ·intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=1408
  ·left;omega
  right
  by_cases high:7104<=S.U.natDegree
  ·left;omega
  right
  by_cases flat:S.U.natDegree=2048/\S.e.natDegree=0
  ·left;constructor <;> omega
  right
  obtain ⟨M,mw,ml⟩:=u57.uAA3 f sep (by omega) (by omega) (by exact fun hy hz=>flat ⟨hy,hz⟩)
  have pay:=bound M mw
  omega
 ·intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2432
  ·left;omega
  right
  by_cases bg:7040<S.U.natDegree
  ·left;omega
  right
  obtain ⟨M,mw,ml⟩:=f.uA8y sep (by omega) (by omega)
  have pay:=bound M mw
  exact ⟨by omega,by omega,by omega⟩
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases sm:S.U.natDegree<=3072
  ·left;omega
  right
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  right
  by_cases far:14336<=S.U.natDegree
  ·right;omega
  left
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(10997+129*S.U.natDegree)/255
  have u1:=f.ujm sep hd u0 55 2805 129 255 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(12867+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (85*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by omega)
  have v:=bound _ u2
  unfold B1 at v
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases small:S.U.natDegree<=512
  ·left;omega
  right
  by_cases y768:S.U.natDegree=768
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 161 1 70 510 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1024:S.U.natDegree=1024
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 210 2 77 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (utT.uDCV emb f (by omega) (by omega)))
   omega
  right
  by_cases y1280:S.U.natDegree=1280
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 249 2 76 505 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1536:S.U.natDegree=1536
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 316 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (u1Z.uBj5 emb f (by omega) (by omega)))
   omega
  right
  by_cases y1792:S.U.natDegree=1792
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 350 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y2048:S.U.natDegree=2048
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 422 4 91 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   by_cases miss:a.coeff 3=0
   ·have val:=bound _ (f.witness (utN.rank74 emb f (by omega) (by omega) miss))
    omega
   have val:=bound _ (f.witness (u1Z.cut74 emb f (by omega) (by omega) miss))
   omega
  right
  by_cases big:7936<=S.U.natDegree
  ·right;omega
  left
  have val:=bound _ (f.witness (ut4.span70 emb f (by omega) (by omega)))
  split at val <;> omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8192<=S.U.natDegree
  ·left;omega
  right
  have lower:6400<=S.U.natDegree:=by omega
  have upper:S.U.natDegree<=7936:=by omega
  refine ⟨by omega,?_⟩
  by_cases ep:0<S.e.natDegree
  ·have val:=bound _ (f.witness (ut4.pole70 emb f ep ((S.U.natDegree-2000)/2) 15 169 512
    (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases h:S.U.natDegree=6656
  ·have val:=bound _ (f.witness (f.uAg4 ge h))
   omega
  by_cases h:S.U.natDegree=7168
  ·have val:=bound _ (f.witness (f.uAg5 ge h))
   omega
  have val:=bound _ (f.witness (f.uAg6 ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  refine ⟨?_,?_,?_⟩
  ·intro eq512
   have v:=bound _ (f.witness (uzx.uDCU emb f (by omega) (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=768
   ·left;omega
   right
   by_cases hi:4096<=S.U.natDegree
   ·left;omega
   right
   by_cases ep:0<S.e.natDegree
   ·left
    have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
    omega
   have e0:S.e.natDegree=0:=by omega
   by_cases q:S.U.natDegree<=1024
   ·left
    have v:=bound _ (f.witness (utN.rank72 emb f e0 (by omega)))
    omega
   right
   refine ⟨by omega,?_⟩
   by_cases q3:S.U.natDegree=1536
   ·left
    have v:=bound _ (f.witness (f.uCMz e0 q3))
    omega
   right
   by_cases q4:S.U.natDegree=2048
   ·left
    by_cases miss:a.coeff 3=0
    ·have v:=bound _ (f.witness (utN.rank74 emb f e0 (by omega) miss))
     omega
    have v:=bound _ (f.witness (u1Z.cut74 emb f e0 (by omega) miss))
    omega
   right
   by_cases q5:S.U.natDegree=2560
   ·left
    have v:=bound _ (f.witness (f.uAzf e0 q5))
    omega
   right
   by_cases q6:S.U.natDegree=3072
   ·left
    have v:=bound _ (f.witness (f.uCM0 e0 q6))
    omega
   right
   have v:=bound _ (f.witness (f.uAzg e0 (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=3840
   ·left;omega
   right
   by_cases hi:S.U.natDegree<=8192
   ·left
    have v:=bound _ (f.witness (ut4.across emb f (by omega) hi))
    omega
   by_cases eq73:S.U.natDegree=8448
   ·left
    have ep73:0<S.e.natDegree:=by omega
    have v:=bound _ (f.witness (ut4.pole70 emb f ep73 2960 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   right;omega
 ·intro hh lim73
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases ep:0<S.e.natDegree
  ·right
   have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
   omega
  left;omega
 ·intro large
  by_cases hi:12<=j
  ·left
   have big:(2:ℕ)^12<=2^j:=Nat.pow_le_pow_right (by decide) hi
   omega
  right
  have hp:j=11:=by
   by_contra b
   have small:(2:ℕ)^j<=2^10:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 11 J e jn en gd ed num sites low11 high11 256
   (by decide) (udv emb low11 12 (by decide) (by decide +kernel)) uDdG
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (8192*S.e.natDegree+4096) (8192*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<8192
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uCOT _))
   omega
  right;omega
 ·intro eq
  have hp:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree<=20928
  ·left;omega
  right
  by_cases hi:32768<=S.U.natDegree
  ·left;omega
  right
  have bot:20992<=S.U.natDegree:=by omega
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  have cc:128*c<=S.U.natDegree/\S.U.natDegree<128*c+128:=by unfold c;omega
  constructor
  ·have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16384+768+S.U.natDegree)/3
   have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(24576+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(16384+59*c+29*S.U.natDegree)/59
   have u2:=f.ujm sep hd u1 c (59*c) 29 59 B1 dc
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by omega)
   have h:=bound _ u2
   unfold B1 at h;omega
  by_cases h:25088<=S.U.natDegree
  ·left;omega
  right
  have u:=f.witness (uAoE.uC8x emb f bot (by omega))
  have pay:=bound _ u
  omega
 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uA2f A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,_,a1,a2⟩:=Frame.uBPV f
  have val:=bound _ w
  constructor
  ·clear a2;omega
  ·clear a1;omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,t,_⟩:=Frame.uBPV f
  have val:=bound _ w
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8448<=S.U.natDegree
  ·right;omega
  left
  have hh73:S.U.natDegree<=8192:=by omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+176*S.U.natDegree)/512) 16 176 512
    (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases t:S.U.natDegree=6656
  ·have v:=bound _ (f.witness (f.uAg4 ge t))
   omega
  by_cases t:S.U.natDegree=7168
  ·have v:=bound _ (f.witness (f.uAg5 ge t))
   omega
  by_cases t:S.U.natDegree=7680
  ·have v:=bound _ (f.witness (f.uAg6 ge t))
   omega
  have v:=bound _ (f.witness (ut4.uAsq emb f ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (Mass (A.secondG B) U sites)
   ((U.natDegree:ℤ)-4*(B.den.natDegree:ℤ)) (by omega) (by omega) (by omega)
   (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v2 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v2 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  exact joint512_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  exact joint128_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v3 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v4 A B J e jn en gd ed num sites
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
end

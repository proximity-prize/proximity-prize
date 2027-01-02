import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max t:max => ((by clear * - h;omega):t)
local notation:max "Q1" t:max => ((by clear * - ;omega):t)
local notation:max "Q2" h:max => (by clear * - h;omega)
local notation:max "Q3" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open CV
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type} := @RArray.leaf α
private abbrev b{α:Type} := @RArray.branch α
private abbrev q:=jE.le (.num 0)
private abbrev o:=jE.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=aFb.Tree.s
private abbrev d:=aFb.Tree.d
private abbrev bk := @Eg.bkE
private abbrev _T{c:Context}{f:jE}(h:Eg.aCH f=true:=by rfl):CV.seen c f:=Eg.aDG h
private abbrev _P{α:Type} := @Eg.b2 α
private abbrev _Q{α:Type} := @Eg.b4 α
private abbrev _B{α:Type} := @Eg.b8 α
private abbrev _W{α:Type} := @Eg.b16 α
private abbrev _d:=Eg.ah8.d
private abbrev _c:=Eg.ah8.c
private noncomputable def _gR:Nat:=0xfc2492e80fe2ee23a2ed23a0852570ff0002a50239828fc2ab97c2333207175363cf3292a93626f249d3c63a25d749a9598936c28892e195247a95094f94e48b5ad95358e5ab35f5774e346833688a4d22ae76392362027e4081853072b172640a39135730327124344460b5383795f343b39f4fb5de3ee93e47426e41c17645974b92091d91c91b91525b2622918d89648bb2933a194d5140ee3123662ff23440d2584573be4282be31231a3415375ff31a40a23137b95b43594b5ad79236c5206e392992837853540316a2d32d526f2d12cc29a29b26d3a52871800822b707931425217671c96b8cb03f3c73f33f20063013524574c634430f3572a132252f26617e0a50a608197497334d8ab93d3e600c3399339327457232612353c85e623b93f93a4d729075237f3532392384522b596a8cb7519217632bf75a8f43aa2fc25e37b3d330a95b6d73a934297a97943a3a20403290024579197345d72558cb0776042b540392a00372a05c0460170272370430440249718d844043a2835d47c89412976653313d62f832d04431849f2c816c5357113059499487b441378893105a91533254732d30b8032fd33916e53c4ad96d8d143341737b2fa6d837631a45a3d04b44442bd6d70f04b430631a2fd6ca6c93ab3413a836816f5d43914543773f92302fa95f95e2807558f29754663989652c794c2c529217c2c617b6e62573fa25734801930002636e2523af3784544574546193aa45136207f9833789605db4663484b931843b5e502552033e35428a4983b89409844444303f849451a02403216e5713a933076e76f53753697c5393673304b437b3123525d82f67172f55372f454d2f160c2f000e2ec2e92ea95a2e79542e52e42e32b22e22c02e06c02dd2d82db1002da0422d937d2d617a2b34d32b00252ad96c2aa4882a82f72a740a2a64522a43a82a318427d02627c52d2795222786652774ed2762752745cb24e06224d32624c18724b0f424a00e24817424700818327b28f27328f3260fd0f30fa1880b327a0b22f30b01860af2dc0842ac06030b04a4191773010f275b23533f02a44e0595ba0202450ee36901f0fb07a17a1723c60580250796e307900f01135e0312f20077280164040150b107707801d0eb02428500005902334800698160a24f6084ae4492ef4013575388f332953371649f6fd2eb4a40046fa8d76fa0773fe4a543c02734e2af3a30773a39618ba2515d838f4371714352e66c195695588695151594c88c3f648e5b806148b50738c3f09475014826954823bd59558d94258b6732503bb34b7cd66558300434a4a434a93c6577b441c4187a293941a2df46c93b4192de35d3992f93022f93e230837231436b3e233d64231d4da31b30496330130d3024e330c30d30c30c32e7e24d23dd92f93046423456345b6293ab40c2d745733132d37f45418934307d37d4bc32330344f4b835825b3550053553003920f433f2fc3224c47263113530a333e34033e5502fc24636633f36604930e2372f807b2f84c82f825a28c3cd26031b07a73b28439300103f49c30361b49c30533941992645100b3573d244d30e16b28871825c6c70403ce3d02fa71723203330d4445ff5f728237f40a3ab02335700e95c3763533215dd3014179383967264ad2535432b49143109379363272d257f2cf3492ce3cd2cd2cb2ca96e2a227229f43c2700eb26c2fc26b7ff26903f2443022412a024034f18201617f2420f837f0f70240ae2fd0ac29e0aa0f605e29c2365722361811770ab0f307d0ef2d423305f17245b23101a01135301103200b54d01602300d2bc01d35901c32101c2bc22f23100361300338600c97f71e60a53a3573514ac3293c653167c8d803f34f9723a25d53fa2d04367e25c230c5af81c34c5864744ee7c505d4e94697a85793ea0f24e63013e931b37229d46b79f3e601e3152c036d93533830d31332536c02930246730d2f930d3de93492e92d92c92b77935a57740d08362d7649273d361b3683950ad32d3913124bc73a0f933333231937d37c3903583633573413553183403034b63aa54737e3543a944d97d2fc2fb39026a3a87612fa3802fd72554272a30654430600d0a437f2582555d42b743731b31431b30137a33125d01d9625e14543000eb72631b0a200f35330716b36d31491a4bc50395d35640534430e28325992275336644e2682960ec29538526733826529926429823f0a828730b0482ff0474012333ce17240123231117023e07936701003f01743e01792400504200d05b01d0a305633105635e2523ce3519775ff0a949e43d3ca5e19663fb3fa9589570288830a739d94669494494346936f64031434841230d3013e430232e32500235940a45729445400f30f36a3423593003533000003927303413184b523d2fc3033903213660ef3305413309765369704a43733c78a949891873333e00d00705631100204200151f30149f6f13c649b5aa69972f91654630a30300333134036d3042c92c423c2632c317d0580342fc07b25a23040401608044c0403632535350582fe8ae5dc52043795b4983c069447968838439c04157236f3252fb40b38040a37f61a54a91701c3922fd3692f83223d030334237b1712ba2f834592575d3103443ab5563a632043c30591e73a05634516c2810143583140315d34372fd40a9699681742c117928b32b07e8d600438600697b8f428e4ab03f3cc5f231752b34e3613165779454ed35f2fd3e60f53143153482c256328d5473213677352fa5220ed2b994a00630d3cf28630e00130d35c61128431a31174091b0ec2b63a249d32130b33e2f83c325f32a17831804596a28225328131a01d45701c3ca96757064991f4bf33f30033e0431732543a801802400133e2fb7630153ab2542fc3549157260061693644455e65e52892bb53c07c3210100140055f23ca3a396716933936e3023d62fb0f13230044413384d733e00130225254f2b498060a1753fe97e4529243190033034573007933e23ee4782ff3c74c416d8aa5d230e3187277264db2b817001c38597832c30e35e30239122f3673002fd35207828504133944f37b36230502300131a3123d027f96f4a44ba2fa0573000eb30e2fd0025383510013577919354c730f3530003c843b3d025630731800c33836932b5e85e72fa30a39135260f913321300
private noncomputable def _gT:Nat:=0x26a8b0990a86a8f03a0801d03f0954c8771785291420e6d0c1490791743b4b81b64d086158a19b8910ba1a01b0c90c834944540341ba1e0dd0e84a03c26cae430090c90585082c2986a488361442d0440603784a1b6240920406c04c8580419e4109e121218943847210a0b0c61908c02c4405a1b21c0d70d84800c204081920a0c60792380821012106000cf0590703035c1e19e0d094090438442705048e290c70e0420203043c1220b247060a984c348161b4300d80e902894358aa130080931e04d02c3583a48e2c0db1606c8ac3685a492060c10d8a301c31c1e122160d20312c87c80c3c11a25100040698d42306e136020e8060452c428d202dc940a9088898cc29876148360924c0512283bcae1d4560e9090708b03885c1c69109b2306f07c96c1e1ca392442b88a8e829c78194890b02a82da0031858154590dd04075020324b22ea81106358a90b434a024b28a0db3588925c424d612a3e089200891f4355321923a0da070781284e10c43a0d5333f8451d4360be1947610f130591705382b52e510c92f0699982a4ca0ac510d505089908560161144b0c60a05498c3289818c63147210600e827c661500510132840988228be1d00408724043120314881b81c1142e87296420cb2194310e41784183c3942e21243089038818c83a0647ac500a20688c0282800e122610c21a074988344c2142540921a0620c421c641862e0861884e888280322c63f0da03064010344606a8371231e84c8502602a1101331f1e22a0ec21c96110031611d84510825c2211e121641f06985c5085a11e41088078478a423c5428a391451884303c3082421e020cf1b0cd0d82045e214260860b20188c80406204051410286e8543704e4bc2a0891404787c2605811e210c50892c0643143011a1e0c70084a03435c2018e0d08a040810483100e8a61508e0f06004835428498150d20708904c310081a4174030c04905c514268061709104a0302028012192570892b84106c220aa886591501a062960304aa63a400892a8631503009a10c520812a0a486827c9c120390a1170a00642405c13a4b0c7190408f057c6a20442240048ae940988762084e403288408783789c28a40241049088449006e11026099038410103145e33c370860f861014c0c98292054511384c8145109c1964508026880050208a61064809a050a002c2008c1044f0d70b8800604040418e100c2278430343287e1143f0cb1c0458f42703e1a8360c51d0618ec2082c332270831d8428e833842282394431f0a007452c16134380031288002c8105e492130d9181018a84685e21c0144f0d8878a82440c382310c21c86b0083306a1a63608f118670d0348021a403210028430a0300322141a8431084083052450200271060584082c31c080860614b0388b08433c2c1aa0908403069875814243881c15409c2185c610382a81108f021008083042a18e030d210189870248441980e092100610848142a104210d70886805c5480c18a1a0890c88a8702242228c0608d0984381020812182060910206000056c4e182341490000d0a49180210c0e1491606e0482301c1aa102490904302833c4228412146018430d02744012e040d10a8410442042619433086018610082683a18c03146028b0078244aa212050970e86095c3600c10457211228681588007e13c56121228a4810314a413c5709d1e86093d00cae1b84f093060610105809043a433441ec019102246e1bc500821f8500d83641233a440c1110800582148018a340d62880190828472192470911c84494c37c4218a1414e0b0480d610c6a40a3d0c91b0a58443749a120191510204285500c3419820803008470604302a18808140010a10185143a118200c30f84187e00c244920a1850e10105c41c0420e12843018ab07015837006021c7008a00a02080210a260c50920186423c4e1002a0d40a86704c3144ca607f2d940897248258c426a930f10208b1a0165001a9190f12185a8b05c8fc1e642c6d400a118c3b8622e8871564a040a4843cf6286970e02406d914324661ca3b0a41a8568f4294741483910b0004646840dbc3347e10c0096ca103a0121365208c058431bc24c6e1b08c15b0784b1b02b4d41d4100cb4d04d80022d341123e0a1158708b838c6026a86f83400822481c9001e08a0ae1906ba28220f81991a0cd4e101a10558d22989e0f16f0639f21650a1363e0a907855048214e6126990891a04c1c0325141d80d0b5608448ec5492e1b88b118360a1a2c424da1d8120c3380a990c2a04c28c401292f88713c31c8e1a638217268740943986c1c4350e10684413c594ba68254089050b296c3604e15264093331219005acbc458560882484991437c0a29a131542e042164368021460f086098a997450c8864e540a10606392435852150030e003085070290681aa400d30188783825c20114122021606e85107c762223d0d21408a1003480e18e4b0d6000620b422c861ba190960d8b08e84445a242400c2178878202082611a0f09409c218dc270722800c210140a20d8304601041708f1106c0b43245c1b6320da1406484474c2a296044030b0670383302410e020d2028488205301a688122400084380440c2c182110d4042018045005e2001d2111c8a080c500782a00d205199248783582c28013246018860d0240588863208e248c28dc804101a0441420ec2188210c5e1281008b068408745645e2180424e0a0670143440e20c14096018460d4248121b4250931b08003c32c1812e0e08d14923000334523a81910d0184109900c3610e050960706a0402241e104140810384780c904062861a08d0712000900c081121a0810406406c3503a688150cd0786102c9000610c080c10c86902027014688251090884a8443644628a2f14f05068078500361041508602086814240641240a0c20d04493c3040a1024a8430a0858403407e1b845100081621109848e120450990522195c4240410e370d2000831203086c1aa1c0c20086f0fc2542e1a6540c01e8410dc2401c28035040210a48049001e10c2308220869090440041a02e0c7180a308a10c04806150d7060670343502840a131140e884800d102e28e031421386189020c481ac270c83907a1b430526682840ca3c067c70220da11f1c1724086ba1c369261086a089070508bc20d161b00e134431981f83cc9225a410da3406e86c300ba2e09711635220a149c9081b4970834507483835c5613c1e0af2b061c045dd141ce3e118370749103d0b02ba0f0d90d84e93040cb015c150c84a8429c82212a2a22b0f53e019a0035cbe186640a41289296840cba148302580586d85c39cae2565a158018a51785087c1263e0e4130b49405a0506ac4d0c9300aa0c4c9ca0136180a72c06a88c2a8564a43f149110810b83642a42a370c3038651082701012c010d7090678403201c4ac0409b0306401842c121a8290e31505107437443086311400f84c86c91c38482050910104f08433c68120171520286986034c2218e0e4030a0a2038324301120c0d10a0498183202411c002490e86e92d11812144310c72504591425c321b2060c12506d02c2207e200260d1150668542787428e200c9158678c831c2c200020ca138a20502081a29808091001a308c310184800608c0d86583433c0a19a1908e0086c03432c241a61408f0288001c2083212005098098410309240e19c1d1030f0a0004414121aa150cc080800143501c2000d102188a583110c481aa0f08a198408683783280607084060408b02147e2183f0df1284100825430400070ce0b8a487824ca8116500851b84c024844161260d141040678383483018a21100030a5000348241901c0890a06005c2201408601095110a1030508141ac590e3188782403459c122ce0961407882c228ee18a6a157438588143306ccb27f0890585402c318fa4ae960d34c84b8b046c081888a10d0f8589103c43c3827a0ed470430902242018e731531a0a789050cd412e1b1473606e1b0b6d021580f0c0318449203d4fa1ee690c73904e1b436ccc4066d197280831043a4c6486420a71b86718c30c8a130281531304292436854106080800f8a48fc4487a10a0a0cb2184d0104907a1801e082040650dc470622980a4031384f894248162863514a018650443601819a100d0068678243080e20a050d80d8698305001a1360b11f200469184008e19c490920186984010c101aa111061608b82421c121b81e0d10686109910c2219216095090a18903602a1aa160910c08187c35c1a406180890984a05c5005811e2009c0b84381c33844284131010004a00c9249c3024e406030480c4408102121f0860c82f10850022182184031b8a49202049e12034043078a00a900c162bc4109d1686b04022430296020cd088a203c7104c18e050d60c8668945000e40a171400486103830ca8194b10ab0a8769103a8224360d114060429ac3493048666087148448e420c581442f0c44589925c2243c1b49409a490611885d07810e6e0f02184f0642d8c41b0190b4250ac1282b424192260f02a08c21825cb821456099088400ec3208a1bc210982f08c0083241a1084414b000620f03a49c1d82e087230b006c3187212a2c803110a10545002819c241400306581832c162880a0c3240708b43103e2ba321441584685842407006260c81f0a190c34852200131000184c8a42380e280120810f882834364201aa2214a0106683834c241a2170dc0b06e87c31c0c1b626091008880142080a102231491887011a10c22280150c20f22302200c202001b0d30706e0ec42402420000c409080048224461b01114c0207596050502129191473405690c31cfa486610802f0611503c4a41665c0c7378420542b49e1da4e107348449d4310d64066b09f0d840190528aa1321a137430629b82d8a010a2b1132e06b974250b220e43089300600b04285e18c460971507493c09ca212c3f0d0198618a438470200151440f06b01c348561a01d0d50984b0243247628c4a0802905008883c0e13a231440e06804c310442140209605064884564481ac1110a0584203c2248a2163f1422704107c8441c11c1909b15c219303406c1b007145260430143845212a090d60c06082c320401d20d19a4204e8703c0bf534801174a0a58f830cc4136960e41b8ba130320e0188660c13a86b0f0458be1923e0c8048ae8603046c1bc20090000a187c34c2c1c02114c0786f8d03884a188150c50b06a0704543618e21081188a00709808c402061402406b87c53428120338031a06e0e8404024a04e0c2050a001424c3c296030970a8a80984652e1300f103290851385292c2ae51087388629c4cc10810c260c9228601442185a1a8390c72786093050cbe13403164120430545443218e2f14e068a582442c1c294081431986688826c2e1a8180c80d08285500c421902e1000d0a00c450040284070d50ca01900510202b6050830a881a504b9261945114c0106525490cd01866c09d4508515035882192220c12584284c274541b8260d40886e8e43604820a08112020480042408c1123a1000506483c3c8fa2607a17123046a70360804347a0e41006f8683084620a201410004789432ca01ac1b0960f86412c530061040b0890b04b834f64fc1c00309c0d08ba18310562148e0f23e0768f09741e1665e109108420284142e1ae2a10c0904b0703084e1123c11e260700c8208501bc3e0d4028819ac28c6420c670c63706a9d090cd41b4460f8298758fc33c60282010c1168500cc3707848208082078a500435cb4406690d930041144310c046a8e0802605992835ce612e43080168a50c03046a20a160c20c04489210c541824908f0040186885d1c11242930428641b03648e2ac440f5268a513c3146c480081002886213c3601410e0b0c41a0a10843102822c430c0258baa54260841b26708124080084859181923f0b0488a98bc5c09029e16113128640585281e4688c0b0459ac9e83d0c818276203218a080900c6c1882309201050014511262da420c12d0608f427c8c1a22f1400504d12035c381cc3d0b02c08708c5106010424151140791ec0c1008063f0c91184d1a43489420a24203338678e027c4c1aa750c90910190435834182860c13c0428905302618277
private noncomputable def _zL:RArray Nat:=(b 128 (b 64 (b 32 (b 16 (_W 0 0x85f409cd9f5f701ba459408fef5697832746542acf041c00c9b8 0x2fdc7db1a4f63352cc63324d89b37cc94a9230fb6349ec666797de8a19926aaf91c40c8707db1a4f6361dd87337cc94a8c323807a41e030278c87b641d3a8d513141d39a52e40c785db641d5c539a52e30c5fb8a9e10c63261f0d744c2b4e514b827c24a3e0730dc048 0x7047376bfd24b699c89b516c7336bdc897642048c0d0737492da67226c733225d9080c303807047376bfd24b6bec89b516c7336bdc897642048c10882006839ba49644da8b6399912ec8406181c024 0x55f21fcd514c69b56c37a43a86cd2f1dd7a528859a336e9d0339b4065f5e7c89f667821e749d30f157c5cf393d54f1e4d514c69b568ad983680f9d6690dda34bc1a3467cba125d19f104954b4c3c55f21fcd514c69b568ad983680f9d6690c72ad2fea4e8cc4da121368192559f0d5816250 0x3d7e3289f8bf66f797c6703fb3e9705098a0e3519e07487afc64a87c24be376becd1a5c142828489741e7a33c0cb1c4 0x30f80b0a989e7c799b6609a7a48f8818863169c6cf30cccdf308cc4f13091b04239c30f80a603989e66d982682b99bf10126023f24a1f84318b4e35798669b998ee6df989e64b823e0849286c0d0 0x365f41185f748c4e5f19e8f07ab4bc4234662858ad59e0849b2fa0ae93a8f05141cbe33d1e0f569788468cc50b15ab3c129365f41130f86985774ba260d97c6613e2bb34bd54ad19d0fa1684af3e4081b9e0b58e61f0 0x196d104a2ad97e675b9d766d19a165199a1e5f5c7a34bb27b30a196cd6744128ab65f99d6e9718cde8c9a1f1e8d2fb9b37165250 0xd1ed146898a76685e0a463bb0e63397d7f2e9780da535367b2ce68f68a344c53b319d563c14d9f542ccc330afe5d2f38fa50d3f1871cc 0x3c67f80205cebf30fd0d2f8d89f319cbebc74697202229cf7524e782d2 0x1f5cf3b378d003383ea0228828b206 0xb442d1f4c6558baaaa7b9b4b92851ca 0x9dfa3b641fa776b079dce695be568c58b3eb05cceb318d148ec5fc1978b321562b89a71496b2c26841a77e8ed907e9ddac1e7739a568c58b3eb05dee3318e1b4ec5fc1978b3d5562b9fa71498b044 0x6a3c7ef1f9b0663c58c46967da535c5f3379f21734145827d34a 0x10a622357e4bd9af76745d1aacbf39b293251cbd593b08564c1d6 0x1b2ecb6b8ca26e7a79cae6afba6701b4ba28424a) (_W 16 0x3dbcc3669bd638b7a9719eaea91b9c66b1a33968d2f4f4e959cda1303642312 0xaae2e19b3e8a798061289a2919ac6661ed38af33e97af467b30a 0x34d00a9bc64c6eb93d6c117de6fd8ff675d8a5e46d8d3a5e47567b38a 0x1a68022bcc3b3d6c117de6fd8ff675d8a5e46d2d3a5e57567b30a 0x577272c75f163cbff724e3f2fefa254feeffd397e57565affa727773e242d2 0xde33cfe4d400cc834abc80722c7d1ca 0x6239a965088727cd2ff551cbeb776e49bf4bc9ddc34ad9a342fdead0197f6e7b256 0xc0b1a9cc7b7b1c4c106 0xbf7739dccf352cccf0b4caf3aad1434b451b2fccebbb352d7331ce43480a32f367b48a 0x815c1351323451cd131945672f8d87f55cd56f3b614b827e34a 0x1a1d060194c61737acd0330bc197e4da325ece57309ead1a5d938c83e0f38e 0x1729ace015378c98dd7208b1d4e28397c675bc73e97a0da50140733e78352 0xd9366cac7612d31718cd2ff551cbeb77634edd2f7e8d01dcf9fa67af3dc9a5e12296 0x49b5091563c5ac24878c4680a23ee6a28b451489f410292 0x643d5b8009406c13d2a942a763399eae2bf99a66b192973c6 0x1e197d85622cc8fd16bd762cbe3c578f56979a2bd2a4a033faf3dd525e78296)) (b 48 (_W 32 0x135741e8ade6699eb32e72607a4310dd4b127b2ca 0x294edd202c5932dc857a7469745086a0e14092809f467819a 0xf252c2e6258eab3d4ccd72f8c8d89ebd2fa1ab4740fb33de6a5e78292 0x11ed18ae05451d09345cd5b404cc6b334cc4b405d13fb1629abe647a5d67a1b27c506 0xfc60bb79e943c6563d19e4664fa1ded098fe3a9af4ffd1bb2ffd2acabce8ca30fbbb2754377e4c356 0x5e8b0e4358f4666abae2d9d1f93b6e5fb2d5973e5ca36ad7942b0b764c216 0x4a38fce55ded48f8e62c76dfd26b3c5cf0f6d7c5bf436ec134dcddba481c8e011bc236452 0x2596891a25e6c99b1e963a25670cd7248fed449cfff32ad007459d4db53dd11384da2c80a973e2a764d2 0x65b443e98cab0bf319ee336971c6 0x629b232fc080c6 0xbf492b074cb7179cdab3d3cc1b30acbe33d9c852047e84f922e782d6 0x12532cc5af352df132bce47794c2f33ecccb2fcceaf612f3908494b820f40a 0x69a6b3a21db2653e4df7f8ca5c8424a 0x9a942ecc9896601a0a4819ea669e7228ebb4bacc432fac94b027b3ca 0xd4b300c80b2f8cdfb332c503322f59af4bc43e8c867d0b568d09f2e81997404105e7821e 0x343a0194cd25fe4fd981e72ba0465f5d3d3a5c947473e7b95460f292) (_W 48 0x6358f9ee8c6300689021ecbef9c55a5e451a1a65d01274e7b252 0x2758e4ddf34dd4978abd77f6a473f6d9d518b2e5200721bc236312 0x1b263eba22e6c7c7ae41199aff6a236467c928bbc7a77e8d17008d0c401a79352 0x352c010178ca27e2fd9bde90d1a34b9a85b9742627eab4678216 0x155c527213c67b8cda5ff369510a 0x4a437cd6b5dbd76b5d9cfeb49acf17211ce8351fdb7b544ff334ddb63524d91c223648a 0x827156cccb5d4e53a5f66978da742927f14e 0x391dc4c17df0137af1dfb36697f2cbd1932e85af46801d2 0xd342d3afcc3f335c71eb629797dec4f97d7968d2f91b47101174e7b2d2 0xd3f5c749c8a48f1b2fed794a4cc9f34ecc5fa4ccc99012f9a5e312 0x165351e3e3396d2b71ddd61165cfff4aad4d38f7eed1a2f942d281eb4676312 0x302a3f0a731a6ee08f00814a 0xd8c03391e60beef2985e09714e694baa8c28a 0x1a1e71194c883a7a74b928e95460f10e 0x31ac5d3d5491f409cd9bd645e73d3f2530add97a21669799a740c515e7c30e 0x5ca51b537ecccb3a9c8c754cc3184f2b4e9791742f63e7828e))) (b 96 (b 80 (_W 64 0x12c3448d12f59512b351ccd7248fed449d11b537cc83536e4953de1368bb0da188040e 0x326e51fd6a419bbe3dd9fceac912c0b238286 0x6ff9b4e4b198066578e32dcd5355cdab2f8ce43d9a74be66d084a021a9cf93c4e78316 0x6ff9b4f6e995e60fa81a0cd63484d53319ee26dd2f7c16e95f9742c7a34050e5e782d6 0x2fdc63b2552d146cc1feda0c66d2fb2e9420a 0x188fe009406c139de339bd297b92a721b0ae5f5e4ba5eb367b34a 0xe7f4d3699463b39ff6e1bb866e17afbe695f4212c92fb25a34a 0x73f9d263b5982e6518ece7fdb86ee19b85ebeff4212c92fb25a34a 0x629925e8d59d9e8d1b251146 0x82400c56a8fa12b6d8a6af991f469297286 0x184d74696545cee4bd9af76745d1aacbf39b293251cbd593b08564c256 0x5333a7cc5f4459b27c146 0x815841f7c71ea2819c0fe68d2f2a13a5d028a007a1d6 0x80f438c891ffc120023910a 0x1b17f90fb3c6c40de687ba4f688398be947b81e885a4fee0593ce49902940a 0x311cc878048f74b7dd6f344c8c1c6) (_W 80 0xd900dae3289b9e9e6f79c0f4a5c142027820e 0x1ede89189cbe3343ef36972139367814e 0x107e9ddac1ecd1a1166c1a1069e39a36843abfe8e9eaa318e72ac5f268c5572e29312 0x64f33ec8e086 0x1f2c81348d8fb36bc6a3349d3d7a6e923323e24a 0x2420e2864 0x473a8d62f7b66e743d3a8f5c516da1b43685fc50f1419bae48d81538a 0x16a98166486a61bd2416d91f325cf9784d903e5c7db2e3c28e 0x321c67f344c8c0c6 0x102b0867fa2be007d32f8e8d319cf672107e28a 0x1eed4a3301d7531d1d26b3c3db733f9d48725fc920323e2ca 0x1cbf610c1f086 0xf7f1c91e6bbb9fe669ba92ebbf9bb686bb7161d92362ca 0x382d32b26469b464d343383ce5f635ddef77ae5d18a39137b3e212ce 0x5e8ce9343ecc175e7e451f0cf2f904f27529dbc3327c43346 0xd6fa48ea27ae06b7fa896b7dadeed6da4870f5c3ce6b7a41e8f782132e0e3ca)) (b 112 (_W 96 0x1b3f6c987780e3bf66cd2f32e85af468014e 0x6bd98ae6058a865f39b86835997665f9846093c4c28a 0x26fc60b8bae695a20e887972793b264246 0x809c6545c3f0c6 0x12734a7d29b34ec56106 0x11df1bfc8437d5d6237d4d0837d3d5fb66bc91a023128a 0x11831a4d17f461d8cf3b1ddcf772d03b444d48840c24e 0xcff41029aae5f7a28e68b8a06817a297246 0x180f0eb306a0a73e9d5a38eaf1b20a206 0x1b6a7f7015c04e7dfad064d3b46748a8d10ca1b20e 0x574ccdf4e1cd6f0fc3e10a 0x48ecb12152fb859e163857d9171003420a 0x73f9b16d28ece62fafcee099d1609384c20a 0x61998b63919f56719b55e911b5570b58251246 0x36344c8c086 0x188e643c0247b9a2665ba5c6eb58293206) (_W 112 0x35f710da8b711181c20c108820 0x17ee831a3462944160ca 0x2ba69c39ade08f8340ca 0xc6f2fdc9a335ccc3333bde6b799c46206 0x33fe0533ec8e0c6 0x7019e3b0d16b40cd3172ffc421c6 0x1d93552c0c086 0xc45013556d16b32cce47760c4a1c6 0x56a06e997ad2eb53b477017922b1c6 0xe37361cfab38cd6cf489d223845c40206 0x1f6dc9f740c120c6 0x1f7f4f2c1c086 0x8aee2b78acd48f3fbc0f146 0xe51c6545c3f0c6 0x5b2c9bf660c090c6 0x677c13046)))) (b 132 (_Q 128 0x515cfdb88bc020c6 0x39fcd3f34ec560c6 0x1c93723c3f086 0xd7f663c31086) (_P 132 0x124b887c11086 0x177b6dfc3f086)))
private noncomputable abbrev sO:=Eg.aIG
private abbrev _pE:=Eg.abX
private abbrev _eP := @Eg.aZc
private abbrev _R := @Eg.a5l _gR _gT 760 _zL
private abbrev Qo:=Eg.auP _gR _gT 760 _zL
theorem l9T{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (O:0<=(1:ℤ)/\(1:ℤ)<=1)(M:0<=zC/\zC<=1)(L:0<=zaz/\zaz<=1)
 (r5:bCT zA zaz)
 (r6:dR3 zd zF zy zA zaz)
 (r9:bCT zM zC)
 (P:cDF zM zC zd zF zg)
 (p:dR4 zM zC zK)
 (r:dRX zL zF zM zC zd zg)
 (Q:(zy>=0))
 (s:(zy<=1))
 (t:(zF>=0))
 (u:(zF<=1))
 (w:((2*zzm)>=0))
 (R:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (S:eUz zM zC zd zF zg zA zaz zT zJ)
 (T:eUw zd zF zg zA zaz zT zJ zM zC zgg)
 (U:dRU zpi zA zaz zM zC zd zF zy)
 (V:ao5 zpi zT)
 (W:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (i:(zg>=0))
 (x:dSq zgg)
 (y:dR6 zT zK)
 (F:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (z:(zyy>=0))
 (wa:anV zg zyy)
 (wb:bZf zK zA zaz zT zJ zd zg zL)
 (wc:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (A:(zexc>=0))
 (wd:dSe zgg zzm)
 (we:cDH zd zrp)
 (B:cDG zrp zd)
 (wf:dR2 zg zT zJ zd zF zM zC zy zA zaz zrp)
 (wg:eUF zd zg zgg zrp)
 (C:bZp zK zL zF zs zA zaz zd zrp)
 (D:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (E:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wh:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wi:dR0 zK zL zF zs zd zrp zT zJ zw)
 (wj:eUv zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wk:dRW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wl:dR1 zK zL zF zs zA zaz zd zrp zw)
 (wm:dRZ zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (wn:eUu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (wo:dRT zK zL zF zs zA zaz zd zrp zT zJ zw)
 (G:dRY zK zL zF zs zA zaz zd zrp zT zJ zw)
 (H:dRV zrp zd zg zzm zgg zyy)
 (wp:eUx zzm zT zJ zgg zs)
 (wq:bZe zA zaz zd zF zy zyy zg)
 (wr:eUt zd zF zzm zgg)
 (I:cDN zs zT zzm zph)
 (ws:bZy zzm zT zJ zgg zph)
 (wt:bZU zL zF zd zzm zyy zT zrp zph)
 (J:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (wu:dSc zd zzm)
 (K:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (N:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(g:zs>0)(h:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(j:zg<(2*(2*zgg+(1:ℤ))))(k:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let n:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
 let d:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let e:ℤ:=((zg-zyy)/2)
 let f:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 exact Qo (jYA zA zC zF zJ zK zL zM zT zaz zd c d e zexc zg zgg n f zph zrp zs zw zy zyy zzm) (b 16 (b 8 (efI cou (l (q fed)) cJI (l (q (a (a aKO KL) aaT))) (l (o ax2 (q (a (a cJT ajz) aeA)))) at1 d66 aYH) (b 12 (b 10 (b 9 d7h d57) d6Y) (b 14 (b 13 aq2 awe) (b 15 a1v apQ)))) (b 24 (b 20 (b 18 (b 17 arU amG) (b 19 bVY (l (q (a fef La))))) (b 22 (b 21 (l (o (q (a (a (a jVWc Hk) Et) La)) (q (a (a (a (a hq9 Et) Hk) aa7) La)))) (l (q (a (a (a (a (a (a d6V (m (-9) Kw)) dej) bMW) aso) d6W) a4t)))) (b 23 (l (o (q (a (a d7n Nw) ajz)) (q (a (a (a bU2 Dp) aH4) Kp)))) (l coj)))) (b 28 (b 26 (b 25 (l (o (q (a (a (a (a (a (a (a cHH ajV) afQ) (v 5)) (v 2)) (v 9)) aH4) Hk)) (q (a (a (a (a (a ajV afQ) aEJ) MI) (v 9)) Hk)))) aoH) (b 27 ai7 (l (q (a d58 MT))))) (b 30 (b 29 bEw d7o) (b 31 (l (q (a aKO aGZ))) bVZ))))) (_c 0x85d9c26381efa7ebc62739b5e6b899c5eac9a17e737b21d8cd86e39f0c1a71fbe85da8a381efa7eb9f76d79ae268f1c41eac9a17e737d21bb970c1c50003dfc72f514d717a07edfa27399f6e7079c5ed77821d7430884cc3872f5c5cfdb3f7cf7f39cd453a1e89f6e707b5de28601099850000b00f68103dfc9435c5d9cf8c4e17885d7135bbcfdf39cce6f5c3c90dc21834a384c9438c4fdb3dece735c2d353465d0bf3f5ce2f39be10eb21bc970c5214352384c72f514e81fb7e89ef69a99ce6b839ad685f9fae717c21d64374850e382c0503f7d0bb5147038c4e1756bcfd75c2ce6f5c3f90dd53e18042a59c7efa8a3819ef718ae16c7ba32e85fc426737f21b847c313cf85ad0a1690503f7d45515c9438c4e1742eceeff457073f5e20b5c3d10d80c6947efa8a397a8a740fdbf44f7b4d4d707881cfd735ac10d8266941402c00007b408060) (_6 (_2 aHC beA) (_2 chC agt) (_2 dMT (akB r5)) (_2 (aAH r6) (aXD p)) (_2 (a24 r) (om3 s)) (_2 t (aeu u)) (_2 (bog w) (bJs x)) (_2 (a0g y) z) (_2 A (atl B)) (_2 (azR C) (beB D)) (_2 (chE E) (dMK G)) (_2 (dML H) (dMU I)) (_2 (Q0 J ((0<=-2+zT+2*zzm+2*zph+zL+zF+zd+(-4)*zgg+zg\/0<=2*zzm+2*zph+(-8)*zJ+(-1)*zrp+zd+zg))) M.1) (_2 L.1 (Q0 N (ba4 zK zL zs zrp zT zJ zw zexc))) (_2 (Q0 g (0<=-1+zs)) (Q0 h (bfD zM zC zd zF zg))) (_2 (Q0 j (0<=1+(-1)*zg+4*zgg)) (Q0 k (aTO zJ zgg)))) (by decide+kernel)
theorem l9U{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (N:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(L:0<=zaz/\zaz<=1)
 (r5:bCT zA zaz)
 (r6:dR3 zd zF zy zA zaz)
 (r9:bCT zM zC)
 (O:cDF zM zC zd zF zg)
 (P:dR4 zM zC zK)
 (p:dRX zL zF zM zC zd zg)
 (Q:(zy>=0))
 (r:(zy<=1))
 (s:(zF>=0))
 (t:(zF<=1))
 (u:((2*zzm)>=0))
 (R:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (S:eUz zM zC zd zF zg zA zaz zT zJ)
 (T:eUw zd zF zg zA zaz zT zJ zM zC zgg)
 (U:dRU zpi zA zaz zM zC zd zF zy)
 (V:ao5 zpi zT)
 (w:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (W:(zg>=0))
 (x:dSq zgg)
 (y:dR6 zT zK)
 (i:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (z:(zyy>=0))
 (F:anV zg zyy)
 (wa:bZf zK zA zaz zT zJ zd zg zL)
 (A:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (B:(zexc>=0))
 (wb:dSe zgg zzm)
 (C:cDH zd zrp)
 (D:cDG zrp zd)
 (wc:dR2 zg zT zJ zd zF zM zC zy zA zaz zrp)
 (wd:eUF zd zg zgg zrp)
 (E:bZp zK zL zF zs zA zaz zd zrp)
 (we:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (G:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wf:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wg:dR0 zK zL zF zs zd zrp zT zJ zw)
 (wh:eUv zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wi:dRW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wj:dR1 zK zL zF zs zA zaz zd zrp zw)
 (wk:dRZ zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (wl:eUu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (wm:dRT zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wn:dRY zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wo:dRV zrp zd zg zzm zgg zyy)
 (wp:eUx zzm zT zJ zgg zs)
 (wq:bZe zA zaz zd zF zy zyy zg)
 (wr:eUt zd zF zzm zgg)
 (H:cDN zs zT zzm zph)
 (ws:bZy zzm zT zJ zgg zph)
 (I:bZU zL zF zd zzm zyy zT zrp zph)
 (wt:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (J:dSc zd zzm)
 (K:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (M:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(g:zs>0)(h:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(j:zg=(2*(2*zgg+(1:ℤ))))(m:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let n:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let c:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
 let d:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let e:ℤ:=((zg-zyy)/2)
 let f:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 exact Qo (jYA zA zC zF zJ zK zL zM zT zaz zd d e zexc zg zgg n f c zph zrp zs zw zy zyy zzm) (b 16 (b 8 (efI (l jVWk) (l (q (a (a (a (k 2) KG) aMx) (v 7)))) (l (o (q (a (a (a Mw ajz) Fd) aEJ)) (q (a (a d7r a1h) Fd)))) (l (q (a (a jVWa aMH) aag))) (l hri) (l (q (a (a (a Mb (v 7)) ajV) afQ))) at1 d66) (b 12 (b 10 (b 9 (l (q (a b9l Ii))) d57) d6Y) (b 14 (b 13 aq2 jVk1) (b 15 atY a1v)))) (b 24 (b 20 (b 18 (b 17 apQ (l (o (q (a (a Ib aEJ) Kp)) fdw))) (b 19 aSj coi)) (b 22 (b 21 amG bVY) (b 23 (l (o (q (a (a (a (a (a hqh Vk) (v 9)) Ib) Et) La)) (q (a (a (a (a hq9 Et) Ib) Xa) La)))) (l (q (a Kw NW)))))) (b 28 (b 26 (b 25 (l (o (q (a (a (a (a (v 7) MB) (v 5)) (v 2)) ajz)) (q (a (a (a d7n Kp) ajz) aeA)))) (l (q (a (v 9) aYA)))) (b 27 ai7 (l (q (a d58 Il))))) (b 30 (b 29 bEw d7s) (b 31 (l (q (a (a (k 2) MT) aMx))) (l fdx)))))) (_c 0x85d9c2639d9dde927ac8f119b626445c47ed8bae46b8fb61ec86e3361838a384c73b1cac88b5c8d71f493d45f39cdb1b4f8d71b38bc10e821b34a347d451cec72b3bbd24f222d45f6c6db174f8d7235c7e10dea6c306940002c0402020f7f1ced6634f3e23b42eceef596cfbb4ffdb0388dd9e36c4db0f143678c709a8aed85b60e3959116927a8be739ae369e7a7c6717821d043669468fa8aa2bb616395b60e7dda7fed81a696b8da79e7dba49ea2f82163c600016020101018222b0701181a444e7eda69e0f063044) (_6 (_2 aHC (Q1 (0<=2+c+4*zgg+zT))) (_2 eMY chC) (_2 agt eMI) (_2 (akB r5) (aAH r6)) (_2 (a24 p) (om3 r)) (_2 s (aeu t)) (_2 (bog u) (eMZ w)) (_2 (bJs x) (a0g y)) (_2 z (cAX A)) (_2 B (aCZ C)) (_2 (atl D) (azR E)) (_2 (chE G) (eMJ H)) (_2 (Q0 I ((0<=zT+zrp+zL+zF+(-2)*zzm\/0<=zrp+(-1)*zd+(-1)*zyy+(-2)*zzm+(-2)*zph))) (cAW J)) (_2 L.1 (Q0 M (ba4 zK zL zs zrp zT zJ zw zexc))) (_2 (Q0 g (0<=-1+zs)) (Q0 h (bfD zM zC zd zF zg))) (_2 (Q0 j (0<=2+(-1)*zg+4*zgg)) (Q0 m (aTO zJ zgg)))) (by decide+kernel)
theorem l9V{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (i:0<=(1:ℤ)/\(1:ℤ)<=1)(V:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bCT zA zaz)
 (r6:dR3 zd zF zy zA zaz)
 (r9:bCT zM zC)
 (F:cDF zM zC zd zF zg)
 (z:dR4 zM zC zK)
 (A:dRX zL zF zM zC zd zg)
 (wa:(zy>=0))
 (wb:(zy<=1))
 (B:(zF>=0))
 (C:(zF<=1))
 (D:((2*zzm)>=0))
 (wc:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (wd:eUz zM zC zd zF zg zA zaz zT zJ)
 (we:eUw zd zF zg zA zaz zT zJ zM zC zgg)
 (E:dRU zpi zA zaz zM zC zd zF zy)
 (G:ao5 zpi zT)
 (wf:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (wg:(zg>=0))
 (H:dSq zgg)
 (I:dR6 zT zK)
 (J:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (K:(zyy>=0))
 (L:anV zg zyy)
 (M:bZf zK zA zaz zT zJ zd zg zL)
 (N:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (O:(zexc>=0))
 (P:dSe zgg zzm)
 (wh:cDH zd zrp)
 (wi:cDG zrp zd)
 (wj:dR2 zg zT zJ zd zF zM zC zy zA zaz zrp)
 (wk:eUF zd zg zgg zrp)
 (wl:bZp zK zL zF zs zA zaz zd zrp)
 (Q:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (R:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wm:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wn:dR0 zK zL zF zs zd zrp zT zJ zw)
 (wo:eUv zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wp:dRW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wq:dR1 zK zL zF zs zA zaz zd zrp zw)
 (wr:dRZ zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (ws:eUu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (wt:dRT zK zL zF zs zA zaz zd zrp zT zJ zw)
 (wu:dRY zK zL zF zs zA zaz zd zrp zT zJ zw)
 (u:dRV zrp zd zg zzm zgg zyy)
 (wv:eUx zzm zT zJ zgg zs)
 (S:bZe zA zaz zd zF zy zyy zg)
 (ww:eUt zd zF zzm zgg)
 (T:cDN zs zT zzm zph)
 (w:bZy zzm zT zJ zgg zph)
 (wx:bZU zL zF zd zzm zyy zT zrp zph)
 (wy:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (U:dSc zd zzm)
 (n:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (W:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(p:zs>0)(r:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(s:zg>(2*(2*zgg+(1:ℤ))))(t:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let x:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let f:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
 let y:ℤ:=(max (2*zA+zaz+3*0) (f))
 let g:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
 let h:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let j:ℤ:=((zg-zyy)/2)
 let m:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 let d:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
 let e:ℤ:=(min (d) (zM+zC+2*0-0))
 let b:ℤ:=(max (0) (-1+2*zA+zaz+e))
 let c:ℤ:=(min (b) (0+2*zd+zF+2*zyy))
 exact Qo (jYT zA zC zF zJ zK zL zM zT zaz zd g h j d zexc zg zgg x m e b c f y zph zpi zrp zs zw zy zyy zzm) (ef6 aqp des b9n (l (q (a (a Im bEt) au7))) (l (q (a (a (a (a (a (a (a Im a7Y) aoS) azM) aaG) ap5) TY) Me))) (l (o (q (a (a LY bEu) alS)) (q (a (a (a (a (a (a (a LY a1w) ajU) aG2) Xy) arT) UR) OI)))) bVK (l (o (q (a (a Kp aaw) (v 8))) cIY)) (l fd8) cJI (l (q (a (a aMB LQ) aaT))) (l (o axY (q (a (a (a Nj Fd) axk) ajz)))) (l fea) (l feb) (l (q (a MI Ib))) (l (o (q (a MB MT)) (q fek))) (l (q hps)) (l (q (a OK Kw))) (l (q (a (a deE (v 2)) am6))) (l (o fcu (q (a (a d6g Gu) asn)))) at1 (l (q (a (a (a bq8 Me) aaX) tX))) aYH cJP arX avD ayP (l cnD) (l (q (a a7K aOw))) au8 a1v (l (o aMy (q (a (a (a hqW (v 8)) TO) bxm)))) aCg (l (o aMy aUg)) (l (o (q hqf) (q deb))) (l (o (q (a (a Ii aEJ) O3)) (q cJQ))) atY (l (o (q a7I) aDo)) (l (q (a (a (a b9j ab5) Vk) OG))) (l (o (q (a (a (a jVWc Ii) Et) OG)) (q (a (a (a (a (a (a (a bMU asn) Fd) aEJ) Et) Ii) aa7) OG)))) (l (o (q (a (a (a KU Dp) Nm) axk)) (q (a (a (a b8F Dp) azL) O3)))) (l (o (q (a (a (a (a (k 2) au5) LQ) Oa) (v 9))) (q (a (a (a (a (k 2) au5) LQ) Nm) axk)))) (l (o (q (a OI b8k)) (q (a Nm LQ)))) (l (q (a Ni LH))) (l (o (q (a (a (a (k 1) adr) Ri) ahK)) (q (a (a (a (k 1) adr) Ri) Nn)))) (l (o (q (a Mr ahK)) (q (a (a bDY Mr) adP)))) (l (q (a (v 9) bxt))) (l (o (q bVV) (q (a (a (a (a (a (a (a (a (k 8) TO) bxm) am6) aaw) (v 8)) afr) Mo) OK)))) aoH (l (q (a (a (a (a (a (a a70 aoT) cnE) (v 7)) aMH) an6) Nw))) (l bVm) d7t (l (q (a (a acp Ii) azL))) cJX (l (o (q (a (a (a (a (a (a Rm ae9) Dp) Nm) Et) Ni) bML)) (q (a (a (a (a (a adG (v 9)) Ii) (v 5)) Lr) bq3)))) (l (o (q (a (a (a (a (a cmN aaX) tX) aso) aOv) DM)) (q (a (a (a (a (a (v 4) aaw) (v 8)) cn2) aMH) Dj)))) (l (o (q (a (a (a (a (a (a (a (a (a (a avA aaX) tX) MB) MU) La) O3) afq) (v 1)) aac) aQF)) (q (a (a (a (a (a (a (a (a (a (a (k 8) aaw) (v 8)) MI) Kw) OK) LQ) afr) Mo) TO) bxm)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a a4A aaw) (v 8)) Fd) aEJ) arT) UR) Nm) OG) afg) aqA) dbT) a7Q)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a Rm bgq) aaX) tX) (v 7)) aJr) ap5) TY) Ii) PZ) agD) aoT) cnE) cm6))))) (_c 0x1c76b95c5361a0632186b95c52e1a0631276a39d3a71ba3c6869a3fea378231008828fe33a1d0c7433c89f6d5cdd7434d25f51edb5b3a0cc7b047228bc1f34e0564fe3494db53588db4f431d0cf497d47b227d47f3a0e293478cc7b247018821f3ce07813125334bce87434d25f51edb5b3a0e28f247208d8928721fc6743a18e867913edab9baed9798f6d6bb696da39e161384c0f82a6a40ac9fc6697b6a6b11b69e6eba19e863913f13f98f6da5b68e785a23809c26088e481e04c494cd2f3a1d0d3425e27b5d0d47b3c2c91c84e131270e41107f1a3d673fb6868ff8a380bc1014e1c0473a8d62f79d0f4ec4ee67babd692b82e0a9250bc3f8c8e36c9db3f6cacce3417db3b38dd1e35d0cc7b5cfcf033c2c11b84e2898223d23f8c8e36c9db3f6cacce3417db3b38dd1e35d0cc7b5cfcf0b89cc11b8227088083d21103610cf6cccc1f31eccf3646e08cc5286e09c239d46b17bd2533a1db37338d05f433e26f89ad5eb375d477434cf03044c0fa0508c20dd0cb5ced737519c997899d257898cdd7497d4773c0f913421534a20dd0cb5ced737519c9975ccdb33434d25f51dcf03e44d487cc280a106ea3199c71aa0be99ba4b66eba12ea3b9e06c899d0a16501c24ed473a7635432d257496e25f51bc91880649449da8e74ec6a865ae66b9fa4b6a379231246028b97a186a3592e6d91a18e671c6ab93a4a699ba8e6d8f9d0e92d9bae84ba8de18a4301c5cbca4f17bce87a7635432d257496cdd76cbd4173c2ce833e1c1188227014f38837432d73b5cdd467417d73364fcdd7425d257505cf0b3a0c9189227042a71c05172f595cdd7430c8e325cdb23431cce38d5727425d4634cdcf0b896e257894db1f046298c0704e08801086184a08c250541c76b95ae4f12785220c2810c3892c340860f8a33a0be1904302c38ed463891c2d0c6168290e3b518c2c086160861c4861a043084) (_6 (_q dMM a6u aHC) (_4 cZE eMM cZF dMN) (_q cZG beA chC) (_4 agt dMT cAU chD) (_q dMO cZH cZI) (_4 (Q1 (XW c b)) eMO cZJ (akB r5)) (_4 (aAH r6) (aXD z) (a24 A) B) (_4 (aeu C) (bog D) (cZK E) (adX G)) (_q (bJs H) (a0g I) (Q0 J ((0<=(-1)*zg\/0<=8+(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg)))) (_4 K (akq L) (eMG M) (cAX N)) (_q O (eMW P) (beB Q)) (_4 (chE R) (dML u) (Q0 u ((0<=2+4*zgg+zyy+(-1)*zrp+zd\/0<=2+4*zgg+zyy+(-1)*zg+(-2)*zzm))) (Q0 S ((0<=(-1)*zy+4*zyy\/0<=(-1)*zg+zyy)))) (_q (dMU T) (Q0 w ((0<=1+2*zgg+(-1)*zzm+(-4)*zJ\/0<=1+2*zgg+(-1)*zzm+(-1)*zph))) (Q0 w ((0<=zph+(-4)*zJ\/0<=-1+zzm+zph+(-2)*zgg)))) (_4 (cAW U) (Q0 n ((0<=(-2)*zM+(-1)*zC\/0<=8+2*zd+16*zgg+2*zyy+2*zA+zaz+(-2)*zM+(-1)*zC+(-1)*c))) V.1 (Q0 W (ba4 zK zL zs zrp zT zJ zw zexc))) (_4 (Q0 p (0<=-1+zs)) (Q0 r (bfD zM zC zd zF zg)) (Q0 s (bTR zg zgg)) (Q0 t (aTO zJ zgg))) (_4 _T _T _T _T)) (by decide+kernel)
private def hCD:RArray jE:=(b 153 (kkv (l (q (a (a a4B Ni) Xa))) d5v (l (q (a Ni aaT))) aEF (l (q (a (a Sj aqA) arV))) (l (o aQE (q (a (a Tx aoT) aDq)))) (l (q (a adK GE))) (l (q (a (a adK arV) Ni))) (l (o (q (a abd Il)) (q (a (a abd aDq) Lr)))) bwY (l (q (a (a (a aco aDq) GE) (v 9)))) (l (o bDZ (q (a (a (a afR arV) Il) Dp)))) (l (q (a bVJ agC))) (l (q (a cJo bqY))) (l (q (a (a (a acr aqA) Dp) Mr))) (l (o (q (a cJB bgl)) (q (a (a (a aiC aoT) (v 9)) Nn)))) (l (q (a aca Dp))) (l (q (a aca aiC))) (l (o (q (a aes (v 9))) (q (a aes acr)))) (l (q (a (a af6 aih) (v 3)))) (l (q (a (a af6 KL) (v 4)))) (l (o (q (a (a ajT ars) IK)) (q (a (a ajT Kp) Ly)))) (l (q (a (a ajk anm) b8P))) (l (q (a (a ajk (v 0)) anE))) (l (o (q (a (a aj9 alT) d6H)) (q (a (a aj9 MQ) aoG)))) fcP (l d4q) fcM faQ (l (q (a (a (a a7y aDq) GE) (v 9)))) (l (o aUg (q (a (a (a bw4 arV) Il) Dp)))) (l fcb) (l (q (a Ri Im))) (l (q (a Ri KL))) (l (o (q (a Oe LY)) (q (a Oe Kp)))) ddc d40 dc8 d42 (l (q (a (a Im aCl) adV))) (l (q (a (a bkG apA) afw))) (l fcc) (l (q (a (a SG aih) (v 3)))) (l (q (a (a SG KL) (v 4)))) (l (o (q (a (a Rc ars) IK)) (q (a (a Rc Kp) Ly)))) aUe (l (q (a VZ Rc))) (l (o aWf (q (a abD SG)))) aKU (l (q (a aaZ akb))) (l (o aV8 (q (a abW anD)))) (l (q (a ddj aeW))) (l (q (a cJk aeX))) (l (q (a abR MB))) (l (q (a dct GE))) (l (o (q (a aaS MI)) (q (a (a acs aaS) Il)))) aMF (l (q (a (a bw8 Dp) abR))) (l (o aYy (q (a (a b8Q (v 9)) aaS)))) (l (q (a acN Vz))) (l (q (a (a d1j af8) bMG))) (l (o (q (a aaW abE)) (q (a (a (a Rm aaW) ai8) d7u)))) (l (o aEE (o (q (a a4B Ni)) (q (a (a aIb Lr) aah))))) aDr aq2 (l (q (a (a cIT bk6) aqB))) (l (q (a (a (a Dp Nn) a4q) akc))) (l (q (a (a arV ai8) af7))) (l (q (a (a aDq af8) ai6))) avz (l (q (a Ni dce))) (l fdy) (l (q (a Oa Sj))) dcc (l (q (a (k 1) aqB))) agT ann d6z (l (q (a (a af8 Vk) MQ))) (l (q (a (a ai8 aag) (v 0)))) (l (q (a cJe af4))) (l (q (a bxq ahL))) (l (o (q (a (a arV Ni) Il)) (q (a (a (a arV Ni) Dp) abS)))) (l (q (a (a adK (v 9)) aeU))) (l (q (a (a hrj Kw) (v 2)))) (l (q (a alT aes))) (l (q (a anm aca))) (l (q (a (a (k 1) alT) anE))) (l (o (q ai9) (q (a ai9 af6)))) ate apQ (l (q (a akc PZ))) (l (q (a aqB OG))) (l fcd) (l (q (a MQ Me))) d2h (l (q (a (v 4) OH))) (l (q (a alT ag2))) (l (q (a (a hrj Ib) (v 2)))) (l (o aEA (q (a (a bqW (v 9)) TY)))) (l (q apA)) (l (o aEA (q aCl))) (l (q (a (a (a afq US) TO) ag2))) (l (q (a (a (a afr OH) aac) ahK))) (l (q (a (a (a (a (a adF ai8) af7) KU) TO) ag2))) (l (q (a (a (a (a (a ac6 af8) ai6) Oa) aac) ahK))) (l (q (a (a (a (a (a (v 5) ai8) af7) Ly) (v 9)) aeU))) (l (q (a (a (a (a (a Et af8) ai6) (v 4)) Dp) abS))) (l (q (a (a (a (a (a (v 8) ai8) LY) aCl) (v 9)) (v 3)))) (l (q (a (a (a (a (a tX af8) Im) apA) Dp) IK))) bxr bqu bgr bqw (l d4V) bbM avC (l (o (q Dp) bU9)) (l (o jVCj (q ars))) bk1 a7V (l (q (a (a DM axk) (v 1)))) (l (q (a (a (a (a (a (a (m 6 OH) a4y) bbI) aWi) d5s) ac2) ah2))) (l (q (a d45 alV))) (l (o (q (a (a d41 (v 7)) alV)) (q (a hrk alV)))) (l (o (q (a (a dcl (v 6)) alV)) (q (a hrk alV)))) (l (q (a (a (a (a (a (a (a (m 7 OH) bq3) (m (-6) afh)) DM) a4q) ah2) abS) bEx))) (l (q (a (a (a (a (a (a (a (a (m 12 OH) a4y) (m (-10) afh)) aH9) ac2) alS) abS) (v 4)) bEx))) (l (q (a (a (a (a (a (a (a (a (m 38 OH) (m (-21) KU)) (m (-43) afh)) bxo) (m 24 af8)) (m 34 Hk)) aWe) bEf) (m 32 alV)))) (l (q (a (a (a (a (a (a cIV aoF) bVk) af8) ac2) ajU) bEx))) (l (q (a (a (a (a (a (a (a (a (a bk0 bq3) (m (-8) afh)) aag) af8) aMx) alS) abS) bEx) alG))) (l (q (a (a (a (a (a (a (a (a (a (m 16 OH) cnE) (m (-16) afh)) bV1) af8) bqT) aSn) ahK) (m 4 alV)) La))) (l (q (a (a (a (a (a (a (a cIV bq3) (m (-6) afh)) (m 3 af8)) bqT) aJy) ahK) (m 4 alV)))) (l (q (a (a (a (a (a (a (a (a (m 16 OH) (m (-5) KU)) (m (-18) afh)) bV1) af8) (m 10 Hk)) aSn) d7l) (m 6 alV)))) (l (o (q (a (a bk5 af7) bVU)) (q (a (a bk5 af4) d7u)))) (l (o (q (a (a (a ahL bMG) Mo) Dj)) (q (a (a (a KL apA) LY) ars)))) (l (o (q hro) (q (a afh abD)))) (l (o (q hro) (q (a ai9 VZ)))) (l (o (q hrq) (q (a afh abD)))) (l (o (q hrq) (q (a ai9 VZ)))) (l (o (q (a (a (a aQw Mr) bk6) (m (-4) apA))) (q (a (a cIT bk6) aQG)))) (l (o (q (a a7B aCl)) (q (a (a (a aSl Dp) Nn) a4q)))) (l (o (q (a (a d5y Vk) d6H)) (q (a (a af8 Vk) aMG)))) (l (o (q (a (a (a (a cIT (m (-3) af8)) (m (-4) apA)) aag) b8P)) (q (a (a (a (a cIT bk6) aoS) aag) b8P)))) (l (q (a afh abW))) (l (q (a ai9 aaZ))) (l (o (q (a (a (a (a (a Oa ai8) aWg) adG) Mo) Dj)) (q (a (a (a (a Oa ai8) aWg) d7u) cnM)))) (l (o (q (a (a (a d7v KU) af8) bVU)) (q (a (a d7v d7u) cnM)))) (l (o (q (a (a (a (a bEh KU) af8) af4) ai6)) (q (a (a (a (a bEh abS) Mo) Dj) ai6)))) (l (q (a Dj aWg))) (l (o aEE (q (a (a (a (a (a cJl a4v) bMG) (v 9)) Ni) acN)))) (l (q (a (a (a (a (a (a (a (a (a (a Rm arS) KU) bgm) DM) ai8) aEG) aeU) Ly) cn6) OK))) bkM) (b 230 (b 191 (b 172 (b 162 (b 157 (b 155 (b 154 (l cJg) (l fbL)) (b 156 bMy ayR)) (b 159 (b 158 bxe (l (o (q (a a4p aaT)) (q deF)))) (b 160 (l (o (q (a Dp ac2)) (q (a aQw adb)))) (b 161 (l (o (q (a (k 7) US)) (q (a amf OH)))) (l d7w))))) (b 167 (b 164 (b 163 bkO (l (o (q (a (a IQ Et) ab5)) (q (a (a aWc (v 5)) acS))))) (b 165 (l (o (q (a IQ adr)) (q (a aWc adP)))) (b 166 (l (o (q (a avA Ly)) (q (a (k 8) (v 4))))) (l (o (q bqM) (q bD5)))))) (b 169 (b 168 bMx (l (o (q (a acs O3)) (q a7y)))) (b 170 (l fbZ) (b 171 (l (o (q (a aQz IQ)) (q (a aV2 (v 6))))) (l (o (q (a aQz Ni)) (q (a aV2 Lr))))))))) (b 181 (b 176 (b 174 (b 173 (l (o (q (a (k 9) abD)) (q (a aEB VZ)))) (l (o (q (a (k 20) Oa)) (q (a bbz KU))))) (b 175 (l (o (q deG) (q (a ahM Mr)))) (l hpf))) (b 178 (b 177 (l hkB) aV1) (b 179 (l (o (q (a (k 8) Gu)) (q (a avA (v 2))))) (b 180 bqG (l jVwQ))))) (b 186 (b 183 (b 182 (l (o (q (a au6 GR)) (q (a (k 6) Gq)))) (l d2K)) (b 184 (l (o (q (a aQA Tx)) (q (a aYu Sj)))) (b 185 (l (o (q (a aV2 SG)) (q (a aQz Rc)))) (l (o (q (a (k 69) aiC)) (q (a (k (-70)) acr))))))) (b 188 (b 187 (l (o (q (a Rm arW)) (q alV))) (l (o (q (a avA adK)) (q (a (k 8) abd))))) (b 189 (l (o (q (a avA GR)) (q (a (k 8) Gq)))) (b 190 (l (o (q (a (k 3) ai8)) (q (a ahM af8)))) (l (o (q (a (k 9) aDq)) (q (a aEB arV)))))))))) (b 210 (b 200 (b 195 (b 193 (b 192 (l (o (q (a aCh abW)) (q (a aKP aaZ)))) (l (o (q (a (k 80) aes)) (q (a (k (-81)) aca))))) (b 194 (l d1Q) (l (o (q (a aJu ajT)) (q (a aYt af6)))))) (b 197 (b 196 (l (o (q (a (k 85) aj9)) (q (a (k (-86)) ajk)))) (l (o (q (a aKQ Nm)) (q (a aKR Ii))))) (b 198 (l (o (q (a a1k anD)) (q (a (k 16) akb)))) (b 199 (l hrw) (l jVwS))))) (b 205 (b 202 (b 201 (l (o (q (a (k 6) ai8)) (q (a au6 af8)))) (l (o (q (a (k 96) anm)) (q (a (k (-97)) alT))))) (b 203 (l (o (q (a a4l Ly)) (q (a aQB (v 4))))) (b 204 (l (o (q (a aMA ai9)) (q (a aV3 afh)))) (l (o (q (a (k 26) US)) (q (a bgb OH))))))) (b 207 (b 206 (l (o (q (a au6 IK)) (q (a (k 6) (v 3))))) bDU) (b 208 (l (o (q (a (k 7) Mo)) (q (a amf (v 1))))) (b 209 (l (o (q (a (k 117) aiC)) (q (a (k (-118)) acr)))) (l (o (q (a (k 44) Oa)) (q (a (k (-45)) KU))))))))) (b 220 (b 215 (b 212 (b 211 (l (o (q (a (k 30) IQ)) (q (a bDW (v 6))))) (l (o (q (a aJu aDq)) (q (a aYt arV))))) (b 213 (l hlq) (b 214 (l (o (q (a aQB Gu)) (q (a a4l (v 2))))) (l (o (q (a (k 34) Ni)) (q (a bxd Lr))))))) (b 217 (b 216 (l (o (q (a aQB tX)) (q (a a4l (v 8))))) (l (o (q (a a4k adK)) (q (a (k 17) abd))))) (b 218 (l (o (q (a (k 144) aes)) (q (a (k (-145)) aca)))) (b 219 (l (o (q (a bgb SG)) (q (a (k 26) Rc)))) axl)))) (b 225 (b 222 (b 221 (l (o (q (a (k 26) tX)) (q (a bgb (v 8))))) (l (o (q (a (k 9) Kp)) (q (a aEB KL))))) (b 223 (l (o (q (a (a (a (a aeU (v 6)) (v 9)) aa7) arV)) (q (a (a (a (a (a Rm abS) IQ) Dp) aaT) aDq)))) (b 224 (l (o (q (a (k 6) Nm)) (q (a au6 Ii)))) (l d6n)))) (b 227 (b 226 (l (o (q (a (a LY apA) afw)) (q (a (a a7B aCl) adV)))) (l hiV)) (b 228 (l cJD) (b 229 faG (l (o (q (a aKP adK)) (q (a aCh abd))))))))))) (b 268 (b 249 (b 239 (b 234 (b 232 (b 231 (l (o (q (a (k 7) Kp)) (q (a amf KL)))) (l (o (q (a amf IK)) (q (a (k 7) (v 3)))))) (b 233 (l (o (q d7x) (q (a a1k (v 2))))) (l d1P))) (b 236 (b 235 (l (o (q (a bD3 adK)) (q (a (k 19) abd)))) (l (o (q (a (k 20) tX)) (q (a bbz (v 8)))))) (b 237 (l (o (q (a (k 19) Mo)) (q (a bD3 (v 1))))) (b 238 (l (o (q (a (k 41) US)) (q (a bxf OH)))) (l jVwT))))) (b 244 (b 241 (b 240 (l (o (q (a (k 41) Ni)) (q (a bxf Lr)))) (l (o (q (a (k 42) IQ)) (q (a cmV (v 6)))))) (b 242 (l (o (q (a (k 62) Tx)) (q (a (k (-63)) Sj)))) (b 243 (l (o (q (a (k 168) aiC)) (q (a (k (-169)) acr)))) (l hlp)))) (b 246 (b 245 (l (o (q (a (k 64) Tx)) (q (a (k (-65)) Sj)))) (l (o (q (a (k 172) aes)) (q (a (k (-173)) aca))))) (b 247 (l (o (q (a bkC SG)) (q (a (k 32) Rc)))) (b 248 (l (o (q (a aQA aDq)) (q (a aYu arV)))) (l (o (q (a (k 34) abD)) (q (a bxd VZ))))))))) (b 258 (b 253 (b 251 (b 250 (l hrA) (l (o (q (a (k 181) aj9)) (q (a (k (-182)) ajk))))) (b 252 (l (o (q (a aOu Ri)) (q (a aQy Oe)))) (l d2L))) (b 255 (b 254 (l hiL) (l (o (q (a (k 37) abW)) (q (a bUV aaZ))))) (b 256 (l (o (q (a (k 36) ajT)) (q (a (k (-37)) af6)))) (b 257 (l (o (q (a (k 197) anm)) (q (a (k (-198)) alT)))) (l (o (q (a aQz Ri)) (q (a aV2 Oe)))))))) (b 263 (b 260 (b 259 (l hiN) (l (o (q (a (k 39) ajT)) (q (a (k (-40)) af6))))) (b 261 (l (o (q (a afR ajI)) (q (a dcq agC)))) (b 262 (l (o (q (a bw4 abO)) (q (a LQ acT)))) (l (o (q (a bgb GR)) (q (a (k 26) Gq))))))) (b 265 (b 264 (l hiP) (l (o (q (a bxf anD)) (q (a (k 41) akb))))) (b 266 (l (o (q (a (k 224) aj9)) (q (a (k (-225)) ajk)))) (b 267 (l cHJ) (l hiQ))))))) (b 287 (b 277 (b 272 (b 270 (b 269 (l (o (q (a (k 43) ai9)) (q (a cmT afh)))) (l (o (q (a aCh Ri)) (q (a aKP Oe))))) (b 271 (l (o (q (a (k 30) NW)) (q (a bDW Mb)))) (l (o (q (a (k 63) US)) (q (a cnP OH)))))) (b 274 (b 273 (l (o (q (a (k 63) IQ)) (q (a cnP (v 6))))) (l (o (q (a (k 252) anm)) (q (a (k (-253)) alT))))) (b 275 (l (o (q (a cnP Ly)) (q (a (k 63) (v 4))))) (b 276 (l (o (q (a (k 32) Gu)) (q (a bkC (v 2))))) (l (o (q (a (k 32) tX)) (q (a bkC (v 8))))))))) (b 282 (b 279 (b 278 (l (o (q (a (k 31) Mo)) (q (a bVv (v 1))))) (l (o (q (a a1k IK)) (q (a (k 16) (v 3)))))) (b 280 (l (o (q (a (k 16) LY)) (q (a a1k Im)))) (b 281 (l hi8) bxn))) (b 284 (b 283 (l (o (q (a (a (a (v 9) GR) GE) Ni)) (q (a (a (a aIb Gq) Il) Lr)))) (l (o (q (a (a (k 2) Dp) ac2)) (q (a (a acp (v 9)) adb))))) (b 285 aSd (b 286 a7H (l d7y)))))) (b 297 (b 292 (b 289 (b 288 (l d1H) bkD) (b 290 (l (o (q (a (k 7) Nm)) (q (a amf Ii)))) (b 291 fdA (l daA)))) (b 294 (b 293 (l d7z) (l d4l)) (b 295 (l fbc) (b 296 bbO (l d3Q))))) (b 302 (b 299 (b 298 (l hrC) (l (o (q (a (a (k 8) afR) ajI)) (q (a (a avA aco) agC))))) (b 300 (l d2S) (b 301 (l (o (q (a aKR GR)) (q (a aKQ Gq)))) (l hjb)))) (b 304 (b 303 (l (o (q (a aQz tX)) (q (a aV2 (v 8))))) (l (o (q (a (k 6) Kp)) (q (a au6 KL))))) (b 305 (l d3N) (b 306 (l (o (q (a (k 6) IK)) (q (a au6 (v 3))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (v 1) (m (-5) (v 3))) ae9) Fd) aac) Dj) Nm) ai6) ahL) OH) Oa) Lr) a4q) ai9) alV) apA) ars)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a bD4 (m 5 (v 3))) adG) (v 7)) TO) DM) Ii) af7) af4) US) KU) Ni) bk6) afh) arW) aCl) aih)))))))))))))
private noncomputable def eDr:RArray Eg.Ck:=Eg.aHg hCD
private theorem mdL{c:Context}(h:_pE c (sO false 61 (sO false 55 eDr))):False :=
 _R (_d 282 (_d 153 (_c 0x209) (_d 222 (_d 28 (_c 0xa6819a054801a0848c8078c359a96c3398065ff987669410766b1b0f711b4b8a85207c36782d20907c0085388989236813f830bccc7d8751a26e7a79cae645fb3e97f17462285a974218930ee89d8d29899ec6c399be6ca547193118fcc1f1441daa5675dba46b130bd84c8b4bad51bb973df27838a806ad4c3dd1f341cec3406cc4b3d7cda3581850c968ad9ea65f1ecbc6a16f129725288a3115954b4c3e01ab452036f4ac547af9b461864b456cf532f8e96f129725288a31048162626239236807ab4c1d51ebe289d7484da332dd30b542ca2fe67d2f3cfa53e5cfbfcf9e10487c18d698988ef8c4b18fdad144eba4265baa567afa4652972e7b24f071c051282623e78c7e657a60e41daa567afac4c2f61322cda3542cc2b9974bb27dc973c1e70c88050260e2e7a2ae0a5936af61546ccc3394cc2ba1a74bec3e8cca7d09d9b3ed73e78356290188de08c98be18fc31746cf4b395c83b4c0cc1b44dce538c4697c50bc4f9e0c38de26007d47c03c61ad867153d2ffd8aa397d6eefb6dba5fb3685a7a74043fb33d9090483e8989237e0cc7d865b90af4ad7a5fb3685934684a5003a4710ea03721a0161321ca6b16acdeb744c69743cdf3252a069050a1ef85af02701544dd0b306cbefca5863652d72e95214b38bf784a9fa01f30983e2d5981e5f5ba0e67de0a6159aa6321984edeee9b34bdaeeed2b92d7a52bd1a15148cb3321d14f725cc03c0ca8cc62c9e5a321aa0e60d829705286946599228a7e1a601985780663164f2d190d507306c14b829434a378940e60f9e10c63143cd10c43de3b62d7a5ea75686bcda008386417ee2938a7e6f5833948cf7acfa5f59f4b63d3a54738bf72829f9bd60ce52751e0a2839a1facfa5f59f4b63d3a54a39f14c130a3a969e1a6158a33ed85f306d85bca6d9f4bf33e96e746959974a5e6cf872c65980c02f3aa266158cc62c9e5a321aa0e60d8297052809f0c39280f9e50cafc130a3a969e1a61599f6c2f9836c2de53f2e978cda5a39f4ad8b9f0e48641cc3e06e00b94513c9b36a9fa01e42d8b26617a5f66219eae8a381a109297b974a9a5188fe0cd72a4cebf254e434bacc2f342dcab2fac858cd9ec6930e0a8327987eec99664d98cce3f78424a5fe5d2a4145800799e67173fdcfb5830dbd2c899f65f9a0466a9d33e97c7469530a311fc01280d82d4f497e6665b09ea8f9c86c2b97d792e97acd9ece29142a244d9b54fd00f73dc0973cc5ab04f4b22a9d8ce67ab8afe4a5d01934014045458188fa89bee6599226cd991e61d9a9f5857f614c7a13cc285e4f338860a4c0f4bbce439cd5a5f77af4af4ba1749f420e922c9e6711eac3052eece6ad2f6dd7a56942d3a3420c90f801e46d32ccc4b170cd9b147f510191c8d703494bdcba5493d967014045458188fa89bee659bb264798766a790303c57f614c93d8f4279870bc9e50100a4c0f4bbce439cd5a5f77af4af4ba1749f424feacf63ac8b279403d5900a5dd9cd5a5edbaf4ad285a74684ff467b1961f06e0f81d401840416cf89016f0a5be80f9916e6faa665f5fc1b34be8adba56e11a32cd1a17769d09ebeccf65345fb9807669bd66f997e6e6d9d6e80fb09e64591bbe96e97f205da576c9d0ba9ab425b3e81fa0b73d98d2482fddf0b5e11e530bcc03084a37319cd5f394f23697150aaa10c39262284a00568c804442d173c6174b9d52f30ed40e2de9a06335a5b67598caf47ab4bd33e84997409c73086a9785a43fa81c5bd340c66b4b6ceb3195e395697c4da121368130e0f0d82d2552d5966a5ae663f6358cc8b732eff5697a4a74a566d194a00c4914250495f1806657a8355c95d0691f4b90a6a10838641f02fdc5d407a5b98e751983689b9be632bce6d2f168d2a0a1494210652c088a27680db9864f0633e353c63b6645cf549cd76191cbf3af4c1bacda5c94a1a8330e05b43c78392cf43198cf4b37bf2d4b7d52372edcb74b6cf53a4da5eb3694e0da1b25cd66a46599a9e31d9c96d6b966683a3ae5793fe286474b6cf53306cbf3652eca521492072484e09e0bf733fd00f564a8bce6d59e9e60d9856e53c8ba5ed3e0f459c3e12824af863b32bc9535725322ea3697050b21b3e1070c83e05fb8b8681e1215e95af4bf6db34af66d0b268d094a00558e21d44300c6a5807d47c03c6c45c3367d7d37af217e758e439cebd2f72e85a7a742701390894ad1367d7d797219965f9d6390fdb6dd2f8357a33b3685a7a7401292180064dc0480d08c150307011836238) (_c 0x19a01e815200683c01c4241f40424641f00214e2007a07a80d26e0e2017a7d081f40049c9e7af9a1c659408cbebbb4697851dc4fa30942df3e7b296207c91160ceaf30ed157c04c2f4c6ccc733ecd0b2f8f09309eae9d2fae8d1879440f990e2c19d5e61da2ae08c2f4c6e555c502fb974bf28c30a3702e999664d99d5e61da2ae0891f357cd9b512c9ac6613d7ead2f27ab464e6d0a71c7c0a403c00f4d9409cc875f4deb33ed83f458c9d3342c5fb357d95408e99f4bec6c847147100713e812019d4507501b90d00b081ba078904e2fbbcb90bef206ce5382d5a5e069d1972e80fe7cf63a47c0dc1a9ee053f0c4fdb0feeed0a77e979c66fd2d3db3b474fa342efead003acd8c0314fcc2fba46272fbcf4737ef2d1a5f2d1a5a2d1a3ba5d18ca14959b3e229f90331c19324cdfb183ce53eacdda5fab37696efb37474285aad5a039fd99eca68f81b806352c03c00042401728a00dd03c4dc104e2fbbcadc9996ba984f5f4e97c0da3265d0a39c7c0061010528015a320bf77c2d79a966a785a48b998e5f9992668bada30d9dae95f33e97a50a7947c018d4b00f0001090d8d4f0b49172fccd17b352d7331c503322fe0d9a5e4caf4659a342eed3a12336802d64508600f51a1d060194c10e26f5832617bf3b0918e72bd66d2e0a3b942420f35201a4e2017a7d0dc10be6cf8b0661d9a303f0061c655408cc93a7a74be3d3a5b269d1c61c42f8b0661d8c2f8259324cc2f345d7140bee5d2ff2e962ca217c58330ec617c04071964c93183e8e9d2f774e96bfa7477280fcd9eca58f81b806352c03c000424033a8a0ea0684600e8a38)) (_c 0x1d2f393cd0774dc66106))) (_c 0x32cdd3f74ec020c6)) h (by decide+kernel)
private theorem mdM{c:Context}(h:_pE c (sO true 61 (sO false 55 eDr))):False :=
 _R (_d 153 (_c 0x209) (_d 58 (_c 0x1d4732cdd43745c99106) (_d 142 (_c 0x7447af26ac212f8ec19967b397d647106c9edd3c109027a0dea484a03d7d1a5f1e927b391c41aa7814e4997e92560e996e3179aa6aa9ee6d2f72e95250b0cf9e074a0100049c9ec1fa2c660fa8192cc1b2f8ec19171e8d2f348d198a1493f666cf06ac6ff99ff6e9d565f1aa3e60f8d07d8ebb306cc8b319e94b9a3021a32126027a0de9bfe32799fe8a98021fea5965897994c8b3b62d1a5e991a3393f187021a321262484a00f055f2ffcc3b348b1a81a0cc1b2f8cd0f354f85d2f92e95206336782d20907c0161460d8c2213cd5f644c2f342f09618e25d2a4292501a26e0e036c4a1d8628d8e310ccd31fbdf93d3cc1b37bcd0f8cda5f65d2cca54e38e036c4a1d8628d8e310ccd31fbdf965709343e33697d974b3295e4e26a47101e188e643847c450afe84a02633398d6669989675da404f6279c51c06623ba28761a0662dbc8334db9034ed343e33697fcda54d282190f30aa3d0c52126698cde9859bdeeb3a03e7ab81bcccb94a9e503c080096f55d909334d01f3d5c0d4c0d89326648a5d94a9874c84a06239b4e6598032bc667505f7935eeb1babeaad99a60a186934a1907c01d50905fba026701aab68b59d56470c32589761109f58c279da74bef3e95e50a29d2ec26b6c5357cc8f0c8499f660781aca5e94b7cba54b386d22fe12dac47c80a6b1e8fd9b4bcfa34a928524e4b00f0c47352e1110f20d07c860781a18c2f342d167306cd0fd67d2fe34e953ca0164fa0481b4c4b8460f86622cc8f4bdccc3355c917548f25d2fb1b47413e8630e16036a5e6f8c4b84647860a4d57303f85d2f3a8d2a429470bc0345b12842d8b266179a2667d9ab6068424a5d94a926328e193cc3f321dd5b199cc031fbcea3c2497652a4945801e4ba5084f20607984f3b4e97de7d2bca161d19ec6486d312ca0a3e60fd4a6818525339bde687b7a5f5f66d2f7d4e9580da5299f3d9a90da62594147c80a755dd4f295c647235c0da52f5cfa5694a527b3124a0369b4e6259432bc51f307ea5340c29a66b69d2fddd7a56e5d0b134e7b2d21900f0f817ee6239a96293910e4f992d64bd9cae687eb3e9784d5a54a280593e8120dc4ba50c1f543d00f555cc63341c29621cc272fae569d2f05ab4ac8ba164a9cf66248b25d2866b9d7e3e9aa1e807aaae68397e672991bd7f6e97c82742f365b9ecc382a0141edcd4f1cf09d476181ece5f5ccba548364f649c2ab8a4e39e1086c1ecf32e9520c729280f6e6a78e78421319cf679974a906394930827237cd535d5553dcda5e7d1a549428a717ee1692a968a3660ff6d0633697d974a10519fe032d310dd53024e4f340cd17e660fd62aa1f6d07b3697a4da5311d1e717ee623805b4c1fa97b0cd66f98cafde8d2fd3ab4ad2859973f9492584a092be7c4caf50f09aafa0fcba5f59f4a928420e1900f1b3e2443c8341f21aa6ba9ca785ab4bd19b34ad33e8524e0907c10c17ee3182318c0d01c0c8744eea537cc94a8831d4) (_c 0x5045d3454ea183e6ab9d6e699bef2a996e96aa3a9ce0784a74b928ea974192809b467cf9466b39a3e06c80d652d5442bec6ad2f068d03b2e80c973c0c91c405040f93e06cbb2ab593a8c5fb357d95309fc3697750229e0938e201404c5147819fcc2f355cf4b36ad19331d39452e46125103e80d5954cb74b5564a6af9e8e8a5c13e14501f2050f87819fcd573d2d952fbc68336ad02f452e49b0928e21d4058518037205a81029aba457c00ade6219ea681985f329f26fbfc052fca58d28dc2504d4da71e5cd115bcc43341c677a3494bce6d2c49432016d0f0d1299826e444531f356cc3f405ccc3c5619f4bf73e7b30a04942199e643a53b29d5e635aa9f9a9897b0d17756c164849ec7740a07641634175c0c06689a226ada2e69939986685d82cc014b9c3464682ea523fbbaa6858f4ec265319c94b94325049423834585647452fbcc4394f66978c274b4b3e8074f44a43216203c02242a3fa2eb83e4e4b6173144fcd0b264cdf73accbefdfa74bd8a3476280baa73d9a916014ae618c662182b9111d5f094b929624a049402114ac7f71e9ec6af84a5c619282c449422234585d14be319bd19bf469790da12809cf16a8cdc4a43201e1b801f458623a8996610c63763cec325bcccf3d6d117de6479a2e6fb8424a5d0185e0a567258e14ecd0b332d2ef6070397d7234e976501de8cf761b3c14922c4e00b2a4c02d40814d5d5415bcf5206fb9426de8fc66218297d52c09ecb38dc2504d4da77550d115bccd3341c6773b4c43252f29b4b1650c805b43c047b462b3d0cd13345cd5b216ceb7405d80297250b29a1227b58cbe3019a2688bab60b30052e58cb1008d68489ed632f8feeea8f4ec2c6a252e50cb112801121500210235a3da3fbd7a3d3a2de6cf9ed66619bdf6351297306588940e1369dd771e5ccaf392d8514ecda33dad818cf1a57a5f3368085d59b8c38641b801f45826ba8d4323d05ce5847307d419a60c9ac70f4e97f8da39940527e3121787018f3f50e4b41516bae4d0714ecccb4bbd87b2faf40d9a5f19f40539b33d9a722c40ac20fbe7258e3d4d5b3d0d017606339c0f32e9705084198724c4e07019c210c3fa87ca0a8b5d726838cee76e9a34bb280fb467830e2c07c01d50900eea58104513980eea324eb0d1e5f1c6d3a5d94071d39e2df5672252b9451322bc79d464997d6e8b14e61597c7cf4e97a5017bab3c5335e722d239028587ad6983e1953b19ce55324cc43303c68fc74697d5a74b5c93a38940593e78b2d59c8c6850ba8c559c8f309d5ea9792066818b2649988668bd8b5e9b46ab1b14e615991e0a5d54b327250e54e199628c304333ceaf584819a06e89eb688ea310c14bba9624f081d1c016d0f0720c6b1e7c3d392d5378c54be4446c5754c8f48c9ec13c1a5270142c3d5b5163623e419f666197c618c27ab46979b46782ca4b00f05170f4bff18ceb184f3b4e97e50baa8cf031c1204133fdc0e0c97ba5e6661991fa297c7674e97050168f9fab256782d2160635ea2625b8323cc1f0c43d97deebfd30ad2f308d1d3cfa04a385e69a6b3a2986319eb608b17dff094b94300da0f052b2ffc633189cf479b4697750a2941200e10a972987e88f91da297c7f2e5d2e6a126367820e2c0058a5025dcda774667a234476c345cdf7f932e97250859432016549972bea4578f25a992f8f9e9d2f4a02129cf77bab3c0e900daa8ccf359c00a3fa8c1f75eceb3450cd032fbceb7a671d1a5e29f4a128085467b39231ac79f33fd15f00daa5ee9798a5e647b9ae8698cec2397d79e8d2f89b4a7f3e7b3ce16070a5e63cb991e86b6a633903744fa5c940727b20e1789401e0a2f50bff18cc8181e613ced3a5f942c3a33deaa33c0e904803842a1c210c3fa87c8e19dc81ba346976501f2e7b20e2c028b8fbe60faa1e807aaae6319a0e2c98ce8e918661397d769b4b8fd49ece39261f037028b8fbe38f5621c31c0ff34e97750b0a033a9cf03a48b00a02628a0bf744eeb1290cd4b752ccc7626cdf3252a46125199e89d8d29899ec7b0c93557c14710340b3881244198874f4e9795a74b4bd3a38538f0ba3cd9886d6ae25f79a2e817d297a52c494d079b064d176b461b206218c1f468d2f268d2cca03e5cf64a47c0dc40b38a02718883a7a74b928e14a3c2e8f36b6ae29cd297186683cd83268bada30d9037468d2eca03e5cf639c7c0dc258079029b3f6c9876441d3d3a5c9470a536333c54f30bccc7d8aafae2817d297251c0a30938e12a6c54f2038998e0cbae6307d1a34ba28e0518ca03e5cf64ac7c0dc048f152a226658a06645e4ead2fca13b9f40dcba021daf3c0cb2284387511817ee3182318c0d00a6870)))) h (by decide+kernel)
private theorem mdN{c:Context}(h:_pE c (sO true 55 eDr)):False :=
 _R (_c 0x237e925720d196e317bb67768d2fca16940f5a33c0e91f0004455f18dce4f35d98d358d177559e6d1a5e19f4a6b3e8c64f5ae8cf04ac6ff9acf6e8c6e7279aecc68cd68bbaacf29b4be0ba30d3d406cf05a4940dff369edd32bc637393cd28634d632f8e669d2f268d194a17e5cff934e782d61907c01e00237e98065ffc83465b8c5e613f62ad2f24fa175368196ebcf04247c0240cfe813990f568d261d8ca7b198c64d5827e76137bcbef322e59f4becba11029027ab46930ec653d8c11aa5f7996e6d5b0de645c9f5e97dcda02769cf869c7c2fdf03c998c668cb77e595c77ecd9a5e65d0b5e8d0133ecce24a47101e90780c09bfe723ab068a98bb6c83a4b5a5a672ba734a5cb1854f458d307368d2d3395cbebc77ecd9a5e65d0b5e8d018dd79ec848d9403298c62c8627a59c9e63599a6625e4bae9e8e8a5ce18c6b174f55247cd9b0c4f4bd6725546ccc330acc27b9abd2fea16af567d34e0286cbb218eb2513951f45ab4bd8ba1225d01e1b3f0c91c40534dff391cd4f454dd90c4bff237c9d3354cea776af5d343cbeb8cda5ee5d29f2e7bc4d9e0f4813d4a06ff9c8eac1a2a66cd863448a3a9f5d2f8cd53b974bc53e959974a74ba4893d446cf06346ff988e4b19b3618d1265b8a4b8cea7d74be3354e94bce6d2b32e9204f532e783564a06d3ab066cd995e1897fe3c97c64d7a5be7539917aec09b34bf280a5e667834e1909211c0704c07d0dc0483a80b0a3006e4e03664e474152e7280d0330cc0f1ca05b43c344a6609adce627a9962f8d2628eb973d9452700534385a26b392332402a29197de6a997d66d5998689f98576e8e655e8d2ac9fce391c1e843459cb6631947e67da6068b797c666597d6c49985675baafeabda2f67b7dcbcca65d2ec9e133a641c06e850f2a0e325cf58e6a6b313dbceb330ff6949c9ee39f1b9e502da1e0242392d577094c636e4c0f2f8ceb755fd57b45ecf6f356dda7342d8329748640ae09457d14f300d323451cd131945672f8cc9355cd56f358f15852fc9ed028d4b359cd9f453cc0318ad573333d143094cc7042ffa606649aade60da41fb93da451bc67010913dac65f55dd8c3204f31605f5aafeabda2f68a59d66c5bb297a52989ed03a097b5323356c9cf216f693d0d01705580297250b292800cace002d4307c1a190e948c075c8f260a823dbcd5b30fd017330f69237d69d2fd74e7b3ca5889c00450114de0700780128547f450f434817355d912fbe41f4be0ba4c1400e71603cfa90267af98768a5987e5f1bb469194ad27b1e8782922fdccff144ceab2fbc1130ecd07455c98b312cc0f319cb11b694e9794d59ecf28a41e300c81345ecebf3aacbe3319d2327b34f0494151fd7040bb225f1e9359ab4bb280894bcf031c5812662245fb83b0d0334c5cbff620c1dac5f1984f3b4e97e50b974e788ba72198904838609457d10d162dbd62268a465f1fc252ec8dcb28557149e611be5f78cf719b4bd66d0c314050a180e010ccf00991a286848ca5f1aa862b3d1a4a5cb1852b2aec79305412a8658bf3f84a5c9196236300c63716ac1131696b985e66398967b7987e7ab97dff259f4bd26d1979b434cba10f487a362009cf159e8d2fbc94b928618a0e000ea180780128547f5121a40b981e6859186c59b15e633a2972862c168a227bc1516749358d19381fb3697250be1b3c12724c0514241c304d498268a465f1d324a5c93d927820e155c0262672d89ae4d8217fd1d256cbef052e0a1813d8d05a406ca180e00128543c601a62672dc805462fd24e0791ebd2f20fa141405445e78252498fe98060889a8199e8646191ae6ab97d65f1829704f649e00f2d22c010c03d941155acc6bcd4c4b5828ea7141cbe3252e4a5193c1a704353df5d941155acc6bcd4c4b16665594c929724f649e0d392803b20b102b1e5d577630d1730944d6e4be337ed31f356d32730fcda33dad8729764dc894032b4003019a263c982a08be337ed31f356cc3f45cd32745bcd9f3daccc337bc94ba632c467119311311dd14416312a6631e417fd75a52f090cb28381c06e8c03d9505553eb1cd5622f675f8a5e75597c69193da278ecd8dcf381d905878cff0075597de6fd9ab68b9b0a993a63e66b987f8ac6a34b8280cb467b38e8c8151fd007c90268ea2de4c99bee5f19297050c49ed93c426e2562c078a13de0a8b26fd999676aa66703f66d2e4a172367828e450016a180789284300ccaf0444dce51d256cbe3252e49ed93c0d05243231122fcc033b0d0334c5cbff620c1da64bef309f09af4bccba176e9cf7efecc86624120f81b80014ea03ba96041144e603a58c93ac34797c71b4e976501c74e78b7d59c8948c6bd54ccf300d9962ac68b16dd5271e4f6f30fcd033d6ebd558d8bf62ecbef368cc2bccda5d947666d184a15548517359c3d6658a30c3458b6ea93c8340c523744be396b6697ce7d007151c016d0f020a53b2822ab5c690681823dbcc3f37cdd52f8c8dbf6bd2ffdd79ee24599e0f393803b20b0c6b1e7c3d45cc8af6e4c0f456cf532c5f1a4c8da3ab367b30a8c80a687007446dd5610222b3981e868623dd8b7652f79b4a81a51c1c11c1c8142cd670f4251e4b06954c93303c68fc74697250164f9e2cb56722d2142cd670f4eaf767e312a63c962fad8bf30ac64b7458bb2f8f1d1a5ec91a30940593e784123900a6cbb0825318f20bfe6079aa7b4a4f974af27b28a4701c01e082289d125ab17c7705bb4befaad0b368d01d8ebb3c0c9048104cff7075f987e38cc3355c322eeab3cf13a5d540424acf059c150c6b7ce8c6330fc50f43431aae60797df38ab4bc8a349ccba00b38b00826a7b86d749ac613ced3a5f942c3233c0e724c0134049078058a5025dcda77488d11c43da2de8cb166c57dcba5dd43426cdc59c32004d31af55333df504630f23fd90d83f1f4ba5c94254b9ecb39280092a8ccf7d41130ed60ff64360fc7ca5c142527b28e4a00f00c11907c00fd45005081b27c001d196d104a2ad97e6c4b8cde8c9a1f1e8d2fb9b3712524c00b4f803c4300a2882601d12405181eecd97c7036cd2f80fa52611a1765d0138d79eea0199e0868417d68920287e32f8ea96dd2f694e85a67d01746ccf7c196e781d64a00608c803f5145a260197fe2ad9996ba9ca7bcab4bcd3e85e4da107390c1f00906e00053a805118068) h (by decide+kernel)
theorem ma5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53:ℤ}
 (r0:gMV x9 x27 x11)
 (r1:ahz x27 x12)
 (r2:aaJ x27 x12)
 (r3:0<=x32)
 (r4:aP3 x32 x27 x49)
 (r5:ayG x32 x27 x49)
 (r6:XW x39 x12)
 (r7:bft x39 x49 x27)
 (r8:aVM x39 x12 x49 x27)
 (r9:0<=x40)
 (yT:aMh x40 x49 x12 x9)
 (yU:bZx x40 x49 x12 x9)
 (yV:ahz x40 x20)
 (yW:bLq x41 x27)
 (yX:bfv x41 x27 x9 x24)
 (yY:bvR x41 x27 x9 x24)
 (yZ:acR x42 x9)
 (y0:acR x42 x41)
 (y1:aX8 x42 x9 x41)
 (y2:0<=x43+x53+x3)
 (y3:0<=x43+x23+x4)
 (y4:aTI x43 x53 x3 x23 x4)
 (y5:cD4 x44 x47 x53)
 (y6:0<=x44+x0+4*x4)
 (y7:b6E x44 x47 x53 x0 x4)
 (y8:bjC x22 x28)
 (y9:bvU x22 x28)
 (ua:bjC x23 x29)
 (ub:bvU x23 x29)
 (uc:cka x30 x49 x12 x9)
 (ud:bvV x30 x49 x12 x9)
 (ue:ahz x30 x13)
 (uf:XW x31 x22)
 (ug:XW x31 x23)
 (uh:am1 x31 x22 x23)
 (ui:afv x9 x14)
 (uj:bCU x6 x5 x15)
 (uk:afv x6 x16)
 (ul:acj x6 x16)
 (um:ahR x22 x52 x17)
 (un:aKo x22 x52 x17)
 (uo:acj x7 x18)
 (up:0<=(-1)*x33+x53+x3)
 (uq:0<=(-1)*x33+x23+x4)
 (ur:bTP x33 x53 x3 x23 x4)
 (us:0<=x34)
 (ut:0<=x34+x33)
 (uu:bjF x34 x33)
 (uv:0<=x35)
 (uw:0<=x35+x46)
 (ux:bjF x35 x46)
 (uy:0<=4+x9+(-2)*x19)
 (uz:ckd x9 x19)
 (uA:XW x36 x19)
 (uB:aP5 x36 x12)
 (uC:cjY x36 x19 x12)
 (uD:0<=x37)
 (uE:bC4 x37 x9 x36)
 (uF:cDU x37 x9 x36)
 (uG:XW x38 x37)
 (uH:aKo x38 x45 x52)
 (uI:bTQ x38 x37 x45 x52)
 (uJ:gMd x27 x9 x11)
 (uK:0<=x9)
 (uL:0<=x24)
 (uM:aKu x9 x24 x45 x51)
 (uN:arn x9 x24 x45 x51)
 (uO:ahR x49 x45 x22)
 (uP:acZ x49 x45 x22)
 (uQ:0<=x27)
 (uR:aaJ x27 x49)
 (uS:ajH x12 x25)
 (uT:XW x26 x32)
 (uU:0<=x51)
 (uV:axa x51)
 (uW:0<=x0)
 (uX:0<=1+(-1)*x0)
 (uY:0<=x53)
 (uZ:alP x45 x10 x0)
 (u0:bZEv x45 x10 x0)
 (u1:ahR x2 x10 x23)
 (u2:acZ x2 x10 x23)
 (u3:baT x49 x27 x12 x9 x3)
 (u4:acZ x39 x9 x3)
 (u5:aoQ x45 x22 x9 x3 x20 x2)
 (u6:acR x47 x42)
 (u7:XW x47 x42)
 (u8:avt x47 x4)
 (u9:aMd x48 x43)
 (va:0<=x22)
 (vb:0<=x23)
 (vc:acR x51 x28)
 (vd:XW x51 x28)
 (ve:acR x0 x29)
 (vf:XW x0 x29)
 (vg:0<=x48)
 (vh:0<=x4+x25)
 (vi:0<=x47+4*x3)
 (vj:aoQ x45 x22 x9 x3 x13 x2)
 (vk:b6M x22 x27 x9 x2)
 (a:0<=x52)
 (b:awx x22 x52)
 (c:aCa x6 x25 x9 x3)
 (d:aOg x6 x25 x9 x3)
 (e:aHO x7 x45 x22 x26 x9 x3)
 (f:aw9 x7 x45 x22 x26 x9 x3)
 (g:azA x5 x45 x22 x4 x9 x3)
 (h:aPW x5 x45 x22 x4 x9 x3)
 (j:awy x8 x45 x22 x52 x9 x3)
 (k:ba1 x8 x45 x22 x52 x9 x3)
 (l:aEm x6 x7)
 (m:aEm x7 x6)
 (n:awx x6 x7)
 (o:am1 x5 x8 x7)
 (p:am1 x8 x5 x7)
 (q:am1 x7 x5 x8)
 (s:0<=x21)
 (t:bjC x9 x21)
 (u:awx x23 x53)
 (v:XW x10 x1)
 (w:0<=x1+x10)
 (x:bLn x10 x31 x1)
 (y:bTT x25 x26 x48 x10 x45 x14 x1)
 (z:b6V x6 x5 x15 x50)
 (A:dR5 x6 x16 x7 x50 x8 x22 x52 x17)
 (B:eU6 x7 x18 x6 x50 x8 x22 x52 x17)
 (C:dSf x25 x26 x48 x10 x45 x1 x3 x50)
 (D:c47 x25 x26 x48 x10 x14 x1 x3 x4 x50)
 (E:cjP x25 x26 x48 x10 x45 x14 x1 x3 x50)
 (G:dSm x25 x26 x48 x45 x14 x1 x50)
 (H:0<=8*x25+(-3)*x26+(-8)*x48+2*x10+x45+4*x14+4*x1+(-2)*x3+2*x50+2*x21)
 (I:0<=16*x25+(-6)*x26+(-16)*x48+6*x10+x45+8*x14+8*x1+(-4)*x3+4*x50+x21)
 (J:bLy x25 x26 x48 x45 x14 x1 x3 x50)
 (K:0<=16*x25+(-5)*x26+(-18)*x48+6*x10+x45+10*x14+8*x1+(-6)*x3+6*x50)
 (L:aVL x1 x10 x22 x53 x23 x52)
 (M:cjL x23 x52 x1 x10 x22 x53)
 (N:(0<=x53+x3+(-1)*x23+(-1)*x4\/0<=x48+(-1)*x34))
 (O:(0<=x53+x3+(-1)*x23+(-1)*x4\/0<=(-1)*x48+x34))
 (P:(0<=(-1)*x53+(-1)*x3+x23+x4\/0<=x48+(-1)*x34))
 (Q:(0<=(-1)*x53+(-1)*x3+x23+x4\/0<=(-1)*x48+x34))
 (R:eUS x9 x24 x45 x52 x22)
 (S:(0<=-1+x22+(-1)*x52\/0<=4*x22+(-1)*x9+(-1)*x24+2*x45))
 (T:eUN x45 x10 x53 x23)
 (U:(0<=x9+x24+(-3)*x45+(-4)*x52+2*x10+4*x53\/0<=x9+x24+(-2)*x45+(-2)*x1+2*x10+4*x53))
 (V:acR x48 x35)
 (W:XW x48 x35)
 (i:c4X x26 x45 x53 x4 x1 x10 x52 x46)
 (F:c49 x4 x1 x10 x26 x45 x53 x52 x46)
 (wa:c46 x46 x26 x45 x23 x22 x3 x1 x10)
 (wb:0<=x10+2*x53)
 (wc:b6Q x27 x10 x23 x52 x9 x38)
 (wd:0<=-1+(-2)*x25+x26+2*x48+(-1)*x10+(-1)*x45+(-3)*x1+2*x3+(-1)*x4+(-2)*x50+(-1)*x21)
 (we:bZV x18)
 (wf:auV x19)
 (wg:baY x11)
 (wh:aOe x12)
 (wi:bZa x13)
 (wj:aOe x16)
 (wk:bvT x27 x12)
 (wl:aX6 x9 x14)
 (wm:b6I x25)
 (wn:baV x15)
 (wo:bZV x20)
 (wp:gMO x6 x5 x15)
 (wq:aX6 x6 x16)
 (wr:dSy x4)
 (ws:aOe x23)
 (wt:auV x17)
 (wu:baY x30)
 (wv:c4Y x3)
 (ww:c43 x6)
 (wx:c43 x27)
 (wy:b6L x34)
 (wz:eUE x26)
 (wA:baV x24)
 (wB:b6I x2)
 (wC:b6I x8)
 (wD:bZa x10)
 (wE:bLj x2)
 (wF:bZa x21)
 (wG:b6L x8)
 (wH:eUT x11)
 (wI:baW x1)
 (wJ:dSa x32)
 (wK:(0<=-13+(-1)*x33\/0<=12+x33))
 (wL:ki7 x41)
 (wM:bZV x50)
 (wN:dSy x39)
 (wO:dSy x11)
 (wP:baV x45)
 (wQ:b6L x49)
 (wR:c4Z x35)
 (wS:(0<=80+(-1)*x42\/0<=-81+x42))
 (wT:b6K x12)
 (wU:cDI x43)
 (wV:(0<=85+(-1)*x44\/0<=-86+x44))
 (wW:b6K x15)
 (wX:(0<=-17+(-1)*x46\/0<=16+x46))
 (wY:bLk x1)
 (wZ:b6J x16)
 (w0:bLk x45)
 (w1:(0<=96+(-1)*x47\/0<=-97+x47))
 (w2:(0<=-25+(-1)*x4\/0<=24+x4))
 (w3:cDJ x48)
 (w4:eUO x25)
 (w5:eUT x3)
 (w6:bZa x17)
 (w7:b6I x1)
 (w8:(0<=117+(-1)*x41\/0<=-118+x41))
 (w9:gM2 x26)
 (xa:dSl x6)
 (xb:cDI x49)
 (xc:bLk x10)
 (xd:cDK x2)
 (xe:eUU x27)
 (xf:cDK x8)
 (xg:kjl x39)
 (xh:(0<=144+(-1)*x42\/0<=-145+x42))
 (xi:gMN x33)
 (xj:bZV x13)
 (xk:eUO x8)
 (xl:b6L x23)
 (xm:(0<=2*x3+x6+x9+(-2)*x12+x49\/0<=-1+(-2)*x3+(-1)*x6+(-1)*x9+2*x12+(-1)*x49))
 (xn:bLk x15)
 (xo:bfr x1)
 (xp:gMt x22 x52 x17)
 (xq:bLj x15)
 (xr:aOe x17)
 (xs:bLk x22)
 (xt:kjb x39)
 (xu:b6I x23)
 (xv:gMu x3)
 (xw:dSb x2)
 (xx:bLj x23)
 (xy:(0<=-20+(-1)*x39\/0<=19+x39))
 (xz:eUE x8)
 (xA:gMl x1)
 (xB:eUM x25)
 (xC:(0<=61+(-1)*x26\/0<=-62+x26))
 (xD:eUM x27)
 (xE:kjk x6)
 (xF:ki9 x32)
 (xG:(0<=168+(-1)*x41\/0<=-169+x41))
 (xH:(0<=-43+(-1)*x4\/0<=42+x4))
 (xI:kiM x32)
 (xJ:(0<=172+(-1)*x42\/0<=-173+x42))
 (xK:(0<=-33+(-1)*x33\/0<=32+x33))
 (xL:dSa x49)
 (xM:eUU x34)
 (xN:gMv x35)
 (xO:(0<=181+(-1)*x44\/0<=-182+x44))
 (xP:b6J x31)
 (xQ:baW x17)
 (xR:dSa x15)
 (xS:kix x35)
 (xT:kjm x43)
 (xU:(0<=197+(-1)*x47\/0<=-198+x47))
 (xV:c43 x31)
 (xW:cDK x15)
 (xX:kiK x43)
 (xY:aX6 x40 x20)
 (xZ:bvT x30 x13)
 (ya:gMN x11)
 (yb:ki6 x12)
 (yc:(0<=-42+(-1)*x46\/0<=41+x46))
 (yd:(0<=224+(-1)*x44\/0<=-225+x44))
 (ye:bLk x17)
 (yf:gMs x15)
 (yg:gME x48)
 (yh:c4Z x31)
 (yi:dSl x16)
 (yj:eVf x25)
 (yk:eVf x6)
 (yl:(0<=252+(-1)*x47\/0<=-253+x47))
 (ym:(0<=-64+(-1)*x4\/0<=63+x4))
 (yn:eUP x2)
 (yo:eUP x8)
 (yp:gMq x1)
 (yq:(0<=-17+(-1)*x3\/0<=16+x3))
 (yr:dSb x22)
 (ys:c41 x23)
 (yt:bZa x20)
 (yu:kiL x9 x11 x12 x27)
 (yv:eUV x9 x14)
 (yw:bZa x15)
 (yx:auV x14)
 (yy:baV x19)
 (yz:auV x23)
 (yA:auV x16)
 (yB:b6I x15)
 (yC:b6L x15)
 (yD:bfr x15)
 (yE:baW x16)
 (yF:baW x20)
 (yG:bfr x17)
 (yH:bZa x3)
 (yI:aOe x3)
 (yJ:cDI x22)
 (yK:(0<=8+(-1)*x40+2*x20\/0<=-9+x40+(-2)*x20))
 (yL:b6J x12)
 (yM:kja x11)
 (yN:cDJ x22)
 (yO:c43 x8)
 (yP:bLk x23)
 (yQ:b6K x17)
 (yR:bLk x3)
 (yS:(0<=x1+(-5)*x3+2*x4+(-1)*x7+(-2)*x9+x10+(-1)*x15+2*x22+2*x23+x25+(-1)*x26+x27+2*x45+(-1)*x48+x50+x52+(-1)*x53\/0<=-1+(-1)*x1+5*x3+(-2)*x4+x7+2*x9+(-1)*x10+x15+(-2)*x22+(-2)*x23+(-1)*x25+x26+(-1)*x27+(-2)*x45+x48+(-1)*x50+(-1)*x52+x53))
 :False:=by
 have r:present (eb2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53) hCD:=(_6 (_6 r0 r1 r2 r3 r4 r5 r6 (_2 r7 r8) r9 yT yU (_2 yV yW) yX yY yZ (_2 y0 y1)) (_6 y2 y3 y4 y5 y6 y7 y8 (_2 y9 ua) ub uc ud (_2 ue uf) ug uh ui (_2 uj uk)) (_6 ul um un uo up uq ur (_2 us ut) uu uv uw (_2 ux uy) uz uA uB (_2 uC uD)) (_6 uE uF uG uH uI uJ uK (_2 uL uM) uN uO uP (_2 uQ uR) uS uT uU (_2 uV uW)) (_6 uX uY uZ u0 u1 u2 u3 (_2 u4 u5) u6 u7 u8 (_2 u9 va) vb vc vd (_2 ve vf)) (_6 vg vh vi vj vk a b (_2 c d) e f g (_2 h j) k l m (_2 n o)) (_6 p q s t u v w (_2 x y) z A B (_2 C D) E G H (_2 I J)) (_6 K L M (_2 N O) P Q R (_2 S T) U V W (_2 i F) wa wb wc (_2 wd we)) (_6 wf wg wh wi wj wk wl (_2 wm wn) wo wp wq (_2 wr ws) wt wu wv (_2 ww wx)) (_6 wy wz wA wB wC wD wE (_2 wF wG) wH wI wJ (_2 wK wL) wM wN wO (_2 wP wQ)) (_6 wR wS wT wU wV wW wX (_2 wY wZ) w0 w1 w2 (_2 w3 w4) w5 w6 w7 (_2 w8 w9)) (_6 xa xb xc (_2 xd xe) xf xg xh (_2 xi xj) xk xl xm (_2 xn xo) xp xq xr (_2 xs xt)) (_6 xu xv xw xx xy xz xA (_2 xB xC) xD xE xF (_2 xG xH) xI xJ xK (_2 xL xM)) (_6 xN xO xP xQ xR xS xT (_2 xU xV) xW xX xY (_2 xZ ya) yb yc yd (_2 ye yf)) (_6 yg yh yi yj yk yl ym (_2 yn yo) yp yq yr (_2 ys yt) yu yv yw (_2 yx yy)) (_6 yz yA yB (_2 yC yD) yE yF yG (_2 yH yI) yJ yK yL (_2 yM yN) yO yP yQ (_2 yR yS)))
 exact(bk 55 (bk 61 mdL mdM) mdN) (_eP r)
theorem lsm{zA zC zF zH zJ zK zL zM zT zaz zb zd ze zexc zg zgg zi zpf zph zpi zrp zs zw zy zyy zzm:ℤ}
 (st:uev ze zi zb zH)(wJ:0<=zpf/\zpf<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bCT zA zaz)
 (r6:((((2*((2*zd)+zF))+zy)-((2*zA)+zaz))>=(-zi)))
 (r9:bCT zM zC)
 (P:cDF zM zC zd zF zg)
 (R:(((2*(zM+zC))-(2*zi))<=(2*zK)))
 (L:(((2*zL)+zF)<=((max 0 ((2*((2*zM)+zC))-(((2*zd)+zF)+(2*zg))))+(2*zi))))
 (wj:(zy>=0))
 (D:(zy<=1))
 (M:(zF>=0))
 (H:(zF<=1))
 (I:((2*zzm)>=0))
 (wk:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-zi)-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (wE:(((min (zM+zC) ((((2*zd)+zF)+(2*zg))-((2*zM)+zC)))-zi)<=(((2*zA)+zaz)+(2*(zT+(8*zJ))))))
 (wl:(((((((2*zd)+zF)+zg)-((2*zA)+zaz))-(zT+(8*zJ)))-(((max 0 (((((2*zd)+zF)+(2*zg))-(zM+zC))-((2*zA)+zaz)))+1)/2))<=(zd+(2*((2*zpf)+(4*zgg))))))
 (wu:gMo zpi zA zaz zi zM zC ze zd zF zy)
 (wv:ao5 zpi zT)
 (wm:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*zpf)+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (wn:(zg>=0))
 (N:(((2*zpf)+(4*zgg))>=0))
 (O:(((zT+(2*zK))+(3*zi))>=0))
 (ww:((zg>0)->(((((2*zM)+zC)+zi)-ze)<=(((2*zA)+zaz)+(2*(zd+(2*((2*zpf)+(4*zgg)))))))))
 (J:(zyy>=0))
 (wa:anV zg zyy)
 (wd:((((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))\/((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=0))/\((((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=0))/\(((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))<=0)\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))<=0))))
 (V:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (B:(zexc>=0))
 (we:((((2*zpf)+(4*zgg))=0)\/((2*zzm)=0)))
 (W:cDH zd zrp)
 (wb:cDG zrp zd)
 (wx:((((zg-zi)-(zT+(8*zJ)))-(((max 0 ((((((2*zd)+zF)+(2*zg))-(zM+zC))-(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-zi))+1)/2))<=((2*zrp)-zd)))
 (wy:((zd+(2*(min zg ((2*zpf)+(4*zgg)))))<=((2*zrp)-zd)))
 (S:(((((((((((6*(2*zK))-(4*((2*zL)+zF)))-(2*zs))+((2*zA)+zaz))+(11*zd))-(4*((2*zd)+zF)))-zaz)+(28*zi))-(6*zb))+(3*((2*zrp)-zd)))>=0))
 (C:((-(((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (wo:((((-((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (wK:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (i:(((((((((((7*(2*zK))-(3*((2*zL)+zF)))-(6*zs))-zd)+(2*((2*zd)+zF)))+(24*zi))+(3*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+(2*zH))+(2*zw))>=0))
 (wL:(((((((((((((12*(2*zK))-(4*((2*zL)+zF)))-(10*zs))+((2*zA)+zaz))+(4*zd))-zaz)+(49*zi))-(8*zb))+(4*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+zT)+(2*zw))>=0))
 (wp:((((((((((((((38*(2*zK))-(21*((2*zL)+zF)))-(43*zs))+(17*((2*zA)+zaz)))-(10*zd))+(24*((2*zd)+zF)))-(17*zaz))+(130*zi))-(8*zb))+(38*((2*zrp)-zd)))-(31*(zT+(8*zJ))))+(21*zH))+(32*zw))>=0))
 (wg:(((((((((((5*(2*zK))-(2*((2*zL)+zF)))-(4*zs))+((2*zA)+zaz))+((2*zd)+zF))-zaz)+(18*zi))-(4*zb))+(2*((2*zrp)-zd)))+(2*zw))>=0))
 (wz:(((((((((((((8*(2*zK))-(3*((2*zL)+zF)))-(8*zs))+(2*((2*zA)+zaz)))+(2*zd))+(1*((2*zd)+zF)))-(2*zaz))+(28*zi))+(4*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+(2*zw))+(2*zexc))>=0))
 (wF:(((((((((((((((16*(2*zK))-(6*((2*zL)+zF)))-(16*zs))+(4*((2*zA)+zaz)))+(6*zd))+(1*((2*zd)+zF)))-(4*zaz))+(57*zi))-(1*zb))+(8*((2*zrp)-zd)))-(4*(zT+(8*zJ))))+(1*zH))+(4*zw))+(1*zexc))>=0))
 (wc:(((((((((((((5*(2*zK))-(3*((2*zL)+zF)))-(6*zs))+(4*((2*zA)+zaz)))+(3*((2*zd)+zF)))-(4*zaz))+(20*zi))-(1*zb))+(6*((2*zrp)-zd)))-(4*(zT+(8*zJ))))+(2*zH))+(4*zw))>=0))
 (wA:(((((((((((((16*(2*zK))-(5*((2*zL)+zF)))-(18*zs))+(5*((2*zA)+zaz)))+(6*zd))+(1*((2*zd)+zF)))-(5*zaz))+(55*zi))+(8*((2*zrp)-zd)))-(6*(zT+(8*zJ))))+(11*zH))+(6*zw))>=0))
 (wB:((((((2*zrp)-zd)-zd)>=(2*(zg+(2*zzm))))\/((((2*zrp)-zd)-zd)>=(2*(((2*zpf)+(4*zgg))+zyy))))/\(((2*(zg+(2*zzm)))>=(((2*zrp)-zd)-zd))\/((2*(zg+(2*zzm)))>=(2*(((2*zpf)+(4*zgg))+zyy))))/\(((2*(((2*zpf)+(4*zgg))+zyy))>=(((2*zrp)-zd)-zd))\/((2*(((2*zpf)+(4*zgg))+zyy))>=(2*(zg+(2*zzm)))))))
 (wC:((((2*zzm)+(zT+(8*zJ)))=(((2*zpf)+(4*zgg))+zT))\/(zs=(max 0 (-(min ((2*zzm)+(zT+(8*zJ))) (((2*zpf)+(4*zgg))+zT)))))))
 (wM:(((ze>=(((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy)))\/(ze>=(4*(zg-zyy))))/\(((((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))>=ze)\/((((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))>=(4*(zg-zyy))))/\(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))))))
 (wG:(((ze>=((((2*zd)+zF)-(2*zd))-(4*(2*zzm))))\/(ze>=(4*(((2*zpf)+(4*zgg))-(2*zzm)))))/\((((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))>=ze)\/(((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))>=(4*(((2*zpf)+(4*zgg))-(2*zzm)))))/\(((4*(((2*zpf)+(4*zgg))-(2*zzm)))>=ze)\/((4*(((2*zpf)+(4*zgg))-(2*zzm)))>=((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))))))
 (wq:cDN zs zT zzm zph)
 (wH:((((2*((2*zzm)+(zT+(8*zJ))))>=(2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT)))\/((2*((2*zzm)+(zT+(8*zJ))))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))>=(2*((2*zzm)+(zT+(8*zJ)))))\/((2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*((zT+(2*zzm))+(2*zph)))>=(2*((2*zzm)+(zT+(8*zJ)))))\/((2*((zT+(2*zzm))+(2*zph)))>=(2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))))))
 (wD:bZU zL zF zd zzm zyy zT zrp zph)
 (wr:(((((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy)))>=((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy))))\/(((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy)))>=(2*((zT+(2*zzm))+(2*zph)))))/\((((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy))))\/(((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*((zT+(2*zzm))+(2*zph)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy))))\/((2*((zT+(2*zzm))+(2*zph)))>=((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))))))
 (ws:((zd+(2*(2*zzm)))>=(-zi)))
 (Q:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+ze)-zi)-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*(ze-zi)))+1)/2) ((((zM+zC)+ze)-zi)+ze)))-1)) ((ze+((2*zd)+zF))+(2*zyy))))))
 (no:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*zi))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*zH))+(1*zT))+(2*zw))+(1*zexc))<0))(wO:ze=0/\zi=0/\zb=0/\zH=0):False:=by
 have wN:zpf=0\/zpf=1:=Q2 wJ
 rcases wO with ⟨rfl,rfl,rfl,rfl⟩
 ·rcases wN with rfl|rfl
  ·by_cases t:zs>0;swap
   ·let w:ℤ:=(min (zg) (2*0+4*zgg))
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let E:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let A:ℤ:=((zg-zyy)/2)
    let d:ℤ:=(min (2*zzm+zT+8*zJ) (2*0+4*zgg+zT))
    let r:ℤ:=(max (0) (-d))
    let e:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    exact Qo (jYB zA zC zF zJ zK zL zM zT zaz zd c E A e zexc zg zgg w d r zrp zs zw zy zyy zzm) (efr (l (o (q (a KG Nm)) (q (a KG azL)))) (l fd8) (l fd9) cJI (l (q (a d6Q aaT))) (l (q (a (a Nj au5) (v 7)))) (l (q (a MB LH))) (l fea) (l feb) at1 cob a7Z bVW bxw arX avD a1v aq2 (l (o (q hqf) (q deb))) atY b9i aqo (l (q (a d4g Kw))) d6R (l hqg) (l hqi) (l (q hqj)) (l (q (a (a (a (a (a (a d6S (m (-43) La)) (m 34 (v 0))) (m 76 Kw)) d6T) d6U) (m 32 Im)))) (l (q hqk)) (l (q (a (a (a (a (a (a d6V (m (-9) La)) dej) blf) aso) d6W) bgt))) (l (o (q (a (a US ahK) adr)) (q (a La MI)))) (l (q (a (v 9) bqO))) ai7 (l (q (a hql Nw))) (l aDp) (l (o (q (a (a (a (a bqF Nn) Il) (v 9)) MU)) (q (a (a (a (a Nm Mr) GE) Dp) Kw)))) bbO ayR (l (o (q (a (a (a bgq MU) (v 5)) La)) (q (a (a (a (a Rm a4A) Kw) Et) OK)))) (l (o (q (a (a (a Rm arT) UR) Nm)) (q (a bq8 Ii)))) (l (o (q (a (a (a fec aMH) LY) Gq)) (q (a (a deb Im) GR)))) bgv (l (o hqm hqn))) (_c 0x175382c8d3567c697563c69b4d0d33b4d1d59b565de07dc712562ab9958878d561834e382cd6f26469b632f75780c6974d0d18f35ad03f77fe9109a3132c63eea9a3bbf6efbbbce8cbdcb8a37d18875d18608384809414070591a6acf8d2fbcab1e99da68eacdab2eef9ee319978aae6af10c6db30c1871c164ceea8c99c1eac3ef28c7a667b8eb75e268bfb710c7fdb860a384a07805d4e0b234d59f1a5f79563d33b4d1d59b565d8d3dc6332f15646ac517357886dbaf0c1891c164ceea8c99c1eac3ef2c6bb1a7b8c1d38a35baf1345fdb8861eedc305242503c0332705a6568c18d2634da3269a19c1e8bf9cbe8c7bbc699ff228b44dc9b11ea21352382d32b460c99464ce0f397f7945fd18f777d03fa61589a25188ec1562184378b4e193160f023118f776ddd7064180ca0c82802423064ca2fe8c3b19e81d9d8eee9a3166b5a07f488c434877a518649061690332120693632d0374cbcd1f383d03b562cec735acf734ccd03f84434864d286934ced0374cdcd1f383d03b562cec74ccd5933dcd03f244d488690c9a7132c63eea68f9c1e81dab167639ad6999a07f89b10821b2ca12824032230668fa2fe60f82c0a08508c000705a65eac3bb8e81d81828c271037770c07086150edfa656edd9d8eedb9a36108c3098) (_6 (_2 eME beA) (_q eMF chC agt) (_2 (Q1 (0<=(-1)*d+4*zgg+zT)) (Q1 (0<=r+d))) (_q cAU chD (akB r5)) (_2 (aAH r6) (akB r9)) (_q (atk P) (om3 D) M) (_q (aeu H) (a0g O) J) (_q (eMG wd) B (aCZ W)) (_2 (atl wb) (eMH wy)) (_q (azR S) (beB C) (chE wo)) (_q (chF i) (dMJ wp) (cAV wc)) (_q (dMK wA) (Q0 wC ((0<=(-1)*zzm+(-4)*zJ+2*zgg\/0<=zs+(-1)*r))) (cAW ws)) (_2 ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc))) (_q (Q0 t (0<=(-1)*zs)) _T aeI) (_q _T _T _T) (_q _T aeI _T)) (by decide+kernel)
   by_cases y:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let wh:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC))
    let K:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
    let wi:ℤ:=(max (2*zA+zaz+3*0) (K))
    let s:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*0-4*zgg-zT))
    let w:ℤ:=(min (zg) (2*0+4*zgg))
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let E:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let A:ℤ:=((zg-zyy)/2)
    let wt:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-16*zJ)/2)
    let e:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    let j:ℤ:=(min (e) (zM+zC+2*0-0))
    let n:ℤ:=(max (0) (-1+2*zA+zaz+j))
    let x:ℤ:=(min (n) (0+2*zd+zF+2*zyy))
    exact Qo (jYR zA zC zF zJ zK zL zM zT zaz zd c E A wt e zexc zg zgg f w wh j n x K wi s zpi zrp zs zw zy zyy zzm) (gOb an7 (l (q hqw)) (l (o axY (q hqx))) (l (q (a d6Z (v 1)))) (l (q (a (a (a (a (a MU TO) (v 2)) adr) afr) Mo))) (l (o hqy (q (a (a (a (a (a Kw aac) Gu) adP) afq) (v 1))))) (l (q (a (a Mr bEt) au7))) (l (q (a (a (a (a (a (a (a Mr a7Y) aoS) azM) aaG) ap5) TY) Oe))) (l (o (q (a (a Nn bEu) alS)) (q (a (a (a (a (a (a (a Nn a1w) ajU) aG2) Xy) arT) UR) Ri)))) (l (q dch)) (l (o (q (a (a US aaw) (v 8))) (q d60))) (l (o (q (a (a (a Oa aEI) Fd) aEJ)) (q (a (a Oa axg) Fd)))) (l (q (a MI Mb))) (l fal) (l (o (q (a MB NW)) fbm)) (l (q (a (a coa adP) aag))) (l fd9) cJI (l (q (a (a Mb Tx) aa7))) (l (q (a (a bgg Sj) aaT))) (l (q (a (a (a (a (a (a (a aSh NW) (v 5)) aaw) (v 8)) adF) aMH) abO))) (l (q (a dee adb))) (l (q (a bld ac2))) (l (q (a OK Hk))) (l hqA) (l (o (q (a La Nw)) hqC)) ate (l (q (a (a (a aWb aaX) tX) OK))) (l (o aEA (q (a (a (a aJw aaw) (v 8)) La)))) (l cIY) (l (q (a feg aG0))) (l (o (q (a KL LY)) (q (a (a (a KL aac) Gu) aV7)))) at1 (l (q hqD)) a7Z aYH (l (q (a b9l LH))) ayP bMw arX avD awJ (l (q (a (a (a (a MU aaw) (v 8)) adF) aMH))) (l (q (a Ni OH))) (l (q (a aUd aOw))) (l (o aFQ (q cJM))) au8 aqp a1v (l (o aFU (q (a dem cIL)))) aEF (l (o aFU aQE)) (l (o (q (a (a (a (v 4) Dp) NW) (v 5))) (q deb))) (l (o fei hqE)) (l (o (q (a (a Mb aEJ) Tx)) (q (a (a (a cJN Mb) (v 7)) (v 5))))) (l (o (q (a (a (a (a Dp NW) Et) Fd) Gu)) (q (a (a (a (a (a Dp Et) Fd) aEJ) Gu) Tx)))) awe (l (o ax2 aGX)) (l (q (a Dp OG))) aCi (l (q (a d5m OG))) (l (q (a (a (a bxx OI) (v 0)) deo))) (l (q (a (a (a b9j adr) Vk) LQ))) (l (o (q (a (a (a jVWc Mb) Et) LQ)) (q (a hqF LQ)))) (l (o (q (a (a (a (a (a (a (a (a d5S Et) azM) aaG) bqz) ajJ) acT) (v 4)) LQ)) (q (a hqF LQ)))) (l (q (a (a (a (a (a cJL (m (-6) Me)) (m 6 OG)) ac6) aOv) am6))) (l (q (a (a (a (a (a (a d6S (m (-43) Me)) (m 34 (v 0))) (m 76 OG)) d6T) d6U) (m 32 LQ)))) (l (q (a (a (a (a (a (a (a (a (a bgw aSk) Gu) bxl) aaw) bkS) Fd) aEJ) LQ) Ii))) (l (q (a (a (a (a (a (a dei bMP) aG2) (m 6 OG)) ac6) aOv) am6))) (l (o (q (a (a d61 NW) aEI)) (q (a (a d61 axg) Tx)))) (l (o (q (a Ri bVj)) (q (a NW Sj)))) (l (q (a (v 9) bEa))) (l (o (q bVV) (q (a (a (a (a (a (a (a TO cIL) aG0) aaw) (v 8)) afr) Mo) Kp)))) aoH b9m ai7 (l (q (a (a (a (a (a (a a70 aoU) d62) (v 7)) aMH) asn) Nm))) (l b8g) (l (q (a cJO au5))) (l (o (q (a (a (a (a (a (a (a d60 Fd) Ly) (v 9)) PZ) ayQ) afr) Mo)) (q (a (a (a (a (a (a (a (a bMs Nn) (v 7)) (v 4)) Dp) OG) axg) afq) (v 1))))) (l (o (q (a d3z O3)) (q (a dbo LQ)))) (l (o (q (a b9k LY)) (q (a bld Im)))) (l (o (q (a (a (a (a (a (a (a Rm afq) (v 1)) Dp) Tx) Il) (v 5)) Ly)) (q (a (a (a (a (a bVV (v 9)) Sj) GE) Et) (v 4))))) (l (o (q (a (a (a (a (a (a (a (a aJw Dp) aaw) (v 8)) (v 5)) aso) Tx) (m (-6) (v 6))) aEG)) (q (a (a (a (a (a (a (a (a Im (v 9)) aaX) tX) Et) cn2) Sj) (m 6 (v 6))) ah2)))) bqD (l (o (q (a LY Mw)) (q (a a7B KG)))) (l (o (q (a (a (a (a (a aME Fd) Ly) Dp) NW) O3)) (q (a (a (a (a (a Et (v 7)) (v 4)) (v 9)) Mb) LQ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (v 2) Fd) (v 4)) OI) deo) aEJ) LQ) afr) Mo) (v 9)) Mb)) (q (a (a (a (a (a (a (a (a (a (a aV4 (v 7)) Ly) Me) bxp) aJr) O3) afq) (v 1)) Dp) NW))))) (_d 45 (_c 0x4d7c4d046) (_d 11 (_c 0x301d047c460d234d9cc37644d04f643d90b641cdaf834927623e145471d76a08ec81e2309b38d4e9b19f0e6d7c1b42e4c8cd8fa115167008301d047c469198412cc7363fd3674daccdb3e0cc6f325cc1336cf926024140abb5047c4691b1f66d7984d9c6a74d8e0dd97265e6c7d08a8b3804014) (_d 5 (_d 2 (_c 0x1426bd8da640f1276589830c509af67338ca45fb8d5e8e1f6a9b79f2e6d98982018510005446c1427c9a3765f3903c49d96260e31427c98ca45fb8d5e8e1f6a9b79f2e6d98982016510005446c0cc1b1c92f4e7cecf468d397644230dd49b8e2b998304cce7338c6df46fd05746ed37f33af8d44a209300138eea4dc715ccc182667399c636fa37e82ba3765f399d6611a2510498009c71b966e38ae6539a356767abbe46da3668df99d68db992eae79b670944126023f3ce1f8370a14e6d1bb2f9c67127c399ce67598462614318dfd88c304f893e1cce733aced7882607e5143f0621b966919846ade973b3d5df236cc3746cce6324a2c93cb289e0d8e497a3566d79cce35db2511861b00909440406e598168cd9c366779ccfc0b28e611bd262930a1ba9625e1ccffe99de671d27a3e271a3265242a4d8ffc5c62525d4b12629c2264d233be24a6c98090951f9070ccea589314d39b302cc9a4677c494d9301212a3f24e1883f01c52886298c372c6e74e0cdaf349d057448c0d9050d80c81c07cbaa4fa3579cc7330cccf3372cf8f4f6928b23e644251c3e59f4f5497ce61999be7c3abce6799b96611d2512499488d91080c5ac3e5d527d1abce63998669b999e66e5c4a4a2493091fb2212921f83406c7646779f469cb82211460e0415c2a35599e67119f1e9ed251247c488473882beb4be71aaccdf33cce23308d928824c646c488484882b301c6ab415ccdf33cce23894944126023f24424243f082b854fa71aad37331dcdbf33ccc97388d928923e244251c3606818a6c86e7388cfa34e5c928822118a0c8512d5e75933419ea91d539335dced78879285248a44251c6379b8e609f3aaeb8fd69c99aee65dbcfeca1c429c1c253c972874b92285c466a46e59b8e615d7419cce3e06779ae69c992482860e05401cd2986378f6636d98af548ea371982665dc434947928524828e2896a98162a586a3ab2367c59f367cfc42c94211e1450380726f11eccc57646b9b27e5f3abc666fa36ec9df25004984884b381a91f8340a01b8ef078fe14be71b7cf8fe855db325cd7736cde87f9729ecb93231f241a71b8ef078fe14be71b7fa1576de8335dcecbf9729ecb93251f2472362d21a0637bc348cc9e151b364dd38fe8537b46bcc1335dde7b325cf97cc5594e042f265e2ac816fab1f209100b54c0b181a986f48be7387cecb33bccbf04a6a93251e16702ba4001c18de5293466b99866aed99de494c718a60242510a5e745432f9d0631b5ccbf3b2d1278a4c058838c6f78f3b98aef39b2668339aee2ef9c3e76b99b6609c4265f925364a3c940f38c6f371cc1379feabae83399c66739c3e6779b8665f99d68d3a7167cbd93e53dfa728719393312022915031bcdc7304de3cde8cf9926739c3e6779b8665f99d68d3a7167cbd93e53dfa72871939331202090e40734a6038a5115d34e1cd6f798c400f8428a010003b49e5abb8c1c3667186bc0d264bde5f3b3d3833b2d526022334a0574800380c978ca262b8c302c6a33e3de5be344c446c49578ca262b8c302c6a3337de57e344c446c494340d7b294c0b274607cc6e199d67679f3e66da6fe9e823e08c1b34e2979d150d0631b5d37f4f4cbf449e88f81620e0c97886a6dd98ef88c9315cce730ccf8733ad92fe37d26010039a703803b4a5dc62bffa2a38eac9398eec91a6f6769992e7c5bca66d9cf3e4fe4993cf8f0f381c13c35eca5302c9d181f318ee6e1b2566759d9e6df9f3e64b823e08c2106ce48a5e74543418c6d731dcc97573cdb332fd1278a4c058a383201da4f0c6f36ef118ae6486a61b98eec919ade6099b667c3a0a771b26323da17041c70381b83506c07c284dbb3e4cbe7207893b2c4c1c628611386c81a482db23e64b9f2f09b207cb8f8928801426dd9f2663b9816c875646cf8b36fd917247c58c3606602023000a828187d942a3519f1e6dfab7e64ba248247c414431f01b3cc33337ccbb308ccbf13091b01041c30fb2301cc33415ccdf32ed5bf880931124023f24e1f8431f01abcc334dccc7736fe0d32fc11f01049436068002a0a00a5bb589314cc0b017913e3ce634f4cbf414c91f0a082cabb589874dbb2f9c05302cc4f337c6cb32fd0531305041855dac4c3a60580a62799be7c5c432fd053249848fdd041670fc1a00a010120) (_c 0xc071fcc6e31b4c6bf32ed9434e0cc23e4ae89389118044a460398a7289cce2ef8dc635f98f7dac4f972be24ee47f32e23244252c60398a67c992968dd8bbe3718d7e63df6b13e5caf893b91fccb88c91096b0cc1f86e5bdfe6298c399d06b1afcc7b049c40c1c0dc7314c907186398da69d399ee765da6cae2092514b649af6733992609d231ecf9f65fd07b36cfc69caf354e4e2485668c80625649f2670d9dae30c13a463db2fe83d9b67f9b2bda6c9cc912e5c805a43308007c0174ae180e749a4640b2266d79cce63ba0de35b9b7f06b23e04546143607f3eb4be7651ccbb308defb7bdc1041030fe66039f46679a36e64b99ee6d998de495c11f84848849487e0fe7d698ee7d1bde6679992e48f89108e50d80174ae124ef7798aeca79b6f98cbb3ebd90733dce27469d5f344ae4948d28c0b864c73339f95315c6bb65ed1bf336cf9b65cdea3413d5f3aa7cafb2e5664a5f9b27dd3e483d6dc4e99ce70f98e7ca98ee83b9db6cbd99b7c6a09eaf9b25724a489451284a4f44907341f06c6e315f9530df820ee83599767d79c4e82db2ee495c12b1248020c4b718ae70ff2a61bf041dce27416deeb7b9ccdb3ebc92b82510490041a907c1f83f3d526b99826cab9b9ecb999d6f719c4ecadb2de64bcfd394b99f2768d38fbb363164426ac563b1c4673e63b5cc1331ecceb8851281a4e24a188615ef3e9c5471d4e63649e49146289e18a68cda83c8f7283b98ae6b99da67c1f25728605164ee643a97ce9d39f16f6f98462931923925181662191bbc8db30dce63659d96341bcf9b3e7c59b64a068c6dba08e629920e70d9dae3104b349d07733dd96b41ce6d195e39f28606c9c69c82398a62b9b246acdaf30dce1f41dd06f31dc9bb389d36ba4a3492191f9c70d80f83f0c072acd967658c05e47b935cced39972bb24e24a05045005d2b83f398167d3c32639b1fe52dbdb663797ce609a6fe7c59b7f06de6ca448fa65c5479c0c29af64ea0963778b7661bab8e8cfa6be6e1a0d67c199ee65d9a4e375b250449088c5038d7b27504b1bbc5bb30dd5c7467d35f2f9c6bb46fccdb3e6cd777b5c6ebf97282a4ec97242270d80174ae0fc57be113e9cbe7386c607398d06b304d95331ecf9f33adecf469d363a5d594b3d19433e9c9d1e8c99f2e3c416198f05432f9ce1f46bcd777b2cedb308c128898494f21931cc607cc5f39c3e8d7ab9e6bb9db66939b7e839f25324a532e50349ec9202039a790c8dde2dd986eae3a33e9afabbe8d99b967cd9a4e9bda35e6bb9f0635b9b7e839d26ca2c941428d7b372cc571facdc3389ccef336cfaf33dd95b1583f2ca0174ae4327138d4ecaba6d629584e0fc11b0a9158784effa82599ce671986e5f38d77d0a6f68d78d6ef61a717b6ab29cdf5e529f464cfca7109e90d80e05307e1f26f5fa0ce6059a4670da096f5d8d6eca9986e6bb9db7d0bd6e5f399cfdcbd67c949527924c4ce1981f139b36ef8164ad90b4e8c929004314310c07302cfa7386de47572cc4f16ecfa33b4cf8b3e0cc6f2f9cc137abd1a74d8e27edca50f4e50fda726247028dc8cd98affe8a8fc29b866b997ce83798de65d9826f55c7a32947a327b24c38e2786dbee181af0276bf72609bd4e6bb98f719b2964b9389261670381b8520155301d9033a541e47b9413cc3331ec1039230282880e49d2cbad35ccbe741bd5e3337d1b764ef928024c244251c7480bd6989e5f399be8db9b7ef4fa746829f25044105940a01a91f8340a00202306298c32fcc33793c02146653cc07874dbb31dc61a46ca59b5eaf5997608a8b186c120)) (_c 0x1f9f7120e9cfb2be639e6662ccf32f9cc2324990884b28927301c6cfe545a7572cc37470fb5336cc2324a2093c4c020b486c7014c37398ccef336d5bf049e030e5070874d232a7f83e26767a38e65d9c4709440824a314d4130dd063398d3777a2ce234e5c128842494190a213c1f9c5734e7d95f31cf333168e599e6693bc96afb924c8442614603e2302a3986e9bb9c4e82db21e8e599e732e3f8455f2e21a4225a474a830aa3869d5a38e679c457dc928324f04984884948a013c1f80d0828301ce9348cce7cc6398da68379f3665d9846893c12602482ce06155efb2611466cfa72f9c619ce9c9a7466759f3e611a24c0200734e198460c53467c81169d5cb370d3770207189e1b6fb854b0d4be7ef46cb049808f07281c014a482511b6cd23e97317ce67ba71e639a346611d2572490595288db6691f4b98be733dc6e7652cc73308ee5caec86cb2832124e3035e07a533dcc234e8e25195c12090503894478fe9538f31cd1cb31dded3468cc973490c8f95151470f663c7f4a5f398eef8798e6373abef69331244e6c5519b0d9290641b164c22c8c3729dcd734e9df0b2f9c6cb649850c3300a52405fb9b8e6dd987c1cce330df80d9e73199de7d79846260106940aa944ec4dbb2f9cc0b65de8d960930718621540f8603c3a6dd97cf8941313cd734ead1c731ccc230498881cc28141b6ef0e67152fbd1b0cedb166d9281031af662b8fd7c0dc341accbb349cfaf472ccf71bad928024e4490041891af68cd93a70da0ce6e18bbe8d9b26e9c79c467cd99b67c19b5e69399ee9c5a0e7f34e57f746508b4648b146314d235ecc571faf820c670f8dae6939f5e8e599ee375b250049c092016020c583207c1ecc6db274618e676d99b67c19b5e2cdd250a971b1450d836dcc0b152c75649d3a71b0cedb166d9285cb8f09281c1180294901b6f088a97de8d8676d8b36c94071866180e74a83c89a4e8279c4ecbb9ae68e3f257249c881ca38147624a59c3676b8c33dcd27661d96b41ce69f2bc66ca1c2e4e28eec4dbb31dcc0b65de8d864dd9c4e9b5b23f2861b0629a7378805854c4f349d04f41cd987414d92bb250249c041690281880e48352340a00fc0176f1302c81e08e1a756619be0682db2570209280403420a0ae020)))) (_6 (_4 dMM a6u aHC (_2 eMK eML)) (_4 chG (_2 cZE eMM) cZF (_2 dMN cZG)) (_4 (Q1 ((0<=(-1)*s+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=(-1)*s+(-4)*zgg+(-1)*zT))) (Q1 (XW w zg)) (Q1 (aKy w zgg)) (_2 eME beA)) (_4 eMF (_2 chC aq3) agt (_2 (Q1 (0<=1+(-1)*zd+(-1)*zg+zL+2*zA+zaz+2*zT+16*zJ+2*wt)) cAU)) (_4 chD dMO (Q1 (0<=(-1)*j+zM+zC)) (_2 cZH dMP)) (_4 cZI (_2 eMN (Q1 (XW x n))) eMO (_2 cZJ (akB r5))) (_4 (aAH r6) (akB r9) (aXD R) (_2 (a24 L) wj)) (_4 (om3 D) (_2 M (aeu H)) (bog I) (_2 (Q0 wE (0<=(-1)*wh+2*zA+zaz+2*zT+16*zJ)) (cZK wu))) (_4 (adX wv) (Q0 wm (aMd zs s)) wn (_2 (Q0 N (0<=zgg)) (a0g O))) (_4 (Q0 ww ((0<=(-1)*zg\/0<=(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg))) (_2 J (akq wa)) (eMG wd) (_2 (eMP wd) (cAX V))) (_4 (eMQ V) B (eMR we) (_2 (aCZ W) (atl wb))) (_4 (eMH wy) (_2 (azR S) (beB C)) (chE wo) (_2 (Q0 wK ((0<=zd+zg+(-1)*zL+(-4)*zA+(-2)*zaz+(-4)*zT+(-32)*zJ+(-2)*wt+zK+zw\/0<=(-1)*zd+(-1)*zF+(-2)*zyy+(-1)*zT+(-8)*zJ+(-1)*zL+zg+(-2)*A+zw))) (chF i))) (_4 (dMJ wp) (eMS wz) (cAV wc) (_2 (Q0 wB ((0<=zrp+(-1)*zd+(-1)*zg+(-2)*zzm\/0<=zrp+(-1)*zd+(-4)*zgg+(-1)*zyy))) (Q0 wM ((0<=(-1)*zy+4*zyy\/0<=(-1)*zg+zyy))))) (_4 (cAW ws) (_2 (eMT Q) mb.1) (ap6 mb) (_2 ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)))) (_4 (Q0 t (0<=-1+zs)) (Q0 y (bfD zM zC zd zF zg)) _T (_2 _T _T)) (_4 _T (_2 _T _T) _T (_2 _T _T))) (by decide+kernel)
   by_cases F:(2*(2*zgg+0))>0;swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let wh:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC))
    let u:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
    let z:ℤ:=((1+u)/2)
    let s:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*0-4*zgg-zT))
    let p:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
    let U:ℤ:=((1+p)/2)
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let e:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    let j:ℤ:=(min (e) (zM+zC+2*0-0))
    let n:ℤ:=(max (0) (-1+2*zA+zaz+j))
    let x:ℤ:=(min (n) (0+2*zd+zF+2*zyy))
    exact Qo (jYY zA zC zF zJ zK zL zM zT zaz zd U c e z zexc zg zgg f p wh j n x u s zrp zs zw zy zyy zzm) (ef2 des b9n (l (q (a (a (a fej ab5) afr) Mo))) (l (o (q fek) (q (a (a (a (a (a MB aac) Gu) acS) afq) (v 1))))) (l (o jVCj hqG)) (l fel) (l (q (a (a Mr au5) (v 7)))) (l (o (q (a (a (a Nn asn) Fd) aEJ)) (q (a (a Nn azL) Fd)))) an7 (l (q (a (a (a (a (a (a (a (a LH TO) (v 2)) acS) (v 6)) (v 1)) OG) aaX) tX))) (l (o axY (q (a (a (a (a (a (a (a (a Nj aac) Gu) ab5) IQ) Mo) PZ) aaw) (v 8))))) (l fdF) (l (q (a (a coa acS) aah))) (l (q (a bld aaT))) (l (o (q (a Kw Il)) hqy)) avC (l (q (a (a (a a7J aaX) tX) MU))) (l (o (q (a Im OK)) (q (a (a (a Im aac) Gu) atR)))) (l (q (a (a (a bq8 OG) aaX) tX))) bVW aYH cJP aCi bEd arX aCg (l (o (q d63) (q (a (a (a (a (a (a (a a71 ab5) afr) Mo) aaX) tX) ac6) aOv)))) (l (q (a (a (a (a MI aaw) (v 8)) adF) aMH))) (l (q (a (a (a hqI aJr) Ib) bDS))) (l (o aAC (q (a Oa Mr)))) au8 aBA (l (o aMy aFQ)) (l (o (q (a (a Ii aEJ) OI)) (q cJQ))) atY (l (q (a Dp OH))) (l (q (a (a (a (a (a Nm (v 7)) aJr) Dj) atd) Dp))) (l (q (a (a (a bxx Oa) (v 0)) b8Y))) (l (q (a (a (a b9j ab5) Xa) Lr))) (l (q (a (a (a (a (a cJL cnE) (m 6 OH)) ac6) aOv) aoT))) (l (q (a (a (a (a (a (a (a (a (m 24 (v 4)) (m (-8) (v 5))) anC) (m (-10) KU)) aaw) bk0) Fd) aOv) aoT))) (l (q (a (a (a (a (a (a d6S (m (-43) KU)) (m 34 (v 0))) (m 76 OH)) d6T) d6U) (m 32 Lr)))) (l (q (a (a (a (a deu a4y) aaw) bqO) aoT))) (l (q (a (a (a (a (a (a d6V (m (-9) KU)) dej) bk0) aso) d6W) b9o))) (l (o (q bVV) (q (a (a (a (a (a (a (a TO bxm) aoU) aaw) (v 8)) afr) Mo) LY)))) aoH ai7 (l (q (a (a (a (a (a (a a70 an4) (m (-6) OH)) (v 7)) aMH) aqA) Nw))) (l cmq) coh (l aFU) (l d64) (l (o (q (a (a aFO Mo) IQ)) (q (a (a DM (v 1)) (v 6))))) (l (o (q (a Mw (v 5))) (q (a bbE Et))))) (_c 0xa49a5e9dbb32fe0a0fe775a1166c199ae841ac2efbb9dbece3ac37b2e35d4d8d325c5fb1b16566c4c8848f68d2f277ceeb7dcdf6f313d11a82310486386a0cc672d613420d1df1bfca93b8c6fb335ceeb465cc4f3eccd1b586d087474df6b972718c935e2fa6d58b2dd18ad2491df1bfd3b7210fc166eceeb422d9b7360d627335cc4f346fc58b4634846312e2f9e7c58089e79f081ed032a0e066044672d07f477d9ab4f0ca9297d3bb4ecd1cf313ceeb346d087670fc5da7c5ff2e2aaea710a07080581ca9276d1d7580d07f668d08b7d9cedf671d087670fc594d58bfe5c551cf8a2a35612392038018a77e697a3b69db9087e0b37e8c59dd6773a10e6c199afe2c4b8d031245ea8b090d020a39a1bfca9210fc17d8ccd766ed96f7d7df5b66bcee7586d9b7474d9b3473d91884e0aa27032a0e11df66ad1db4f0cee72a4ee3277fc134ad18b7d2c59f97cbc632fd78bd9146fa313d035e1a35610011066277eb03a3b65493b68ebac06fa3a0fecd3be86f9fa10e2cff231bc7c5e68ab513e33e0a396038210d7f41fdf3b587cc4f042428c340149584d0837cdca923bc6fb335d1874f1d61f473ceeb3eccd1bf16451762fc66bc579cf8a6eef76243d24f0ca923bc6fb666d187585cfab667d1cf3bad5ff474f125631baf662f91a715df3e29baf6621925b70d1ad3e66ccda7869db91de37da30eb0b9f56ad9be5e6c1abfe8e9fca318d29b317ddd38afb362985cb70d1cb010100110031108cc9a0feb03907e8ebac06695be4e76f8b3f62e31967c5e48aa91394901c7c8d99302c2186602835fdf1f7c6c310c6018afda766188430b07c5c300460e8106868473d3af146209845004) (_6 (_q a6u aHC eML) (_q chG a0h a0i) (_q (Q1 (0<=s+4*zgg+zT)) (Q1 ((0<=(-1)*s+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=(-1)*s+(-4)*zgg+(-1)*zT))) (Q1 (0<=p))) (_4 (Q1 (0<=p+2*zd+zF+(-2)*zg+zM+zC+zy+(-2)*zA+(-1)*zaz)) dMQ dMR beA) (_q chD cZH dMP) (_4 cZI cZJ (aAH r6) (atk P)) (_q (aXD R) (a24 L) wj) (_4 (om3 D) M (bog I) (dMS wk)) (_q (Q0 wE (0<=(-1)*wh+2*zA+zaz+2*zT+16*zJ)) (Q0 wl (0<=(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+z+8*zgg)) (Q0 wm (aMd zs s))) (_q (Q0 N (0<=zgg)) J (akq wa)) (_q (cAX V) B (aCZ W)) (_4 (eMU wx) (azR S) (beB C) (chF i)) (_q (Q0 wL (0<=24*zK+(-8)*zL+(-4)*zF+(-10)*zs+2*zA+8*zrp+(-1)*zT+(-16)*zJ+2*zw)) (dMJ wp) (cZL wg)) (_4 (dMK wA) (eMT Q) mb.1 ab.1) (_q (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 t (0<=-1+zs)) (Q0 y (aFH zM zC zd zF zg))) (_4 (Q0 F (0<=(-1)*zgg)) eMV _T _T)) (by decide+kernel)
   by_cases T:8*zJ>(2*(2*zgg+0));swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let p:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
    let U:ℤ:=((1+p)/2)
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let G:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact Qo (jYD zA zC zF zJ zK zL zM zT zaz zd U c zexc zg zgg f p G zph zrp zs zw zy zzm) (eff (l jVWk) (l (o aFU (q (a (a (a (a (a (a (a (a NW aac) Gu) abO) IQ) Mo) LY) aaw) (v 8))))) d65 (l (q (a (a coa acT) aah))) (l (o ax2 (q (a (a cJT af4) aeA)))) d66 a7Z b9p aYH (l (q (a b9l Ii))) d57 arX avD apQ arU a1v aSj coi amG (l (q (a (a (a (a (a MT (v 7)) aJr) Dj) aeX) Dp))) bVY (l (q (a (a (a b9j abO) Xa) La))) (l (q (a (a (a (a deu aT3) aaw) a7P) alG))) (l coj) (l (o (q (a LH ahK)) (q (a (a KL LH) adb)))) aoH ai7 (l (q (a d58 Il))) bEw (l bVh) (l (q (a abS Hk)))) (_c 0x2c96383d0590d63f424c9b739bd647347c70b3edd63b3dce93618642a8814e38e6b424d64b1c1e82c86b1f936e737ac8e68f8e167dbb3af49b0c321538a0088f3ac86b1f9a3ecedac6eb17d04d2cfb739bd9d744300854c2800211e9eba3d63839ddf410931a7d9d34f4ced3347d63b3dcc70b58ce65186c90b6cb8537d1815048e6b424d08f4f5d1eb1c1ceefa034fb3a69e99da668fac567b98e16b19cc3e1b042d8851138021a3e9ebac5e8f3bf2f4108f673df933bbd0931a7d3d37e3d63b3dcd63758ccd0d82c2815238d1f39ad0934f5d1eb58bd1e7a08479dde34fa7a69e7bf0e7dbac567b9bf060b321501d238020000c00f6810) (_6 aHC (_2 dMQ dMR) (_2 beA dMT) (_2 (aAH r6) (akB r9)) (_2 (atk P) (aXD R)) (_2 (a24 L) (om3 D)) (_2 M (aeu H)) (_2 (bog I) wn) (_2 (a0g O) B) (_2 (aCZ W) (atl wb)) (_2 (eMU wx) (azR S)) (_2 (beB C) (cZL wg)) (_2 (dMU wq) (Q0 wH (eVd zph zJ zzm zgg))) (_2 mb.1 ab.1) (_2 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 t (0<=-1+zs))) (_2 (Q0 F (0<=-1+zgg)) (Q0 T (ajH zJ zgg)))) (by decide+kernel)
   by_cases wf:zg>0;swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let K:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
    let wi:ℤ:=(max (2*zA+zaz+3*0) (K))
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    exact Qo (jYF zA zC zF zJ zK zL zM zT zaz zd c zexc zg zgg f K wi zpi zrp zs zw zy zzm) (eff (l hqJ) fem (l hqK) (l (o hqL (q (a feq OK)))) (l (q (a Mb Nm))) (l fes) (l (q fen)) cok (l feo) avC (l (o (q fet) (q (a (a (a (a (a (a (a a71 aaT) afr) Mo) aaX) tX) ac6) aOv)))) (l (q bVo)) (l (q (a bk9 aOw))) aQH (l (o bD1 aEA)) (l (q (a Dp LH))) (l (q (a fep Kw))) (l (q (a (a (a (a deu a4u) aaw) aMC) ajI))) (l (q (a (a (a (a (a (a (a (a (a a72 cJV) deA) bEb) (m 8 (v 0))) (m 16 LH)) bqz) ajJ) aT4) Gq))) (l (q (a (a (a (a (a (a dei bMa) aG2) (m 6 LH)) ac6) aOv) ajI))) (l (o (q (a Gu b9q)) (q (a acT Im)))) aoH ai7 (l (q (a hqq GR))) cJU (l b8n) (l (q (a cJW MT))) (l (q Il)) (l (o (q (a (a (a (a (a bgq (v 5)) MB) LH) Dp) Il)) (q (a (a (a (a (a (a Rm a4A) Et) MI) Nj) (v 9)) GE)))) (l (o (q (a (a (a (a (a (a (a (a (a a7Y aoS) Dp) Il) ac6) ae9) MI) bgf) aEJ) Kw)) (q (a (a (a (a (a (a (a (a (a (a Rm a1w) ajU) (v 9)) GE) adF) adG) MB) bxb) aJr) MU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a aWk Gu) dd3) (v 7)) bxb) aoG) agD) aeX) MQ) aMH) MU) aQG)) (q (a (a (a (a (a (a (a (a (a (a (a (a Rm bbN) (v 2)) dd1) Fd) bgf) anE) afg) aeW) (v 0)) aOv) Kw) aSl))))) (_c 0x59cda1f0502199ff0641181c2ce6d01acff001acef129cbe018e32cf6d0fb42664dacfed0bb41ed05aca7129cbefffb436ffdbfeec87a65c2e79464dacfed0bb426d07b416b29c4a72fbfe6ff7921e2c60f0b3dacef12b40e769acde739bfd6c8748183a2cf664dacef12b40e72fbfceff192172060e0031673680dfdf895fdb3deced3343048287280a33fe0c8230380a0feb9efe0c04302859bd3af143003845004) (_6 a6u (_2 aHC cZE) (_2 cZF dMN) (_2 cZG beA) (_2 (atk P) (a24 L)) (_2 wj (dMS wk)) (_2 (cZK wu) (adX wv)) (_2 B (eMR we)) (_2 (aCZ W) (beB C)) (_2 (cZL wg) (Q0 wF (0<=32*zK+(-12)*zL+(-5)*zF+(-16)*zs+8*zA+16*zrp+(-4)*zT+(-32)*zJ+4*zw+zexc))) (_2 (cAV wc) (Q0 wG ((0<=(-1)*zF+8*zzm\/0<=(-2)*zgg+zzm)))) (_2 mb.1 ab.1) (_2 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 y (aFH zM zC zd zF zg))) (_2 (Q0 F (0<=-1+zgg)) (Q0 T (aTO zJ zgg))) (_2 (Q0 wf (0<=(-1)*zg)) _T) (_2 _T _T)) (by decide+kernel)
   let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
   let u:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
   let z:ℤ:=((1+u)/2)
   let w:ℤ:=(min (zg) (2*0+4*zgg))
   let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
   let G:ℤ:=(max (0) (-zT-2*zzm-2*zph))
   let e:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
   let j:ℤ:=(min (e) (zM+zC+2*0-0))
   let n:ℤ:=(max (0) (-1+2*zA+zaz+j))
   let x:ℤ:=(min (n) (0+2*zd+zF+2*zyy))
   exact Qo (jYd zA zC zF zJ zK zL zM zT zaz zd c e z zexc zg zgg f w G j n x u zph zrp zs zw zy zyy zzm) (b 32 (b 16 (b 8 (b 4 (b 2 fev (b 3 ate (l (o aEA (q (a (a (a (a (a (a (a LY TO) (v 2)) ac2) IQ) Mo) aaX) tX)))))) (b 6 (b 5 d6e d6f) (b 7 (l (q (a Mw aGZ))) (l (o (q (a KG Nw)) (q (a KG aH4))))))) (b 12 (b 10 (b 9 (l (q fed)) (l (o axY (q (a (a (a Nj Fd) atR) af4))))) (b 11 (l (q (a dee Xa))) (l (q (a bld aah))))) (b 14 (b 13 (l (q (a MI Gq))) (l (o (q (a MB GR)) (q fek)))) (b 15 aqo (l (q hps)))))) (b 24 (b 20 (b 18 (b 17 (l (o aFT (q (a (a (a a7A aaw) (v 8)) MB)))) (l (o fcu (q (a (a d6g Gu) an6))))) (b 19 at1 (l (q (a (a (a bq8 Lr) aaX) tX))))) (b 22 (b 21 a73 aYH) (b 23 d7h (l (q bqW))))) (b 28 (b 26 (b 25 arX avD) (b 27 (l (o deB (q (a (a hpu ac6) aOv)))) (l (q (a (a (a fex aJr) GE) a1u))))) (b 30 (b 29 a1v (l (o aYx (q (a dem bD7))))) (b 31 aCi (l (o aYx aCj))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (o fei (q (a jVv6 aMH)))) (l (o (q (a (a Hk aEJ) PZ)) (q d7i)))) (b 35 arU (l (o aMy aFQ)))) (b 38 (b 37 (l (q (a d4g Mr))) (l (q (a fef KU)))) (b 39 (l (q (a (a (a (a deu bkz) aaw) aYA) an4))) (l (q (a (a (a (a (a (a dei bVP) aG2) (m 6 Mr)) ac6) aOv) an4)))))) (b 44 (b 42 (b 41 (l (o (q (a Gu deC)) (q (a acS Me)))) d3E) (b 43 (l (o (q (a KL ahK)) (q (a (a Me KL) acS)))) (l (q (a (v 9) bk2))))) (b 46 (b 45 (l (o (q bVV) (q (a (a (a (a (a (a (a TO bD7) ams) aaw) (v 8)) afr) Mo) OK)))) aoH) (b 47 ai7 (l (q (a (a (a (a (a (a a70 atd) (m (-6) Mr)) (v 7)) aMH) aoF) MT))))))) (b 56 (b 52 (b 50 (b 49 (l bkT) bxy) (b 51 bMV bVZ)) (b 54 (b 53 (l bVh) (l hpw)) (b 55 (l (o (q (a aUb MU)) (q (a MI Kw)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a MU aaw) (v 8)) MB) (v 4)) Et) US) bEl) KU) afr) Mo) Hk)) (q (a (a (a (a (a (a (a (a (a (a (a bkI aaX) tX) MI) Ly) (v 5)) OH) bMS) Oa) afq) (v 1)) Nw))))))) (b 60 (b 58 (b 57 (l (o (q (a (a (a (a (a (a (a (a (a cJJ GR) Et) Gu) ae9) US) bEl) KU) Dp) Nw)) (q (a (a (a (a (a (a (a (a (a d6d Gq) (v 5)) (v 2)) adG) OH) bMS) Oa) (v 9)) Hk)))) (l (o (q (a (a (a (a bq4 aoS) TO) (v 2)) ac2)) (q (a (a (a (a (a Rm ddT) ajU) aac) Gu) adb))))) (b 59 (l (o (q (a (k 4) Et)) (q (a aka (v 5))))) (l fey))) (b 62 (b 61 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a aG2 Xy) Xa) Gu) Dp) Mr) adF) aMH) Nw) Dj) acS) Me) KL)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a Rm azM) aaG) aah) (v 2)) (v 9)) Nn) ac6) aOv) Hk) DM) ab5) OI) Kp)))) (l (o (q (a (a (a (a (a (a Ly (v 2)) afq) (v 1)) bMQ) (m (-7) Me)) GR)) (q (a (a (a (a (a (a bqU Gu) afr) Mo) a1u) (m 7 Me)) Gq))))) (b 63 (l (o (q (a (a (a (a (a bga Gu) Ly) Dp) Nw) aJr)) (q (a (a (a (a (a GR (v 2)) (v 4)) (v 9)) Hk) aEJ)))) (l (o (q (a (a (a (a (a hpk (v 2)) Hk) DM) bMP) aH4)) (q (a (a (a (a (a hpm Gu) Nw) Dj) bVS) aGZ)))))))))) (_c 0x5aad0a30a021870f223e2d374d407427d20b691e0dbf24c4f346d4d045e08841099a7214677b9a5e77da14e6e98e2e84f9a56909a836699b4f70399a3706bb4a61b05e89477bf328539ba638b9a66695a826909b517069c530679b0799b1f6cb8f4917e4b8b0e48d7f3bdd0a71c6cd2b36dcdd3832d4134f1d4172478099650f4831d0a336dd0a7374d407427d20b69fe0c3504da4b34ccd2b6a2d4d360e11fb23e447808e111622b0443bdcee36760bf82ee0b7484ce77506cfb3360e2982cd217502e11bd236c4d8b1915621a3d616077b911e771c5a6e9c15e38ba426d319cd67e19e06699b4a6a0d86cc8bc1131e70ec595d0a35abe2d374e0ab3bed407829d20b828cfc36a1cedf3c0d41b0d81128a2040e1d03f1a83428cdb75abda4f69fd0a739dcdd3480d09f69ed5b339ad41764780b1e5040068697a13e699a11704f989eb0580238c3e0d2f35fd0a73f0cd2b485fc9826e097824d407823c91e1830f034bcefb34ce08b3eccd83346e087247040c38070f500cefb35fd9d66fce77480d40f3f0fc93b9d6b3535a77485d40be454e84d129627504c70f500cefb35fd9d480e08339dd40f3f0fc93b9d6b3535a77485d40be45498c11070f500cd7f503cfc381fd217674efb34cd1973b9ce77484d6b353540b0be25c548942c0421a5e447c5ad398e36d379cd6699a41e68da9a6e98e2648bc90d9a5111f16b4bed399dee6978e36d379cd66998e2703dc0eecd39e0648941a04cf38060a8675a6b07c2183e33ad3583a10c1d1a57428d20b5abe2d34bcefb35fc71bf25203346d4d0bcd18127326bf9dc6903b4c67359a667d99cee9079a36d2dc0de6e98e2714ed3e2fd9713f4b899039a5fe64ee3696d20734ccfb339dcd831c4e06b3b7e29b27c5f32e27c9713321bbcd850d5806732771ad5677f9ba69038e2e699a11673b9b0676fc5314f8bf913ccb89a53614352150d2bf329059dc6b559dfe9039a667d99cee6c19dbf14f4b8bd913b226c4286a40914033bfe067481c21106108070efb3bdd09f693da4b4ece063346d9b3246e48c370d7f817c310861c902dc0ae020430d4589e053691cc4f03c4186c1afe7e1ac3e76f822010610028204f0c811846041a1a0e6b812cef7480d3b34ebc9188c3004) (_6 (_4 a6u aHC chH a0h) (_4 a0i (Q1 (XW w zg)) (Q1 (aKy w zgg)) eME) (_4 beA dMT cAU chD) (_4 dMO cZH dMP cZI) (_4 eMN cZJ (akB r5) (aAH r6)) (_4 (atk P) (aXD R) (a24 L) (om3 D)) (_4 M (aeu H) (dMS wk) (Q0 wl (0<=(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+z+8*zgg))) (_4 (a0g O) (Q0 ww ((0<=(-1)*zg\/0<=(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg))) J (akq wa)) (_4 (eMP wd) (cAX V) B (eMR we)) (_4 (eMH wy) (beB C) (cZL wg) (cAV wc)) (_4 (Q0 wG ((0<=(-1)*zF+8*zzm\/0<=(-2)*zgg+zzm))) (dMU wq) (Q0 wH (eVd zph zJ zzm zgg)) (cAW ws)) (_4 (eMT Q) mb.1 ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc))) (_4 (Q0 t (0<=-1+zs)) (Q0 y (aFH zM zC zd zF zg)) (Q0 F (0<=-1+zgg)) (Q0 T (aTO zJ zgg))) (_4 (Q0 wf (0<=-1+zg)) cZM _T _T) (_4 _T _T a2V aAG) (_4 _T _T _T _T)) (by decide+kernel)
  ·by_cases t:zs>0;swap
   ·let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let E:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let A:ℤ:=((zg-zyy)/2)
    let G:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact Qo (jYD zA zC zF zJ zK zL zM zT zaz zd c E A zexc zg zgg G zph zrp zs zw zy zyy zzm) (b 17 (b 8 (efI (l (q fed)) (l fd9) cJI (l hqo) (l (q (a (a (a Mb (v 7)) ahL) afw))) at1 (l (q hqp)) a7Z) (b 12 (b 10 (b 9 aYH d6X) d6Y) (b 14 (b 13 apQ atY) (b 15 awe (b 16 a1v ate))))) (b 26 (b 21 (b 19 (b 18 arU an7) (b 20 (l (q (a (a (a bxx MI) (v 0)) bgf))) (l (q (a fef Kw))))) (b 23 (b 22 (l (o (q (a (a (a jVWc Hk) Et) Kw)) (q (a (a (a (a (a (a (a bMU af7) Fd) aEJ) Et) Hk) aa7) Kw)))) (l (q (a (a (a (a (a cJL dek) (m 6 LH)) ac6) aOv) ajI)))) (b 24 (l (q (a (a (a (a (a (a d6S (m (-43) MB)) (m 34 (v 0))) (m 76 LH)) d6T) d6U) (m 32 Kw)))) (b 25 (l (o (q (a (a (a LH Dp) Nw) af4)) (q (a (a (a cIo Dp) aH4) LY)))) (l (q (a MB NW))))))) (b 30 (b 28 (b 27 (l (o (q (a (a (a (a (a cIu Gu) aGZ) Fd) aEJ) Nj)) (q (a (a (a (a (a (a (a cIu Gu) Dp) aGZ) Nw) Fd) af4) adV)))) aoH) (b 29 ai7 (l (q (a hqq MT))))) (b 32 (b 31 (l aFP) (l (o (q (a bld IK)) (q (a b9k (v 3)))))) (b 33 (l (o (q (a aJw Il)) (q (a Im GE)))) (b 34 (l (o (q (a (a (a (a (a (a (a (a (a bqU ac6) aOv) GR) aac) Gu) Et) MI) bgf) Kw)) (q (a (a (a (a (a (a (a (a (a Ly adF) aMH) Gq) TO) (v 2)) (v 5)) MB) bxb) MU)))) (l (o (q (a (a (a (a (a (a b9k aWk) UR) LH) KL) Im) GE)) (q (a (a (a (a (a (a bld bbN) TY) Nj) Kp) LY) Il)))))))))) (_c 0x410ce1356ed35b3ddc873385f7d56dd8f3074a19043384d5bb4d6c8733ddde4378ff7d56dd8f756ad8e778ec10e821a38a0a88219c26adda6b67bb90e7beab6ef1bb1bead582142c60d0709b1de9a7ab4e5619eee7bda6aef19b1e6488850e94520867bf9eee537bc46ad7bc5ef15ab66f13b22228611082190e6f0fbc36f0b9221146108c75a6b6f0980618c20104363bd8eb4d3d5a74d5d5a33ddd5af783d34b56ad353638d8e7bbd587613616c2d5854f382a1efe9a7ab4ead19ef67bbbc169a5b1c6c6fb1b60bc4b850b283e060) (_6 (_2 beA eMF) (_2 chC agt) (_2 eMI (akB r5)) (_2 (aAH r6) (akB r9)) (_2 (aXD R) (om3 D)) (_2 M (aeu H)) (_2 (bog I) wn) (_q (bJs N) (a0g O) J) (_2 B (atl wb)) (_2 (azR S) (beB C)) (_2 (chE wo) (chF i)) (_q (dMJ wp) (dML wB) (eMJ wq)) (_2 (Q0 wr ((0<=2+(-1)*zL+(-1)*zF+4*zgg+(-1)*zT+(-8)*zJ+(-1)*zrp\/0<=2+(-1)*zL+(-1)*zF+(-1)*zd+4*zgg+(-1)*zg+(-1)*zT+(-2)*zzm+(-2)*zph))) mb.1) (_2 ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc))) (_2 (Q0 t (0<=(-1)*zs)) _T) (_q bJo _T _T)) (by decide+kernel)
   by_cases y:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   ·rcases lt_trichotomy zg (2*(2*zgg+1)) with g|g|g
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
      let s:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
      let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact Qo (jYG zA zC zF zJ zK zL zM zT zaz zd c zexc zg zgg f s zrp zs zw zy zzm) (efZ fem (l (o (q (a (a (a Nm agC) Fd) aEJ)) (q (a (a cHz azK) Fd)))) (l (q fen)) fdu aYH (l feo) d7m arX aqo (l (o ax2 (q d1E))) a1v aQH (l (q (a Dp Mb))) au8 (l (q (a fep LH))) (l (q (a (a (a (a (a cJL (m (-6) KG)) daO) ac6) aOv) afQ))) (l (q (a (a (a (a deu axg) aaw) au5) afQ))) aoH ai7 (l (q (a (a (a (a (a (a a70 afw) (m (-6) Mb)) (v 7)) aMH) aeA) GR))) (l bDT) (l (q (a cJO aJt))) com (l (o (q (a (a (a (a (a Fd (v 4)) Mw) aWa) aEJ) LH)) (q (a (a (a (a (a aV6 Ly) KG) bge) aJr) Nj)))) (l (o (q (a (a (a (a (a (a Fd (v 4)) Et) Mw) aWa) aEJ) LH)) (q (a (a (a (a (a (a aV6 Ly) (v 5)) KG) bge) aJr) Nj))))) (_c 0xa23a48ea27ae06d71adfea25adf6b7ba41ed75a486ccfc406b79a886d73a3df0ffb2130413296f3511d443491d44f5c0d6ff512d6fb5bdd20f6bad2436b9e1fb47bc10641c81400017d511dadf513dae387dd443636d44b6b6e1f367ec90c02a0838b39247490e1ef04c3183005c05f56f3511d443491d243878c131860b80000243be0a023024) (_6 aHC (_2 eMY beA) (aAH r6) (_2 (aXD R) (a24 L)) (om3 D) (_2 M (bog I)) (eMZ wm) (_2 (a0g O) B) (aCZ W) (_2 (atl wb) (beB C)) (chF i) (_2 (cZL wg) mb.1) ab.1 (_2 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 t (0<=-1+zs))) (_2 (Q0 y (bfD zM zC zd zF zg)) (Q0 h (ajH zJ zgg))) (_2 _T _T)) (by decide+kernel)
     ·exact l9T (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) wJ mb ab r5 r6 r9 P R L wj D M H I wk wE wl wu wv wm wn N O ww J wa wd V B we W wb wx wy S C wo wK i wL wp wg wz wF wc wA wB wC wM wG wq wH wD wr ws Q no t y g (lt_of_not_ge h)
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact Qo (jYH zA zF zJ zK zL zT zaz zd c zexc zg zgg zph zrp zs zw zy zyy zzm) (b 9 (b 4 jVwG hrd) (b 14 hrf (b 16 hrg (b 17 (l (q (a hrh Dp))) (b 18 (l (q (a bDQ aH7))) d7q))))) (_c 0x9) (_6 beA (akB r5) (aAH r6) (om3 D) (aeu H) (bog I) (bJs N) (_2 J (akq wa)) (eMQ V) B (beB C) (_2 (eMS wz) (Q0 wD ((0<=zT+2*zph+zL+zF+zd+zyy\/0<=2*zzm+2*zph+(-1)*zrp+zd+zyy)))) (eMX wr) ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (_2 (Q0 g (0<=-2+zg+(-4)*zgg)) (Q0 h (ajH zJ zgg)))) (by decide+kernel)
     ·exact l9U (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) wJ mb ab r5 r6 r9 P R L wj D M H I wk wE wl wu wv wm wn N O ww J wa wd V B we W wb wx wy S C wo wK i wL wp wg wz wF wc wA wB wC wM wG wq wH wD wr ws Q no t y g (lt_of_not_ge h)
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact Qo (jYH zA zF zJ zK zL zT zaz zd c zexc zg zgg zph zrp zs zw zy zyy zzm) (b 9 (b 4 jVwG hrd) (b 14 hrf (b 16 hrg (b 17 (l (q (a hrh Dp))) (b 18 (l (q (a b8G aH7))) d7q))))) (_c 0x9) (_6 beA (akB r5) (aAH r6) (om3 D) (aeu H) (bog I) (bJs N) (_2 J (akq wa)) (eMQ V) B (beB C) (_2 (eMS wz) (Q0 wD ((0<=zT+2*zph+zL+zF+zd+zyy\/0<=2*zzm+2*zph+(-1)*zrp+zd+zyy)))) (eMX wr) ab.1 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (_2 (Q0 g (bTR zg zgg)) (Q0 h (ajH zJ zgg)))) (by decide+kernel)
     ·exact l9V (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) wJ mb ab r5 r6 r9 P R L wj D M H I wk wE wl wu wv wm wn N O ww J wa wd V B we W wb wx wy S C wo wK i wL wp wg wz wF wc wA wB wC wM wG wq wH wD wr ws Q no t y g (lt_of_not_ge h)
   by_cases F:(2*(2*zgg+1))>0;swap
   ·exact Qo (l zgg) cJS (_c 0x7dec01046) ⟨(bJs N),(Q0 F (0<=-1+(-1)*zgg))⟩ (by decide+kernel)
   by_cases T:8*zJ>(2*(2*zgg+1));swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let d:ℤ:=(min (2*zzm+zT+8*zJ) (2*1+4*zgg+zT))
    let r:ℤ:=(max (0) (-d))
    let G:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact Qo (jYA zA zC zF zJ zK zL zM zT zaz zd c zexc zg zgg f d r G zph zrp zs zw zy zyy zzm) (efj (l hqJ) fem (l (q fen)) (l (q (a (a (a Nm ajV) (v 7)) aJr))) (l (o (q (a (a d59 Fd) aEJ)) (q (a (a cmW azK) Fd)))) (l (o aFU (q (a NW Nm)))) (l (q (a (a d6a ajV) afQ))) d66 cok (l feo) d57 arX avD aq2 aSj arU a1v apQ aQH (l (o (q a1l) awc)) amG bVY (l (q (a fep La))) (l (o (q (a (a bk3 ag2) acT)) (q (a MU Mb)))) (l (q (a Kw Mw))) (l (o (q (a (a (a dew ajV) Fd) MI)) (q (a (a (a d6b Kp) Fd) aeA)))) (l (o (q (a (a (a (a (a cHH aJr) MB) (v 5)) (v 2)) azK)) (q (a (a (a (a (a aJr MB) Dp) Il) ajz) aeA)))) ai7 (l (q (a d58 GR))) bEw cJU com bw0 (l (o (q (a dey aa7)) (q (a dez aaT)))) (l (o (q (a (a (a (a Fd Nn) Nj) Ly) MU)) (q (a (a (a (a aV6 Mr) LH) (v 4)) Kw))))) (_c 0x164f4f6dfd30103181fd098b25acd6fe7acceb2fa7969efa3aecfba12eb1bbf96cf9b3decfd8216040013ce679d3df3b1dfc7018418442cde9d78a1e020228022cd6fe1acceb31bf7e847b3d6b2fa7969efa3aecfb9d8ecf9bf76b2da3defdba7c64871319fb367bc1e0861082019db59ad9df7ebd667598d3db423d9eb679dfab597df8b4f7dfa77e8df9f596d9e37e6d1ef442ca8cb27a7b6b2b83418c1903403fa130082ca69e583a10c05164f4f6c1708607f42605c) (_6 (_2 a6u aHC) (_2 beA (Q1 (0<=(-1)*d+2*zzm+zT+8*zJ))) (_2 (Q1 ((0<=d+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=-2+d+(-4)*zgg+(-1)*zT))) (Q1 (bjF r d))) (_2 eMI (aAH r6)) (_2 (atk P) (a24 L)) (_2 (om3 D) M) (_2 (aeu H) (bog I)) (_q wn (bJs N) (a0g O)) (_2 J B) (_2 (eMW we) (atl wb)) (_2 (azR S) (beB C)) (_q (Q0 wC ((0<=-1+zzm+4*zJ+(-2)*zgg\/0<=(-1)*zs+r))) (eMJ wq) (Q0 wD ((0<=(-1)*zL+(-1)*zF+2*zzm+(-1)*zT+(-1)*zrp\/0<=(-1)*zL+(-1)*zF+(-1)*zd+(-1)*zyy+(-1)*zT+(-2)*zph)))) (_2 (eMX wr) ab.1) (_2 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 t (0<=-1+zs))) (_2 (Q0 y (aFH zM zC zd zF zg)) (Q0 T (ajH zJ zgg))) (_q aeI _T _T)) (by decide+kernel)
   by_cases wf:zg>0;swap
   ·let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let u:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
    let z:ℤ:=((1+u)/2)
    let s:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
    let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let E:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let A:ℤ:=((zg-zyy)/2)
    exact Qo (jYB zA zC zF zJ zK zL zM zT zaz zd c E A z zexc zg zgg f u s zrp zs zw zy zyy zzm) (efs b9n an7 (l (o axY hpj)) (l (q (a a7X acT))) (l (q (a (a d1S au5) (v 7)))) (l (o (q (a (a (a MI arS) Fd) aEJ)) (q (a (a d1O azL) Fd)))) (l fd8) cJI (l (q (a d6Q aaT))) at1 cob bVW aYH cJP bxw avD ape (l (q (a (a (a (a (a (a (a (a (a (k 4) Dp) Gu) Nm) aaw) (v 8)) (v 7)) aJr) Ib) bDS))) (l feu) au8 a1v aq2 (l (o (q (a (a Ii aEJ) Nn)) (q cJQ))) atY b9i d6R (l hqg) (l hqi) (l (q hqj)) (l (q hqk)) aoH b9m ai7 (l (q (a hql Nw))) coo coh cJX coq bk8 (l (o (q (a (a (a (a (a (a hpk (v 2)) Ii) DM) afr) Mo) (v 5))) (q (a (a (a (a (a (a hpm Gu) Nm) Dj) afq) (v 1)) Et)))) (l (o (q (a (a (a (a aWc (v 1)) aac) Gu) acS)) (q (a (a (a (a IQ Mo) TO) (v 2)) ab5)))) bEr (l (o (q (a (a (a (a (a (a (a (a (a (a (a Rm aoG) (v 0)) (v 7)) aJr) aac) TY) acS) (v 6)) (v 1)) a1t) LY)) (q (a (a (a (a (a (a (a (a (a (a anE MQ) Fd) aEJ) TO) UR) ab5) IQ) Mo) aSk) Im)))) (l (o (q (a (a (a (a (a (a (a (a (a (a MQ tX) Et) Mo) ae9) OK) bVX) Fd) aEJ) Im) IQ)) (q (a (a (a (a (a (a (a (a (a (a bD0 (v 8)) (v 5)) (v 1)) adG) La) (m (-3) Kw)) (v 7)) aJr) LY) (v 6)))))) (_c 0x690d09b4f9f6d47cd495a6ce2b5a4d357397cfbf4ffce2f689f110b219841679cd21a3ee84da7cfb6a3e68f3a7d6d11ad36715ad269ab9cbe7dfa7fe7119c5f888590cc20b48e0290239ade569c56d1fa927df9de6b51a7eeb4f8af7288c57b8f8abd1f10c03e1dfc7c3662c0f08ac35bcad40dce2b68de04347eda3b5a8d6a73bce03f4fdd3ef15eeb362ace7c4379b0ee26c367a42901a51506b795a715b47ea49f7e779c07701ba7ef0079c47019f06c57f8f8ab89f13ea2310c86c3a6ac0f08ac069454346e63780610c2900423fe6db81610c2813fbdb51fb5a9ce2f808c57b68cc2106c10590709c2b503738ada2b68be01f5a8cef35253f73efd69f15eeb55621bf461dea7c39994e1b35231bda2fdb4e2b68ad493efcef3806d3875a7c57b9ca710d13e1dd8d872f5186cc48042d36b4ba7e6717ad06c89c1058a509c1308fba7d700b80a18c050362d1e6b7a3f684da7ce56a3e6a49c56b49a7e6779ad16b43b44e2884f1968f35bd1fb426cad47cd4938ad3f33bcd68b5a1d32f804c9a71442286cf28362d1e6b7a3f68fba13656a3e68f3a7d6d119c569f99de6b45ad0f005ad0688691180a0004fbc2204609084da7d69f3c00e12883058) (_6 (_2 aHC chH) (_q a0h a0i (Q1 (0<=2+s+4*zgg+zT))) (_q eMY beA chC) (_q agt (akB r5) (aAH r6)) (_2 (atk P) (aXD R)) (_q (a24 L) (om3 D) (aeu H)) (_q (bog I) (Q0 wl (0<=4+(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+z+8*zgg)) (eMZ wm)) (_q (bJs N) (a0g O) J) (_2 (cAX V) B) (_q (aCZ W) (azR S) (beB C)) (_q (chE wo) (chF i) (cAV wc)) (_q mb.1 (ap6 mb) ab.1) (_2 (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (Q0 t (0<=-1+zs))) (_q (Q0 y (aFH zM zC zd zF zg)) (Q0 T (aTO zJ zgg)) (Q0 wf (0<=(-1)*zg))) (_q aeI _T _T) (_q cAY _T _T)) (by decide+kernel)
   let wI:ℤ:=((2*zA+zaz+0-0-2*zM-zC)/2)
   let f:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
   let u:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
   let z:ℤ:=((1+u)/2)
   let K:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
   let wi:ℤ:=(max (2*zA+zaz+3*0) (K))
   let p:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
   let U:ℤ:=((1+p)/2)
   let c:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
   let d:ℤ:=(min (2*zzm+zT+8*zJ) (2*1+4*zgg+zT))
   let r:ℤ:=(max (0) (-d))
   let e:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
   let j:ℤ:=(min (e) (zM+zC+2*0-0))
   let n:ℤ:=(max (0) (-1+2*zA+zaz+j))
   let x:ℤ:=(min (n) (0+2*zd+zF+2*zyy))
   exact Qo (jYa zA zC zF zJ zK zL zM zT zaz zd wI U c e z zexc zg zgg f p d r j n x u K wi zpi zrp zs zw zy zyy zzm) (gOd (l (q (a (a (a cJJ afr) Mo) Vk))) (l (q (a (a (a (a (a (k 1) aaX) tX) afq) (v 1)) aag))) (l (q hqw)) (l (o axY (q hqx))) (l (q (a (a (a (a (a (a (a OH aac) Gu) adP) (v 6)) (v 1)) aaw) (v 8)))) (l (o awd (q (a (a (a (a (a (a d5H (v 2)) adr) IQ) Mo) aaX) tX)))) cHZ d2s (l (q (a (a KU bEt) au7))) (l (o (q (a (a Oa bEu) alS)) (q (a (a (a (a (a (a (a Oa a1w) ajU) aG2) Xy) arT) UR) Tx)))) b9b (l (o (q (a (a Ni aaw) (v 8))) cIz)) amG (l (o aFP (q (a (a (a (a (a (a (a (a MI aac) Gu) adr) IQ) Mo) Tx) aaw) (v 8))))) (l (q (a bqH Xa))) (l (q (a (a coa adP) aaT))) (l (q (a (a dbN ayQ) (v 7)))) (l (o (q (a (a (a Kw aFR) Fd) aEJ)) (q (a (a cHF axg) Fd)))) (l (o aDp (q (a OK MU)))) (l fea) (l feb) (l (q (a LY Ib))) (l (o (q (a Im MT)) (q (a (a Im IQ) Mo)))) apQ (l (q hpx)) (l (o jVCj (q hpy))) (l (q (a (a (a Nn TO) (v 2)) aBx))) (l (o (q (a Mr Kp)) (q (a (a (a Mr aac) Gu) aEI)))) at1 (l (q (a (a (a bq8 Sj) aaX) tX))) (l (q (a cJK au5))) aYH (l (q (a b9l LH))) aEF bEi arX avD aUe (l (o (q (a (a (a a71 adr) bq4) aoS)) (q (a (a (a (a (a (a (a a71 adr) afr) Mo) aaX) tX) ac6) aOv)))) (l (q (a (a (a (a (a (a (a (a (a (k 4) Dp) Gu) NW) aaw) (v 8)) (v 7)) aJr) Hk) bVF))) (l daH) (l (q (a bgc aOw))) aqp a1v (l (o aFU (q (a (a (a hqW (v 8)) TO) cIL)))) awJ (l (o aFU aGX)) (l (o fei hqE)) awe (l (o (q a1n) aWf)) (l (q (a (a (a (a (a NW (v 7)) aJr) Gq) aoU) Dp))) (l (q (a (a (a bxx O3) (v 0)) bVS))) (l (q (a (a (a b9j adr) aa7) Oe))) (l (q (a (a (a (a (a cJL d7j) (m 6 Me)) ac6) aOv) auE))) (l (q (a (a (a (a (a (a (a (a (a a72 cJV) deA) (m (-16) LQ)) (m 8 (v 0))) (m 16 Me)) bqz) ajJ) bxt) Ii))) (l (q (a (a (a (a (a (a dei a7Q) aG2) (m 6 Me)) ac6) aOv) auE))) (l (q (a (a (a (a (a (a d6V (m (-9) LQ)) dej) deC) aso) d6W) (m 3 Oe)))) (l (o (q (a (a (a Me Dp) NW) aFR)) (q (a (a (a d7k Dp) axg) SG)))) (l (o (q (a (a (a (k 1) abD) ahK) afw)) (q (a O3 La)))) (l (q (a (v 9) b9f))) (l (o (q bVV) (q (a (a (a (a (a (a (a (a (k 8) TO) cIL) aBx) aaw) (v 8)) afr) Mo) Nn)))) aoH ai7 au9 (l (q (a (a (a (a (a (a a70 am6) (m (-6) Me)) (v 7)) aMH) axk) Nm))) (l cmC) (l (q (a cJR azL))) (l (q (a cJW Mw))) (l bkB) cmM (l (o hqm hqn)) (l (o (q (a (a (a b9k MT) Im) Kp)) (q (a (a (a bld Ib) LY) KL)))) bbO (l cH8) (l (o hqX hqY)) (l (o (q (a ayS Me)) (q (a (a Rm axZ) OI)))) (l (o (q (a (a (a (a cHP aac) adP) (m 6 (v 3))) Mw)) (q (a (a (a (a aKO TO) adr) d7l) KG)))) aWl (l (o (q (a (a (a (a (a ae9 O3) bVS) Oe) afr) Mo)) (q (a (a (a (a (a (a Rm adG) LQ) bMP) Ri) afq) (v 1))))) (l (o (q (a hqZ adr)) (q (a (a hq7 Gu) adP)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) aaw) (v 8)) adF) aMH) Dp) NW) GE) IQ) Mo) abD) ayQ) aoU)) (q (a (a (a (a (a (a (a (a (a (a (a (a acp aaX) tX) ac6) aOv) (v 9)) Mb) Il) (v 6)) (v 1)) VZ) axg) atR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) a4A) aEJ) Oe) aFR) Mo) Et) O3) bk2) ayQ) IQ)) (q (a (a (a (a (a (a (a (a (a (a acp bgq) aJr) Ri) aFS) (v 1)) (v 5)) LQ) bxl) axg) (v 6))))) (l (o (q (a (a cog (v 6)) Dj)) (q (a (a (v 0) IQ) DM)))) (l (o (q (a (a (a b9k MT) aac) Gu)) (q (a (a (a bld Ib) TO) (v 2))))) (l (o (q (a (a (a (a (a (a bxg Dp) Gu) IQ) Mo) Me) ayQ)) (q (a (a (a (a (a (a ddR (v 9)) (v 2)) (v 6)) (v 1)) OI) axg)))) (l (o (q (a (a (a aIb Gu) (v 8)) Mo)) (q (a (a cJN tX) (v 1))))) (l (o (q (a (a (a (a (a (a (a b9k afr) Mo) DM) aac) Gu) Fd) Ly)) (q (a (a (a (a (a (a (a bld afq) (v 1)) Dj) TO) (v 2)) (v 7)) (v 4))))) a7D (l (o (q (a (a (a (a (a (a (a (a (a (a (a Et ac6) (v 4)) aFR) O3) bVS) aOv) Oe) IQ) Mo) Mb) MQ)) (q (a (a (a (a (a (a (a (a (a (a (a aME adF) Ly) aFS) LQ) bMP) aMH) Ri) (v 6)) (v 1)) NW) (v 0))))) (l (o (q (a (a (a (a (a (a (a (a (a (a acp aaX) tX) afq) (v 1)) (v 4)) aEJ) (v 9)) (v 2)) Il) axg)) (q (a (a (a (a (a (a (a (a (a (a (k 2) aaw) (v 8)) afr) Mo) Ly) aJr) Dp) Gu) GE) ayQ))))) (_c 0x3cd2c521b876d433224cf0738cd22748cd42f5b0e1d73f3f52132349cd8751069c979a58a47eb73a866d5bad764499e0ed59added61a83e7e79c669199f97290a920426c4c89c8559c6e91d9b0f0e9a87e3919cf6d699c66d43a85ed55b596c964925023c38e1c9e1cf214e7b5b3d237872e1c76b1d42b870e1bf86ed41f24a6101c515c361d22f42de1b738cdaaf6b5e1b324b040c58123b316d6c742ace3786bd43f6b4dacf86ac3c2862a88559c6e393ad8f0d3added67c3470cfadbe917a6de49400130a2a0619a4766c3adc685ba87e429cf6719b59691bb58e433e25904a00900d38b20e4e71b90a915c336a819cf6a13abf691bc32e9b7b250449468f011a18906c06d4a0035a510fd33f1cd8742dcc5b3c1c8542ce1936a8d43750ad07b6afcfcb4cfd43fc8f6647c4d6640bb271e53a31bed231b738b3134165e1d45e50ecfd33f1e18f361d0b7316c8542cd22b663d503862dac3488ce7b41edabf3f2f8b2f23e16ac8d45ab20786c791cf8deb36364da0d8a1dadae7e99b0eb71a16e62da43e915a84e917a166b4b90ce73db53749001e40a0c839143b3c1cfd330ce187316d23f860e17f42cd437844c0f1650b807949c05848fcfab85ed6df4fec421461e07e99c6e58a47eb759e0e42a46ed5d8e3f0bba86e7e7f3a32053d38d2336329971674b89990e9ad12c50ecf073f4fcd6a9cb148fd6e750cdabb1c7cacb48cd6b750dd07b3f2f65c80c8d64518991385803f24a0122b86783ad7e6c3adc685ba4367e9ad96449b52eccbc2e638fa85f0b79f9ec8d2936269cd8751395c33c1fcd2c521b5b9d4336add6bb224dab338cd2273f3d2333f2d9215240b4d8990387275b6ce37361c72347fd2fb4f1c8671c7c928124a100919149036a0d6944281e6b54e91d9b0e90fa5f70adadbeb61a0f67e5c2af0a986c68c2c0c333f1cd875b6da9f5b2c9bf48be14f852d3ef5adce33489ce7b6a8d42f851e1433f3d42b4cffe5c8ff2e34a44eb1cb6b9b0e90fadb6d4fc27e42a456a13ad9e91bc2769119f9f09ba4667e5ce3e409cd8de919da274520c86199f8e58a846b699c66917a1669139cf6b1590cf099a85699fdcb91f12006c79cb6b9f8e58a43ea11ada6391c25e915a84f0959cf70939546d4da83ea9002040a0c861998b6a11ada67d5a167091a44708ff24c246260a11c236030430142483901e5270162113570c0e0862280fc9280480d210f568c3f086268855c21708383a18c530c5b5b1d0af000318a44206b5f88610c4810ab6a4e0ff6a5e0fb6a3c9210383140b121f83dc130862308ffc1e6b6185e18c2f16bf0c41186241deb5dc1d6291c140ca238a0fb5268559f56d47c1ce4908618061f8e90dc1c6088630444fbd6b71042182418b706f88410c4f0c5b4fec420861307e3a4361d0430e8) (_6 (_4 (Q1 (0<=2*zA+zaz+(-2)*zM+(-1)*zC+(-2)*wI)) (Q1 (0<=1+(-2)*zA+(-1)*zaz+2*zM+zC+2*wI)) a6u (_2 aHC (Q1 (0<=u+(-2)*zd+(-1)*zF+(-2)*zg+zM+zC+2*zA+zaz)))) (_4 a0h (_2 a0i (Q1 (aaJ u z))) cZE (_2 cZF dMN)) (_4 cZG (Q1 (0<=p)) dMQ (_2 dMR beA)) (_4 (Q1 (0<=2+(-1)*d+4*zgg+zT)) (_2 (Q1 ((0<=d+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=-2+d+(-4)*zgg+(-1)*zT))) (Q1 (bjF r d))) cAU (_2 chD dMO)) (_4 cZH dMP cZI (_2 eMN eMO)) (_4 cZJ (_2 (akB r5) (aAH r6)) (atk P) (_2 (aXD R) (a24 L))) (_4 wj (_2 (om3 D) M) (aeu H) (_2 (bog I) (dMS wk))) (_4 (Q0 wl (0<=4+(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+z+8*zgg)) (_2 (cZK wu) (adX wv)) (bJs N) (_2 (a0g O) (Q0 ww ((0<=(-1)*zg\/0<=8+(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg))))) (_4 J (akq wa) (eMP wd) (_2 B (eMW we))) (_4 (eMU wx) (_2 (azR S) (beB C)) (chF i) (_2 (Q0 wF (0<=32*zK+(-12)*zL+(-5)*zF+(-16)*zs+8*zA+16*zrp+(-4)*zT+(-32)*zJ+4*zw+zexc)) (cAV wc))) (_4 (dMK wA) (dML wB) (Q0 wC ((0<=1+(-1)*zzm+(-4)*zJ+2*zgg\/0<=(-1)*zs+r))) (_2 (cAW ws) (Q0 Q ((0<=(-2)*zM+(-1)*zC\/0<=8+2*zd+16*zgg+2*zyy+2*zA+zaz+(-2)*zM+(-1)*zC+(-1)*x))))) (_4 mb.1 (_2 ab.1 (ap6 ab)) (Q0 no (ba4 zK zL zs zrp zT zJ zw zexc)) (_2 (Q0 t (0<=-1+zs)) (Q0 y (aFH zM zC zd zF zg)))) (_4 (Q0 T (aTO zJ zgg)) (Q0 wf (0<=-1+zg)) eMV (_2 _T _T)) (_4 aeI (_2 cAY _T) _T (_2 _T om8)) (_4 _T (_2 _T _T) _T (_2 _T _T)) (_4 _T (_2 _T _T) aeI (_2 _T _T))) (by decide+kernel)
theorem uBcX{zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zexc zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zth zw zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:amR za zh zo zy)
 (r8:adJ zth zo zg)
 (r9:(zm>=0))
 (wm:am4 zm zth)
 (wn:anX zm zi zk)
 (wO:aqz zl zm zth zi)
 (w1:(zy>=0))
 (wo:(zy<=1))
 (wp:(zF>=0))
 (wq:(zF<=1))
 (wr:(zzd>=0))
 (N:amS zo zd zF)
 (wl:adJ zQ zd zg1)
 (wP:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (wQ:atM zm zth zi za zR)
 (wR:ao6 zo zg za zR zth zm zQ)
 (W:anT zpi za zi zm ze zh)
 (ws:ao5 zpi zT)
 (wt:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (wu:(zg>=0))
 (wv:(zg1>=0))
 (O:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (xc:((zl%2)=zF))
 (xd:(zs>=0))
 (ww:av7 zT zk zi)
 (w2:aDf zpi ze zR)
 (xe:aCb zo zg za zR zth zm ze zi zQ)
 (w3:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (wx:(zyy>=0))
 (xf:anV zg zyy)
 (i:aro zX zk zH za zR)
 (R:asF zY zo zg zl za zR)
 (F:ao8 zU zo zg zT za zR)
 (wa:aqY zZz zo zg zyy za zR)
 (wd:apO zX zY)
 (wb:apY zU zZz zY)
 (wy:(zexc>=0))
 (xm:(((ze=1)/\(zi=0)/\(zH=0)/\(za>0))->(zexc>=1)))
 (wS:anV zg1 zzd)
 (wz:(zd<=zP))
 (wA:((zP+zd)>=0))
 (xn:(((zP+zd)%2)=0))
 (xg:aRW zg zi zR zth zm zh zP)
 (w4:a3J zd zg zg1 zP)
 (wB:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))
 (xo:(((zR-zT)%8)=0))
 (xh:(((zR-zT)%2)=0))
 (wC:((-((zX+zU)%2))<=zw))
 (wD:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (xi:((((-(zY%2))-zX)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (wT:b6N zk zl zs zd zo zi zP zR zH zw)
 (wU:(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-(za%2))+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0))
 (wV:((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*(za%2)))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0))
 (wW:(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-(za%2))+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0))
 (wE:(((((((((((((8*zk)-(3*zl))-(8*zs))+(2*za))+(2*zd))+(1*zo))-(2*(za%2)))+(28*zi))+(4*zP))-(2*zR))+(2*zw))+(2*zexc))>=0))
 (w5:(((((((((((((((16*zk)-(6*zl))-(16*zs))+(4*za))+(6*zd))+(1*zo))-(4*(za%2)))+(57*zi))-(1*zb))+(8*zP))-(4*zR))+(1*zH))+(4*zw))+(1*zexc))>=0))
 (wF:(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*(za%2)))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0))
 (wX:(((((((((((((16*zk)-(5*zl))-(18*zs))+(5*za))+(6*zd))+(1*zo))-(5*(za%2)))+(55*zi))+(8*zP))-(6*zR))+(11*zH))+(6*zw))>=0))
 (wG:aOf zP zd zg zzd zg1 zyy)
 (wH:bC2 zzd zR zg1 zT zs)
 (xj:((zg1%2)=0))
 (xk:((zzd%2)=0))
 (w6:asE ze za zh zo zyy zg)
 (w7:aGN ze zo zd zzd zg1)
 (xp:bpg za zh zo zyy zd zzd zP)
 (we:(zs=(max 0 (-zoPhi2))))
 (xl:aTJ zzd zR zg1 zT zoPhi2)
 (wI:bvS zl zo zzd zyy zT zP zd zoPhi2)
 (wY:aVK zl zo zg1 zzd zg zyy zR zP zd zoPhi2)
 (xq:((((zoPhi2-zT)-zzd)%2)=0))
 (wZ:((zd+(2*zzd))>=(-zi)))
 (V:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))
 :0<=((((((((((((0+(2*zk))+((-1)*zl))+((-2)*zs))+(1*zd))+(1*zo))+(9*zi))+(3*zP))+((-2)*zR))+(2*zH))+(1*zT))+(2*zw))+(1*zexc)):=by
 by_contra! no
 by_cases xb:ze=0/\zi=0/\zb=0/\zH=0
 ·let zaz:ℤ:=za%2
  let zM:ℤ:=zm/2
  let zC:ℤ:=zm%2
  let zA:ℤ:=za/2
  let zK:ℤ:=zk/2
  let zL:ℤ:=zl/2
  let zrp:ℤ:=(zP+zd)/2
  let zJ:ℤ:=(zR-zT)/8
  let zgg:ℤ:=zg1/4
  let zpf:ℤ:=zg1/2%2
  let zzm:ℤ:=zzd/2
  let zph:ℤ:=(zoPhi2-zT-zzd)/2
  have T:(za%2)=zaz:=Q3
  have wk:((zm+1)/2)=(zM+zC):=Q3
  have xr:(zg1%4)=(2*zpf):=Q2 xj
  have wL:zX=(zK+2*zH-za-2*zR):=Q2 i
  have wM:zY=(zd+zg-zL-za-2*zR):=by clear*-R N xc;omega
  have w9:zU=(zth+zT-za-2*zR):=by clear*-F r8;omega
  have w0:zZz=(zo+zg+zyy-za-zR):=Q2 wa
  have xa:zQ=(zd+2*zg1):=Q2 wl
  have wN:zh=(2*zo+zy-za):=Q2 r7
  have U:zth=(zo+2*zg):=Q2 r8
  have d:zo=(2*zd+zF):=Q2 N
  have t:zk=(2*zK):=Q2 i
  have e:za=(2*zA+zaz):=Q3
  have r:zl=(2*zL+zF):=Q2 xc
  have h:zP=(2*zrp-zd):=Q2 xn
  have g:zR=(zT+8*zJ):=Q2 xo
  have w:zg1=(2*zpf+4*zgg):=Q2 xj
  have x:zzd=(2*zzm):=Q2 xk
  have wj:zoPhi2=(zT+2*zzm+2*zph):=by clear*-xk xq;omega
  have G:zm=(2*zM+zC):=Q3
  exact lsm (zA:=zA) (zC:=zC) (zF:=zF) (zH:=zH) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zb:=zb) (zd:=zd) (ze:=ze) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zi:=zi) (zpf:=zpf) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) st (Q3) (Q3) (Q3)
   (by have u:=r5;rw[e] at u;exact u)
   (by have u:=r6;rw[wN,d,e] at u;exact u)
   (by have u:=r9;rw[G] at u;exact u)
   (by have u:=wm;unfold am4 at u;rw[U,d,G] at u;exact u)
   (by have u:=wn;unfold anX at u;rw[wk,t] at u;exact u)
   (by have u:=wO;unfold aqz at u;rw[U,d,r,G] at u;exact u)
   w1
   wo
   wp
   wq
   (by have u:=wr;rw[x] at u;exact u)
   (by have u:=wP;rw[wk,U,d,e,g,G] at u;exact u)
   (by have u:=wQ;unfold atM at u;rw[wk,U,d,e,g,G] at u;exact u)
   (by have u:=wR;unfold ao6 at u;rw[wk,xa,U,d,e,g,w] at u;exact u)
   (by have u:=W;unfold anT at u;rw[wN,d,e,G] at u;exact u)
   ws
   (by have u:=wt;rw[g,w,x] at u;exact u)
   wu
   (by have u:=wv;rw[w] at u;exact u)
   (by have u:=ww;unfold av7 at u;rw[t] at u;exact u)
   (by have u:=w3;rw[xa,e,w,G] at u;exact u)
   wx
   xf
   (by have u:=wd;unfold apO at u;rw[wL,wM,e,g] at u;exact u)
   (by have u:=wb;unfold apY at u;rw[wM,w9,w0,U,d,e,g] at u;exact u)
   wy
   (by have u:=wS;unfold anV at u;rw[w,x] at u;exact u)
   (by have u:=wz;rw[h] at u;exact u)
   (by have u:=wA;rw[h] at u;exact u)
   (by have u:=xg;unfold aRW at u;rw[wk,wN,U,d,e,h,g] at u;exact u)
   (by have u:=w4;unfold a3J at u;rw[h,w] at u;exact u)
   (by have u:=wB;rw[T,d,t,e,r,h] at u;exact u)
   (by have u:=wC;rw[wL,w9,U,d,e,g] at u;exact u)
   (by have u:=wD;rw[wL,wM,w0,d,e,g] at u;exact u)
   (by have u:=xi;rw[wL,wM,w0,d,e,g] at u;exact u)
   (by have u:=wT;unfold b6N at u;rw[d,t,r,h,g] at u;exact u)
   (by have u:=wU;rw[T,t,e,r,h,g] at u;exact u)
   (by have u:=wV;rw[T,d,t,e,r,h,g] at u;exact u)
   (by have u:=wW;rw[T,d,t,e,r,h] at u;exact u)
   (by have u:=wE;rw[T,d,t,e,r,h,g] at u;exact u)
   (by have u:=w5;rw[T,d,t,e,r,h,g] at u;exact u)
   (by have u:=wF;rw[T,d,t,e,r,h,g] at u;exact u)
   (by have u:=wX;rw[T,d,t,e,r,h,g] at u;exact u)
   (by have u:=wG;unfold aOf at u;rw[h,w,x] at u;exact u)
   (by have u:=wH;unfold bC2 at u;rw[g,w,x] at u;exact u)
   (by have u:=w6;unfold asE at u;rw[wN,d,e] at u;exact u)
   (by have u:=w7;unfold aGN at u;rw[d,w,x] at u;exact u)
   (by have u:=we;rw[wj] at u;exact u)
   (by have u:=xl;unfold aTJ at u;rw[g,w,x,wj] at u;exact u)
   (by have u:=wI;unfold bvS at u;rw[d,r,h,x,wj] at u;exact u)
   (by have u:=wY;unfold aVK at u;rw[d,r,h,g,w,x,wj] at u;exact u)
   (by have u:=wZ;rw[x] at u;exact u)
   (by have u:=V;rw[wk,d,e,w,x,G] at u;exact u)
   (by have u:=no;rw[d,t,r,h,g] at u;exact u)
   xb
 unfold uev at st
 rcases st with hh|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·exact xb hh
 ·let wJ:ℤ:=((za+1-0-zm)/2)
  let f:ℤ:=((1+zm)/2)
  let P:ℤ:=(max (0) (2*zm-zth))
  let Q:ℤ:=(min (f) (zth-zm))
  let H:ℤ:=(max (0) (zth-f-za))
  let wc:ℤ:=((1+H)/2)
  let y:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let z:ℤ:=(max (za+3*0) (y))
  let M:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let wK:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let J:ℤ:=(if 0<zg then 1 else 0)
  let D:ℤ:=(if 0<zg1 then 1 else 0)
  let E:ℤ:=(max (0) (zth-f-za-1+0))
  let I:ℤ:=((1+E)/2)
  let wi:ℤ:=(min (zg) (zg1))
  let c:ℤ:=((za)/2)
  let A:ℤ:=((zX+zU)/2)
  let B:ℤ:=((zX)/2)
  let C:ℤ:=((zg-zyy)/2)
  let wg:ℤ:=((zY)/2)
  let K:ℤ:=(min (zzd+zR) (zg1+zT))
  let S:ℤ:=(max (0) (-K))
  let L:ℤ:=(max (0) (-zoPhi2))
  let j:ℤ:=((1+za+3*1-3*0)/2)
  let n:ℤ:=(min (j) (f+2*1-0))
  let p:ℤ:=(max (0) (-1+za+n))
  let s:ℤ:=(min (p) (1+zo+2*zyy))
  exact ma5 (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=wJ) (x12:=f) (x13:=I) (x14:=c) (x15:=A) (x16:=B) (x17:=C) (x18:=wg) (x19:=j) (x20:=wc) (x21:=zexc) (x22:=zg) (x23:=zg1) (x24:=zh) (x25:=zk) (x26:=zl) (x27:=zm) (x28:=J) (x29:=D) (x30:=E) (x31:=wi) (x32:=P) (x33:=K) (x34:=S) (x35:=L) (x36:=n) (x37:=p) (x38:=s) (x39:=Q) (x40:=H) (x41:=y) (x42:=z) (x43:=M) (x44:=wK) (x45:=zo) (x46:=zoPhi2) (x47:=zpi) (x48:=zs) (x49:=zth) (x50:=zw) (x51:=zy) (x52:=zyy) (x53:=zzd)
   bR5
   aiL
   om5
   akP
   alH
   af9
   apC
   aoI
   alX
   aja
   air
   aeB
   aeC
   awN
   ayV
   aua
   aB0
   aBa
   aub
   aCW
   atf
   ajK
   aGv
   aGw
   at8
   amg
   alr
   amg
   alr
   boc
   a0c
   a0d
   aHB
   aPw
   aFi
   Vu
   ava
   Vu
   Qh
   aq3
   agt
   Qh
   cAG
   cAH
   cAI
   (Q3)
   cAJ
   cZr
   bSb
   bBI
   a6t
   b4u
   b4v
   b4w
   cAO
   b4x
   (Q3)
   b4y
   dMF
   dMG
   b4z
   b4A
   (cAx r4)
   r5
   (aii r6)
   (aiY r7)
   (om7 r7)
   (om4 r8)
   (Qp r8)
   r9
   (adl wm)
   (ajl wn)
   (ano wO)
   w1
   (om3 wo)
   wp
   (aeu wq)
   wr
   (om9 N)
   (afi N)
   (om4 wl)
   (Qp wl)
   (aqC wP)
   (azN wQ)
   (aeD wR)
   (bBB W)
   (auF W)
   (adX ws)
   (ajL wt)
   wu
   wv
   (aGy O)
   (aB1 O)
   (auc O)
   (aBc O)
   xd
   (aru ww)
   (arY w2)
   (a0e xe)
   (aRz w3)
   wx
   (akq xf)
   (Q2 i)
   (Q2 i)
   (agE R)
   (ahN R)
   (afj F)
   (aga F)
   (aeY wa)
   (ath wa)
   (apg wd)
   (apS wd)
   (amU wd)
   (amu wb)
   (a2R wb)
   (aiD wb)
   wy
   (Q2 xm)
   (akq wS)
   (aB2 wz)
   (azQ wA)
   (aGA w4)
   (bak wB)
   (ax3 wC)
   (aFj wD)
   (dMx xi)
   (Q2 wT)
   (buG wU)
   (Q2 wV)
   (boe wW)
   (Q2 wE)
   (Q2 w5)
   (Q2 wF)
   (Q2 wX)
   (aB3 wG)
   (bBJ wG)
   (eMz wH)
   (dMq wH)
   (eMc wH)
   (Q2 wH)
   (cZt w6)
   (eMD w6)
   (cAK w7)
   (Q2 xp)
   (bof we)
   (a2Y we)
   (dMA wI)
   (dMr wI)
   (cAL wY)
   (bSf wZ)
   (chy V)
   (Q2 no)
   om6
   chz
   (Q3)
   bBG
   eLZ
   bJb
   aKc
   ati
   a2W
   eMB
   (Q3)
   eL3
   ati
   eM0
   aGz
   baj
   (Q3)
   bJk
   cht
   cht
   (Q3)
   cZD
   aNO
   a2W
   a2W
   aeI
   cAC
   aeI
   bBE
   (Q3)
   bBC
   (Q3)
   (Q3)
   (Q3)
   om8
   (Q3)
   (Q3)
   aNO
   bBE
   (Q3)
   (Q3)
   dMf
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   bBF
   eM1
   bBF
   eLS
   (Q3)
   bR6
   cZd
   cAv
   a6s
   a2W
   (Q3)
   dMV
   dMW
   cZm
   bBF
   b4r
   cY9
   b4r
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   cZd
   bBE
   (Q3)
   (Q3)
   a2V
   dMX
   (Q3)
   chr
   bBF
   (Q3)
   a2W
   eM2
   cAB
   cAC
   (Q3)
   cZD
   eM3
   cZN
   (Q3)
   cZN
   (Q3)
   (Q3)
   (Q3)
   eL9
   (Q3)
   (Q3)
   (Q3)
   chn
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   bJg
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   (Q3)
   cAA
   (Q3)
   (Q3)
   (Q3)
   eMa
   (Q3)
   (Q3)
   (Q3)
   cZO
   (Q3)
   (Q3)
   eM4
   eM4
   (Q3)
   (Q3)
   cZb
   cZb
   cZe
   (Q3)
   cAB
   cZa
   aLY
   (Q3)
   (Q3)
   (Q3)
   aVu
   (Q3)
   aAG
   aVu
   (Q3)
   (Q3)
   (Q3)
   chs
   eMb
   dMI
   aeI
   aGz
   cZm
   (Q3)
   eM5
   (Q3)
   bR6
   cht
   bBF
   dMY
   bBF
   (Q3)
 ·let f:ℤ:=((1+zm)/2)
  let y:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let z:ℤ:=(max (za+3*0) (y))
  let M:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let c:ℤ:=((za)/2)
  let A:ℤ:=((zX+zU)/2)
  let B:ℤ:=((zX)/2)
  let C:ℤ:=((zg-zyy)/2)
  let j:ℤ:=((1+za+3*1-3*0)/2)
  let n:ℤ:=(min (j) (f+2*1-0))
  let p:ℤ:=(max (0) (-1+za+n))
  let s:ℤ:=(min (p) (1+zo+2*zyy))
  exact Qo (jYh zF zP zR zT zU zX zY zZz za zd f c A B C j zexc zg zg1 zh zk zl zm n p s y z M zo zpi zs zth zw zy zyy zzd) (kkb (l fdB) cnU (l (q (a a1o aQG))) (l (q (a (a (a KU af7) tX) MB))) (l (o (q (a aSe aSl)) (q (a (a (a Oa ai6) (v 8)) MI)))) b9b (l (o (q (a Ni (v 8))) cIz)) (l hrE) (l (o (q (a (a PZ abR) Gu)) fdC)) bwX (l (q (a (a bbB Ly) aaT))) jVWv (l (q (a (a KG abW) adb))) (l (q (a d7A ac2))) (l (q (a (a (k 4) (v 8)) acS))) (l (q (a (a acp tX) ab5))) (l (q (a Kp Ii))) (l (q (a bqM Dj))) (l (o (q (a KL Nm)) (q (a bVb DM)))) (l (q (a (a a7R tX) Kp))) (l (q (a (a cH7 Me) aId))) (l (o (q dch) (q (a (a bMs OI) aSm)))) ai7 amG (l (q fdD)) (l fdE) ate (l (q d7B)) bEk deI agT ann aV5 d21 (l hkg) (l (q (a LQ Ni))) (l (q dcC)) d6u (l (o aDo (q ddW))) aqp an7 (l (q (a (v 3) Kw))) aKU (l (q feJ)) (l (q feK)) (l (q feL)) (l (q feM)) (l (q feN)) (l (q (a (a (a (a (a Fd Me) KG) aaZ) tX) Gu))) aGY aAB au8 (l (o axY bkU)) (l fd3) (l (q d5M)) (l (q (a (a (a (a (a (a ddk aWd) axk) (m 11 (v 9))) bxl) aah) ah2))) (l (q (a (a cnW aa7) Rc))) (l (o (q (a (a (a (v 5) acT) (v 6)) Rc)) (q (a (a (a d48 abW) adb) Rc)))) (l (q (a (a (a (a (a (a (a (a (m 12 Kw) aWd) (m (-10) Oe)) ap5) aah) alS) UR) (v 3)) aBx))) (l (q (a (a (a (a (a (a (a (a (a blf bq0) (m (-8) Oe)) TO) Me) aFM) alS) UR) aBx) adr))) (l (q (a (a (a (a (a (a (a (a (k 2) (m 5 Kw)) bq0) (m (-6) Oe)) bVS) bqA) aJy) anC) bEa))) (l (o (q (a d6O a4o)) (q (a d6P aSm)))) (l (q (a (v 9) aJv))) (l (o aEA (q (a (a (a (a (a (a (k 1) TO) aMC) aId) (v 8)) LY) US)))) (l (q (a (a (a (a (a (a (a (a (a (a acp agC) La) auE) Dp) OI) aEG) TY) IK) aEI) NW))) a7O aV1 aQx aSf bw0 b8H (l d3s) (l (o (q (a (k 3) Tx)) (q (a ahM Sj)))) (l (o (q (a (k 5) PZ)) (q (a an5 OG)))) (l (o (q (a (k 29) Oa)) (q (a bqI KU)))) (l (o (q (a (k 3) Fd)) (q (a ahM (v 7))))) (l (o (q d5T) (q d5U))) (l (o (q (a (k 7) Ri)) (q (a amf Oe)))) (l (o (q (a (k 40) Ni)) (q (a cmU Lr)))) (l hlu) (l (o (q (a (k 5) Tx)) (q (a an5 Sj)))) (l feO) (l d2L) (l (o (q d1u) (q (a bqR Xa)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a dbk aIa) aeU) IQ) tX) (v 9)) DM) KG) LH) Kw) OK) ai6) Me) Ri) Rc) aaZ)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a dbm aCk) abS) (v 6)) (v 8)) Dp) Dj) Mw) Nj) MU) La) af7) OI) Oe) SG) abW))))) (_c 0x4a1eefd516fc9471d2cfeb154d37048048d892886f56482f22455248028c42250f77ea8b7e4a38e967f591e669b931e48e091b14510deac905e44b02c8e0518844a6e3d0dff55777251c74b3facc07455c134dc9201239646c61d7aab264dc556448ffe090011c8c51081903907bff547471accf0f8f549b316c97f048048c0b48f4326d74b520ce556548b6ebcfeb5e1c95f5e4eb51549201a310823ed74f5d8c9e36eec6b38f495f23ce313376c91fb2382ca5d3e521bebbdaee67ddc7a741a946a4d98b6515b7666ed8a81c1c515004148411f6ba7b76e7f9ae8f1eaec64f1b776bc98b7e62da2ae0925404727153ab76e7f9ae8f1e9ad67ddaf2662da946603a2b153b766c95051c85671c542758c3fd55ddc747301d158f4ddf316dc1648132e3f647259c34080f564891ffc120023910a21032149f1d0c8bb1accfef1cfd2673c5d78f316d7836e7d78787a720533e3fd971e1a70f41c864dae9655ba1c6a45b75e499d6a2a9240246085410521009a8c81c83f0c9b6eadba76e8d773b86f520cc55248048c64db756dd3b746bb9dc37a9066c0b238246bd4d6b522d75f5dbd76b5d9ee1255c967454937705120123d447269ca4f9c7edc7a1be6b5a916bafaedebb5aece93592ae4b3aeae39fa4ce78baf1e7f3b73ea901d1e874a1c3d0640e4326d55158c937525d0e322455248040c0b48f4203d0e3158c8331549200a30fc326d55158c937525d0e322581647040c3dfc73185c60ea49a1aedafc6069319a6ea43b71608f83b246c61caa92167f7dc2dcd9bbe53db72686daf16789aa2a49a1aedcbf4b90011e406c6db2e313d21883d080f438c56320cd81647028c3f0c9b437c563455b9b3a0d4a35d4c747526cc5b704120023930a527c74322ecfef171e2ff435cf175e3d78b498cc5b6e5fa5c8008f265c7269ca4f8e867f9c5f669bb72717bb6de42392163599fdf70c5e62e3af16789a1ae933a4c792e40047848ec918a890c41e809a8fc19039024054020437905f5ab02c8e041886f20beb51549200835ea64dd6a3ff82400472214390640189d474b5d7fd9377ef9154cf0f3c4ec1376fe5c8048eae5c7114f8d8b4817103146411f686fc5df7cc5d7eca4d678b9bbe69ba90ed4af06a07b6c62e3d66c7cc8e7f36389cd8d90487a0e405c40d59471f9caa47c72bc3b706bb1941edc3b53173b6f6a8a9367f3c5c6db5a927968c816f4e3daba71c26701324b155242cddf154d77f5d4e2df8b6e2d78b4d7575e0c98f647088d8d282a042a3f01f12103dfb6ef1c9e1e86db70ea3f9e267f99fce933a4c71679bb7c90111e87748e0e48860480314720c81d0d48f3fbdb8322eda93c5cf0fb04fe7376f89f2050a31ec23a9b4638a46e5ac04cae9671f9caac908f161fb2d49e26a89a6f15f9bb71cf90291e573e38be7c6c6a406a8c807c42410825872b6ee787b6e6db7908e741a8fe7f99a6e789d826edf240647a48f191c6236356218aa91767f78e7e9339e2e6ef9a6ea43b52931c66c81b9b1f3237d971b1690e41e8042755d6fd9377ef9154cf0f3c4ec1376fe5c8048eae5c712cf8d8a4a755d6fd9377ef9154cf13545b6b376fe5c81b9b1c4b3e3628e55652eb6babdf27f59bbe2a98b8edb3aa286bdcb90091dd239c4d8d8c48640e4030080bf735acfbb520cc07436ce5326e51266c092382c62fdcd6b3eed483301d0db394c9b944998aa0900b18c07326d55436cfe75d1d15704400e4828720c8131151c53e0b043104) (_6 (_4 aiL om5 awN (_2 ayV aua)) (_4 aBa aub atf (_2 ajK Vu)) (_4 ava Qh aq3 (_2 agt b4u)) (_4 b4v (_2 b4w cAO) b4x (_2 b4y b4z)) (_4 b4A r5 (Q0 r6 (0<=zh)) (_2 (om7 r7) (Qp r8))) (_4 r9 (adl wm) (Q0 wn (ajH f zk)) (_2 (om3 wo) wp)) (_4 (aeu wq) wr (om9 N) (_2 (afi N) (Q0 W (acR zpi z)))) (_4 (Q0 W (XW zpi z)) (_2 (adX ws) (ajL wt)) wu (_2 wv (Q0 ww (0<=zT+zk)))) (_4 wx (agE R) (ahN R) (_2 (afj F) (aga F))) (_4 (aeY wa) (ath wa) (amu wb) (_2 (aiD wb) wy)) (_4 (akq wS) (aB2 wz) (azQ wA) (_2 (Q0 wB (bTT zk zl zs zd zo c zP)) (ax3 wC))) (_4 (aFj wD) (_2 (Q0 wU (c47 zk zl zs zd c zP zR zT zw)) (Q0 wE (0<=8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*c+4*zP+(-2)*zR+2*zw+2*zexc))) (Q0 wF (c5z zk zl zs zo c zP zR zw)) (_2 (aB3 wG) (Q0 wZ (0<=zd+2*zzd)))) (_4 (Q0 V (b6Q zm zd zg1 zyy za s)) (Q0 no (0<=-3+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc)) chz (_2 aGx at9)) (_4 a6s (_2 aeI bBG) aGz (_2 aNO _T)) (_4 _T aNO bJa (_2 a2W _T)) (_4 _T (_2 bBC aGz) bBC (_2 _T _T))) (by decide+kernel)
 ·let f:ℤ:=((1+zm)/2)
  let P:ℤ:=(max (0) (2*zm-zth))
  let Q:ℤ:=(min (f) (zth-zm))
  let H:ℤ:=(max (0) (zth-f-za))
  let wc:ℤ:=((1+H)/2)
  let y:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let z:ℤ:=(max (za+3*1) (y))
  let M:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let D:ℤ:=(if 0<zg1 then 1 else 0)
  let c:ℤ:=((za)/2)
  let A:ℤ:=((zX+zU)/2)
  let B:ℤ:=((zX)/2)
  let C:ℤ:=((zg-zyy)/2)
  let L:ℤ:=(max (0) (-zoPhi2))
  let j:ℤ:=((1+za+3*1-3*1)/2)
  let n:ℤ:=(min (j) (f+2*1-1))
  let p:ℤ:=(max (0) (-1+za+n))
  let s:ℤ:=(min (p) (1+zo+2*zyy))
  exact Qo (jYN zF zP zQ zR zT zU zX zY zZz za zd f c A B C j wc zexc zg zg1 zh zk zl zm D P L n p s Q H y z M zo zoPhi2 zpi zs zth zw zy zyy zzd) (kkg d4L avB (l (q (a (a KU ajz) aco))) (l (o aAC (q (a (a Oa ajV) afR)))) (l (q (a (a Ri aco) Nn))) (l (o (q (a Oe GR)) (q (a (a Oe afR) Mr)))) aEF (l (o aQE (q (a (a (a Tx aco) GR) Dp)))) (l (q (a bMq adV))) (l (q (a deJ a4s))) (l (q (a (a (a (a acs Rc) ajz) Dp) La))) (l (o (q (a (a (k 3) SG) aYA)) (q (a (a (a (a (k 2) SG) ajV) (v 9)) OK)))) d5r (l (o (q (a dco (v 9))) fc2)) (l (q (a (a aaZ Kw) (v 4)))) (l (o (q (a (a abW aj9) IK)) hog)) (l (o aFT bkT)) (l (o bVD awd)) (l fcG) cI9 jVVS cnN (l (q (a (a bqZ af6) ab5))) (l (q (a Lr Vz))) (l (o aEE (q (a Ni abE)))) (l (q (a a4B adP))) (l (q (a Dp adr))) (l (q (a PZ Mb))) (l (o (q (a OG NW)) (q (a a7S GR)))) aBA (l (q (a (a bkQ Dp) PZ))) (l (o aFQ (q (a (a b8R (v 9)) OG)))) (l (q (a (a cnT aaS) bbG))) (l (o fcF (q (a (a bqJ abR) b8N)))) aDr d2l (l (q (a (a cI5 aJv) aca))) (l (q (a (a aco abR) aeW))) (l (q (a daz aeX))) aq2 (l (q (a Nn bf6))) (l (q (a bVI Im))) (l (q (a bqM KU))) dax agT ann bbx (l (q (a (a aaS Vk) MQ))) (l (q (a (a abR aag) (v 0)))) cI6 (l (o (q (a (a aco Nn) GR)) (q (a (a (a dcq Nn) Dp) abS)))) (l hol) (l (q (a (a (a (a (a abR MI) (v 9)) (v 3)) KG) (v 2)))) (l (q (a acN VZ))) (l (q (a cmI anE))) (l (o bD9 (q d1A))) amG aqo cJc bVO (l fcT) (l (q (a aaW ag2))) (l dcM) bMh dcN dcO (l (q (a (a (a (a (a adF abR) aeW) KL) TO) ag2))) (l (q (a (a (a (a (a ac6 aaS) aeX) Kp) aac) ahK))) (l (q (a (a (a (a (a (v 5) abR) aeW) Ly) (v 9)) aeU))) (l (q (a (a (a (a (a (v 8) abR) MI) ajT) (v 9)) (v 3)))) bxr bqu bgr bbM an7 bk1 a7V (l (q (a (a (a (a (a (a (a (k 28) cnI) aMG) a1s) aWi) cnl) aaT) ah2))) (l (q (a cJd acr))) (l (o (q (a dc5 acr)) (q (a (a (a (a bEe MB) ajT) acS) acr)))) (l (q (a (a (a (a (a (a hnB bMC) DM) aJv) ah2) abS) aEy))) (l (q (a (a (a (a (a (a (a (a (a (k 130) dcS) dcT) d33) bxo) (m 24 aaS)) (m 34 GE)) aWe) bEf) (m 32 acr)))) (l (q (a (a (a (a (a (a (a aMA bk4) af4) b8K) aaS) aaT) ajU) aEy))) (l (q (a (a (a (a (a (a (a (a (a (a (k 28) b9q) a4z) (m (-8) abd)) aag) aaS) aJt) alS) abS) aEy) afQ))) (l (q (a (a (a (a (a (a (a (a (k 20) bk4) a4z) bMC) dbV) aYB) aJy) ahK) dbW))) (l (q (a (a (a (a (a (a (a (a (a (k 55) (m 16 Im)) (m (-5) KL)) (m (-18) abd)) bV1) aaS) (m 10 GE)) aSn) d7l) (m 6 acr)))) (l (o (q (a (a cI7 Vk) d1t)) (q (a (a aaS Vk) aT3)))) (l (q (a abd Ni))) (l (q (a adK Lr))) (l (o (q (a (a Vz aj9) IK)) (q (a (a Vz MU) Ly)))) (l (o (q (a (a (a d7v KL) aaS) a4r)) (q (a (a d7v b8N) aWh)))) (l (o (q (a (a (a (a axi KL) aaS) a4r) bbG)) (q (a (a (a (a axi adG) Mo) Dj) bbG)))) (l (o (q (a (a (a (a (a Kp abR) ajI) abS) Mo) Dj)) (q (a (a (a (a Kp abR) ajI) aeW) aWh)))) (l (o (q (a (a (a (a axi KL) aaS) agC) aeX)) (q (a (a (a (a axi abS) Mo) Dj) aeX)))) (l (o awc (q (a (a (a (a (a aag aT4) bbG) (v 9)) Nn) O3)))) (l (q (a (a (a (a (a (a (a (a (a (a aEB af7) KL) aWj) DM) abR) aEG) aeU) Ly) a7W) Nj))) (l cJ0) (l (o (q (a bDP KG)) (q (a Sj Mw)))) (l (o (q (a (a (a (a (a (a (a acs aco) MI) LY) IK) (v 1)) acr) ajk)) (q (a (a (a (a (a (a (a (k 1) afR) MB) Im) (v 3)) Mo) aiC) aj9)))) (l (o (q (a (a bw9 aiC) Hk)) (q (a (a (v 6) acr) Nw)))) (l (o (q (a (a (a (a (a (a (a d1S Im) adK) (v 1)) IK) acr) Nn) MU)) (q (a (a (a (a (a (a (a (a acp MI) LY) abd) Mo) (v 3)) aiC) Mr) Kw)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) Oa) Mr) afR) aaS) MB) (v 9)) IK) acr) adK) Im) Dj) ajU) Vz) af6)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a aka KU) Nn) aco) abR) MI) Dp) (v 3)) aiC) abd) LY) DM) aoS) abE) ajT)))) (l (o (q (a (a (a (a (a (a (a (a (v 6) Nw) aaS) MB) DM) ajT) Vz) agC) (v 1))) (q (a (a (a (a (a (a (a (a bw9 Hk) abR) MI) Dj) af6) abE) ajI) Mo))))) (_c 0x2540952382bb90d63d1af25fd9d1ea67e4edb97ecbaf2e725af9728d616ec983ac5c129ffc94d8b0e2ebaf26959a76747a5265fd8ee7c97f65cbc097325cac4930c5bf1b162c3dc5e46f32fed2a33cac773d972fe66cbcc9737365a2922380c895804741b104e40e53c8ce93373c76b43ce3c7305d4c7b85fde8e91e1a21ee2bd8eaccb59ab2fca9b32d1e71b16879c8a30a976797e84a4cc5f8efd7f3350c5d306318033e15d70f1b5e46f334ecbfb317d7f7529d10f70eef3666e4cbb2e5e34e328660ba13c0887498ed660b8bae8839728879e4ec990818c80aef7058f9c94997f7d12a75eece8ba53665fb7bb72d7cb947cfd9938a48b8253e5ea5362c38b1678f9a763a799aae8ee7c97c12e124c2ce161c58b373dc93757938ffa17f63b9f806ecbf3fd7972d67765adf46512922380289704a7d29b3f6e17fe40197f630afb6beba20e69d9e56a67afa7932b2fdeeacbd844e568cd944f483803225601190814e7ff8570b1678f9a763af9e5666fd2797b81e63fc25fd972d025034e39fcfd162cdcf72475f2feccd1854bb3cbce3f716cf2bb4ebcbf15ab2e4275e5ae4a2724630e7f4c69fae272d2e71d7ccd5f2d7e3317cf1b2fee3bb4a9dc4f3a2fe5cc9bcf939128cc03126400512e00d88c266c5b88e37ba5462d1af8ebd598fedf59ff6e2998bf1dbb896c998d2e9e51cfe69faf866c593865ffafb6bebb7d6bdfa96648d3b31fcc5f8ecce8b24cb114e5f80465dc4d94e869c9c8ac3e0f234c939ae3a4caa74a8cf2bb8bf5e83c6cbfb531d7f7443dc5724cac979128060c266c5938722e8f95c93c7d2a3317cc9f442d4a731fdc53713dc4b9cd99b65ccbc979138ca265d70f1b711d4c7d1f2972bf99a87497d90f16511c4c69faeb878daf3f297f6be5afc662fafee887df3e66b9732321e34e3305d131227706152ecf2fd1f2972bf99a87497d90f16518c0624c82615dee0b1e5ff93d678f97f7d12a7f7606565ff75596a8d564efd461e2d22e01c0ac13c088211797710cf333f528f124cd707dc54a9d5d3a3e846dcbf4e8ca3974e50ebfb7261890aee9478922c7ce574e8f533fee6dcbf6dab2e6f3e5adf4651bcfdd930858b8178058df391fe69fb8867eaf9ebf79a76747b79e943c75e6e79baaea1cf3b4e5fe4ab6c4e4c964624412a54d3f3f5287714d3b1d3d5d439e769cbfc9575519309380603404a41e7c2a5f92264cd8eae1c9ff65fdb87feeee35e5fb8ebc9c5143700392c8bd1c68ff09226bcf8eae1c9ff65fdb87feeee35e5fb8ebc9c5941826d695bf79c64f994677fa99694ba4de6a1943e2396ab5e5fd94bcbb32e51824650afa7275de33261cd4da3b7b78e4a7193e6519dfea65a20694ba1d62394d3b32fc7cb32edcb946529ca10d56e4cbc5664639a298dc171dbc8ff27dceff10a65a4df1d58c3cbf5af2ff575e5dacd94639f28693b32618b00c0285eae43ecca31bde41442e3a7282cc7f1d6d0eb3fdc5012c41024d4a6d69497d2651afde37997f6881a52e2235f4a8f964b97fe5cbc29421364f84d930e581912b008e8444a7cbd4a6d724ff1b194fe78f9a76747893f49946e1d92709c4296e7979fee28024c10c415129a5a1531cca370ac47cae4afde87ba96e74b9a86a53af9ebe3af561cde6cbff2e5e8cd97633656a4a092c1c01912b008c844108799af866c5994660bafbf197af6ebdf9ba5fffd22110b2fed1034a5dc238e8e4b565fd3465a9f4650bdd593fdf564c4d61f05e93ef1cfa4df1cd9946e15a96e74ba4f66a1b84e21c238e5f39197f01f2d5a6ca079c63179743ecf335c947892e0fb8b20afd620ca3442cc7f1d6ce9743ae469cbf79b2a4e6ca089c5e2959a528b1267295e651c82e0d88530c75b3a5d0ebfe7cbe49531281c700c059f90fb3ccd7250ee2a1ee3a7afd6651a21663f8eb674ba1d6bd3d33e5f64abe4f9310381a174214cca3212dc1b0e4ff714c4b18a2d801c9645e8d79b705d7b75e5e695e7e7295e651c8293d97f694ba4de6a1a1d742e5f04a8282270602f4c1721ac7a3334f23327d0ef684c7f1d4f276dcbff2e51b56bca117f6e4eac2dd930b5a6db939293d1d17e7704d4cf8e4ce8bb2a733495397e5b2f2d0251dd464e2d604e4ba01ca660e931dacc17168c49441cb93c9d932103190305c58b373dc93749523a0e3f327cc7f3a5fa7806ecbf6b3bb2d6fa328d45b328460eec9c6ac9a6d914917fe4f59e3e64fe8e8bf3a9971c7fbbc44e5fc5d596a09564e827c8dce8c3c72c8fb82208c102a3ee986138e2cd8b43fcf1f43dcf1b102d18ec662fb8164f3f26644c9098a92f1e926362ce9334fc7c310d297f71c3c706791af96bf1993f1bf92663c6182d0ff1f0cf2f1d9d0ef4a2cc9f31fe37b8ddd7d324ca0990c28ca26182d0ff1dbe37325f48838fcc9f1d8cb92fee931425f34a0286613182e87f9a7f2292d05ab80e62fb8067939262306310305af5e4018f867978838fc5a331fc7632e4ff724c460c60b9a7ebd790062127b441d0ef5f3cb5701cc5f700cf2724c42e1c517a6c5c6de879b7fe60bce184417f6dfd9a861ce4eb32fc89332eee232e7251b555940d58bd362e36b49bdbff305e70c220bfb6fecd430e7275997e4499977711973928daaaca06ac483f4d2d2b7ee37b993e87b9dffca3676f2cd4343cdbf349ddbef64bfa974509972608282dfa691dbc90dee64fa1ee77fa2068799d2ea55b7e69419d1e93bb7dfc97f85cbb52e5a14a119b2622b0142485c0c41802b0111a83305c5d78d6d7db5f5c917fe401d2264f98fe74b9e56be9f13dc32fea9fc32f4335e5592f6651e34650f58dd938f682026fc60b9a562d18ec65c9e4e4990818c81740e0211be743ecf33305d28f6f0c49334bffa44c9f904bfb350e02d997f73651ef4650dfd5938e48bc02c00e4b201220d01790c14a9e6660ba516555b8aa579badf1a97ed0a9863a9e9eacbf12e51e0d943da9c9d5a97930d5894d29458922c797febe3c6a71a7a95e747b42a61957f8e8cbf92e5a24a30a8c9d794e4c39624799af8660ba516523af7e6eb7c6a5f97fed0a9863a9e56acbe4956e5ca3934e4e9d6bc9872c3e01602520f0f233a4cdcf5e6c8ff3c7d4bf5c4cdd2293d97f6795ce2acbf228cb532e5193a7271a90dca54d3f305d287714d3b1d3e912fed0e79da72ff25587464ed5464c2920680310f352ece8b13c4e0ca3184f08c10a665190961c9fee29896294429b796a5b9a861c8c27fb8a6258e50c1693faf6e791b78e8778852adbdf49dc393c9dbdb8d0d12204c714ddf8ad693f9e4719f9b9e87791465a98fe9419ff662fb7a782e5f14e1279c70ad687f9b9ea59928cecb5440d4ab4a0cc5f6f7d2775ecf25cbec950e2be149ccfd49fe3372538b5e4745b7ae74ba20693ba1cfd94e5fb972ae7a32670a3249e92f369399e6660b90d66e79ba451883cacd676f6cc7f8cce7a7765f96a72ae66ca396f6e4fecbb7221cb0ad687f9b9e451a966249ff65ab7ae6a198bede9d25f249e6140b009106846064464e2b5af5f1919146214b3245a98ff18faf5694198be7fbb26224bb093cf38c01a7e60bb4a48b552acc7f4a0cc5f8c6d7a744be58c6200e17405e43052a69fa4e67e8eafc95d439e75197d92aea3e4c20ea5456b1d5f95225fda1cf3a8cbec95619f276a3e4c1d22300309213c2d0ddfc62e04043184) (_6 (_4 om5 (_2 akP alH) af9 (_2 aoI alX)) (_4 aja (_2 aeB aeC) om70 (_2 avE arv)) (_4 ayW (_2 arw atf) ajK (_2 amg alr)) (_4 Vu (_2 ava Vu) (_2 Qh agt) (_2 bBI a6t)) (_4 b4C (_2 b4D b4E) b4F (_2 b4G b4H)) (_4 dMC (_2 chA b4I) (_2 r5 (anG r6)) (_2 (om7 r7) (om4 r8))) (_4 (Qp r8) (_2 r9 (adl wm)) (aqD wn) (_2 (ayX wO) (om3 wo))) (_4 wp (_2 (aeu wq) wr) (_2 (om9 N) (afi N)) (_2 (Qp wl) (aBb wP))) (_4 (aGB wQ) (_2 (aeD wR) (arZ W)) (adX ws) (_2 (ajL wt) wu)) (_4 wv (_2 (auc O) (aBc O)) (_2 (aD4 ww) (arY w2)) (_2 (aKd w3) wx)) (_4 (Q0 i (aCa zX zk za zR)) (_2 (Q0 i (aOg zX zk za zR)) (agE R)) (ahN R) (_2 (afj F) (aeY wa))) (_4 (apg wd) (_2 (apS wd) (amU wd)) (_2 (aiD wb) wy) (_2 (aB2 wz) (azQ wA))) (_4 (Q0 wB (0<=28+6*zk+(-4)*zl+(-2)*zs+11*zd+(-4)*zo+2*c+3*zP)) (_2 (ax3 wC) (aFj wD)) (Q0 wT (eUI zk zl zs zd zo zP zR zw)) (_2 (Q0 wV (cDT zk zl zs zd zo c zP zR zw)) (Q0 wW (0<=18+5*zk+(-2)*zl+(-4)*zs+zo+2*c+2*zP+2*zw)))) (_4 (Q0 wE (0<=28+8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*c+4*zP+(-2)*zR+2*zw+2*zexc)) (_2 (Q0 wF (0<=20+5*zk+(-3)*zl+(-6)*zs+3*zo+8*c+6*zP+(-4)*zR+4*zw)) (Q0 wX (0<=55+16*zk+(-5)*zl+(-18)*zs+6*zd+zo+10*c+8*zP+(-6)*zR+6*zw))) (_2 (cAK w7) (bof we)) (_2 (a2Y we) (om192 xl))) (_4 (dMr wI) (_2 (eMq wI) (chx wY)) (cAL wY) (_2 (chB V) (Q0 no (0<=-10+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc)))) (_4 _T (_2 aNP _T) (_2 dMs _T) (_2 _T _T))) (by decide+kernel)
 ·let wJ:ℤ:=((za+1-1-zm)/2)
  let f:ℤ:=((1+zm)/2)
  let P:ℤ:=(max (0) (2*zm-zth))
  let Q:ℤ:=(min (f) (zth-zm))
  let H:ℤ:=(max (0) (zth-f-za))
  let wc:ℤ:=((1+H)/2)
  let y:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let z:ℤ:=(max (za+3*1) (y))
  let M:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let wK:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let J:ℤ:=(if 0<zg then 1 else 0)
  let D:ℤ:=(if 0<zg1 then 1 else 0)
  let E:ℤ:=(max (0) (zth-f-za-1+1))
  let I:ℤ:=((1+E)/2)
  let wh:ℤ:=(max (0) (zth-f-zh-1))
  let wf:ℤ:=((1+wh)/2)
  let wi:ℤ:=(min (zg) (zg1))
  let c:ℤ:=((za)/2)
  let w8:ℤ:=((zR-zT)/2)
  let A:ℤ:=((zX+zU)/2)
  let B:ℤ:=((zX)/2)
  let C:ℤ:=((zg-zyy)/2)
  let wg:ℤ:=((zY)/2)
  let K:ℤ:=(min (zzd+zR) (zg1+zT))
  let S:ℤ:=(max (0) (-K))
  let L:ℤ:=(max (0) (-zoPhi2))
  let j:ℤ:=((1+za+3*1-3*1)/2)
  let n:ℤ:=(min (j) (f+2*1-1))
  let p:ℤ:=(max (0) (-1+za+n))
  let s:ℤ:=(min (p) (1+zo+2*zyy))
  exact Qo (jYU zF zP zQ zR zT zU zX zY zZz za zd wJ f I wf c w8 A B C wg j wc zexc zg zg1 zh zk zl zm J D E wh wi P K S L n p s Q H y z M wK zo zoPhi2 zpi zs zth zw zy zyy zzd) (b 129 (gOh (l (q (a (a (v 9) OI) Xa))) (l (q (a (a aSh Me) aah))) (l fcj) (l (q (a OI aaT))) aKU (l (q (a (a aaZ atR) apA))) (l (q (a aes GE))) (l (q (a (a aes apA) OI))) (l (o (q (a aca Il)) (q (a (a aca aCl) Me)))) bMh (l (q (a (a (a af6 aCl) GE) (v 9)))) (l (q (a cHR af7))) (l (q (a ajT ai6))) (l (q (a (a acp ajk) bxl))) (l (q (a (a (a (a acs ajk) atR) Dp) KU))) (l (o (q (a (a (k 3) aj9) bk2)) (q (a (a (a (a (k 2) aj9) aoU) (v 9)) Oa)))) (l (q (a (a acp af8) Dp))) (l fdY) (l (o (q (a (a (k 3) ai8) (v 9))) fdZ)) (l (q (a (a akb apR) (v 3)))) (l (q (a (a akb OH) (v 4)))) (l (o (q (a (a anD aAE) IK)) (q (a (a anD US) Ly)))) (l (q (a (a alT arW) deK))) (l (q (a (a alT (v 0)) anE))) (l (o (q (a (a anm alV) d3g)) (q (a (a anm MQ) aoG)))) fco (l (o awd (q bDY))) (l (o bkT aDo)) aEF (l (q (a (a (a Sj aCl) GE) (v 9)))) (l (q (a bMq acT))) (l (q (a Tx abO))) awJ (l (q (a (a (a aYG aCl) GE) KU))) (l (q (a aYG adb))) (l (q (a SG ac2))) (l (q (a abD Mr))) (l fd4) dcY dcZ (l (q (a aFV adP))) (l (q (a (a bV0 (v 4)) adr))) (l (q d4W)) (l (q (a cnH afw))) (l (q (a (v 6) aeA))) d4U (l (q (a (a Mr apB) aeW))) (l (q (a (a bgk alU) aeX))) (l (q (a (v 7) agC))) (l (q (a aKS ajI))) (l (q (a (a abR apR) (v 3)))) (l (q (a (a abR OH) (v 4)))) (l (o (q (a (a aaS aAE) IK)) (q (a (a aaS US) Ly)))) aMF (l (q (a Vz aaS))) (l (o aYy (q (a abE abR)))) a7F (l (q (a aaW arV))) (l (q (a a4B agr))) (l (q (a Dp alG))) (l (q (a adK La))) (l (q (a cI8 GE))) (l (o (q (a abd OK)) (q (a (a Rm abd) Il)))) bwY (l (q (a (a bVJ Dp) adK))) (l (o bDZ (q (a (a (a Rm afR) (v 9)) abd)))) (l (q (a aiC aco))) (l (q (a (a (a (k 1) aiC) afh) bkZ))) (l (o (q (a acr afR)) (q (a (a d2j ai9) bq2)))) aDr (l (q a1o)) (l (q (a (a (a (v 9) KU) bbI) aT2))) (l (q (a (a (a Dp Oa) bgm) aCm))) (l (q (a d29 ajz))) (l (q (a db9 ajV))) aBA (l (q (a OI bMG))) (l (q (a (a (k 2) aa7) Lr))) (l (q (a cIW aaZ))) dca (l fb5) agT ann dcb (l hrF) (l hrG) (l (q (a cJe arS))) (l (q (a bxq atd))) (l (o (q (a (a apA OI) Il)) (q (a (a (a (a Rm apA) OI) Dp) abS)))) (l (q (a (a (a (k 1) aes) (v 9)) aeU))) (l (q (a (a hrH Im) (v 2)))) (l (q (a alV ai8))) (l fdO) (l (q (a d3b anE))) (l hqd) aq2 ape (l (q (a aCm O3))) (l (q (a aT2 LQ))) (l (q (a (v 0) Ri))) (l fbp) dcc (l (q (a b8W Lr))) (l (q (a alV ag2))) (l (q (a (a hrH Ib) (v 2)))) cIG (l (q (a (a (a afq Ni) TO) ag2))) (l (q (a (a (a afr Lr) aac) ahK))) (l (q (a (a (a (a (a adF ai9) ajz) OG) TO) ag2))) (l (q (a (a (a (a (a ac6 afh) ajV) PZ) aac) ahK))) (l (q (a (a (a (a (a (v 5) ai9) ajz) Ly) (v 9)) aeU))) (l (q (a (a (a (a (a Et afh) ajV) (v 4)) Dp) abS))) (l (q (a (a (a (a (a (v 8) ai9) Nn) apB) (v 9)) (v 3)))) (l (q (a (a (a (a (a tX afh) Mr) alU) Dp) IK))) bbM apQ (l (o awd (q aAE))) bk1 a7V (l (q (a (a (a bgk (v 3)) Hk) (v 1)))) (l (q (a (a DM aFR) (v 1)))) (l (q (a (a (a (a (a hmy cII) aWi) bVk) ab5) ah2))) (l (q (a aFV adP))) (l (q (a aKW adr))) (l (q (a d4W aih))) (l (o (q (a (a (a (v 6) aeA) (v 7)) aih)) (q (a (a (a (a bEe Mr) apB) aeW) aih)))) (l (q (a (a (a (a (a (a hmz cIK) DM) bgm) ah2) abS) aWg))) (l (q (a (a (a (a (a (a (a jVsp (m (-10) akc)) aH9) ab5) alS) abS) (v 4)) aWg))) (l (q (a (a (a (a (a (a (a jVsq (m (-43) akc)) bxo) (m 24 afh)) (m 34 Ii)) aWe) bEf) (m 32 aih))))) (b 193 (b 161 (b 145 (b 137 (b 133 (b 131 (b 130 (l (q (a (a (a (a (a (a (a aCh dcu) an6) (m (-4) akc)) afh) ab5) ajU) aWg))) (l (q (a (a (a (a (a (a (a (a (a (a (k 28) cJ1) bxp) (m (-8) akc)) aag) afh) aGZ) alS) abS) aWg) ahL)))) (b 132 (l (q (a (a (a (a (a (a (a (a (a (a (k 56) (m 16 Lr)) d62) (m (-16) akc)) bV1) afh) a1u) aSn) ahK) b8P) KL))) (l (q (a (a (a (a (a (a (a (a (k 19) dcu) bxp) cIK) (m 3 afh)) a1u) aJy) ahK) b8P))))) (b 135 (b 134 (l (q (a (a (a (a (a (a (a (a (a (k 55) (m 16 Lr)) (m (-5) OG)) (m (-18) akc)) bV1) afh) (m 10 Ii)) aSn) d7l) (m 6 aih)))) (l (o (q (a (a bk5 ajz) bxk)) (q (a (a bk5 arS) bq2))))) (b 136 (l (q (a akc acN))) (l (q (a aqB aaW)))))) (b 141 (b 139 (b 138 (l (q (a bVu bgn))) (l (o aFQ (q (a (a (a (a (a aag bqO) bkZ) (v 9)) OI) aiC))))) (b 140 (l (q (a (a (a (a (a (a (a (a (a (a aEB aqA) OG) cJC) DM) ai9) aEG) aeU) Ly) bVU) Kp))) axh)) (b 143 (b 142 (l hjh) (l d2T)) (b 144 (l hiT) (l dci))))) (b 153 (b 149 (b 147 (b 146 aQD bVQ) (b 148 (l (o (q (a au6 Mw)) (q (a (k 6) KG)))) (l d3r))) (b 151 (b 150 bgv aSd) (b 152 (l (o (q (a IQ afQ)) (q (a aWc aeA)))) bxn))) (b 157 (b 155 (b 154 bqG (l cJg)) (b 156 (l faX) b8h)) (b 159 (b 158 (l (o (q cJ2) (q cJ3))) bxe) (b 160 bqE (l (o (q (a (a Nn alU) aeX)) (q (a (a bk3 apB) aeW))))))))) (b 177 (b 169 (b 165 (b 163 (b 162 feP (l d7z)) (b 164 (l d3V) (l d52))) (b 167 (b 166 (l d7C) (l (o (q (a aka Mw)) (q (a (k 4) KG))))) (b 168 cm5 (l (o (q d5E) (q d5D)))))) (b 173 (b 171 (b 170 (l daQ) (l (o (q (a aka GR)) (q (a (k 4) Gq))))) (b 172 (l fdV) (l d7D))) (b 175 (b 174 (l d2K) (l d2U)) (b 176 (l hjn) (l d3Q))))) (b 185 (b 181 (b 179 (b 178 (l hlQ) (l jVpr)) (b 180 (l fbb) (l (o (q (a amf GR)) (q (a (k 7) Gq)))))) (b 183 (b 182 (l (o (q (a (k 4) US)) (q (a aka OH)))) (l jVwS)) (b 184 (l (o (q (a aKQ PZ)) (q (a aKR OG)))) (l jVwQ)))) (b 189 (b 187 (b 186 bkW (l hpA)) (b 188 (l (o (q (a (k 5) abD)) (q (a an5 VZ)))) (l (o (q (a aJu acN)) (q (a aYt aaW)))))) (b 191 (b 190 (l (o (q (a (k 9) Gu)) (q (a aEB (v 2))))) (l (o (q (a aMA Nn)) (q (a aV3 Mr))))) (b 192 (l (o (q (a (k 16) acN)) (q (a a1k aaW)))) (l (o (q (a aKQ Gu)) (q (a aKR (v 2))))))))))) (b 225 (b 209 (b 201 (b 197 (b 195 (b 194 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) (v 1)) (m (-5) (v 3))) (v 4)) IQ) Fd) aac) Dj) Mr) OH) Lr) PZ) Me) afh) aqB) aih) alU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a aka Mo) (m 5 (v 3))) Ly) (v 6)) (v 7)) TO) DM) Nn) US) Ni) OG) OI) ai9) akc) ars) apB)))) (l d7y)) (b 196 (l hjo) bMy)) (b 199 (b 198 (l (o (q (a (k 6) NW)) (q (a au6 Mb)))) (l (o (q (a (k 9) MT)) (q (a aEB Ib))))) (b 200 fdk (l (o (q (a amf Mw)) (q (a (k 7) KG))))))) (b 205 (b 203 (b 202 (l (o (q (a aKQ LY)) (q (a aKR Im)))) (l (o (q (a aQz Nn)) (q (a aV2 Mr))))) (b 204 (l (o (q (a avA Nj)) (q (a (k 8) LH)))) (l hkC))) (b 207 (b 206 (l hrI) (l (o (q (a aKR Mw)) (q (a aKQ KG))))) (b 208 (l (o (q (a (k 7) MI)) (q (a amf MB)))) (l (o (q (a aQy Nj)) (q (a aOu LH)))))))) (b 217 (b 213 (b 211 (b 210 (l (o (q (a (a (a (a ahM IK) GE) Nj) ai9)) (q (a (a (a bq6 Il) LH) afh)))) (l (o (q (a an5 Mw)) (q (a (k 5) KG))))) (b 212 (l (o (q (a (k 9) NW)) (q (a aEB Mb)))) (l (o (q (a aEB Mw)) (q (a (k 9) KG)))))) (b 215 (b 214 (l (o (q (a (k 16) MT)) (q (a a1k Ib)))) (l (o (q (a (k 16) Nw)) (q (a a1k Hk))))) (b 216 (l (o (q (a aQz NW)) (q (a aV2 Mb)))) (l (o (q (a a1j Mw)) (q (a (k 13) KG))))))) (b 221 (b 219 (b 218 fbg (l (o (q (a aKP Nj)) (q (a aCh LH))))) (b 220 (l hrJ) (l (o (q (a aYt Mw)) (q (a aJu KG)))))) (b 223 (b 222 (l (o (q (a (k 23) Nn)) (q (a a7E Mr)))) faF) (b 224 (l (o (q (a a4k Nj)) (q (a (k 17) LH)))) (l hkG)))))) (b 241 (b 233 (b 229 (b 227 (b 226 (l (o (q (a aQA Nw)) (q (a aYu Hk)))) (l (o (q (a aQz MI)) (q (a aV2 MB))))) (b 228 (l (o (q (a (a (a (a (a bMO a4A) LH) OI) afh) alV)) (q (a (a (a (a (a IK bgq) Nj) Me) ai9) arW)))) (l hje))) (b 231 (b 230 (l (o (q (a (k 8) LY)) (q (a avA Im)))) (l (o (q ddP) (q (a ahM OH))))) (b 232 (l (o (q (a aKQ NW)) (q (a aKR Mb)))) (l hrK)))) (b 237 (b 235 (b 234 (l (o (q (a aV2 Mw)) (q (a aQz KG)))) (l (o (q (a aMA IK)) (q (a aV3 (v 3)))))) (b 236 (l (o (q (a a1k Nj)) (q (a (k 16) LH)))) (l hjd))) (b 239 (b 238 (l (o (q (a (k 28) Nn)) (q (a bVc Mr)))) (l (o (q (a aV3 Mw)) (q (a aMA KG))))) (b 240 (l hrL) (l (o (q (a aMA NW)) (q (a aV3 Mb)))))))) (b 249 (b 245 (b 243 (b 242 (l (o (q (a bbz Nj)) (q (a (k 20) LH)))) (l (o (q (a aJu MI)) (q (a aYt MB))))) (b 244 (l (o (q (a d3O Mw)) (q (a d3P KG)))) (l (o (q (a aJu NW)) (q (a aYt Mb)))))) (b 247 (b 246 (l d23) (l (o (q (a aCh MI)) (q (a aKP MB))))) (b 248 (l (o (q (a aQA IK)) (q (a aYu (v 3))))) (l (o (q (a bD3 Nj)) (q (a (k 19) LH))))))) (b 253 (b 251 (b 250 (l (o (q (a (k 33) Nn)) (q (a cmY Mr)))) faJ) (b 252 (l (o (q (a bw3 Mw)) (q (a (k 21) KG)))) (l hjg))) (b 255 (b 254 (l (o (q (a aYu Mw)) (q (a aQA KG)))) (l (o (q (a (k 26) IK)) (q (a bgb (v 3)))))) (b 256 (l (o (q (a a7E Nj)) (q (a (k 23) LH)))) (b 257 (l (o (q (a (k 37) Nn)) (q (a bUV Mr)))) (l (o (q (a (a (a (v 3) (v 6)) Nj) US)) (q (a (a (a bgh IQ) LH) OH))))))))))))) (_c 0x3e3b8c6229cb6653b056b48efe4b04145727220ebc3e3b8c6229cb6653ad23bfb2c1051572e7220e2206c9c9a88bc0720ce5b329ce9b3ffed223e6cb955ea7fa00f4b0513b12723ce60843bfeab48bb742b2c12514294705eb81694df320d2affd4d97722d4fb23ad1609144a1813e1893043ceea1545e44b911c78b58490f4b3d69176e85b9760d28afcd8f8c3af10eee3db066653ad22edd0b72ec1a51449008387c0b977801808a59bc6a6f97e6e43994e6cbb916a7d91d68b0413e0ec71cc108803c04b4d93a04e9f30511753afd1166c9f081924025b409d3e60fa537c5db71adc6764e040c9201e2284b2cd93cf52c7229c787402d2bb22dc943327c24a4b0c7d363c5cb608cf122dc943327c03473832215e6c78b97221c87e641a55695fb036a798b66c099bc6959b02f42c876889df6ad176e8d0343ab3e247259679f9b26b759c2e6c7b04e6afa58e653a57673d116e4a1993e1c525863ea57e6c78b9670bfa22de9435cb9f192c1070642c00f10c0f8e5ff994e74d88a641c86e6cb8efecc0765ce449429998a789166c9f041a81304bff114f3760ec77fc4e4358e52488081205eb363c82353ace9b90ccfff8f3e42f80801d0a47590309f313b0986a42f59b1e716eb385e42b3afe4271ddce9b378cfff400e85908d1138517c9f2e5cec81c0802a0fae79d9bc68019c1f50122cc93e1031781f1ce1722ac99f329ce9b114c8332ad1339f4960a28b2ca00477ba848ab329c4532ad1339f4c83658250c0f05333158233c4512516068a51b2679d8ef660a22ea759a8e3c39956e2fc83e46582c122cc292410ee655feab4cfacb049450a55e21dccab71ed833329d699f6e5d834a2892010711014cce9f317d0a24a2c518f3b1dece9ff4609956899cfacb04819242280783e0e0bd700cabb4641a55ffa9b2e803a9fea73a2c1251645128631239780180655da2fcdc87329cd97401d4ff539d160928b1d875352221269d3f0101b488f99566cba00ea7fa9ce8b049459652286086c9fe2629e7e88b994ec119e2403828b04fa069270ef651d9b2679da55e8a59bc62f9a9ae72d9e6e8998a6ee3f8fa3e1c5248fc4d933cee0390672da2966f19b2f20d990688fa55ee39a2cee37a236c01b2c11f07248e60800a15e567fea89397e6899c82e29bafffcb06945327d28e1f4f3b3a6d4e360acde716ce413604cde32fccf3760ee40f14dd7ff658249f502a02002453b05700f37365c983b4c17a9f790f2c1851609f4b398200ea01a9c760d82322477a4d603ff9379cf1188ce9b60dcbf3735945927d64e261c891de935807fe493f379cf37405837178c9459632540d09907c00ea01a802857a9c7fc994e893da535cbf317ccde7365e40b14dd7ffe6024b0413e9e71c77794ef379c5b3243cf3760ec9833a6e40760bd4db60dcbf3658249f4f2a02264bc009c80311c8071ff994e6cbda60bd4fbc86f36c1e9745a27d0ecd49820f8607ce0035091563c5a59e22b01724c7f6e699064a5c9459286120d48035bdfcda17ccde7535f214b3d13371dc53771fc7d1f0c2af1a8ffcc0b46cbb8ef90a59ee39a2cee37a236c01b2c11f07238e6089907c25c448c1b0460d01b0881e7ff89d3fe980f602e49320d11f734945b27128a3cfff13a7d4f33163ef4add117329c45201c145827d2caa04e9f305807f479ba2cee35b8cec9c0919242544500f0fa01921500290154fa17838ec1b0464b2cd93cf52c7229c787402d2bb144c8325164a18a2809d0a8961a25e3ee7a895a24ea7199566a397e701003604cde3267e3cb178c1458ba8940808540c801497803a4fa225e6c7a2566a39bce95ba0164a7a566c0b8f0688d919e5f9c92a7be66d164a10941a07259679f9b279ea58e6539c24fcde7385d8274aec51320c9459286130e3809d0a8961a25e3ea57f9ea256893a9c66559a8e5f99c2fe85e3a516c960e281010a81900292f08979b1e8959a8f50b04eb0a5662cb8f06641a9a6bfddaaad1739ab436a6d0b09b409a91f42c00f034303eb2914e3c3a01695d8a2641928b250c414c0f9c24fcde7402ccab8facc838f9c5e32516ca24a281e1c76b2a9de411fda74d9ffe955995695fb036803a9e64e39196889f28b2502c9f21367641238ed6553bc823fb5014aaccab4afd81b401d4f3271c8cb444f945928164f879c0f02a01d28579b1e6a39bce95ba0164a7a566c0b8b2e3c1a9b65f9a9ef99b459284250671c8579b1e6a3d42805ac29598b2e3c197e6a69aff76ad7a2f59f42c33e818a7cb06245801e1f438ec7d7378d4ef400ce0fa808a20a2c9180553e85e112306c1183406c43029998a788a24a2c41a813040153acf11449458c3248594e17fe3bbac249199573ea2ef1eda2277a4e8b3501568cf9392b3b16905400a4bc1e7ff898a95b943622900e0a2c13e8e51e7e2d99abe5039a8ec07b01724990688fb9a4a2d93896550260b00e52594465ff9e6ee2fa236c01919ea738a8b1f0c292a24803242a00aa5e165351cbff1ddd61165cfff4aad4d35fefb1568b927d0ba9b40cb75e762924307d0241c8) (_6 (_6 bI9 bR3 aiL om5 akP alH apC aoI alX aja air aeC awf om70 avE arv) (_6 aAF ayW arw aCW atf ajK aGv aGw at8 alr amg alr dMZ cAQ bSg (Q1 (aaJ E I))) (_6 cAD cAE bJj (Q1 (aaJ wh wf)) aHB aPw Vu Qh aq3 agt bSc ava Vu Qh aq3 agt) (_6 Vu Qh cAG cAH cAI (Q1 (0<=S)) cAJ cZr bSb bBI b4C b4D b4E eMt b4F b4G) (_6 b4H dMC eMu chA b4I r5 (Q0 r6 (0<=1+zh)) (aiY r7) (om7 r7) (om4 r8) (Qp r8) r9 (adl wm) (Q0 wn (aTP f zk)) (Q0 wO (aP5 zl P)) w1) (_6 (om3 wo) wp (aeu wq) wr (om9 N) (afi N) (om4 wl) (Qp wl) (Q0 wP (bpf zth zm f za zR)) (Q0 wQ (aKo Q za zR)) (aeD wR) (Q0 W (acR zpi z)) (Q0 W (XW zpi z)) (adX ws) (ajL wt) wu) (_6 wv (Q0 O (acR zy J)) (Q0 O (XW zy J)) (Q0 O (acR zF D)) (Q0 O (XW zF D)) xd (Q0 ww (0<=3+zT+zk)) (Q0 w2 (0<=zpi+4*zR)) (Q0 xe (aoQ zo zg za zR I zQ)) wx (Q0 i (aCa zX zk za zR)) (Q0 i (aOg zX zk za zR)) (agE R) (ahN R) (afj F) (aga F)) (_6 (aeY wa) (ath wa) (aiD wb) wy (akq wS) (aB2 wz) (azQ wA) (Q0 xg (0<=1+(-1)*zg+zR+wf+zP)) (aGA w4) (Q0 wB (gMI zk zl zs zd zo c zP)) (eMs xh) (awg xh) (ax3 wC) (aFj wD) (Q0 wT (eUI zk zl zs zd zo zP zR zw)) (_2 (Q0 wU (0<=41+12*zk+(-4)*zl+(-10)*zs+4*zd+2*c+4*zP+(-2)*zR+zT+2*zw)) (Q0 wV (c5c zk zl zs zd zo c zP zR zw)))) (_6 (Q0 wW (0<=14+5*zk+(-2)*zl+(-4)*zs+zo+2*c+2*zP+2*zw)) (Q0 wE (0<=28+8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*c+4*zP+(-2)*zR+2*zw+2*zexc)) (Q0 w5 (0<=56+16*zk+(-6)*zl+(-16)*zs+6*zd+zo+8*c+8*zP+(-4)*zR+4*zw+zexc)) (Q0 wF (c5x zk zl zs zo c zP zR zw)) (Q0 wX (0<=55+16*zk+(-5)*zl+(-18)*zs+6*zd+zo+10*c+8*zP+(-6)*zR+6*zw)) (aB3 wG) (bof we) (a2Y we) (Q0 wZ (0<=1+zd+2*zzd)) (Q0 V (c42 zm zd zg1 zyy za s)) (Q0 no (0<=-10+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc)) dMy _T _T eMb chr) (_6 om6 aeI _T bJh aeI at9 ati at9 _T baj _T _T _T chr bJi dMX) (_6 dMI bJg dM0 aAG eL4 _T _T eM6 aNO _T bJa bBC bBC _T _T aGz) (_6 bR8 _T _T _T a2V eM7 bR8 bBE dMi dM1 _T _T bBE bR6 _T bR8) (_6 _T bJh _T bBG _T _T a2W _T _T cht _T _T dM1 _T _T _T) (_6 _T _T eM8 _T _T _T _T _T dMY _T cAB _T eM9 _T _T _T) (_6 _T _T _T _T dMl aNO dMY dM2 _T bR6 _T dM2 eNa _T _T _T) (_6 _T cZP _T cZP eM7 _T chn _T dMg _T _T eMe _T cZd _T (_2 _T _T))) (by decide+kernel)

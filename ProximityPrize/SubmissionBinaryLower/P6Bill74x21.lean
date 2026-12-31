import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type} := @RArray.leaf α
private abbrev b{α:Type} := @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev bk := @Gap74RePair.bkE
private abbrev _T{c:Context}{f:Formula}(h:Gap74RePair.tautAlt32 f=true:=by rfl):ubP.seen c f:=Gap74RePair.tautAlt32_sound h
private abbrev _P{α:Type} := @Gap74RePair.b2 α
private abbrev _Q{α:Type} := @Gap74RePair.b4 α
private abbrev _B{α:Type} := @Gap74RePair.b8 α
private abbrev _W{α:Type} := @Gap74RePair.b16 α
private abbrev _d:=Gap74RePair.RTree.d
private abbrev _c:=Gap74RePair.RTree.c
private noncomputable def _gR:Nat:=0xfc2492e80fe2ee23a2ed23a0852570ff0002a50239828fc2ab97c2333207175363cf3292a93626f249d3c63a25d749a9598936c28892e195247a95094f94e48b5ad95358e5ab35f5774e346833688a4d22ae76392362027e4081853072b172640a39135730327124344460b5383795f343b39f4fb5de3ee93e47426e41c17645974b92091d91c91b91525b2622918d89648bb2933a194d5140ee3123662ff23440d2584573be4282be31231a3415375ff31a40a23137b95b43594b5ad79236c5206e392992837853540316a2d32d526f2d12cc29a29b26d3a52871800822b707931425217671c96b8cb03f3c73f33f20063013524574c634430f3572a132252f26617e0a50a608197497334d8ab93d3e600c3399339327457232612353c85e623b93f93a4d729075237f3532392384522b596a8cb7519217632bf75a8f43aa2fc25e37b3d330a95b6d73a934297a97943a3a20403290024579197345d72558cb0776042b540392a00372a05c0460170272370430440249718d844043a2835d47c89412976653313d62f832d04431849f2c816c5357113059499487b441378893105a91533254732d30b8032fd33916e53c4ad96d8d143341737b2fa6d837631a45a3d04b44442bd6d70f04b430631a2fd6ca6c93ab3413a836816f5d43914543773f92302fa95f95e2807558f29754663989652c794c2c529217c2c617b6e62573fa25734801930002636e2523af3784544574546193aa45136207f9833789605db4663484b931843b5e502552033e35428a4983b89409844444303f849451a02403216e5713a933076e76f53753697c5393673304b437b3123525d82f67172f55372f454d2f160c2f000e2ec2e92ea95a2e79542e52e42e32b22e22c02e06c02dd2d82db1002da0422d937d2d617a2b34d32b00252ad96c2aa4882a82f72a740a2a64522a43a82a318427d02627c52d2795222786652774ed2762752745cb24e06224d32624c18724b0f424a00e24817424700818327b28f27328f3260fd0f30fa1880b327a0b22f30b01860af2dc0842ac06030b04a4191773010f275b23533f02a44e0595ba0202450ee36901f0fb07a17a1723c60580250796e307900f01135e0312f20077280164040150b107707801d0eb02428500005902334800698160a24f6084ae4492ef4013575388f332953371649f6fd2eb4a40046fa8d76fa0773fe4a543c02734e2af3a30773a39618ba2515d838f4371714352e66c195695588695151594c88c3f648e5b806148b50738c3f09475014826954823bd59558d94258b6732503bb34b7cd66558300434a4a434a93c6577b441c4187a293941a2df46c93b4192de35d3992f93022f93e230837231436b3e233d64231d4da31b30496330130d3024e330c30d30c30c32e7e24d23dd92f93046423456345b6293ab40c2d745733132d37f45418934307d37d4bc32330344f4b835825b3550053553003920f433f2fc3224c47263113530a333e34033e5502fc24636633f36604930e2372f807b2f84c82f825a28c3cd26031b07a73b28439300103f49c30361b49c30533941992645100b3573d244d30e16b28871825c6c70403ce3d02fa71723203330d4445ff5f728237f40a3ab02335700e95c3763533215dd3014179383967264ad2535432b49143109379363272d257f2cf3492ce3cd2cd2cb2ca96e2a227229f43c2700eb26c2fc26b7ff26903f2443022412a024034f18201617f2420f837f0f70240ae2fd0ac29e0aa0f605e29c2365722361811770ab0f307d0ef2d423305f17245b23101a01135301103200b54d01602300d2bc01d35901c32101c2bc22f23100361300338600c97f71e60a53a3573514ac3293c653167c8d803f34f9723a25d53fa2d04367e25c230c5af81c34c5864744ee7c505d4e94697a85793ea0f24e63013e931b37229d46b79f3e601e3152c036d93533830d31332536c02930246730d2f930d3de93492e92d92c92b77935a57740d08362d7649273d361b3683950ad32d3913124bc73a0f933333231937d37c3903583633573413553183403034b63aa54737e3543a944d97d2fc2fb39026a3a87612fa3802fd72554272a30654430600d0a437f2582555d42b743731b31431b30137a33125d01d9625e14543000eb72631b0a200f35330716b36d31491a4bc50395d35640534430e28325992275336644e2682960ec29538526733826529926429823f0a828730b0482ff0474012333ce17240123231117023e07936701003f01743e01792400504200d05b01d0a305633105635e2523ce3519775ff0a949e43d3ca5e19663fb3fa9589570288830a739d94669494494346936f64031434841230d3013e430232e32500235940a45729445400f30f36a3423593003533000003927303413184b523d2fc3033903213660ef3305413309765369704a43733c78a949891873333e00d00705631100204200151f30149f6f13c649b5aa69972f91654630a30300333134036d3042c92c423c2632c317d0580342fc07b25a23040401608044c0403632535350582fe8ae5dc52043795b4983c069447968838439c04157236f3252fb40b38040a37f61a54a91701c3922fd3692f83223d030334237b1712ba2f834592575d3103443ab5563a632043c30591e73a05634516c2810143583140315d34372fd40a9699681742c117928b32b07e8d600438600697b8f428e4ab03f3cc5f231752b34e3613165779454ed35f2fd3e60f53143153482c256328d5473213677352fa5220ed2b994a00630d3cf28630e00130d35c61128431a31174091b0ec2b63a249d32130b33e2f83c325f32a17831804596a28225328131a01d45701c3ca96757064991f4bf33f30033e0431732543a801802400133e2fb7630153ab2542fc3549157260061693644455e65e52892bb53c07c3210100140055f23ca3a396716933936e3023d62fb0f13230044413384d733e00130225254f2b498060a1753fe97e4529243190033034573007933e23ee4782ff3c74c416d8aa5d230e3187277264db2b817001c38597832c30e35e30239122f3673002fd35207828504133944f37b36230502300131a3123d027f96f4a44ba2fa0573000eb30e2fd0025383510013577919354c730f3530003c843b3d025630731800c33836932b5e85e72fa30a39135260f913321300
private noncomputable def _gT:Nat:=0x26a8b0990a86a8f03a0801d03f0954c8771785291420e6d0c1490791743b4b81b64d086158a19b8910ba1a01b0c90c834944540341ba1e0dd0e84a03c26cae430090c90585082c2986a488361442d0440603784a1b6240920406c04c8580419e4109e121218943847210a0b0c61908c02c4405a1b21c0d70d84800c204081920a0c60792380821012106000cf0590703035c1e19e0d094090438442705048e290c70e0420203043c1220b247060a984c348161b4300d80e902894358aa130080931e04d02c3583a48e2c0db1606c8ac3685a492060c10d8a301c31c1e122160d20312c87c80c3c11a25100040698d42306e136020e8060452c428d202dc940a9088898cc29876148360924c0512283bcae1d4560e9090708b03885c1c69109b2306f07c96c1e1ca392442b88a8e829c78194890b02a82da0031858154590dd04075020324b22ea81106358a90b434a024b28a0db3588925c424d612a3e089200891f4355321923a0da070781284e10c43a0d5333f8451d4360be1947610f130591705382b52e510c92f0699982a4ca0ac510d505089908560161144b0c60a05498c3289818c63147210600e827c661500510132840988228be1d00408724043120314881b81c1142e87296420cb2194310e41784183c3942e21243089038818c83a0647ac500a20688c0282800e122610c21a074988344c2142540921a0620c421c641862e0861884e888280322c63f0da03064010344606a8371231e84c8502602a1101331f1e22a0ec21c96110031611d84510825c2211e121641f06985c5085a11e41088078478a423c5428a391451884303c3082421e020cf1b0cd0d82045e214260860b20188c80406204051410286e8543704e4bc2a0891404787c2605811e210c50892c0643143011a1e0c70084a03435c2018e0d08a040810483100e8a61508e0f06004835428498150d20708904c310081a4174030c04905c514268061709104a0302028012192570892b84106c220aa886591501a062960304aa63a400892a8631503009a10c520812a0a486827c9c120390a1170a00642405c13a4b0c7190408f057c6a20442240048ae940988762084e403288408783789c28a40241049088449006e11026099038410103145e33c370860f861014c0c98292054511384c8145109c1964508026880050208a61064809a050a002c2008c1044f0d70b8800604040418e100c2278430343287e1143f0cb1c0458f42703e1a8360c51d0618ec2082c332270831d8428e833842282394431f0a007452c16134380031288002c8105e492130d9181018a84685e21c0144f0d8878a82440c382310c21c86b0083306a1a63608f118670d0348021a403210028430a0300322141a8431084083052450200271060584082c31c080860614b0388b08433c2c1aa0908403069875814243881c15409c2185c610382a81108f021008083042a18e030d210189870248441980e092100610848142a104210d70886805c5480c18a1a0890c88a8702242228c0608d0984381020812182060910206000056c4e182341490000d0a49180210c0e1491606e0482301c1aa102490904302833c4228412146018430d02744012e040d10a8410442042619433086018610082683a18c03146028b0078244aa212050970e86095c3600c10457211228681588007e13c56121228a4810314a413c5709d1e86093d00cae1b84f093060610105809043a433441ec019102246e1bc500821f8500d83641233a440c1110800582148018a340d62880190828472192470911c84494c37c4218a1414e0b0480d610c6a40a3d0c91b0a58443749a120191510204285500c3419820803008470604302a18808140010a10185143a118200c30f84187e00c244920a1850e10105c41c0420e12843018ab07015837006021c7008a00a02080210a260c50920186423c4e1002a0d40a86704c3144ca607f2d940897248258c426a930f10208b1a0165001a9190f12185a8b05c8fc1e642c6d400a118c3b8622e8871564a040a4843cf6286970e02406d914324661ca3b0a41a8568f4294741483910b0004646840dbc3347e10c0096ca103a0121365208c058431bc24c6e1b08c15b0784b1b02b4d41d4100cb4d04d80022d341123e0a1158708b838c6026a86f83400822481c9001e08a0ae1906ba28220f81991a0cd4e101a10558d22989e0f16f0639f21650a1363e0a907855048214e6126990891a04c1c0325141d80d0b5608448ec5492e1b88b118360a1a2c424da1d8120c3380a990c2a04c28c401292f88713c31c8e1a638217268740943986c1c4350e10684413c594ba68254089050b296c3604e15264093331219005acbc458560882484991437c0a29a131542e042164368021460f086098a997450c8864e540a10606392435852150030e003085070290681aa400d30188783825c20114122021606e85107c762223d0d21408a1003480e18e4b0d6000620b422c861ba190960d8b08e84445a242400c2178878202082611a0f09409c218dc270722800c210140a20d8304601041708f1106c0b43245c1b6320da1406484474c2a296044030b0670383302410e020d2028488205301a688122400084380440c2c182110d4042018045005e2001d2111c8a080c500782a00d205199248783582c28013246018860d0240588863208e248c28dc804101a0441420ec2188210c5e1281008b068408745645e2180424e0a0670143440e20c14096018460d4248121b4250931b08003c32c1812e0e08d14923000334523a81910d0184109900c3610e050960706a0402241e104140810384780c904062861a08d0712000900c081121a0810406406c3503a688150cd0786102c9000610c080c10c86902027014688251090884a8443644628a2f14f05068078500361041508602086814240641240a0c20d04493c3040a1024a8430a0858403407e1b845100081621109848e120450990522195c4240410e370d2000831203086c1aa1c0c20086f0fc2542e1a6540c01e8410dc2401c28035040210a48049001e10c2308220869090440041a02e0c7180a308a10c04806150d7060670343502840a131140e884800d102e28e031421386189020c481ac270c83907a1b430526682840ca3c067c70220da11f1c1724086ba1c369261086a089070508bc20d161b00e134431981f83cc9225a410da3406e86c300ba2e09711635220a149c9081b4970834507483835c5613c1e0af2b061c045dd141ce3e118370749103d0b02ba0f0d90d84e93040cb015c150c84a8429c82212a2a22b0f53e019a0035cbe186640a41289296840cba148302580586d85c39cae2565a158018a51785087c1263e0e4130b49405a0506ac4d0c9300aa0c4c9ca0136180a72c06a88c2a8564a43f149110810b83642a42a370c3038651082701012c010d7090678403201c4ac0409b0306401842c121a8290e31505107437443086311400f84c86c91c38482050910104f08433c68120171520286986034c2218e0e4030a0a2038324301120c0d10a0498183202411c002490e86e92d11812144310c72504591425c321b2060c12506d02c2207e200260d1150668542787428e200c9158678c831c2c200020ca138a20502081a29808091001a308c310184800608c0d86583433c0a19a1908e0086c03432c241a61408f0288001c2083212005098098410309240e19c1d1030f0a0004414121aa150cc080800143501c2000d102188a583110c481aa0f08a198408683783280607084060408b02147e2183f0df1284100825430400070ce0b8a487824ca8116500851b84c024844161260d141040678383483018a21100030a5000348241901c0890a06005c2201408601095110a1030508141ac590e3188782403459c122ce0961407882c228ee18a6a157438588143306ccb27f0890585402c318fa4ae960d34c84b8b046c081888a10d0f8589103c43c3827a0ed470430902242018e731531a0a789050cd412e1b1473606e1b0b6d021580f0c0318449203d4fa1ee690c73904e1b436ccc4066d197280831043a4c6486420a71b86718c30c8a130281531304292436854106080800f8a48fc4487a10a0a0cb2184d0104907a1801e082040650dc470622980a4031384f894248162863514a018650443601819a100d0068678243080e20a050d80d8698305001a1360b11f200469184008e19c490920186984010c101aa111061608b82421c121b81e0d10686109910c2219216095090a18903602a1aa160910c08187c35c1a406180890984a05c5005811e2009c0b84381c33844284131010004a00c9249c3024e406030480c4408102121f0860c82f10850022182184031b8a49202049e12034043078a00a900c162bc4109d1686b04022430296020cd088a203c7104c18e050d60c8668945000e40a171400486103830ca8194b10ab0a8769103a8224360d114060429ac3493048666087148448e420c581442f0c44589925c2243c1b49409a490611885d07810e6e0f02184f0642d8c41b0190b4250ac1282b424192260f02a08c21825cb821456099088400ec3208a1bc210982f08c0083241a1084414b000620f03a49c1d82e087230b006c3187212a2c803110a10545002819c241400306581832c162880a0c3240708b43103e2ba321441584685842407006260c81f0a190c34852200131000184c8a42380e280120810f882834364201aa2214a0106683834c241a2170dc0b06e87c31c0c1b626091008880142080a102231491887011a10c22280150c20f22302200c202001b0d30706e0ec42402420000c409080048224461b01114c0207596050502129191473405690c31cfa486610802f0611503c4a41665c0c7378420542b49e1da4e107348449d4310d64066b09f0d840190528aa1321a137430629b82d8a010a2b1132e06b974250b220e43089300600b04285e18c460971507493c09ca212c3f0d0198618a438470200151440f06b01c348561a01d0d50984b0243247628c4a0802905008883c0e13a231440e06804c310442140209605064884564481ac1110a0584203c2248a2163f1422704107c8441c11c1909b15c219303406c1b007145260430143845212a090d60c06082c320401d20d19a4204e8703c0bf534801174a0a58f830cc4136960e41b8ba130320e0188660c13a86b0f0458be1923e0c8048ae8603046c1bc20090000a187c34c2c1c02114c0786f8d03884a188150c50b06a0704543618e21081188a00709808c402061402406b87c53428120338031a06e0e8404024a04e0c2050a001424c3c296030970a8a80984652e1300f103290851385292c2ae51087388629c4cc10810c260c9228601442185a1a8390c72786093050cbe13403164120430545443218e2f14e068a582442c1c294081431986688826c2e1a8180c80d08285500c421902e1000d0a00c450040284070d50ca01900510202b6050830a881a504b9261945114c0106525490cd01866c09d4508515035882192220c12584284c274541b8260d40886e8e43604820a08112020480042408c1123a1000506483c3c8fa2607a17123046a70360804347a0e41006f8683084620a201410004789432ca01ac1b0960f86412c530061040b0890b04b834f64fc1c00309c0d08ba18310562148e0f23e0768f09741e1665e109108420284142e1ae2a10c0904b0703084e1123c11e260700c8208501bc3e0d4028819ac28c6420c670c63706a9d090cd41b4460f8298758fc33c60282010c1168500cc3707848208082078a500435cb4406690d930041144310c046a8e0802605992835ce612e43080168a50c03046a20a160c20c04489210c541824908f0040186885d1c11242930428641b03648e2ac440f5268a513c3146c480081002886213c3601410e0b0c41a0a10843102822c430c0258baa54260841b26708124080084859181923f0b0488a98bc5c09029e16113128640585281e4688c0b0459ac9e83d0c818276203218a080900c6c1882309201050014511262da420c12d0608f427c8c1a22f1400504d12035c381cc3d0b02c08708c5106010424151140791ec0c1008063f0c91184d1a43489420a24203338678e027c4c1aa750c90910190435834182860c13c0428905302618277
private noncomputable def _zL:RArray Nat:=(b 128 (b 64 (b 32 (b 16 (_W 0 0x85f409cd9f5f701ba459408fef5697832746542acf041c00c9b8 0x2fdc7db1a4f63352cc63324d89b37cc94a9230fb6349ec666797de8a19926aaf91c40c8707db1a4f6361dd87337cc94a8c323807a41e030278c87b641d3a8d513141d39a52e40c785db641d5c539a52e30c5fb8a9e10c63261f0d744c2b4e514b827c24a3e0730dc048 0x7047376bfd24b699c89b516c7336bdc897642048c0d0737492da67226c733225d9080c303807047376bfd24b6bec89b516c7336bdc897642048c10882006839ba49644da8b6399912ec8406181c024 0x55f21fcd514c69b56c37a43a86cd2f1dd7a528859a336e9d0339b4065f5e7c89f667821e749d30f157c5cf393d54f1e4d514c69b568ad983680f9d6690dda34bc1a3467cba125d19f104954b4c3c55f21fcd514c69b568ad983680f9d6690c72ad2fea4e8cc4da121368192559f0d5816250 0x3d7e3289f8bf66f797c6703fb3e9705098a0e3519e07487afc64a87c24be376becd1a5c142828489741e7a33c0cb1c4 0x30f80b0a989e7c799b6609a7a48f8818863169c6cf30cccdf308cc4f13091b04239c30f80a603989e66d982682b99bf10126023f24a1f84318b4e35798669b998ee6df989e64b823e0849286c0d0 0x365f41185f748c4e5f19e8f07ab4bc4234662858ad59e0849b2fa0ae93a8f05141cbe33d1e0f569788468cc50b15ab3c129365f41130f86985774ba260d97c6613e2bb34bd54ad19d0fa1684af3e4081b9e0b58e61f0 0x196d104a2ad97e675b9d766d19a165199a1e5f5c7a34bb27b30a196cd6744128ab65f99d6e9718cde8c9a1f1e8d2fb9b37165250 0xd1ed146898a76685e0a463bb0e63397d7f2e9780da535367b2ce68f68a344c53b319d563c14d9f542ccc330afe5d2f38fa50d3f1871cc 0x3c67f80205cebf30fd0d2f8d89f319cbebc74697202229cf7524e782d2 0x1f5cf3b378d003383ea0228828b206 0xb442d1f4c6558baaaa7b9b4b92851ca 0x9dfa3b641fa776b079dce695be568c58b3eb05cceb318d148ec5fc1978b321562b89a71496b2c26841a77e8ed907e9ddac1e7739a568c58b3eb05dee3318e1b4ec5fc1978b3d5562b9fa71498b044 0x6a3c7ef1f9b0663c58c46967da535c5f3379f21734145827d34a 0x10a622357e4bd9af76745d1aacbf39b293251cbd593b08564c1d6 0x1b2ecb6b8ca26e7a79cae6afba6701b4ba28424a) (_W 16 0x3dbcc3669bd638b7a9719eaea91b9c66b1a33968d2f4f4e959cda1303642312 0xaae2e19b3e8a798061289a2919ac6661ed38af33e97af467b30a 0x34d00a9bc64c6eb93d6c117de6fd8ff675d8a5e46d8d3a5e47567b38a 0x1a68022bcc3b3d6c117de6fd8ff675d8a5e46d2d3a5e57567b30a 0x577272c75f163cbff724e3f2fefa254feeffd397e57565affa727773e242d2 0xde33cfe4d400cc834abc80722c7d1ca 0x6239a965088727cd2ff551cbeb776e49bf4bc9ddc34ad9a342fdead0197f6e7b256 0xc0b1a9cc7b7b1c4c106 0xbf7739dccf352cccf0b4caf3aad1434b451b2fccebbb352d7331ce43480a32f367b48a 0x815c1351323451cd131945672f8d87f55cd56f3b614b827e34a 0x1a1d060194c61737acd0330bc197e4da325ece57309ead1a5d938c83e0f38e 0x1729ace015378c98dd7208b1d4e28397c675bc73e97a0da50140733e78352 0xd9366cac7612d31718cd2ff551cbeb77634edd2f7e8d01dcf9fa67af3dc9a5e12296 0x49b5091563c5ac24878c4680a23ee6a28b451489f410292 0x643d5b8009406c13d2a942a763399eae2bf99a66b192973c6 0x1e197d85622cc8fd16bd762cbe3c578f56979a2bd2a4a033faf3dd525e78296)) (b 48 (_W 32 0x135741e8ade6699eb32e72607a4310dd4b127b2ca 0x294edd202c5932dc857a7469745086a0e14092809f467819a 0xf252c2e6258eab3d4ccd72f8c8d89ebd2fa1ab4740fb33de6a5e78292 0x11ed18ae05451d09345cd5b404cc6b334cc4b405d13fb1629abe647a5d67a1b27c506 0xfc60bb79e943c6563d19e4664fa1ded098fe3a9af4ffd1bb2ffd2acabce8ca30fbbb2754377e4c356 0x5e8b0e4358f4666abae2d9d1f93b6e5fb2d5973e5ca36ad7942b0b764c216 0x4a38fce55ded48f8e62c76dfd26b3c5cf0f6d7c5bf436ec134dcddba481c8e011bc236452 0x2596891a25e6c99b1e963a25670cd7248fed449cfff32ad007459d4db53dd11384da2c80a973e2a764d2 0x65b443e98cab0bf319ee336971c6 0x629b232fc080c6 0xbf492b074cb7179cdab3d3cc1b30acbe33d9c852047e84f922e782d6 0x12532cc5af352df132bce47794c2f33ecccb2fcceaf612f3908494b820f40a 0x69a6b3a21db2653e4df7f8ca5c8424a 0x9a942ecc9896601a0a4819ea669e7228ebb4bacc432fac94b027b3ca 0xd4b300c80b2f8cdfb332c503322f59af4bc43e8c867d0b568d09f2e81997404105e7821e 0x343a0194cd25fe4fd981e72ba0465f5d3d3a5c947473e7b95460f292) (_W 48 0x6358f9ee8c6300689021ecbef9c55a5e451a1a65d01274e7b252 0x2758e4ddf34dd4978abd77f6a473f6d9d518b2e5200721bc236312 0x1b263eba22e6c7c7ae41199aff6a236467c928bbc7a77e8d17008d0c401a79352 0x352c010178ca27e2fd9bde90d1a34b9a85b9742627eab4678216 0x155c527213c67b8cda5ff369510a 0x4a437cd6b5dbd76b5d9cfeb49acf17211ce8351fdb7b544ff334ddb63524d91c223648a 0x827156cccb5d4e53a5f66978da742927f14e 0x391dc4c17df0137af1dfb36697f2cbd1932e85af46801d2 0xd342d3afcc3f335c71eb629797dec4f97d7968d2f91b47101174e7b2d2 0xd3f5c749c8a48f1b2fed794a4cc9f34ecc5fa4ccc99012f9a5e312 0x165351e3e3396d2b71ddd61165cfff4aad4d38f7eed1a2f942d281eb4676312 0x302a3f0a731a6ee08f00814a 0xd8c03391e60beef2985e09714e694baa8c28a 0x1a1e71194c883a7a74b928e95460f10e 0x31ac5d3d5491f409cd9bd645e73d3f2530add97a21669799a740c515e7c30e 0x5ca51b537ecccb3a9c8c754cc3184f2b4e9791742f63e7828e))) (b 96 (b 80 (_W 64 0x12c3448d12f59512b351ccd7248fed449d11b537cc83536e4953de1368bb0da188040e 0x326e51fd6a419bbe3dd9fceac912c0b238286 0x6ff9b4e4b198066578e32dcd5355cdab2f8ce43d9a74be66d084a021a9cf93c4e78316 0x6ff9b4f6e995e60fa81a0cd63484d53319ee26dd2f7c16e95f9742c7a34050e5e782d6 0x2fdc63b2552d146cc1feda0c66d2fb2e9420a 0x188fe009406c139de339bd297b92a721b0ae5f5e4ba5eb367b34a 0xe7f4d3699463b39ff6e1bb866e17afbe695f4212c92fb25a34a 0x73f9d263b5982e6518ece7fdb86ee19b85ebeff4212c92fb25a34a 0x629925e8d59d9e8d1b251146 0x82400c56a8fa12b6d8a6af991f469297286 0x184d74696545cee4bd9af76745d1aacbf39b293251cbd593b08564c256 0x5333a7cc5f4459b27c146 0x815841f7c71ea2819c0fe68d2f2a13a5d028a007a1d6 0x80f438c891ffc120023910a 0x1b17f90fb3c6c40de687ba4f688398be947b81e885a4fee0593ce49902940a 0x311cc878048f74b7dd6f344c8c1c6) (_W 80 0xd900dae3289b9e9e6f79c0f4a5c142027820e 0x1ede89189cbe3343ef36972139367814e 0x107e9ddac1ecd1a1166c1a1069e39a36843abfe8e9eaa318e72ac5f268c5572e29312 0x64f33ec8e086 0x1f2c81348d8fb36bc6a3349d3d7a6e923323e24a 0x2420e2864 0x473a8d62f7b66e743d3a8f5c516da1b43685fc50f1419bae48d81538a 0x16a98166486a61bd2416d91f325cf9784d903e5c7db2e3c28e 0x321c67f344c8c0c6 0x102b0867fa2be007d32f8e8d319cf672107e28a 0x1eed4a3301d7531d1d26b3c3db733f9d48725fc920323e2ca 0x1cbf610c1f086 0xf7f1c91e6bbb9fe669ba92ebbf9bb686bb7161d92362ca 0x382d32b26469b464d343383ce5f635ddef77ae5d18a39137b3e212ce 0x5e8ce9343ecc175e7e451f0cf2f904f27529dbc3327c43346 0xd6fa48ea27ae06b7fa896b7dadeed6da4870f5c3ce6b7a41e8f782132e0e3ca)) (b 112 (_W 96 0x1b3f6c987780e3bf66cd2f32e85af468014e 0x6bd98ae6058a865f39b86835997665f9846093c4c28a 0x26fc60b8bae695a20e887972793b264246 0x809c6545c3f0c6 0x12734a7d29b34ec56106 0x11df1bfc8437d5d6237d4d0837d3d5fb66bc91a023128a 0x11831a4d17f461d8cf3b1ddcf772d03b444d48840c24e 0xcff41029aae5f7a28e68b8a06817a297246 0x180f0eb306a0a73e9d5a38eaf1b20a206 0x1b6a7f7015c04e7dfad064d3b46748a8d10ca1b20e 0x574ccdf4e1cd6f0fc3e10a 0x48ecb12152fb859e163857d9171003420a 0x73f9b16d28ece62fafcee099d1609384c20a 0x61998b63919f56719b55e911b5570b58251246 0x36344c8c086 0x188e643c0247b9a2665ba5c6eb58293206) (_W 112 0x35f710da8b711181c20c108820 0x17ee831a3462944160ca 0x2ba69c39ade08f8340ca 0xc6f2fdc9a335ccc3333bde6b799c46206 0x33fe0533ec8e0c6 0x7019e3b0d16b40cd3172ffc421c6 0x1d93552c0c086 0xc45013556d16b32cce47760c4a1c6 0x56a06e997ad2eb53b477017922b1c6 0xe37361cfab38cd6cf489d223845c40206 0x1f6dc9f740c120c6 0x1f7f4f2c1c086 0x8aee2b78acd48f3fbc0f146 0xe51c6545c3f0c6 0x5b2c9bf660c090c6 0x677c13046)))) (b 132 (_Q 128 0x515cfdb88bc020c6 0x39fcd3f34ec560c6 0x1c93723c3f086 0xd7f663c31086) (_P 132 0x124b887c11086 0x177b6dfc3f086)))
private noncomputable abbrev _sE:=Gap74RePair.stepEnc
private abbrev _pE:=Gap74RePair.presentEnc
private abbrev _eP := @Gap74RePair.encTree32_present
private abbrev _R := @Gap74RePair.rtreeFalse _gR _gT 760 _zL
private abbrev _uR:=Gap74RePair.uciRePair _gR _gT 760 _zL
theorem uCgG{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (par:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bZDv zA zaz)
 (r6:bZCO zd zF zy zA zaz)
 (r9:bZDv zM zC)
 (r10:bZCI zM zC zd zF zg)
 (r11:bZDO zM zC zK)
 (r12:bZAq zL zF zM zC zd zg)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:((2*zzm)>=0))
 (r20:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (r21:bZDt zM zC zd zF zg zA zaz zT zJ)
 (r22:bZDD zd zF zg zA zaz zT zJ zM zC zgg)
 (r23:bZAJ zpi zA zaz zM zC zd zF zy)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:bZLC zgg)
 (r37:bZDl zT zK)
 (r41:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (r42:(zyy>=0))
 (r43:bZE9 zg zyy)
 (r48:bZf zK zA zaz zT zJ zd zg zL)
 (r49:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (r52:(zexc>=0))
 (r54:bZIV zgg zzm)
 (r55:bZFn zd zrp)
 (r56:bZET zrp zd)
 (r58:bZBq zg zT zJ zd zF zM zC zy zA zaz zrp)
 (r59:bZHL zd zg zgg zrp)
 (r60:bZp zK zL zF zs zA zaz zd zrp)
 (r67:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (r69:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r70:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r73:bZBi zK zL zF zs zd zrp zT zJ zw)
 (r74:bZBW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r75:bZAk zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r76:bZBo zK zL zF zs zA zaz zd zrp zw)
 (r77:bZBL zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r79:bZAu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r80:bZA9 zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r82:bZBA zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r83:bZAX zrp zd zg zzm zgg zyy)
 (r84:bZDP zzm zT zJ zgg zs)
 (r88:bZe zA zaz zd zF zy zyy zg)
 (r89:bZAL zd zF zzm zgg)
 (r92:bZHw zs zT zzm zph)
 (r93:bZy zzm zT zJ zgg zph)
 (r94:bZU zL zF zd zzm zyy zT zrp zph)
 (r95:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (r98:bZIG zd zzm)
 (r100:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (no:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(r700:zs>0)(r701:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(r702:zg<(2*(2*zgg+(1:ℤ))))(r703:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
 let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let zdq18:ℤ:=((zg-zyy)/2)
 let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 exact _uR (jYA zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zexc zg zgg zmx1 zmx22 zph zrp zs zw zy zyy zzm) (b 16 (b 8 (efI jVPw (l (q jVkh)) jVSH (l (q (a (a jVD1 jVU) jVAL))) (l (o jVCk (q (a (a jVSS jVBN) jVAq)))) jVCK jVdz jVFf) (b 12 (b 10 (b 9 jVeA jVd0) jVdr) (b 14 (b 13 jVB5 jVCY) (b 15 jVFy jVBy)))) (b 24 (b 20 (b 18 (b 17 jVCA jVBe) (b 19 jVMc (l (q (a jVki jVW))))) (b 22 (b 21 (l (o (q (a (a (a jVWc jVK) jVE) jVW)) (q (a (a (a (a jVwF jVE) jVK) jVAP) jVW)))) (l (q (a (a (a (a (a (a jVdo (m (-9) jVS)) jVWe) jVLV) jVCF) jVdp) jVGG)))) (b 23 (l (o (q (a (a jVeG jVq) jVBN)) (q (a (a (a jVL7 jVC) jVDj) jVR)))) (l jVPr)))) (b 28 (b 26 (b 25 (l (o (q (a (a (a (a (a (a (a jVQ9 jVBS) jVA0) (v 5)) (v 2)) (v 9)) jVDj) jVK)) (q (a (a (a (a (a jVBS jVA0) jVDS) jVi) (v 9)) jVK)))) jVBr) (b 27 jVBJ (l (q (a jVd1 jVk))))) (b 30 (b 29 jVKc jVeH) (b 31 (l (q (a jVD1 jVDf))) jVMd))))) (_c 0x85d9c26381efa7ebc62739b5e6b899c5eac9a17e737b21d8cd86e39f0c1a71fbe85da8a381efa7eb9f76d79ae268f1c41eac9a17e737d21bb970c1c50003dfc72f514d717a07edfa27399f6e7079c5ed77821d7430884cc3872f5c5cfdb3f7cf7f39cd453a1e89f6e707b5de28601099850000b00f68103dfc9435c5d9cf8c4e17885d7135bbcfdf39cce6f5c3c90dc21834a384c9438c4fdb3dece735c2d353465d0bf3f5ce2f39be10eb21bc970c5214352384c72f514e81fb7e89ef69a99ce6b839ad685f9fae717c21d64374850e382c0503f7d0bb5147038c4e1756bcfd75c2ce6f5c3f90dd53e18042a59c7efa8a3819ef718ae16c7ba32e85fc426737f21b847c313cf85ad0a1690503f7d45515c9438c4e1742eceeff457073f5e20b5c3d10d80c6947efa8a397a8a740fdbf44f7b4d4d707881cfd735ac10d8266941402c00007b408060) (_6 (_2 om124 om194) (_2 om353 om24) (_2 om600 (om40 r5)) (_2 (om99 r6) (om158 r11)) (_2 (om179 r12) (om3 r14)) (_2 r15 (om14 r16)) (_2 (om213 r17) (om269 r29)) (_2 (om166 r37) r42) (_2 r52 (om72 r56)) (_2 (om95 r60) (om195 r67)) (_2 (om355 r69) (om591 r82)) (_2 (om592 r83) (om601 r92)) (_2 (show (0<=-2+zT+2*zzm+2*zph+zL+zF+zd+(-4)*zgg+zg\/0<=2*zzm+2*zph+(-8)*zJ+(-1)*zrp+zd+zg) by clear*-r95;omega) mb.1) (_2 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_2 (show 0<=-1+zs by clear*-r700;omega) (show bZKX zM zC zd zF zg by clear*-r701;omega)) (_2 (show 0<=1+(-1)*zg+4*zgg by clear*-r702;omega) (show bZHD zJ zgg by clear*-r703;omega))) (by decide+kernel)
theorem uCgI{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (par:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bZDv zA zaz)
 (r6:bZCO zd zF zy zA zaz)
 (r9:bZDv zM zC)
 (r10:bZCI zM zC zd zF zg)
 (r11:bZDO zM zC zK)
 (r12:bZAq zL zF zM zC zd zg)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:((2*zzm)>=0))
 (r20:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (r21:bZDt zM zC zd zF zg zA zaz zT zJ)
 (r22:bZDD zd zF zg zA zaz zT zJ zM zC zgg)
 (r23:bZAJ zpi zA zaz zM zC zd zF zy)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:bZLC zgg)
 (r37:bZDl zT zK)
 (r41:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (r42:(zyy>=0))
 (r43:bZE9 zg zyy)
 (r48:bZf zK zA zaz zT zJ zd zg zL)
 (r49:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (r52:(zexc>=0))
 (r54:bZIV zgg zzm)
 (r55:bZFn zd zrp)
 (r56:bZET zrp zd)
 (r58:bZBq zg zT zJ zd zF zM zC zy zA zaz zrp)
 (r59:bZHL zd zg zgg zrp)
 (r60:bZp zK zL zF zs zA zaz zd zrp)
 (r67:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (r69:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r70:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r73:bZBi zK zL zF zs zd zrp zT zJ zw)
 (r74:bZBW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r75:bZAk zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r76:bZBo zK zL zF zs zA zaz zd zrp zw)
 (r77:bZBL zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r79:bZAu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r80:bZA9 zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r82:bZBA zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r83:bZAX zrp zd zg zzm zgg zyy)
 (r84:bZDP zzm zT zJ zgg zs)
 (r88:bZe zA zaz zd zF zy zyy zg)
 (r89:bZAL zd zF zzm zgg)
 (r92:bZHw zs zT zzm zph)
 (r93:bZy zzm zT zJ zgg zph)
 (r94:bZU zL zF zd zzm zyy zT zrp zph)
 (r95:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (r98:bZIG zd zzm)
 (r100:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (no:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(r700:zs>0)(r701:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(r702:zg=(2*(2*zgg+(1:ℤ))))(r703:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let zmx7:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
 let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let zdq18:ℤ:=((zg-zyy)/2)
 let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 exact _uR (jYA zA zC zF zJ zK zL zM zT zaz zd zdq17 zdq18 zexc zg zgg zmx1 zmx22 zmx7 zph zrp zs zw zy zyy zzm) (b 16 (b 8 (efI (l jVWk) (l (q (a (a (a (k 2) jVT) jVEC) (v 7)))) (l (o (q (a (a (a jVg jVBN) jVF) jVDS)) (q (a (a jVeK jVFk) jVF)))) (l (q (a (a jVWa jVEM) jVAG))) (l jVwL) (l (q (a (a (a jVc (v 7)) jVBS) jVA0))) jVCK jVdz) (b 12 (b 10 (b 9 (l (q (a jVNq jVM))) jVd0) jVdr) (b 14 (b 13 jVB5 jVk1) (b 15 jVCJ jVFy)))) (b 24 (b 20 (b 18 (b 17 jVBy (l (o (q (a (a jVL jVDS) jVR)) jVk2))) (b 19 jVEl jVPq)) (b 22 (b 21 jVBe jVMc) (b 23 (l (o (q (a (a (a (a (a jVvd jVAA) (v 9)) jVL) jVE) jVW)) (q (a (a (a (a jVwF jVE) jVL) jVAD) jVW)))) (l (q (a jVS jVr)))))) (b 28 (b 26 (b 25 (l (o (q (a (a (a (a (v 7) jVh) (v 5)) (v 2)) jVBN)) (q (a (a (a jVeG jVR) jVBN) jVAq)))) (l (q (a (v 9) jVFY)))) (b 27 jVBJ (l (q (a jVd1 jVN))))) (b 30 (b 29 jVKc jVeL) (b 31 (l (q (a (a (k 2) jVk) jVEC))) (l jVk3)))))) (_c 0x85d9c2639d9dde927ac8f119b626445c47ed8bae46b8fb61ec86e3361838a384c73b1cac88b5c8d71f493d45f39cdb1b4f8d71b38bc10e821b34a347d451cec72b3bbd24f222d45f6c6db174f8d7235c7e10dea6c306940002c0402020f7f1ced6634f3e23b42eceef596cfbb4ffdb0388dd9e36c4db0f143678c709a8aed85b60e3959116927a8be739ae369e7a7c6717821d043669468fa8aa2bb616395b60e7dda7fed81a696b8da79e7dba49ea2f82163c600016020101018222b0701181a444e7eda69e0f063044) (_6 (_2 om124 (show 0<=2+zmx7+4*zgg+zT by clear*-;omega)) (_2 om745 om353) (_2 om24 om729) (_2 (om40 r5) (om99 r6)) (_2 (om179 r12) (om3 r14)) (_2 r15 (om14 r16)) (_2 (om213 r17) (om746 r25)) (_2 (om269 r29) (om166 r37)) (_2 r42 (om408 r49)) (_2 r52 (om110 r55)) (_2 (om72 r56) (om95 r60)) (_2 (om355 r69) (om730 r92)) (_2 (show (0<=zT+zrp+zL+zF+(-2)*zzm\/0<=zrp+(-1)*zd+(-1)*zyy+(-2)*zzm+(-2)*zph) by clear*-r94;omega) (om407 r98)) (_2 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_2 (show 0<=-1+zs by clear*-r700;omega) (show bZKX zM zC zd zF zg by clear*-r701;omega)) (_2 (show 0<=2+(-1)*zg+4*zgg by clear*-r702;omega) (show bZHD zJ zgg by clear*-r703;omega))) (by decide+kernel)
theorem uCgK{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zw zy zyy zzm:ℤ}
 (par:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bZDv zA zaz)
 (r6:bZCO zd zF zy zA zaz)
 (r9:bZDv zM zC)
 (r10:bZCI zM zC zd zF zg)
 (r11:bZDO zM zC zK)
 (r12:bZAq zL zF zM zC zd zg)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:((2*zzm)>=0))
 (r20:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (r21:bZDt zM zC zd zF zg zA zaz zT zJ)
 (r22:bZDD zd zF zg zA zaz zT zJ zM zC zgg)
 (r23:bZAJ zpi zA zaz zM zC zd zF zy)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*(1:ℤ))+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:bZLC zgg)
 (r37:bZDl zT zK)
 (r41:((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((2*(1:ℤ))+(4*zgg)))))))))
 (r42:(zyy>=0))
 (r43:bZE9 zg zyy)
 (r48:bZf zK zA zaz zT zJ zd zg zL)
 (r49:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (r52:(zexc>=0))
 (r54:bZIV zgg zzm)
 (r55:bZFn zd zrp)
 (r56:bZET zrp zd)
 (r58:bZBq zg zT zJ zd zF zM zC zy zA zaz zrp)
 (r59:bZHL zd zg zgg zrp)
 (r60:bZp zK zL zF zs zA zaz zd zrp)
 (r67:((-(((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (r69:((((-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r70:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r73:bZBi zK zL zF zs zd zrp zT zJ zw)
 (r74:bZBW zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r75:bZAk zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r76:bZBo zK zL zF zs zA zaz zd zrp zw)
 (r77:bZBL zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r79:bZAu zK zL zF zs zA zaz zd zrp zT zJ zw zexc)
 (r80:bZA9 zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r82:bZBA zK zL zF zs zA zaz zd zrp zT zJ zw)
 (r83:bZAX zrp zd zg zzm zgg zyy)
 (r84:bZDP zzm zT zJ zgg zs)
 (r88:bZe zA zaz zd zF zy zyy zg)
 (r89:bZAL zd zF zzm zgg)
 (r92:bZHw zs zT zzm zph)
 (r93:bZy zzm zT zJ zgg zph)
 (r94:bZU zL zF zd zzm zyy zT zrp zph)
 (r95:bZW zL zF zd zgg zzm zg zyy zT zJ zrp zph)
 (r98:bZIG zd zzm)
 (r100:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*(1:ℤ))+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy))))))
 (no:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*(0:ℤ)))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*(0:ℤ)))+(1*zT))+(2*zw))+(1*zexc))<0))(r700:zs>0)(r701:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg)))(r702:zg>(2*(2*zgg+(1:ℤ))))(r703:8*zJ>(2*(2*zgg+(1:ℤ)))):False:=by
 let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
 let zmx5:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
 let zmx6:ℤ:=(max (2*zA+zaz+3*0) (zmx5))
 let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
 let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
 let zdq18:ℤ:=((zg-zyy)/2)
 let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
 let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
 let zmx24:ℤ:=(min (zdq23) (zM+zC+2*0-0))
 let zmx25:ℤ:=(max (0) (-1+2*zA+zaz+zmx24))
 let zmx26:ℤ:=(min (zmx25) (0+2*zd+zF+2*zyy))
 exact _uR (jYT zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zdq23 zexc zg zgg zmx1 zmx22 zmx24 zmx25 zmx26 zmx5 zmx6 zph zpi zrp zs zw zy zyy zzm) (ef6 jVB2 jVWi jVNs (l (q (a (a jVO jVKZ) jVCO))) (l (q (a (a (a (a (a (a (a jVO jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVd))) (l (o (q (a (a jVb jVKa) jVBY)) (q (a (a (a (a (a (a (a jVb jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jVw)))) jVMO (l (o (q (a (a jVR jVAI) (v 8))) jVRX)) (l jVkc) jVSH (l (q (a (a jVEG jVa) jVAL))) (l (o jVCh (q (a (a (a jVn jVF) jVCe) jVBN)))) (l jVke) (l jVkf) (l (q (a jVi jVL))) (l (o (q (a jVh jVk)) (q jVkn))) (l (q jVv4)) (l (q (a jVx jVS))) (l (q (a (a jVWs (v 2)) jVBf))) (l (o jVj2 (q (a (a jVd9 jVH) jVCE)))) jVCK (l (q (a (a (a jVJE jVd) jVAN) jVA))) jVFf jVSO jVCD jVCV jVCl (l jVPE) (l (q (a jVGe jVEP))) jVCP jVFy (l (o jVED (q (a (a (a jVwA (v 8)) jV6) jVJf)))) jVC2 (l (o jVED jVEz)) (l (o (q jVvb) (q jVWZ))) (l (o (q (a (a jVM jVDS) jVy)) (q jVSP))) jVCJ (l (o (q jVGc) jVDA)) (l (q (a (a (a jVNo jVAX) jVAA) jVu))) (l (o (q (a (a (a jVWc jVM) jVE) jVu)) (q (a (a (a (a (a (a (a jVLT jVCE) jVF) jVDS) jVE) jVM) jVAP) jVu)))) (l (o (q (a (a (a jVV jVC) jVo) jVCe)) (q (a (a (a jVNB jVC) jVCs) jVy)))) (l (o (q (a (a (a (a (k 2) jVCM) jVa) jVs) (v 9))) (q (a (a (a (a (k 2) jVCM) jVa) jVo) jVCe)))) (l (o (q (a jVw jVMq)) (q (a jVo jVa)))) (l (q (a jVm jVZ))) (l (o (q (a (a (a (k 1) jVAj) jV1) jVBC)) (q (a (a (a (k 1) jVAj) jV1) jVp)))) (l (o (q (a jVf jVBC)) (q (a (a jVJ9 jVf) jVAn)))) (l (q (a (v 9) jVJm))) (l (o (q jVMZ) (q (a (a (a (a (a (a (a (a (k 8) jV6) jVJf) jVBf) jVAI) (v 8)) jVAy) jVe) jVx)))) jVBr (l (q (a (a (a (a (a (a jVGu jVBt) jVPF) (v 7)) jVEM) jVBn) jVq))) (l jVLq) jVeM (l (q (a (a jVAa jVM) jVCs))) jVSW (l (o (q (a (a (a (a (a (a jV2 jVAu) jVC) jVo) jVE) jVm) jVLK)) (q (a (a (a (a (a jVAl (v 9)) jVM) (v 5)) jVX) jVIz)))) (l (o (q (a (a (a (a (a jVOV jVAN) jVA) jVCF) jVEO) jVD)) (q (a (a (a (a (a (v 4) jVAI) (v 8)) jVPd) jVEM) jVB)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVCS jVAN) jVA) jVh) jVl) jVW) jVy) jVAx) (v 1)) jVAF) jVEa)) (q (a (a (a (a (a (a (a (a (a (a (k 8) jVAI) (v 8)) jVi) jVS) jVx) jVa) jVAy) jVe) jV6) jVJf)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVGN jVAI) (v 8)) jVF) jVDS) jVB9) jV8) jVo) jVu) jVAv) jVB3) jVUR) jVGk)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVHe) jVAN) jVA) (v 7)) jVD0) jVB0) jV7) jVM) jVz) jVA8) jVBt) jVPF) jVOj))))) (_c 0x1c76b95c5361a0632186b95c52e1a0631276a39d3a71ba3c6869a3fea378231008828fe33a1d0c7433c89f6d5cdd7434d25f51edb5b3a0cc7b047228bc1f34e0564fe3494db53588db4f431d0cf497d47b227d47f3a0e293478cc7b247018821f3ce07813125334bce87434d25f51edb5b3a0e28f247208d8928721fc6743a18e867913edab9baed9798f6d6bb696da39e161384c0f82a6a40ac9fc6697b6a6b11b69e6eba19e863913f13f98f6da5b68e785a23809c26088e481e04c494cd2f3a1d0d3425e27b5d0d47b3c2c91c84e131270e41107f1a3d673fb6868ff8a380bc1014e1c0473a8d62f79d0f4ec4ee67babd692b82e0a9250bc3f8c8e36c9db3f6cacce3417db3b38dd1e35d0cc7b5cfcf033c2c11b84e2898223d23f8c8e36c9db3f6cacce3417db3b38dd1e35d0cc7b5cfcf0b89cc11b8227088083d21103610cf6cccc1f31eccf3646e08cc5286e09c239d46b17bd2533a1db37338d05f433e26f89ad5eb375d477434cf03044c0fa0508c20dd0cb5ced737519c997899d257898cdd7497d4773c0f913421534a20dd0cb5ced737519c9975ccdb33434d25f51dcf03e44d487cc280a106ea3199c71aa0be99ba4b66eba12ea3b9e06c899d0a16501c24ed473a7635432d257496e25f51bc91880649449da8e74ec6a865ae66b9fa4b6a379231246028b97a186a3592e6d91a18e671c6ab93a4a699ba8e6d8f9d0e92d9bae84ba8de18a4301c5cbca4f17bce87a7635432d257496cdd76cbd4173c2ce833e1c1188227014f38837432d73b5cdd467417d73364fcdd7425d257505cf0b3a0c9189227042a71c05172f595cdd7430c8e325cdb23431cce38d5727425d4634cdcf0b896e257894db1f046298c0704e08801086184a08c250541c76b95ae4f12785220c2810c3892c340860f8a33a0be1904302c38ed463891c2d0c6168290e3b518c2c086160861c4861a043084) (_6 (_q om593 om183 om124) (_4 om482 om733 om483 om594) (_q om484 om194 om353) (_4 om24 om600 om405 om354) (_q om595 om485 om486) (_4 (show bZAt zmx26 zmx25 by clear*-;omega) om735 om487 (om40 r5)) (_4 (om99 r6) (om158 r11) (om179 r12) r15) (_4 (om14 r16) (om213 r17) (om488 r23) (om12 r24)) (_q (om269 r29) (om166 r37) (show (0<=(-1)*zg\/0<=8+(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg) by clear*-r41;omega)) (_4 r42 (om38 r43) (om727 r48) (om408 r49)) (_q r52 (om743 r54) (om195 r67)) (_4 (om355 r69) (om592 r83) (show (0<=2+4*zgg+zyy+(-1)*zrp+zd\/0<=2+4*zgg+zyy+(-1)*zg+(-2)*zzm) by clear*-r83;omega) (show (0<=(-1)*zy+4*zyy\/0<=(-1)*zg+zyy) by clear*-r88;omega)) (_q (om601 r92) (show (0<=1+2*zgg+(-1)*zzm+(-4)*zJ\/0<=1+2*zgg+(-1)*zzm+(-1)*zph) by clear*-r93;omega) (show (0<=zph+(-4)*zJ\/0<=-1+zzm+zph+(-2)*zgg) by clear*-r93;omega)) (_4 (om407 r98) (show (0<=(-2)*zM+(-1)*zC\/0<=8+2*zd+16*zgg+2*zyy+2*zA+zaz+(-2)*zM+(-1)*zC+(-1)*zmx26) by clear*-r100;omega) mb.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_4 (show 0<=-1+zs by clear*-r700;omega) (show bZKX zM zC zd zF zg by clear*-r701;omega) (show bZH7 zg zgg by clear*-r702;omega) (show bZHD zJ zgg by clear*-r703;omega)) (_4 _T _T _T _T)) (by decide+kernel)
private def uAWH:RArray Formula:=(b 153 (efBd (l (q (a (a jVGO jVm) jVAD))) jVcO (l (q (a jVm jVAL))) jVDO (l (q (a (a jV3 jVB3) jVCB))) (l (o jVEZ (q (a (a jV5 jVBt) jVDC)))) (l (q (a jVAm jVI))) (l (q (a (a jVAm jVCB) jVm))) (l (o (q (a jVAQ jVN)) (q (a (a jVAQ jVDC) jVX)))) jVJH (l (q (a (a (a jVAZ jVDC) jVI) (v 9)))) (l (o jVJv (q (a (a (a jVA1 jVCB) jVN) jVC)))) (l (q (a jVMN jVA7))) (l (q (a jVRx jVIu))) (l (q (a (a (a jVAb jVB3) jVC) jVf))) (l (o (q (a jVSA jVHZ)) (q (a (a (a jVBH jVBt) (v 9)) jVp)))) (l (q (a jVAY jVC))) (l (q (a jVAY jVBH))) (l (o (q (a jVAp (v 9))) (q (a jVAp jVAb)))) (l (q (a (a jVA3 jVBG) (v 3)))) (l (q (a (a jVA3 jVU) (v 4)))) (l (o (q (a (a jVBQ jVB6) jVP)) (q (a (a jVBQ jVR) jVY)))) (l (q (a (a jVBM jVBg) jVNL))) (l (q (a (a jVBM (v 0)) jVBk))) (l (o (q (a (a jVBT jVBZ) jVda)) (q (a (a jVBT jVj) jVBq)))) jVjN (l jVbJ) jVjK jVhS (l (q (a (a (a jVGS jVDC) jVI) (v 9)))) (l (o jVEz (q (a (a (a jVJN jVCB) jVN) jVC)))) (l jVin) (l (q (a jV1 jVO))) (l (q (a jV1 jVU))) (l (o (q (a jVt jVb)) (q (a jVt jVR)))) jVVc jVbt jVVY jVbv (l (q (a (a jVO jVC7) jVAo))) (l (q (a (a jVH6 jVBw) jVAz))) (l jVio) (l (q (a (a jV4 jVBG) (v 3)))) (l (q (a (a jV4 jVU) (v 4)))) (l (o (q (a (a jV0 jVB6) jVP)) (q (a (a jV0 jVR) jVY)))) jVEx (l (q (a jVAC jV0))) (l (o jVFK (q (a jVAR jV4)))) jVD7 (l (q (a jVAO jVBV))) (l (o jVFD (q (a jVAW jVBj)))) (l (q (a jVVj jVAs))) (l (q (a jVRt jVAt))) (l (q (a jVAU jVh))) (l (q (a jVUu jVI))) (l (o (q (a jVAK jVi)) (q (a (a jVAc jVAK) jVN)))) jVEK (l (q (a (a jVJR jVC) jVAU))) (l (o jVFW (q (a (a jVNM (v 9)) jVAK)))) (l (q (a jVAd jVAB))) (l (q (a (a jVY1 jVA5) jVLF))) (l (o (q (a jVAM jVAS)) (q (a (a (a jV2 jVAM) jVBK) jVeN)))) (l (o jVDN (o (q (a jVGO jVm)) (q (a (a jVDq jVX) jVAH))))) jVDD jVB5 (l (q (a (a jVRS jVIJ) jVB4))) (l (q (a (a (a jVC jVp) jVGD) jVBW))) (l (q (a (a jVCB jVBK) jVA4))) (l (q (a (a jVDC jVA5) jVBI))) jVCR (l (q (a jVm jVUf))) (l jVk4) (l (q (a jVs jV3))) jVUd (l (q (a (k 1) jVB4))) jVA9 jVBh jVdS (l (q (a (a jVA5 jVAA) jVj))) (l (q (a (a jVBK jVAG) (v 0)))) (l (q (a jVRn jVA2))) (l (q (a jVJj jVBD))) (l (o (q (a (a jVCB jVm) jVN)) (q (a (a (a jVCB jVm) jVC) jVAV)))) (l (q (a (a jVAm (v 9)) jVAr))) (l (q (a (a jVwM jVS) (v 2)))) (l (q (a jVBZ jVAp))) (l (q (a jVBg jVAY))) (l (q (a (a (k 1) jVBZ) jVBk))) (l (o (q jVBL) (q (a jVBL jVA3)))) jVCH jVBy (l (q (a jVBW jVz))) (l (q (a jVB4 jVu))) (l jVip) (l (q (a jVj jVd))) jVZB (l (q (a (v 4) jVv))) (l (q (a jVBZ jVBA))) (l (q (a (a jVwM jVL) (v 2)))) (l (o jVDJ (q (a (a jVIs (v 9)) jV7)))) (l (q jVBw)) (l (o jVDJ (q jVC7))) (l (q (a (a (a jVAx jV9) jV6) jVBA))) (l (q (a (a (a jVAy jVv) jVAF) jVBC))) (l (q (a (a (a (a (a jVAk jVBK) jVA4) jVV) jV6) jVBA))) (l (q (a (a (a (a (a jVAh jVA5) jVBI) jVs) jVAF) jVBC))) (l (q (a (a (a (a (a (v 5) jVBK) jVA4) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a jVE jVA5) jVBI) (v 4)) jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVBK) jVb) jVC7) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVA5) jVO) jVBw) jVC) jVP))) jVJk jVI3 jVHf jVI5 (l jVbo) jVHE jVCU (l (o (q jVC) jVLd)) (l (o jVCj (q jVB6))) jVIE jVGp (l (q (a (a jVD jVCe) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jVv) jVGL) jVHA) jVFN) jVcL) jVAg) jVBF))) (l (q (a jVby jVBb))) (l (o (q (a (a jVbu (v 7)) jVBb)) (q (a jVwN jVBb)))) (l (o (q (a (a jVUm (v 6)) jVBb)) (q (a jVwN jVBb)))) (l (q (a (a (a (a (a (a (a (m 7 jVv) jVIz) (m (-6) jVAw)) jVD) jVGD) jVBF) jVAV) jVKd))) (l (q (a (a (a (a (a (a (a (a (m 12 jVv) jVGL) (m (-10) jVAw)) jVDo) jVAg) jVBY) jVAV) (v 4)) jVKd))) (l (q (a (a (a (a (a (a (a (a (m 38 jVv) (m (-21) jVV)) (m (-43) jVAw)) jVJh) (m 24 jVA5)) (m 34 jVK)) jVFJ) jVKL) (m 32 jVBb)))) (l (q (a (a (a (a (a (a jVRU jVBp) jVLo) jVA5) jVAg) jVBR) jVKd))) (l (q (a (a (a (a (a (a (a (a (a jVID jVIz) (m (-8) jVAw)) jVAG) jVA5) jVEC) jVBY) jVAV) jVKd) jVBX))) (l (q (a (a (a (a (a (a (a (a (a (m 16 jVv) jVPF) (m (-16) jVAw)) jVMf) jVA5) jVIp) jVEp) jVBC) (m 4 jVBb)) jVW))) (l (q (a (a (a (a (a (a (a jVRU jVIz) (m (-6) jVAw)) (m 3 jVA5)) jVIp) jVDz) jVBC) (m 4 jVBb)))) (l (q (a (a (a (a (a (a (a (a (m 16 jVv) (m (-5) jVV)) (m (-18) jVAw)) jVMf) jVA5) (m 10 jVK)) jVEp) jVeE) (m 6 jVBb)))) (l (o (q (a (a jVII jVA4) jVMY)) (q (a (a jVII jVA2) jVeN)))) (l (o (q (a (a (a jVBD jVLF) jVe) jVB)) (q (a (a (a jVU jVBw) jVb) jVB6)))) (l (o (q jVwO) (q (a jVAw jVAR)))) (l (o (q jVwO) (q (a jVBL jVAC)))) (l (o (q jVwP) (q (a jVAw jVAR)))) (l (o (q jVwP) (q (a jVBL jVAC)))) (l (o (q (a (a (a jVER jVf) jVIJ) (m (-4) jVBw))) (q (a (a jVRS jVIJ) jVEb)))) (l (o (q (a jVGV jVC7)) (q (a (a (a jVEn jVC) jVp) jVGD)))) (l (o (q (a (a jVcR jVAA) jVda)) (q (a (a jVA5 jVAA) jVEL)))) (l (o (q (a (a (a (a jVRS (m (-3) jVA5)) (m (-4) jVBw)) jVAG) jVNL)) (q (a (a (a (a jVRS jVIJ) jVBs) jVAG) jVNL)))) (l (q (a jVAw jVAW))) (l (q (a jVBL jVAO))) (l (o (q (a (a (a (a (a jVs jVBK) jVFL) jVAl) jVe) jVB)) (q (a (a (a (a jVs jVBK) jVFL) jVeN) jVPN)))) (l (o (q (a (a (a jVeO jVV) jVA5) jVMY)) (q (a (a jVeO jVeN) jVPN)))) (l (o (q (a (a (a (a jVKN jVV) jVA5) jVA2) jVBI)) (q (a (a (a (a jVKN jVAV) jVe) jVB) jVBI)))) (l (q (a jVB jVFL))) (l (o jVDN (q (a (a (a (a (a jVRu jVGI) jVLF) (v 9)) jVm) jVAd)))) (l (q (a (a (a (a (a (a (a (a (a (a jV2 jVB8) jVV) jVHa) jVD) jVBK) jVDP) jVAr) jVY) jVPh) jVx))) jVHp) (b 230 (b 191 (b 172 (b 162 (b 157 (b 155 (b 154 (l jVRp) (l jViN)) (b 156 jVKx jVCn)) (b 159 (b 158 jVJX (l (o (q (a jVGC jVAL)) (q jVWt)))) (b 160 (l (o (q (a jVC jVAg)) (q (a jVER jVAi)))) (b 161 (l (o (q (a (k 7) jV9)) (q (a jVBc jVv)))) (l jVeP))))) (b 167 (b 164 (b 163 jVHr (l (o (q (a (a jVQ jVE) jVAX)) (q (a (a jVFH (v 5)) jVAe))))) (b 165 (l (o (q (a jVQ jVAj)) (q (a jVFH jVAn)))) (b 166 (l (o (q (a jVCS jVY)) (q (a (k 8) (v 4))))) (l (o (q jVIi) (q jVKB)))))) (b 169 (b 168 jVKw (l (o (q (a jVAc jVy)) (q jVGS)))) (b 170 (l jVib) (b 171 (l (o (q (a jVEU jVQ)) (q (a jVE7 (v 6))))) (l (o (q (a jVEU jVm)) (q (a jVE7 jVX))))))))) (b 181 (b 176 (b 174 (b 173 (l (o (q (a (k 9) jVAR)) (q (a jVDK jVAC)))) (l (o (q (a (k 20) jVs)) (q (a jVG2 jVV))))) (b 175 (l (o (q jVWu) (q (a jVBE jVf)))) (l jVux))) (b 178 (b 177 (l jVr9) jVE6) (b 179 (l (o (q (a (k 8) jVH)) (q (a jVCS (v 2))))) (b 180 jVIc (l jVwQ))))) (b 186 (b 183 (b 182 (l (o (q (a jVCN jVJ)) (q (a (k 6) jVG)))) (l jVZe)) (b 184 (l (o (q (a jVEV jV5)) (q (a jVFS jV3)))) (b 185 (l (o (q (a jVE7 jV4)) (q (a jVEU jV0)))) (l (o (q (a (k 69) jVBH)) (q (a (k (-70)) jVAb))))))) (b 188 (b 187 (l (o (q (a jV2 jVCC)) (q jVBb))) (l (o (q (a jVCS jVAm)) (q (a (k 8) jVAQ))))) (b 189 (l (o (q (a jVCS jVJ)) (q (a (k 8) jVG)))) (b 190 (l (o (q (a (k 3) jVBK)) (q (a jVBE jVA5)))) (l (o (q (a (k 9) jVDC)) (q (a jVDK jVCB)))))))))) (b 210 (b 200 (b 195 (b 193 (b 192 (l (o (q (a jVC3 jVAW)) (q (a jVD2 jVAO)))) (l (o (q (a (k 80) jVAp)) (q (a (k (-81)) jVAY))))) (b 194 (l jVYs) (l (o (q (a jVDv jVBQ)) (q (a jVFR jVA3)))))) (b 197 (b 196 (l (o (q (a (k 85) jVBT)) (q (a (k (-86)) jVBM)))) (l (o (q (a jVD3 jVo)) (q (a jVD4 jVM))))) (b 198 (l (o (q (a jVFn jVBj)) (q (a (k 16) jVBV)))) (b 199 (l jVwR) (l jVwS))))) (b 205 (b 202 (b 201 (l (o (q (a (k 6) jVBK)) (q (a jVCN jVA5)))) (l (o (q (a (k 96) jVBg)) (q (a (k (-97)) jVBZ))))) (b 203 (l (o (q (a jVF8 jVY)) (q (a jVEW (v 4))))) (b 204 (l (o (q (a jVEF jVBL)) (q (a jVE8 jVAw)))) (l (o (q (a (k 26) jV9)) (q (a jVHP jVv))))))) (b 207 (b 206 (l (o (q (a jVCN jVP)) (q (a (k 6) (v 3))))) jVJ5) (b 208 (l (o (q (a (k 7) jVe)) (q (a jVBc (v 1))))) (b 209 (l (o (q (a (k 117) jVBH)) (q (a (k (-118)) jVAb)))) (l (o (q (a (k 44) jVs)) (q (a (k (-45)) jVV))))))))) (b 220 (b 215 (b 212 (b 211 (l (o (q (a (k 30) jVQ)) (q (a jVJ7 (v 6))))) (l (o (q (a jVDv jVDC)) (q (a jVFR jVCB))))) (b 213 (l jVrr) (b 214 (l (o (q (a jVEW jVH)) (q (a jVF8 (v 2))))) (l (o (q (a (k 34) jVm)) (q (a jVJW jVX))))))) (b 217 (b 216 (l (o (q (a jVEW jVA)) (q (a jVF8 (v 8))))) (l (o (q (a jVF7 jVAm)) (q (a (k 17) jVAQ))))) (b 218 (l (o (q (a (k 144) jVAp)) (q (a (k (-145)) jVAY)))) (b 219 (l (o (q (a jVHP jV4)) (q (a (k 26) jV0)))) jVCf)))) (b 225 (b 222 (b 221 (l (o (q (a (k 26) jVA)) (q (a jVHP (v 8))))) (l (o (q (a (k 9) jVR)) (q (a jVDK jVU))))) (b 223 (l (o (q (a (a (a (a jVAr (v 6)) (v 9)) jVAP) jVCB)) (q (a (a (a (a (a jV2 jVAV) jVQ) jVC) jVAL) jVDC)))) (b 224 (l (o (q (a (k 6) jVo)) (q (a jVCN jVM)))) (l jVdG)))) (b 227 (b 226 (l (o (q (a (a jVb jVBw) jVAz)) (q (a (a jVGV jVC7) jVAo)))) (l jVps)) (b 228 (l jVSC) (b 229 jVhI (l (o (q (a jVD2 jVAm)) (q (a jVC3 jVAQ))))))))))) (b 268 (b 249 (b 239 (b 234 (b 232 (b 231 (l (o (q (a (k 7) jVR)) (q (a jVBc jVU)))) (l (o (q (a jVBc jVP)) (q (a (k 7) (v 3)))))) (b 233 (l (o (q jVeQ) (q (a jVFn (v 2))))) (l jVYr))) (b 236 (b 235 (l (o (q (a jVJz jVAm)) (q (a (k 19) jVAQ)))) (l (o (q (a (k 20) jVA)) (q (a jVG2 (v 8)))))) (b 237 (l (o (q (a (k 19) jVe)) (q (a jVJz (v 1))))) (b 238 (l (o (q (a (k 41) jV9)) (q (a jVJY jVv)))) (l jVwT))))) (b 244 (b 241 (b 240 (l (o (q (a (k 41) jVm)) (q (a jVJY jVX)))) (l (o (q (a (k 42) jVQ)) (q (a jVOd (v 6)))))) (b 242 (l (o (q (a (k 62) jV5)) (q (a (k (-63)) jV3)))) (b 243 (l (o (q (a (k 168) jVBH)) (q (a (k (-169)) jVAb)))) (l jVrq)))) (b 246 (b 245 (l (o (q (a (k 64) jV5)) (q (a (k (-65)) jV3)))) (l (o (q (a (k 172) jVAp)) (q (a (k (-173)) jVAY))))) (b 247 (l (o (q (a jVH3 jV4)) (q (a (k 32) jV0)))) (b 248 (l (o (q (a jVEV jVDC)) (q (a jVFS jVCB)))) (l (o (q (a (k 34) jVAR)) (q (a jVJW jVAC))))))))) (b 258 (b 253 (b 251 (b 250 (l jVwU) (l (o (q (a (k 181) jVBT)) (q (a (k (-182)) jVBM))))) (b 252 (l (o (q (a jVEN jV1)) (q (a jVET jVt)))) (l jVZf))) (b 255 (b 254 (l jVp3) (l (o (q (a (k 37) jVAW)) (q (a jVL0 jVAO))))) (b 256 (l (o (q (a (k 36) jVBQ)) (q (a (k (-37)) jVA3)))) (b 257 (l (o (q (a (k 197) jVBg)) (q (a (k (-198)) jVBZ)))) (l (o (q (a jVEU jV1)) (q (a jVE7 jVt)))))))) (b 263 (b 260 (b 259 (l jVp5) (l (o (q (a (k 39) jVBQ)) (q (a (k (-40)) jVA3))))) (b 261 (l (o (q (a jVA1 jVBO)) (q (a jVUr jVA7)))) (b 262 (l (o (q (a jVJN jVAT)) (q (a jVa jVAf)))) (l (o (q (a jVHP jVJ)) (q (a (k 26) jVG))))))) (b 265 (b 264 (l jVp7) (l (o (q (a jVJY jVBj)) (q (a (k 41) jVBV))))) (b 266 (l (o (q (a (k 224) jVBT)) (q (a (k (-225)) jVBM)))) (b 267 (l jVQJ) (l jVp8))))))) (b 287 (b 277 (b 272 (b 270 (b 269 (l (o (q (a (k 43) jVBL)) (q (a jVOb jVAw)))) (l (o (q (a jVC3 jV1)) (q (a jVD2 jVt))))) (b 271 (l (o (q (a (k 30) jVr)) (q (a jVJ7 jVc)))) (l (o (q (a (k 63) jV9)) (q (a jVPQ jVv)))))) (b 274 (b 273 (l (o (q (a (k 63) jVQ)) (q (a jVPQ (v 6))))) (l (o (q (a (k 252) jVBg)) (q (a (k (-253)) jVBZ))))) (b 275 (l (o (q (a jVPQ jVY)) (q (a (k 63) (v 4))))) (b 276 (l (o (q (a (k 32) jVH)) (q (a jVH3 (v 2))))) (l (o (q (a (k 32) jVA)) (q (a jVH3 (v 8))))))))) (b 282 (b 279 (b 278 (l (o (q (a (k 31) jVe)) (q (a jVLz (v 1))))) (l (o (q (a jVFn jVP)) (q (a (k 16) (v 3)))))) (b 280 (l (o (q (a (k 16) jVb)) (q (a jVFn jVO)))) (b 281 (l jVpy) jVJg))) (b 284 (b 283 (l (o (q (a (a (a (v 9) jVJ) jVI) jVm)) (q (a (a (a jVDq jVG) jVN) jVX)))) (l (o (q (a (a (k 2) jVC) jVAg)) (q (a (a jVAa (v 9)) jVAi))))) (b 285 jVEf (b 286 jVGb (l jVeR)))))) (b 297 (b 292 (b 289 (b 288 (l jVYj) jVH4) (b 290 (l (o (q (a (k 7) jVo)) (q (a jVBc jVM)))) (b 291 jVk5 (l jVTH)))) (b 294 (b 293 (l jVeS) (l jVbE)) (b 295 (l jVho) (b 296 jVHG (l jVaj))))) (b 302 (b 299 (b 298 (l jVwV) (l (o (q (a (a (k 8) jVA1) jVBO)) (q (a (a jVCS jVAZ) jVA7))))) (b 300 (l jVZm) (b 301 (l (o (q (a jVD4 jVJ)) (q (a jVD3 jVG)))) (l jVpz)))) (b 304 (b 303 (l (o (q (a jVEU jVA)) (q (a jVE7 (v 8))))) (l (o (q (a (k 6) jVR)) (q (a jVCN jVU))))) (b 305 (l jVag) (b 306 (l (o (q (a (k 6) jVP)) (q (a jVCN (v 3))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (v 1) (m (-5) (v 3))) jVAu) jVF) jVAF) jVB) jVo) jVBI) jVBD) jVv) jVs) jVX) jVGD) jVBL) jVBb) jVBw) jVB6)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVKA (m 5 (v 3))) jVAl) (v 7)) jV6) jVD) jVM) jVA4) jVA2) jV9) jVV) jVm) jVIJ) jVAw) jVCC) jVC7) jVBG)))))))))))))
private noncomputable def uAWH_e:RArray Gap74RePair.EncF:=Gap74RePair.encTree32 uAWH
private theorem uCqX{c:Context}(h:_pE c (_sE false 61 (_sE false 55 uAWH_e))):False :=
 _R (_d 282 (_d 153 (_c 0x209) (_d 222 (_d 28 (_c 0xa6819a054801a0848c8078c359a96c3398065ff987669410766b1b0f711b4b8a85207c36782d20907c0085388989236813f830bccc7d8751a26e7a79cae645fb3e97f17462285a974218930ee89d8d29899ec6c399be6ca547193118fcc1f1441daa5675dba46b130bd84c8b4bad51bb973df27838a806ad4c3dd1f341cec3406cc4b3d7cda3581850c968ad9ea65f1ecbc6a16f129725288a3115954b4c3e01ab452036f4ac547af9b461864b456cf532f8e96f129725288a31048162626239236807ab4c1d51ebe289d7484da332dd30b542ca2fe67d2f3cfa53e5cfbfcf9e10487c18d698988ef8c4b18fdad144eba4265baa567afa4652972e7b24f071c051282623e78c7e657a60e41daa567afac4c2f61322cda3542cc2b9974bb27dc973c1e70c88050260e2e7a2ae0a5936af61546ccc3394cc2ba1a74bec3e8cca7d09d9b3ed73e78356290188de08c98be18fc31746cf4b395c83b4c0cc1b44dce538c4697c50bc4f9e0c38de26007d47c03c61ad867153d2ffd8aa397d6eefb6dba5fb3685a7a74043fb33d9090483e8989237e0cc7d865b90af4ad7a5fb3685934684a5003a4710ea03721a0161321ca6b16acdeb744c69743cdf3252a069050a1ef85af02701544dd0b306cbefca5863652d72e95214b38bf784a9fa01f30983e2d5981e5f5ba0e67de0a6159aa6321984edeee9b34bdaeeed2b92d7a52bd1a15148cb3321d14f725cc03c0ca8cc62c9e5a321aa0e60d829705286946599228a7e1a601985780663164f2d190d507306c14b829434a378940e60f9e10c63143cd10c43de3b62d7a5ea75686bcda008386417ee2938a7e6f5833948cf7acfa5f59f4b63d3a54738bf72829f9bd60ce52751e0a2839a1facfa5f59f4b63d3a54a39f14c130a3a969e1a6158a33ed85f306d85bca6d9f4bf33e96e746959974a5e6cf872c65980c02f3aa266158cc62c9e5a321aa0e60d8297052809f0c39280f9e50cafc130a3a969e1a61599f6c2f9836c2de53f2e978cda5a39f4ad8b9f0e48641cc3e06e00b94513c9b36a9fa01e42d8b26617a5f66219eae8a381a109297b974a9a5188fe0cd72a4cebf254e434bacc2f342dcab2fac858cd9ec6930e0a8327987eec99664d98cce3f78424a5fe5d2a4145800799e67173fdcfb5830dbd2c899f65f9a0466a9d33e97c7469530a311fc01280d82d4f497e6665b09ea8f9c86c2b97d792e97acd9ece29142a244d9b54fd00f73dc0973cc5ab04f4b22a9d8ce67ab8afe4a5d01934014045458188fa89bee6599226cd991e61d9a9f5857f614c7a13cc285e4f338860a4c0f4bbce439cd5a5f77af4af4ba1749f420e922c9e6711eac3052eece6ad2f6dd7a56942d3a3420c90f801e46d32ccc4b170cd9b147f510191c8d703494bdcba5493d967014045458188fa89bee659bb264798766a790303c57f614c93d8f4279870bc9e50100a4c0f4bbce439cd5a5f77af4af4ba1749f424feacf63ac8b279403d5900a5dd9cd5a5edbaf4ad285a74684ff467b1961f06e0f81d401840416cf89016f0a5be80f9916e6faa665f5fc1b34be8adba56e11a32cd1a17769d09ebeccf65345fb9807669bd66f997e6e6d9d6e80fb09e64591bbe96e97f205da576c9d0ba9ab425b3e81fa0b73d98d2482fddf0b5e11e530bcc03084a37319cd5f394f23697150aaa10c39262284a00568c804442d173c6174b9d52f30ed40e2de9a06335a5b67598caf47ab4bd33e84997409c73086a9785a43fa81c5bd340c66b4b6ceb3195e395697c4da121368130e0f0d82d2552d5966a5ae663f6358cc8b732eff5697a4a74a566d194a00c4914250495f1806657a8355c95d0691f4b90a6a10838641f02fdc5d407a5b98e751983689b9be632bce6d2f168d2a0a1494210652c088a27680db9864f0633e353c63b6645cf549cd76191cbf3af4c1bacda5c94a1a8330e05b43c78392cf43198cf4b37bf2d4b7d52372edcb74b6cf53a4da5eb3694e0da1b25cd66a46599a9e31d9c96d6b966683a3ae5793fe286474b6cf53306cbf3652eca521492072484e09e0bf733fd00f564a8bce6d59e9e60d9856e53c8ba5ed3e0f459c3e12824af863b32bc9535725322ea3697050b21b3e1070c83e05fb8b8681e1215e95af4bf6db34af66d0b268d094a00558e21d44300c6a5807d47c03c6c45c3367d7d37af217e758e439cebd2f72e85a7a742701390894ad1367d7d797219965f9d6390fdb6dd2f8357a33b3685a7a7401292180064dc0480d08c150307011836238) (_c 0x19a01e815200683c01c4241f40424641f00214e2007a07a80d26e0e2017a7d081f40049c9e7af9a1c659408cbebbb4697851dc4fa30942df3e7b296207c91160ceaf30ed157c04c2f4c6ccc733ecd0b2f8f09309eae9d2fae8d1879440f990e2c19d5e61da2ae08c2f4c6e555c502fb974bf28c30a3702e999664d99d5e61da2ae0891f357cd9b512c9ac6613d7ead2f27ab464e6d0a71c7c0a403c00f4d9409cc875f4deb33ed83f458c9d3342c5fb357d95408e99f4bec6c847147100713e812019d4507501b90d00b081ba078904e2fbbcb90bef206ce5382d5a5e069d1972e80fe7cf63a47c0dc1a9ee053f0c4fdb0feeed0a77e979c66fd2d3db3b474fa342efead003acd8c0314fcc2fba46272fbcf4737ef2d1a5f2d1a5a2d1a3ba5d18ca14959b3e229f90331c19324cdfb183ce53eacdda5fab37696efb37474285aad5a039fd99eca68f81b806352c03c00042401728a00dd03c4dc104e2fbbcadc9996ba984f5f4e97c0da3265d0a39c7c0061010528015a320bf77c2d79a966a785a48b998e5f9992668bada30d9dae95f33e97a50a7947c018d4b00f0001090d8d4f0b49172fccd17b352d7331c503322fe0d9a5e4caf4659a342eed3a12336802d64508600f51a1d060194c10e26f5832617bf3b0918e72bd66d2e0a3b942420f35201a4e2017a7d0dc10be6cf8b0661d9a303f0061c655408cc93a7a74be3d3a5b269d1c61c42f8b0661d8c2f8259324cc2f345d7140bee5d2ff2e962ca217c58330ec617c04071964c93183e8e9d2f774e96bfa7477280fcd9eca58f81b806352c03c000424033a8a0ea0684600e8a38)) (_c 0x1d2f393cd0774dc66106))) (_c 0x32cdd3f74ec020c6)) h (by decide+kernel)
private theorem uCqY{c:Context}(h:_pE c (_sE true 61 (_sE false 55 uAWH_e))):False :=
 _R (_d 153 (_c 0x209) (_d 58 (_c 0x1d4732cdd43745c99106) (_d 142 (_c 0x7447af26ac212f8ec19967b397d647106c9edd3c109027a0dea484a03d7d1a5f1e927b391c41aa7814e4997e92560e996e3179aa6aa9ee6d2f72e95250b0cf9e074a0100049c9ec1fa2c660fa8192cc1b2f8ec19171e8d2f348d198a1493f666cf06ac6ff99ff6e9d565f1aa3e60f8d07d8ebb306cc8b319e94b9a3021a32126027a0de9bfe32799fe8a98021fea5965897994c8b3b62d1a5e991a3393f187021a321262484a00f055f2ffcc3b348b1a81a0cc1b2f8cd0f354f85d2f92e95206336782d20907c0161460d8c2213cd5f644c2f342f09618e25d2a4292501a26e0e036c4a1d8628d8e310ccd31fbdf93d3cc1b37bcd0f8cda5f65d2cca54e38e036c4a1d8628d8e310ccd31fbdf965709343e33697d974b3295e4e26a47101e188e643847c450afe84a02633398d6669989675da404f6279c51c06623ba28761a0662dbc8334db9034ed343e33697fcda54d282190f30aa3d0c52126698cde9859bdeeb3a03e7ab81bcccb94a9e503c080096f55d909334d01f3d5c0d4c0d89326648a5d94a9874c84a06239b4e6598032bc667505f7935eeb1babeaad99a60a186934a1907c01d50905fba026701aab68b59d56470c32589761109f58c279da74bef3e95e50a29d2ec26b6c5357cc8f0c8499f660781aca5e94b7cba54b386d22fe12dac47c80a6b1e8fd9b4bcfa34a928524e4b00f0c47352e1110f20d07c860781a18c2f342d167306cd0fd67d2fe34e953ca0164fa0481b4c4b8460f86622cc8f4bdccc3355c917548f25d2fb1b47413e8630e16036a5e6f8c4b84647860a4d57303f85d2f3a8d2a429470bc0345b12842d8b266179a2667d9ab6068424a5d94a926328e193cc3f321dd5b199cc031fbcea3c2497652a4945801e4ba5084f20607984f3b4e97de7d2bca161d19ec6486d312ca0a3e60fd4a6818525339bde687b7a5f5f66d2f7d4e9580da5299f3d9a90da62594147c80a755dd4f295c647235c0da52f5cfa5694a527b3124a0369b4e6259432bc51f307ea5340c29a66b69d2fddd7a56e5d0b134e7b2d21900f0f817ee6239a96293910e4f992d64bd9cae687eb3e9784d5a54a280593e8120dc4ba50c1f543d00f555cc63341c29621cc272fae569d2f05ab4ac8ba164a9cf66248b25d2866b9d7e3e9aa1e807aaae68397e672991bd7f6e97c82742f365b9ecc382a0141edcd4f1cf09d476181ece5f5ccba548364f649c2ab8a4e39e1086c1ecf32e9520c729280f6e6a78e78421319cf679974a906394930827237cd535d5553dcda5e7d1a549428a717ee1692a968a3660ff6d0633697d974a10519fe032d310dd53024e4f340cd17e660fd62aa1f6d07b3697a4da5311d1e717ee623805b4c1fa97b0cd66f98cafde8d2fd3ab4ad2859973f9492584a092be7c4caf50f09aafa0fcba5f59f4a928420e1900f1b3e2443c8341f21aa6ba9ca785ab4bd19b34ad33e8524e0907c10c17ee3182318c0d01c0c8744eea537cc94a8831d4) (_c 0x5045d3454ea183e6ab9d6e699bef2a996e96aa3a9ce0784a74b928ea974192809b467cf9466b39a3e06c80d652d5442bec6ad2f068d03b2e80c973c0c91c405040f93e06cbb2ab593a8c5fb357d95309fc3697750229e0938e201404c5147819fcc2f355cf4b36ad19331d39452e46125103e80d5954cb74b5564a6af9e8e8a5c13e14501f2050f87819fcd573d2d952fbc68336ad02f452e49b0928e21d4058518037205a81029aba457c00ade6219ea681985f329f26fbfc052fca58d28dc2504d4da71e5cd115bcc43341c677a3494bce6d2c49432016d0f0d1299826e444531f356cc3f405ccc3c5619f4bf73e7b30a04942199e643a53b29d5e635aa9f9a9897b0d17756c164849ec7740a07641634175c0c06689a226ada2e69939986685d82cc014b9c3464682ea523fbbaa6858f4ec265319c94b94325049423834585647452fbcc4394f66978c274b4b3e8074f44a43216203c02242a3fa2eb83e4e4b6173144fcd0b264cdf73accbefdfa74bd8a3476280baa73d9a916014ae618c662182b9111d5f094b929624a049402114ac7f71e9ec6af84a5c619282c449422234585d14be319bd19bf469790da12809cf16a8cdc4a43201e1b801f458623a8996610c63763cec325bcccf3d6d117de6479a2e6fb8424a5d0185e0a567258e14ecd0b332d2ef6070397d7234e976501de8cf761b3c14922c4e00b2a4c02d40814d5d5415bcf5206fb9426de8fc66218297d52c09ecb38dc2504d4da77550d115bccd3341c6773b4c43252f29b4b1650c805b43c047b462b3d0cd13345cd5b216ceb7405d80297250b29a1227b58cbe3019a2688bab60b30052e58cb1008d68489ed632f8feeea8f4ec2c6a252e50cb112801121500210235a3da3fbd7a3d3a2de6cf9ed66619bdf6351297306588940e1369dd771e5ccaf392d8514ecda33dad818cf1a57a5f3368085d59b8c38641b801f45826ba8d4323d05ce5847307d419a60c9ac70f4e97f8da39940527e3121787018f3f50e4b41516bae4d0714ecccb4bbd87b2faf40d9a5f19f40539b33d9a722c40ac20fbe7258e3d4d5b3d0d017606339c0f32e9705084198724c4e07019c210c3fa87ca0a8b5d726838cee76e9a34bb280fb467830e2c07c01d50900eea58104513980eea324eb0d1e5f1c6d3a5d94071d39e2df5672252b9451322bc79d464997d6e8b14e61597c7cf4e97a5017bab3c5335e722d239028587ad6983e1953b19ce55324cc43303c68fc74697d5a74b5c93a38940593e78b2d59c8c6850ba8c559c8f309d5ea9792066818b2649988668bd8b5e9b46ab1b14e615991e0a5d54b327250e54e199628c304333ceaf584819a06e89eb688ea310c14bba9624f081d1c016d0f0720c6b1e7c3d392d5378c54be4446c5754c8f48c9ec13c1a5270142c3d5b5163623e419f666197c618c27ab46979b46782ca4b00f05170f4bff18ceb184f3b4e97e50baa8cf031c1204133fdc0e0c97ba5e6661991fa297c7674e97050168f9fab256782d2160635ea2625b8323cc1f0c43d97deebfd30ad2f308d1d3cfa04a385e69a6b3a2986319eb608b17dff094b94300da0f052b2ffc633189cf479b4697750a2941200e10a972987e88f91da297c7f2e5d2e6a126367820e2c0058a5025dcda774667a234476c345cdf7f932e97250859432016549972bea4578f25a992f8f9e9d2f4a02129cf77bab3c0e900daa8ccf359c00a3fa8c1f75eceb3450cd032fbceb7a671d1a5e29f4a128085467b39231ac79f33fd15f00daa5ee9798a5e647b9ae8698cec2397d79e8d2f89b4a7f3e7b3ce16070a5e63cb991e86b6a633903744fa5c940727b20e1789401e0a2f50bff18cc8181e613ced3a5f942c3a33deaa33c0e904803842a1c210c3fa87c8e19dc81ba346976501f2e7b20e2c028b8fbe60faa1e807aaae6319a0e2c98ce8e918661397d769b4b8fd49ece39261f037028b8fbe38f5621c31c0ff34e97750b0a033a9cf03a48b00a02628a0bf744eeb1290cd4b752ccc7626cdf3252a46125199e89d8d29899ec7b0c93557c14710340b3881244198874f4e9795a74b4bd3a38538f0ba3cd9886d6ae25f79a2e817d297a52c494d079b064d176b461b206218c1f468d2f268d2cca03e5cf64a47c0dc40b38a02718883a7a74b928e14a3c2e8f36b6ae29cd297186683cd83268bada30d9037468d2eca03e5cf639c7c0dc258079029b3f6c9876441d3d3a5c9470a536333c54f30bccc7d8aafae2817d297251c0a30938e12a6c54f2038998e0cbae6307d1a34ba28e0518ca03e5cf64ac7c0dc048f152a226658a06645e4ead2fca13b9f40dcba021daf3c0cb2284387511817ee3182318c0d00a6870)))) h (by decide+kernel)
private theorem uCqZ{c:Context}(h:_pE c (_sE true 55 uAWH_e)):False :=
 _R (_c 0x237e925720d196e317bb67768d2fca16940f5a33c0e91f0004455f18dce4f35d98d358d177559e6d1a5e19f4a6b3e8c64f5ae8cf04ac6ff9acf6e8c6e7279aecc68cd68bbaacf29b4be0ba30d3d406cf05a4940dff369edd32bc637393cd28634d632f8e669d2f268d194a17e5cff934e782d61907c01e00237e98065ffc83465b8c5e613f62ad2f24fa175368196ebcf04247c0240cfe813990f568d261d8ca7b198c64d5827e76137bcbef322e59f4becba11029027ab46930ec653d8c11aa5f7996e6d5b0de645c9f5e97dcda02769cf869c7c2fdf03c998c668cb77e595c77ecd9a5e65d0b5e8d0133ecce24a47101e90780c09bfe723ab068a98bb6c83a4b5a5a672ba734a5cb1854f458d307368d2d3395cbebc77ecd9a5e65d0b5e8d018dd79ec848d9403298c62c8627a59c9e63599a6625e4bae9e8e8a5ce18c6b174f55247cd9b0c4f4bd6725546ccc330acc27b9abd2fea16af567d34e0286cbb218eb2513951f45ab4bd8ba1225d01e1b3f0c91c40534dff391cd4f454dd90c4bff237c9d3354cea776af5d343cbeb8cda5ee5d29f2e7bc4d9e0f4813d4a06ff9c8eac1a2a66cd863448a3a9f5d2f8cd53b974bc53e959974a74ba4893d446cf06346ff988e4b19b3618d1265b8a4b8cea7d74be3354e94bce6d2b32e9204f532e783564a06d3ab066cd995e1897fe3c97c64d7a5be7539917aec09b34bf280a5e667834e1909211c0704c07d0dc0483a80b0a3006e4e03664e474152e7280d0330cc0f1ca05b43c344a6609adce627a9962f8d2628eb973d9452700534385a26b392332402a29197de6a997d66d5998689f98576e8e655e8d2ac9fce391c1e843459cb6631947e67da6068b797c666597d6c49985675baafeabda2f67b7dcbcca65d2ec9e133a641c06e850f2a0e325cf58e6a6b313dbceb330ff6949c9ee39f1b9e502da1e0242392d577094c636e4c0f2f8ceb755fd57b45ecf6f356dda7342d8329748640ae09457d14f300d323451cd131945672f8cc9355cd56f358f15852fc9ed028d4b359cd9f453cc0318ad573333d143094cc7042ffa606649aade60da41fb93da451bc67010913dac65f55dd8c3204f31605f5aafeabda2f68a59d66c5bb297a52989ed03a097b5323356c9cf216f693d0d01705580297250b292800cace002d4307c1a190e948c075c8f260a823dbcd5b30fd017330f69237d69d2fd74e7b3ca5889c00450114de0700780128547f450f434817355d912fbe41f4be0ba4c1400e71603cfa90267af98768a5987e5f1bb469194ad27b1e8782922fdccff144ceab2fbc1130ecd07455c98b312cc0f319cb11b694e9794d59ecf28a41e300c81345ecebf3aacbe3319d2327b34f0494151fd7040bb225f1e9359ab4bb280894bcf031c5812662245fb83b0d0334c5cbff620c1dac5f1984f3b4e97e50b974e788ba72198904838609457d10d162dbd62268a465f1fc252ec8dcb28557149e611be5f78cf719b4bd66d0c314050a180e010ccf00991a286848ca5f1aa862b3d1a4a5cb1852b2aec79305412a8658bf3f84a5c9196236300c63716ac1131696b985e66398967b7987e7ab97dff259f4bd26d1979b434cba10f487a362009cf159e8d2fbc94b928618a0e000ea180780128547f5121a40b981e6859186c59b15e633a2972862c168a227bc1516749358d19381fb3697250be1b3c12724c0514241c304d498268a465f1d324a5c93d927820e155c0262672d89ae4d8217fd1d256cbef052e0a1813d8d05a406ca180e00128543c601a62672dc805462fd24e0791ebd2f20fa141405445e78252498fe98060889a8199e8646191ae6ab97d65f1829704f649e00f2d22c010c03d941155acc6bcd4c4b5828ea7141cbe3252e4a5193c1a704353df5d941155acc6bcd4c4b16665594c929724f649e0d392803b20b102b1e5d577630d1730944d6e4be337ed31f356d32730fcda33dad8729764dc894032b4003019a263c982a08be337ed31f356cc3f45cd32745bcd9f3daccc337bc94ba632c467119311311dd14416312a6631e417fd75a52f090cb28381c06e8c03d9505553eb1cd5622f675f8a5e75597c69193da278ecd8dcf381d905878cff0075597de6fd9ab68b9b0a993a63e66b987f8ac6a34b8280cb467b38e8c8151fd007c90268ea2de4c99bee5f19297050c49ed93c426e2562c078a13de0a8b26fd999676aa66703f66d2e4a172367828e450016a180789284300ccaf0444dce51d256cbe3252e49ed93c0d05243231122fcc033b0d0334c5cbff620c1da64bef309f09af4bccba176e9cf7efecc86624120f81b80014ea03ba96041144e603a58c93ac34797c71b4e976501c74e78b7d59c8948c6bd54ccf300d9962ac68b16dd5271e4f6f30fcd033d6ebd558d8bf62ecbef368cc2bccda5d947666d184a15548517359c3d6658a30c3458b6ea93c8340c523744be396b6697ce7d007151c016d0f020a53b2822ab5c690681823dbcc3f37cdd52f8c8dbf6bd2ffdd79ee24599e0f393803b20b0c6b1e7c3d45cc8af6e4c0f456cf532c5f1a4c8da3ab367b30a8c80a687007446dd5610222b3981e868623dd8b7652f79b4a81a51c1c11c1c8142cd670f4251e4b06954c93303c68fc74697250164f9e2cb56722d2142cd670f4eaf767e312a63c962fad8bf30ac64b7458bb2f8f1d1a5ec91a30940593e784123900a6cbb0825318f20bfe6079aa7b4a4f974af27b28a4701c01e082289d125ab17c7705bb4befaad0b368d01d8ebb3c0c9048104cff7075f987e38cc3355c322eeab3cf13a5d540424acf059c150c6b7ce8c6330fc50f43431aae60797df38ab4bc8a349ccba00b38b00826a7b86d749ac613ced3a5f942c3233c0e724c0134049078058a5025dcda77488d11c43da2de8cb166c57dcba5dd43426cdc59c32004d31af55333df504630f23fd90d83f1f4ba5c94254b9ecb39280092a8ccf7d41130ed60ff64360fc7ca5c142527b28e4a00f00c11907c00fd45005081b27c001d196d104a2ad97e6c4b8cde8c9a1f1e8d2fb9b3712524c00b4f803c4300a2882601d12405181eecd97c7036cd2f80fa52611a1765d0138d79eea0199e0868417d68920287e32f8ea96dd2f694e85a67d01746ccf7c196e781d64a00608c803f5145a260197fe2ad9996ba9ca7bcab4bcd3e85e4da107390c1f00906e00053a805118068) h (by decide+kernel)
theorem uClh{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53:ℤ}
 (r0:bZPl x9 x27 x11)
 (r1:bZBg x27 x12)
 (r2:bZAz x27 x12)
 (r3:0<=x32)
 (r4:bZIh x32 x27 x49)
 (r5:bZAg x32 x27 x49)
 (r6:bZAt x39 x12)
 (r7:bZF8 x39 x49 x27)
 (r8:bZCW x39 x12 x49 x27)
 (r9:0<=x40)
 (r10:bZGJ x40 x49 x12 x9)
 (r11:bZx x40 x49 x12 x9)
 (r12:bZBg x40 x20)
 (r13:bZJ0 x41 x27)
 (r14:bZGG x41 x27 x9 x24)
 (r15:bZBt x41 x27 x9 x24)
 (r16:bZBf x42 x9)
 (r17:bZBf x42 x41)
 (r18:bZCX x42 x9 x41)
 (r19:0<=x43+x53+x3)
 (r20:0<=x43+x23+x4)
 (r21:bZAV x43 x53 x3 x23 x4)
 (r22:bZMF x44 x47 x53)
 (r23:0<=x44+x0+4*x4)
 (r24:bZBz x44 x47 x53 x0 x4)
 (r25:bZDS x22 x28)
 (r26:bZDW x22 x28)
 (r27:bZDS x23 x29)
 (r28:bZDW x23 x29)
 (r29:bZOO x30 x49 x12 x9)
 (r30:bZEE x30 x49 x12 x9)
 (r31:bZBg x30 x13)
 (r32:bZAt x31 x22)
 (r33:bZAt x31 x23)
 (r34:bZAE x31 x22 x23)
 (r35:bZDj x9 x14)
 (r36:bZFJ x6 x5 x15)
 (r37:bZDj x6 x16)
 (r38:bZAf x6 x16)
 (r39:bZAy x22 x52 x17)
 (r40:bZC3 x22 x52 x17)
 (r41:bZAf x7 x18)
 (r42:0<=(-1)*x33+x53+x3)
 (r43:0<=(-1)*x33+x23+x4)
 (r44:bZFV x33 x53 x3 x23 x4)
 (r45:0<=x34)
 (r46:0<=x34+x33)
 (r47:bZFA x34 x33)
 (r48:0<=x35)
 (r49:0<=x35+x46)
 (r50:bZFA x35 x46)
 (r51:0<=4+x9+(-2)*x19)
 (r52:bZQa x9 x19)
 (r53:bZAt x36 x19)
 (r54:bZIx x36 x12)
 (r55:bZLe x36 x19 x12)
 (r56:0<=x37)
 (r57:bZLB x37 x9 x36)
 (r58:bZKD x37 x9 x36)
 (r59:bZAt x38 x37)
 (r60:bZC3 x38 x45 x52)
 (r61:bZGn x38 x37 x45 x52)
 (r62:bZI1 x27 x9 x11)
 (r63:0<=x9)
 (r64:0<=x24)
 (r65:bZE2 x9 x24 x45 x51)
 (r66:bZCB x9 x24 x45 x51)
 (r67:bZAy x49 x45 x22)
 (r68:bZBM x49 x45 x22)
 (r69:0<=x27)
 (r70:bZAz x27 x49)
 (r71:bZE8 x12 x25)
 (r72:bZAt x26 x32)
 (r73:0<=x51)
 (r74:bZDk x51)
 (r75:0<=x0)
 (r76:0<=1+(-1)*x0)
 (r77:0<=x53)
 (r78:bZCa x45 x10 x0)
 (r79:bZEv x45 x10 x0)
 (r80:bZAy x2 x10 x23)
 (r81:bZBM x2 x10 x23)
 (r82:bZBO x49 x27 x12 x9 x3)
 (r83:bZBM x39 x9 x3)
 (r84:bZCr x45 x22 x9 x3 x20 x2)
 (r85:bZBf x47 x42)
 (r86:bZAt x47 x42)
 (r87:bZHR x47 x4)
 (r88:bZBI x48 x43)
 (r89:0<=x22)
 (r90:0<=x23)
 (r91:bZBf x51 x28)
 (r92:bZAt x51 x28)
 (r93:bZBf x0 x29)
 (r94:bZAt x0 x29)
 (r95:0<=x48)
 (r96:0<=x4+x25)
 (r97:0<=x47+4*x3)
 (r98:bZCr x45 x22 x9 x3 x13 x2)
 (r99:bZGb x22 x27 x9 x2)
 (r100:0<=x52)
 (r101:bZA2 x22 x52)
 (r102:bZES x6 x25 x9 x3)
 (r103:bZDu x6 x25 x9 x3)
 (r104:bZCR x7 x45 x22 x26 x9 x3)
 (r105:bZBb x7 x45 x22 x26 x9 x3)
 (r106:bZBn x5 x45 x22 x4 x9 x3)
 (r107:bZB3 x5 x45 x22 x4 x9 x3)
 (r108:bZB9 x8 x45 x22 x52 x9 x3)
 (r109:bZFU x8 x45 x22 x52 x9 x3)
 (r110:bZBs x6 x7)
 (r111:bZBs x7 x6)
 (r112:bZA2 x6 x7)
 (r113:bZAE x5 x8 x7)
 (r114:bZAE x8 x5 x7)
 (r115:bZAE x7 x5 x8)
 (r116:0<=x21)
 (r117:bZDS x9 x21)
 (r118:bZA2 x23 x53)
 (r119:bZAt x10 x1)
 (r120:0<=x1+x10)
 (r121:bZIX x10 x31 x1)
 (r122:bZHa x25 x26 x48 x10 x45 x14 x1)
 (r123:bZM7 x6 x5 x15 x50)
 (r124:bZDi x6 x16 x7 x50 x8 x22 x52 x17)
 (r125:bZNv x7 x18 x6 x50 x8 x22 x52 x17)
 (r126:bZIu x25 x26 x48 x10 x45 x1 x3 x50)
 (r127:bZIH x25 x26 x48 x10 x14 x1 x3 x4 x50)
 (r128:bZJU x25 x26 x48 x10 x45 x14 x1 x3 x50)
 (r129:bZKi x25 x26 x48 x45 x14 x1 x50)
 (r130:0<=8*x25+(-3)*x26+(-8)*x48+2*x10+x45+4*x14+4*x1+(-2)*x3+2*x50+2*x21)
 (r131:0<=16*x25+(-6)*x26+(-16)*x48+6*x10+x45+8*x14+8*x1+(-4)*x3+4*x50+x21)
 (r132:bZKq x25 x26 x48 x45 x14 x1 x3 x50)
 (r133:0<=16*x25+(-5)*x26+(-18)*x48+6*x10+x45+10*x14+8*x1+(-6)*x3+6*x50)
 (r134:bZCV x1 x10 x22 x53 x23 x52)
 (r135:bZD5 x23 x52 x1 x10 x22 x53)
 (r136:(0<=x53+x3+(-1)*x23+(-1)*x4\/0<=x48+(-1)*x34))
 (r137:(0<=x53+x3+(-1)*x23+(-1)*x4\/0<=(-1)*x48+x34))
 (r138:(0<=(-1)*x53+(-1)*x3+x23+x4\/0<=x48+(-1)*x34))
 (r139:(0<=(-1)*x53+(-1)*x3+x23+x4\/0<=(-1)*x48+x34))
 (r140:bZLG x9 x24 x45 x52 x22)
 (r141:(0<=-1+x22+(-1)*x52\/0<=4*x22+(-1)*x9+(-1)*x24+2*x45))
 (r142:bZKR x45 x10 x53 x23)
 (r143:(0<=x9+x24+(-3)*x45+(-4)*x52+2*x10+4*x53\/0<=x9+x24+(-2)*x45+(-2)*x1+2*x10+4*x53))
 (r144:bZBf x48 x35)
 (r145:bZAt x48 x35)
 (r146:bZFH x26 x45 x53 x4 x1 x10 x52 x46)
 (r147:bZJI x4 x1 x10 x26 x45 x53 x52 x46)
 (r148:bZID x46 x26 x45 x23 x22 x3 x1 x10)
 (r149:0<=x10+2*x53)
 (r150:bZJN x27 x10 x23 x52 x9 x38)
 (r151:0<=-1+(-2)*x25+x26+2*x48+(-1)*x10+(-1)*x45+(-3)*x1+2*x3+(-1)*x4+(-2)*x50+(-1)*x21)
 (r152:bZV x18)
 (r153:bZAN x19)
 (r154:bZDy x11)
 (r155:bZBK x12)
 (r156:bZa x13)
 (r157:bZBK x16)
 (r158:bZC2 x27 x12)
 (r159:bZBC x9 x14)
 (r160:bZEq x25)
 (r161:bZCi x15)
 (r162:bZV x20)
 (r163:bZPH x6 x5 x15)
 (r164:bZBC x6 x16)
 (r165:bZMk x4)
 (r166:bZBK x23)
 (r167:bZAN x17)
 (r168:bZDy x30)
 (r169:bZFc x3)
 (r170:bZHO x6)
 (r171:bZHO x27)
 (r172:bZFp x34)
 (r173:bZH6 x26)
 (r174:bZCi x24)
 (r175:bZEq x2)
 (r176:bZEq x8)
 (r177:bZa x10)
 (r178:bZFf x2)
 (r179:bZa x21)
 (r180:bZFp x8)
 (r181:bZLM x11)
 (r182:bZDA x1)
 (r183:bZGj x32)
 (r184:(0<=-13+(-1)*x33\/0<=12+x33))
 (r185:bZOy x41)
 (r186:bZV x50)
 (r187:bZMk x39)
 (r188:bZMk x11)
 (r189:bZCi x45)
 (r190:bZFp x49)
 (r191:bZGD x35)
 (r192:(0<=80+(-1)*x42\/0<=-81+x42))
 (r193:bZFb x12)
 (r194:bZG4 x43)
 (r195:(0<=85+(-1)*x44\/0<=-86+x44))
 (r196:bZFb x15)
 (r197:(0<=-17+(-1)*x46\/0<=16+x46))
 (r198:bZFr x1)
 (r199:bZFQ x16)
 (r200:bZFr x45)
 (r201:(0<=96+(-1)*x47\/0<=-97+x47))
 (r202:(0<=-25+(-1)*x4\/0<=24+x4))
 (r203:bZG7 x48)
 (r204:bZKT x25)
 (r205:bZLM x3)
 (r206:bZa x17)
 (r207:bZEq x1)
 (r208:(0<=117+(-1)*x41\/0<=-118+x41))
 (r209:bZQO x26)
 (r210:bZKQ x6)
 (r211:bZG4 x49)
 (r212:bZFr x10)
 (r213:bZG8 x2)
 (r214:bZLO x27)
 (r215:bZG8 x8)
 (r216:bZQC x39)
 (r217:(0<=144+(-1)*x42\/0<=-145+x42))
 (r218:bZP9 x33)
 (r219:bZV x13)
 (r220:bZKT x8)
 (r221:bZFp x23)
 (r222:(0<=2*x3+x6+x9+(-2)*x12+x49\/0<=-1+(-2)*x3+(-1)*x6+(-1)*x9+2*x12+(-1)*x49))
 (r223:bZFr x15)
 (r224:bZDg x1)
 (r225:bZM9 x22 x52 x17)
 (r226:bZFf x15)
 (r227:bZBK x17)
 (r228:bZFr x22)
 (r229:bZPE x39)
 (r230:bZEq x23)
 (r231:bZMj x3)
 (r232:bZHt x2)
 (r233:bZFf x23)
 (r234:(0<=-20+(-1)*x39\/0<=19+x39))
 (r235:bZH6 x8)
 (r236:bZJn x1)
 (r237:bZKN x25)
 (r238:(0<=61+(-1)*x26\/0<=-62+x26))
 (r239:bZKN x27)
 (r240:bZQB x6)
 (r241:bZP6 x32)
 (r242:(0<=168+(-1)*x41\/0<=-169+x41))
 (r243:(0<=-43+(-1)*x4\/0<=42+x4))
 (r244:bZO6 x32)
 (r245:(0<=172+(-1)*x42\/0<=-173+x42))
 (r246:(0<=-33+(-1)*x33\/0<=32+x33))
 (r247:bZGj x49)
 (r248:bZLO x34)
 (r249:bZMt x35)
 (r250:(0<=181+(-1)*x44\/0<=-182+x44))
 (r251:bZFQ x31)
 (r252:bZDA x17)
 (r253:bZGj x15)
 (r254:bZMr x35)
 (r255:bZQD x43)
 (r256:(0<=197+(-1)*x47\/0<=-198+x47))
 (r257:bZHO x31)
 (r258:bZG8 x15)
 (r259:bZNq x43)
 (r260:bZBC x40 x20)
 (r261:bZC2 x30 x13)
 (r262:bZP9 x11)
 (r263:bZOx x12)
 (r264:(0<=-42+(-1)*x46\/0<=41+x46))
 (r265:(0<=224+(-1)*x44\/0<=-225+x44))
 (r266:bZFr x17)
 (r267:bZLH x15)
 (r268:bZNt x48)
 (r269:bZGD x31)
 (r270:bZKQ x16)
 (r271:bZQE x25)
 (r272:bZQE x6)
 (r273:(0<=252+(-1)*x47\/0<=-253+x47))
 (r274:(0<=-64+(-1)*x4\/0<=63+x4))
 (r275:bZKW x2)
 (r276:bZKW x8)
 (r277:bZL4 x1)
 (r278:(0<=-17+(-1)*x3\/0<=16+x3))
 (r279:bZHt x22)
 (r280:bZGs x23)
 (r281:bZa x20)
 (r282:bZNs x9 x11 x12 x27)
 (r283:bZLg x9 x14)
 (r284:bZa x15)
 (r285:bZAN x14)
 (r286:bZCi x19)
 (r287:bZAN x23)
 (r288:bZAN x16)
 (r289:bZEq x15)
 (r290:bZFp x15)
 (r291:bZDg x15)
 (r292:bZDA x16)
 (r293:bZDA x20)
 (r294:bZDg x17)
 (r295:bZa x3)
 (r296:bZBK x3)
 (r297:bZG4 x22)
 (r298:(0<=8+(-1)*x40+2*x20\/0<=-9+x40+(-2)*x20))
 (r299:bZFQ x12)
 (r300:bZPA x11)
 (r301:bZG7 x22)
 (r302:bZHO x8)
 (r303:bZFr x23)
 (r304:bZFb x17)
 (r305:bZFr x3)
 (r306:(0<=x1+(-5)*x3+2*x4+(-1)*x7+(-2)*x9+x10+(-1)*x15+2*x22+2*x23+x25+(-1)*x26+x27+2*x45+(-1)*x48+x50+x52+(-1)*x53\/0<=-1+(-1)*x1+5*x3+(-2)*x4+x7+2*x9+(-1)*x10+x15+(-2)*x22+(-2)*x23+(-1)*x25+x26+(-1)*x27+(-2)*x45+x48+(-1)*x50+(-1)*x52+x53))
 :False:=by
 have r:present (eb2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53) uAWH:=(_6 (_6 r0 r1 r2 r3 r4 r5 r6 (_2 r7 r8) r9 r10 r11 (_2 r12 r13) r14 r15 r16 (_2 r17 r18)) (_6 r19 r20 r21 r22 r23 r24 r25 (_2 r26 r27) r28 r29 r30 (_2 r31 r32) r33 r34 r35 (_2 r36 r37)) (_6 r38 r39 r40 r41 r42 r43 r44 (_2 r45 r46) r47 r48 r49 (_2 r50 r51) r52 r53 r54 (_2 r55 r56)) (_6 r57 r58 r59 r60 r61 r62 r63 (_2 r64 r65) r66 r67 r68 (_2 r69 r70) r71 r72 r73 (_2 r74 r75)) (_6 r76 r77 r78 r79 r80 r81 r82 (_2 r83 r84) r85 r86 r87 (_2 r88 r89) r90 r91 r92 (_2 r93 r94)) (_6 r95 r96 r97 r98 r99 r100 r101 (_2 r102 r103) r104 r105 r106 (_2 r107 r108) r109 r110 r111 (_2 r112 r113)) (_6 r114 r115 r116 r117 r118 r119 r120 (_2 r121 r122) r123 r124 r125 (_2 r126 r127) r128 r129 r130 (_2 r131 r132)) (_6 r133 r134 r135 (_2 r136 r137) r138 r139 r140 (_2 r141 r142) r143 r144 r145 (_2 r146 r147) r148 r149 r150 (_2 r151 r152)) (_6 r153 r154 r155 r156 r157 r158 r159 (_2 r160 r161) r162 r163 r164 (_2 r165 r166) r167 r168 r169 (_2 r170 r171)) (_6 r172 r173 r174 r175 r176 r177 r178 (_2 r179 r180) r181 r182 r183 (_2 r184 r185) r186 r187 r188 (_2 r189 r190)) (_6 r191 r192 r193 r194 r195 r196 r197 (_2 r198 r199) r200 r201 r202 (_2 r203 r204) r205 r206 r207 (_2 r208 r209)) (_6 r210 r211 r212 (_2 r213 r214) r215 r216 r217 (_2 r218 r219) r220 r221 r222 (_2 r223 r224) r225 r226 r227 (_2 r228 r229)) (_6 r230 r231 r232 r233 r234 r235 r236 (_2 r237 r238) r239 r240 r241 (_2 r242 r243) r244 r245 r246 (_2 r247 r248)) (_6 r249 r250 r251 r252 r253 r254 r255 (_2 r256 r257) r258 r259 r260 (_2 r261 r262) r263 r264 r265 (_2 r266 r267)) (_6 r268 r269 r270 r271 r272 r273 r274 (_2 r275 r276) r277 r278 r279 (_2 r280 r281) r282 r283 r284 (_2 r285 r286)) (_6 r287 r288 r289 (_2 r290 r291) r292 r293 r294 (_2 r295 r296) r297 r298 r299 (_2 r300 r301) r302 r303 r304 (_2 r305 r306)))
 exact(bk 55 (bk 61 uCqX uCqY) uCqZ) (_eP r)
theorem uBi3{zA zC zF zH zJ zK zL zM zT zaz zb zd ze zexc zg zgg zi zpf zph zpi zrp zs zw zy zyy zzm:ℤ}
 (st:uev ze zi zb zH)(par:0<=zpf/\zpf<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)
 (r5:bZDv zA zaz)
 (r6:((((2*((2*zd)+zF))+zy)-((2*zA)+zaz))>=(-zi)))
 (r9:bZDv zM zC)
 (r10:bZCI zM zC zd zF zg)
 (r11:(((2*(zM+zC))-(2*zi))<=(2*zK)))
 (r12:(((2*zL)+zF)<=((max 0 ((2*((2*zM)+zC))-(((2*zd)+zF)+(2*zg))))+(2*zi))))
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:((2*zzm)>=0))
 (r20:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-zi)-((2*zA)+zaz))=(2*(zT+(8*zJ))))))
 (r21:(((min (zM+zC) ((((2*zd)+zF)+(2*zg))-((2*zM)+zC)))-zi)<=(((2*zA)+zaz)+(2*(zT+(8*zJ))))))
 (r22:(((((((2*zd)+zF)+zg)-((2*zA)+zaz))-(zT+(8*zJ)))-(((max 0 (((((2*zd)+zF)+(2*zg))-(zM+zC))-((2*zA)+zaz)))+1)/2))<=(zd+(2*((2*zpf)+(4*zgg))))))
 (r23:bZKf zpi zA zaz zi zM zC ze zd zF zy)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-(2*zzm))-(zT+(8*zJ))) ((-((2*zpf)+(4*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(2*zzm))) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(((2*zpf)+(4*zgg))>=0))
 (r37:(((zT+(2*zK))+(3*zi))>=0))
 (r41:((zg>0)->(((((2*zM)+zC)+zi)-ze)<=(((2*zA)+zaz)+(2*(zd+(2*((2*zpf)+(4*zgg)))))))))
 (r42:(zyy>=0))
 (r43:bZE9 zg zyy)
 (r48:((((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))\/((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=0))/\((((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))>=0))/\(((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))<=0)\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))<=0))))
 (r49:bZJ zd zF zg zT zA zaz zJ zyy zL)
 (r52:(zexc>=0))
 (r54:((((2*zpf)+(4*zgg))=0)\/((2*zzm)=0)))
 (r55:bZFn zd zrp)
 (r56:bZET zrp zd)
 (r58:((((zg-zi)-(zT+(8*zJ)))-(((max 0 ((((((2*zd)+zF)+(2*zg))-(zM+zC))-(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-zi))+1)/2))<=((2*zrp)-zd)))
 (r59:((zd+(2*(min zg ((2*zpf)+(4*zgg)))))<=((2*zrp)-zd)))
 (r60:(((((((((((6*(2*zK))-(4*((2*zL)+zF)))-(2*zs))+((2*zA)+zaz))+(11*zd))-(4*((2*zd)+zF)))-zaz)+(28*zi))-(6*zb))+(3*((2*zrp)-zd)))>=0))
 (r67:((-(((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))+((((((2*zd)+zF)+(2*zg))+zT)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))%2))<=zw))
 (r69:((((-((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r70:((((-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ))))%2))-(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(8*zJ)))))<=zw)\/(((((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(8*zJ)))-((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(8*zJ)))))-((zg-zyy)%2))<=zw)))
 (r73:(((((((((((7*(2*zK))-(3*((2*zL)+zF)))-(6*zs))-zd)+(2*((2*zd)+zF)))+(24*zi))+(3*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+(2*zH))+(2*zw))>=0))
 (r74:(((((((((((((12*(2*zK))-(4*((2*zL)+zF)))-(10*zs))+((2*zA)+zaz))+(4*zd))-zaz)+(49*zi))-(8*zb))+(4*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+zT)+(2*zw))>=0))
 (r75:((((((((((((((38*(2*zK))-(21*((2*zL)+zF)))-(43*zs))+(17*((2*zA)+zaz)))-(10*zd))+(24*((2*zd)+zF)))-(17*zaz))+(130*zi))-(8*zb))+(38*((2*zrp)-zd)))-(31*(zT+(8*zJ))))+(21*zH))+(32*zw))>=0))
 (r76:(((((((((((5*(2*zK))-(2*((2*zL)+zF)))-(4*zs))+((2*zA)+zaz))+((2*zd)+zF))-zaz)+(18*zi))-(4*zb))+(2*((2*zrp)-zd)))+(2*zw))>=0))
 (r77:(((((((((((((8*(2*zK))-(3*((2*zL)+zF)))-(8*zs))+(2*((2*zA)+zaz)))+(2*zd))+(1*((2*zd)+zF)))-(2*zaz))+(28*zi))+(4*((2*zrp)-zd)))-(2*(zT+(8*zJ))))+(2*zw))+(2*zexc))>=0))
 (r79:(((((((((((((((16*(2*zK))-(6*((2*zL)+zF)))-(16*zs))+(4*((2*zA)+zaz)))+(6*zd))+(1*((2*zd)+zF)))-(4*zaz))+(57*zi))-(1*zb))+(8*((2*zrp)-zd)))-(4*(zT+(8*zJ))))+(1*zH))+(4*zw))+(1*zexc))>=0))
 (r80:(((((((((((((5*(2*zK))-(3*((2*zL)+zF)))-(6*zs))+(4*((2*zA)+zaz)))+(3*((2*zd)+zF)))-(4*zaz))+(20*zi))-(1*zb))+(6*((2*zrp)-zd)))-(4*(zT+(8*zJ))))+(2*zH))+(4*zw))>=0))
 (r82:(((((((((((((16*(2*zK))-(5*((2*zL)+zF)))-(18*zs))+(5*((2*zA)+zaz)))+(6*zd))+(1*((2*zd)+zF)))-(5*zaz))+(55*zi))+(8*((2*zrp)-zd)))-(6*(zT+(8*zJ))))+(11*zH))+(6*zw))>=0))
 (r83:((((((2*zrp)-zd)-zd)>=(2*(zg+(2*zzm))))\/((((2*zrp)-zd)-zd)>=(2*(((2*zpf)+(4*zgg))+zyy))))/\(((2*(zg+(2*zzm)))>=(((2*zrp)-zd)-zd))\/((2*(zg+(2*zzm)))>=(2*(((2*zpf)+(4*zgg))+zyy))))/\(((2*(((2*zpf)+(4*zgg))+zyy))>=(((2*zrp)-zd)-zd))\/((2*(((2*zpf)+(4*zgg))+zyy))>=(2*(zg+(2*zzm)))))))
 (r84:((((2*zzm)+(zT+(8*zJ)))=(((2*zpf)+(4*zgg))+zT))\/(zs=(max 0 (-(min ((2*zzm)+(zT+(8*zJ))) (((2*zpf)+(4*zgg))+zT)))))))
 (r88:(((ze>=(((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy)))\/(ze>=(4*(zg-zyy))))/\(((((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))>=ze)\/((((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))>=(4*(zg-zyy))))/\(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(((((2*zA)+zaz)+(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-(2*((2*zd)+zF)))-(4*zyy))))))
 (r89:(((ze>=((((2*zd)+zF)-(2*zd))-(4*(2*zzm))))\/(ze>=(4*(((2*zpf)+(4*zgg))-(2*zzm)))))/\((((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))>=ze)\/(((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))>=(4*(((2*zpf)+(4*zgg))-(2*zzm)))))/\(((4*(((2*zpf)+(4*zgg))-(2*zzm)))>=ze)\/((4*(((2*zpf)+(4*zgg))-(2*zzm)))>=((((2*zd)+zF)-(2*zd))-(4*(2*zzm)))))))
 (r92:bZHw zs zT zzm zph)
 (r93:((((2*((2*zzm)+(zT+(8*zJ))))>=(2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT)))\/((2*((2*zzm)+(zT+(8*zJ))))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))>=(2*((2*zzm)+(zT+(8*zJ)))))\/((2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*((zT+(2*zzm))+(2*zph)))>=(2*((2*zzm)+(zT+(8*zJ)))))\/((2*((zT+(2*zzm))+(2*zph)))>=(2*(((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))+zT))))))
 (r94:bZU zL zF zd zzm zyy zT zrp zph)
 (r95:(((((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy)))>=((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy))))\/(((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy)))>=(2*((zT+(2*zzm))+(2*zph)))))/\((((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy))))\/(((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=(2*((zT+(2*zzm))+(2*zph)))))/\(((2*((zT+(2*zzm))+(2*zph)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm))))-(2*((zg-zyy)+zyy))))\/((2*((zT+(2*zzm))+(2*zph)))>=((((2*(zT+(8*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))))))
 (r98:((zd+(2*(2*zzm)))>=(-zi)))
 (r100:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((2*zpf)+(4*zgg))-(2*zzm))+(2*zzm)))))+(2*zyy))+((2*zA)+zaz))+ze)-zi)-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*(ze-zi)))+1)/2) ((((zM+zC)+ze)-zi)+ze)))-1)) ((ze+((2*zd)+zF))+(2*zyy))))))
 (no:(((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-2)*zs))+(1*zd))+(1*((2*zd)+zF)))+(9*zi))+(3*((2*zrp)-zd)))+((-2)*(zT+(8*zJ))))+(2*zH))+(1*zT))+(2*zw))+(1*zexc))<0))(fix:ze=0/\zi=0/\zb=0/\zH=0):False:=by
 have bits:zpf=0\/zpf=1:=by clear*-par;omega
 rcases fix with ⟨rfl,rfl,rfl,rfl⟩
 ·rcases bits with rfl|rfl
  ·by_cases r600:zs>0;swap
   ·let zmx15:ℤ:=(min (zg) (2*0+4*zgg))
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let zdq18:ℤ:=((zg-zyy)/2)
    let zmx20:ℤ:=(min (2*zzm+zT+8*zJ) (2*0+4*zgg+zT))
    let zmx21:ℤ:=(max (0) (-zmx20))
    let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    exact _uR (jYB zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zdq23 zexc zg zgg zmx15 zmx20 zmx21 zrp zs zw zy zyy zzm) (efr (l (o (q (a jVT jVo)) (q (a jVT jVCs)))) (l jVkc) (l jVkd) jVSH (l (q (a jVdj jVAL))) (l (q (a (a jVn jVCM) (v 7)))) (l (q (a jVh jVZ))) (l jVke) (l jVkf) jVCK jVPm jVGt jVMa jVJp jVCD jVCV jVFy jVB5 (l (o (q jVvb) (q jVWZ))) jVCJ jVNn jVB1 (l (q (a jVb9 jVS))) jVdk (l jVvc) (l jVve) (l (q jVvf)) (l (q (a (a (a (a (a (a jVdl (m (-43) jVW)) (m 34 (v 0))) (m 76 jVS)) jVdm) jVdn) (m 32 jVO)))) (l (q jVvg)) (l (q (a (a (a (a (a (a jVdo (m (-9) jVW)) jVWe) jVIQ) jVCF) jVdp) jVHh))) (l (o (q (a (a jV9 jVBC) jVAj)) (q (a jVW jVi)))) (l (q (a (v 9) jVIk))) jVBJ (l (q (a jVvh jVq))) (l jVDB) (l (o (q (a (a (a (a jVIb jVp) jVN) (v 9)) jVl)) (q (a (a (a (a jVo jVf) jVI) jVC) jVS)))) jVHG jVCn (l (o (q (a (a (a jVHe jVl) (v 5)) jVW)) (q (a (a (a (a jV2 jVGN) jVS) jVE) jVx)))) (l (o (q (a (a (a jV2 jVB9) jV8) jVo)) (q (a jVJE jVM)))) (l (o (q (a (a (a jVkg jVEM) jVb) jVG)) (q (a (a jVWZ jVO) jVJ)))) jVHj (l (o jVvi jVvj))) (_c 0x175382c8d3567c697563c69b4d0d33b4d1d59b565de07dc712562ab9958878d561834e382cd6f26469b632f75780c6974d0d18f35ad03f77fe9109a3132c63eea9a3bbf6efbbbce8cbdcb8a37d18875d18608384809414070591a6acf8d2fbcab1e99da68eacdab2eef9ee319978aae6af10c6db30c1871c164ceea8c99c1eac3ef28c7a667b8eb75e268bfb710c7fdb860a384a07805d4e0b234d59f1a5f79563d33b4d1d59b565d8d3dc6332f15646ac517357886dbaf0c1891c164ceea8c99c1eac3ef2c6bb1a7b8c1d38a35baf1345fdb8861eedc305242503c0332705a6568c18d2634da3269a19c1e8bf9cbe8c7bbc699ff228b44dc9b11ea21352382d32b460c99464ce0f397f7945fd18f777d03fa61589a25188ec1562184378b4e193160f023118f776ddd7064180ca0c82802423064ca2fe8c3b19e81d9d8eee9a3166b5a07f488c434877a518649061690332120693632d0374cbcd1f383d03b562cec735acf734ccd03f84434864d286934ced0374cdcd1f383d03b562cec74ccd5933dcd03f244d488690c9a7132c63eea68f9c1e81dab167639ad6999a07f89b10821b2ca12824032230668fa2fe60f82c0a08508c000705a65eac3bb8e81d81828c271037770c07086150edfa656edd9d8eedb9a36108c3098) (_6 (_2 om725 om194) (_q om726 om353 om24) (_2 (show 0<=(-1)*zmx20+4*zgg+zT by clear*-;omega) (show 0<=zmx21+zmx20 by clear*-;omega)) (_q om405 om354 (om40 r5)) (_2 (om99 r6) (om40 r9)) (_q (om71 r10) (om3 r14) r15) (_q (om14 r16) (om166 r37) r42) (_q (om727 r48) r52 (om110 r55)) (_2 (om72 r56) (om728 r59)) (_q (om95 r60) (om195 r67) (om355 r69)) (_q (om356 r73) (om590 r75) (om406 r80)) (_q (om591 r82) (show (0<=(-1)*zzm+(-4)*zJ+2*zgg\/0<=zs+(-1)*zmx21) by clear*-r84;omega) (om407 r98)) (_2 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_q (show 0<=(-1)*zs by clear*-r600;omega) _T om18) (_q _T _T _T) (_q _T om18 _T)) (by decide+kernel)
   by_cases r601:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zmx2:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC))
    let zmx5:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
    let zmx6:ℤ:=(max (2*zA+zaz+3*0) (zmx5))
    let zmx7:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*0-4*zgg-zT))
    let zmx15:ℤ:=(min (zg) (2*0+4*zgg))
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let zdq18:ℤ:=((zg-zyy)/2)
    let zdq19:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-16*zJ)/2)
    let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    let zmx24:ℤ:=(min (zdq23) (zM+zC+2*0-0))
    let zmx25:ℤ:=(max (0) (-1+2*zA+zaz+zmx24))
    let zmx26:ℤ:=(min (zmx25) (0+2*zd+zF+2*zyy))
    exact _uR (jYR zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zdq19 zdq23 zexc zg zgg zmx1 zmx15 zmx2 zmx24 zmx25 zmx26 zmx5 zmx6 zmx7 zpi zrp zs zw zy zyy zzm) (efAa jVBo (l (q jVvn)) (l (o jVCh (q jVvo))) (l (q (a jVds (v 1)))) (l (q (a (a (a (a (a jVl jV6) (v 2)) jVAj) jVAy) jVe))) (l (o jVvp (q (a (a (a (a (a jVS jVAF) jVH) jVAn) jVAx) (v 1))))) (l (q (a (a jVf jVKZ) jVCO))) (l (q (a (a (a (a (a (a (a jVf jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVt))) (l (o (q (a (a jVp jVKa) jVBY)) (q (a (a (a (a (a (a (a jVp jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jV1)))) (l (q jVUi)) (l (o (q (a (a jV9 jVAI) (v 8))) (q jVdt))) (l (o (q (a (a (a jVs jVDR) jVF) jVDS)) (q (a (a jVs jVCa) jVF)))) (l (q (a jVi jVc))) (l jVh0) (l (o (q (a jVh jVr)) jVhy)) (l (q (a (a jVPl jVAn) jVAG))) (l jVkd) jVSH (l (q (a (a jVc jV5) jVAP))) (l (q (a (a jVHU jV3) jVAL))) (l (q (a (a (a (a (a (a (a jVEj jVr) (v 5)) jVAI) (v 8)) jVAk) jVEM) jVAT))) (l (q (a jVWb jVAi))) (l (q (a jVIP jVAg))) (l (q (a jVx jVK))) (l jVvq) (l (o (q (a jVW jVq)) jVvr)) jVCH (l (q (a (a (a jVFG jVAN) jVA) jVx))) (l (o jVDJ (q (a (a (a jVDx jVAI) (v 8)) jVW)))) (l jVRX) (l (q (a jVkj jVDg))) (l (o (q (a jVU jVb)) (q (a (a (a jVU jVAF) jVH) jVFC)))) jVCK (l (q jVvs)) jVGt jVFf (l (q (a jVNq jVZ))) jVCl jVKv jVCD jVCV jVCZ (l (q (a (a (a (a jVl jVAI) (v 8)) jVAk) jVEM))) (l (q (a jVm jVv))) (l (q (a jVEw jVEP))) (l (o jVDX (q jVSL))) jVCP jVB2 jVFy (l (o jVDb (q (a jVWg jVRK)))) jVDO (l (o jVDb jVEZ)) (l (o (q (a (a (a (v 4) jVC) jVr) (v 5))) (q jVWZ))) (l (o jVkl jVvt)) (l (o (q (a (a jVc jVDS) jV5)) (q (a (a (a jVSM jVc) (v 7)) (v 5))))) (l (o (q (a (a (a (a jVC jVr) jVE) jVF) jVH)) (q (a (a (a (a (a jVC jVE) jVF) jVDS) jVH) jV5)))) jVCY (l (o jVCk jVDd)) (l (q (a jVC jVu))) jVC4 (l (q (a jVcF jVu))) (l (q (a (a (a jVJq jVw) (v 0)) jVWh))) (l (q (a (a (a jVNo jVAj) jVAA) jVa))) (l (o (q (a (a (a jVWc jVc) jVE) jVa)) (q (a jVvu jVa)))) (l (o (q (a (a (a (a (a (a (a (a jVcl jVE) jVCt) jVAJ) jVI8) jVBP) jVAf) (v 4)) jVa)) (q (a jVvu jVa)))) (l (q (a (a (a (a (a jVSK (m (-6) jVd)) (m 6 jVu)) jVAh) jVEO) jVBf))) (l (q (a (a (a (a (a (a jVdl (m (-43) jVd)) (m 34 (v 0))) (m 76 jVu)) jVdm) jVdn) (m 32 jVa)))) (l (q (a (a (a (a (a (a (a (a (a jVHk jVEm) jVH) jVJe) jVAI) jVHv) jVF) jVDS) jVa) jVM))) (l (q (a (a (a (a (a (a jVWd jVLO) jVDi) (m 6 jVu)) jVAh) jVEO) jVBf))) (l (o (q (a (a jVdu jVr) jVDR)) (q (a (a jVdu jVCa) jV5)))) (l (o (q (a jV1 jVLn)) (q (a jVr jV3)))) (l (q (a (v 9) jVKG))) (l (o (q jVMZ) (q (a (a (a (a (a (a (a jV6 jVRK) jVDg) jVAI) (v 8)) jVAy) jVe) jVR)))) jVBr jVNr jVBJ (l (q (a (a (a (a (a (a jVGu jVBu) jVdv) (v 7)) jVEM) jVCE) jVo))) (l jVM6) (l (q (a jVSN jVCM))) (l (o (q (a (a (a (a (a (a (a jVdt jVF) jVY) (v 9)) jVz) jVCm) jVAy) jVe)) (q (a (a (a (a (a (a (a (a jVKr jVp) (v 7)) (v 4)) jVC) jVu) jVCa) jVAx) (v 1))))) (l (o (q (a jVaS jVy)) (q (a jVTw jVa)))) (l (o (q (a jVNp jVb)) (q (a jVIP jVO)))) (l (o (q (a (a (a (a (a (a (a jV2 jVAx) (v 1)) jVC) jV5) jVN) (v 5)) jVY)) (q (a (a (a (a (a jVMZ (v 9)) jV3) jVI) jVE) (v 4))))) (l (o (q (a (a (a (a (a (a (a (a jVDx jVC) jVAI) (v 8)) (v 5)) jVCF) jV5) (m (-6) (v 6))) jVDP)) (q (a (a (a (a (a (a (a (a jVO (v 9)) jVAN) jVA) jVE) jVPd) jV3) (m 6 (v 6))) jVBF)))) jVIZ (l (o (q (a jVb jVg)) (q (a jVGV jVT)))) (l (o (q (a (a (a (a (a jVEJ jVF) jVY) jVC) jVr) jVy)) (q (a (a (a (a (a jVE (v 7)) (v 4)) (v 9)) jVc) jVa)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (v 2) jVF) (v 4)) jVw) jVWh) jVDS) jVa) jVAy) jVe) (v 9)) jVc)) (q (a (a (a (a (a (a (a (a (a (a jVE9 (v 7)) jVY) jVd) jVJi) jVD0) jVy) jVAx) (v 1)) jVC) jVr))))) (_d 45 (_c 0x4d7c4d046) (_d 11 (_c 0x301d047c460d234d9cc37644d04f643d90b641cdaf834927623e145471d76a08ec81e2309b38d4e9b19f0e6d7c1b42e4c8cd8fa115167008301d047c469198412cc7363fd3674daccdb3e0cc6f325cc1336cf926024140abb5047c4691b1f66d7984d9c6a74d8e0dd97265e6c7d08a8b3804014) (_d 5 (_d 2 (_c 0x1426bd8da640f1276589830c509af67338ca45fb8d5e8e1f6a9b79f2e6d98982018510005446c1427c9a3765f3903c49d96260e31427c98ca45fb8d5e8e1f6a9b79f2e6d98982016510005446c0cc1b1c92f4e7cecf468d397644230dd49b8e2b998304cce7338c6df46fd05746ed37f33af8d44a209300138eea4dc715ccc182667399c636fa37e82ba3765f399d6611a2510498009c71b966e38ae6539a356767abbe46da3668df99d68db992eae79b670944126023f3ce1f8370a14e6d1bb2f9c67127c399ce67598462614318dfd88c304f893e1cce733aced7882607e5143f0621b966919846ade973b3d5df236cc3746cce6324a2c93cb289e0d8e497a3566d79cce35db2511861b00909440406e598168cd9c366779ccfc0b28e611bd262930a1ba9625e1ccffe99de671d27a3e271a3265242a4d8ffc5c62525d4b12629c2264d233be24a6c98090951f9070ccea589314d39b302cc9a4677c494d9301212a3f24e1883f01c52886298c372c6e74e0cdaf349d057448c0d9050d80c81c07cbaa4fa3579cc7330cccf3372cf8f4f6928b23e644251c3e59f4f5497ce61999be7c3abce6799b96611d2512499488d91080c5ac3e5d527d1abce63998669b999e66e5c4a4a2493091fb2212921f83406c7646779f469cb82211460e0415c2a35599e67119f1e9ed251247c488473882beb4be71aaccdf33cce23308d928824c646c488484882b301c6ab415ccdf33cce23894944126023f24424243f082b854fa71aad37331dcdbf33ccc97388d928923e244251c3606818a6c86e7388cfa34e5c928822118a0c8512d5e75933419ea91d539335dced78879285248a44251c6379b8e609f3aaeb8fd69c99aee65dbcfeca1c429c1c253c972874b92285c466a46e59b8e615d7419cce3e06779ae69c992482860e05401cd2986378f6636d98af548ea371982665dc434947928524828e2896a98162a586a3ab2367c59f367cfc42c94211e1450380726f11eccc57646b9b27e5f3abc666fa36ec9df25004984884b381a91f8340a01b8ef078fe14be71b7cf8fe855db325cd7736cde87f9729ecb93231f241a71b8ef078fe14be71b7fa1576de8335dcecbf9729ecb93251f2472362d21a0637bc348cc9e151b364dd38fe8537b46bcc1335dde7b325cf97cc5594e042f265e2ac816fab1f209100b54c0b181a986f48be7387cecb33bccbf04a6a93251e16702ba4001c18de5293466b99866aed99de494c718a60242510a5e745432f9d0631b5ccbf3b2d1278a4c058838c6f78f3b98aef39b2668339aee2ef9c3e76b99b6609c4265f925364a3c940f38c6f371cc1379feabae83399c66739c3e6779b8665f99d68d3a7167cbd93e53dfa728719393312022915031bcdc7304de3cde8cf9926739c3e6779b8665f99d68d3a7167cbd93e53dfa72871939331202090e40734a6038a5115d34e1cd6f798c400f8428a010003b49e5abb8c1c3667186bc0d264bde5f3b3d3833b2d526022334a0574800380c978ca262b8c302c6a33e3de5be344c446c49578ca262b8c302c6a3337de57e344c446c494340d7b294c0b274607cc6e199d67679f3e66da6fe9e823e08c1b34e2979d150d0631b5d37f4f4cbf449e88f81620e0c97886a6dd98ef88c9315cce730ccf8733ad92fe37d26010039a703803b4a5dc62bffa2a38eac9398eec91a6f6769992e7c5bca66d9cf3e4fe4993cf8f0f381c13c35eca5302c9d181f318ee6e1b2566759d9e6df9f3e64b823e08c2106ce48a5e74543418c6d731dcc97573cdb332fd1278a4c058a383201da4f0c6f36ef118ae6486a61b98eec919ade6099b667c3a0a771b26323da17041c70381b83506c07c284dbb3e4cbe7207893b2c4c1c628611386c81a482db23e64b9f2f09b207cb8f8928801426dd9f2663b9816c875646cf8b36fd917247c58c3606602023000a828187d942a3519f1e6dfab7e64ba248247c414431f01b3cc33337ccbb308ccbf13091b01041c30fb2301cc33415ccdf32ed5bf880931124023f24e1f8431f01abcc334dccc7736fe0d32fc11f01049436068002a0a00a5bb589314cc0b017913e3ce634f4cbf414c91f0a082cabb589874dbb2f9c05302cc4f337c6cb32fd0531305041855dac4c3a60580a62799be7c5c432fd053249848fdd041670fc1a00a010120) (_c 0xc071fcc6e31b4c6bf32ed9434e0cc23e4ae89389118044a460398a7289cce2ef8dc635f98f7dac4f972be24ee47f32e23244252c60398a67c992968dd8bbe3718d7e63df6b13e5caf893b91fccb88c91096b0cc1f86e5bdfe6298c399d06b1afcc7b049c40c1c0dc7314c907186398da69d399ee765da6cae2092514b649af6733992609d231ecf9f65fd07b36cfc69caf354e4e2485668c80625649f2670d9dae30c13a463db2fe83d9b67f9b2bda6c9cc912e5c805a43308007c0174ae180e749a4640b2266d79cce63ba0de35b9b7f06b23e04546143607f3eb4be7651ccbb308defb7bdc1041030fe66039f46679a36e64b99ee6d998de495c11f84848849487e0fe7d698ee7d1bde6679992e48f89108e50d80174ae124ef7798aeca79b6f98cbb3ebd90733dce27469d5f344ae4948d28c0b864c73339f95315c6bb65ed1bf336cf9b65cdea3413d5f3aa7cafb2e5664a5f9b27dd3e483d6dc4e99ce70f98e7ca98ee83b9db6cbd99b7c6a09eaf9b25724a489451284a4f44907341f06c6e315f9530df820ee83599767d79c4e82db2ee495c12b1248020c4b718ae70ff2a61bf041dce27416deeb7b9ccdb3ebc92b82510490041a907c1f83f3d526b99826cab9b9ecb999d6f719c4ecadb2de64bcfd394b99f2768d38fbb363164426ac563b1c4673e63b5cc1331ecceb8851281a4e24a188615ef3e9c5471d4e63649e49146289e18a68cda83c8f7283b98ae6b99da67c1f25728605164ee643a97ce9d39f16f6f98462931923925181662191bbc8db30dce63659d96341bcf9b3e7c59b64a068c6dba08e629920e70d9dae3104b349d07733dd96b41ce6d195e39f28606c9c69c82398a62b9b246acdaf30dce1f41dd06f31dc9bb389d36ba4a3492191f9c70d80f83f0c072acd967658c05e47b935cced39972bb24e24a05045005d2b83f398167d3c32639b1fe52dbdb663797ce609a6fe7c59b7f06de6ca448fa65c5479c0c29af64ea0963778b7661bab8e8cfa6be6e1a0d67c199ee65d9a4e375b250449088c5038d7b27504b1bbc5bb30dd5c7467d35f2f9c6bb46fccdb3e6cd777b5c6ebf97282a4ec97242270d80174ae0fc57be113e9cbe7386c607398d06b304d95331ecf9f33adecf469d363a5d594b3d19433e9c9d1e8c99f2e3c416198f05432f9ce1f46bcd777b2cedb308c128898494f21931cc607cc5f39c3e8d7ab9e6bb9db66939b7e839f25324a532e50349ec9202039a790c8dde2dd986eae3a33e9afabbe8d99b967cd9a4e9bda35e6bb9f0635b9b7e839d26ca2c941428d7b372cc571facdc3389ccef336cfaf33dd95b1583f2ca0174ae4327138d4ecaba6d629584e0fc11b0a9158784effa82599ce671986e5f38d77d0a6f68d78d6ef61a717b6ab29cdf5e529f464cfca7109e90d80e05307e1f26f5fa0ce6059a4670da096f5d8d6eca9986e6bb9db7d0bd6e5f399cfdcbd67c949527924c4ce1981f139b36ef8164ad90b4e8c929004314310c07302cfa7386de47572cc4f16ecfa33b4cf8b3e0cc6f2f9cc137abd1a74d8e27edca50f4e50fda726247028dc8cd98affe8a8fc29b866b997ce83798de65d9826f55c7a32947a327b24c38e2786dbee181af0276bf72609bd4e6bb98f719b2964b9389261670381b8520155301d9033a541e47b9413cc3331ec1039230282880e49d2cbad35ccbe741bd5e3337d1b764ef928024c244251c7480bd6989e5f399be8db9b7ef4fa746829f25044105940a01a91f8340a00202306298c32fcc33793c02146653cc07874dbb31dc61a46ca59b5eaf5997608a8b186c120)) (_c 0x1f9f7120e9cfb2be639e6662ccf32f9cc2324990884b28927301c6cfe545a7572cc37470fb5336cc2324a2093c4c020b486c7014c37398ccef336d5bf049e030e5070874d232a7f83e26767a38e65d9c4709440824a314d4130dd063398d3777a2ce234e5c128842494190a213c1f9c5734e7d95f31cf333168e599e6693bc96afb924c8442614603e2302a3986e9bb9c4e82db21e8e599e732e3f8455f2e21a4225a474a830aa3869d5a38e679c457dc928324f04984884948a013c1f80d0828301ce9348cce7cc6398da68379f3665d9846893c12602482ce06155efb2611466cfa72f9c619ce9c9a7466759f3e611a24c0200734e198460c53467c81169d5cb370d3770207189e1b6fb854b0d4be7ef46cb049808f07281c014a482511b6cd23e97317ce67ba71e639a346611d2572490595288db6691f4b98be733dc6e7652cc73308ee5caec86cb2832124e3035e07a533dcc234e8e25195c12090503894478fe9538f31cd1cb31dded3468cc973490c8f95151470f663c7f4a5f398eef8798e6373abef69331244e6c5519b0d9290641b164c22c8c3729dcd734e9df0b2f9c6cb649850c3300a52405fb9b8e6dd987c1cce330df80d9e73199de7d79846260106940aa944ec4dbb2f9cc0b65de8d960930718621540f8603c3a6dd97cf8941313cd734ead1c731ccc230498881cc28141b6ef0e67152fbd1b0cedb166d9281031af662b8fd7c0dc341accbb349cfaf472ccf71bad928024e4490041891af68cd93a70da0ce6e18bbe8d9b26e9c79c467cd99b67c19b5e69399ee9c5a0e7f34e57f746508b4648b146314d235ecc571faf820c670f8dae6939f5e8e599ee375b250049c092016020c583207c1ecc6db274618e676d99b67c19b5e2cdd250a971b1450d836dcc0b152c75649d3a71b0cedb166d9285cb8f09281c1180294901b6f088a97de8d8676d8b36c94071866180e74a83c89a4e8279c4ecbb9ae68e3f257249c881ca38147624a59c3676b8c33dcd27661d96b41ce69f2bc66ca1c2e4e28eec4dbb31dcc0b65de8d864dd9c4e9b5b23f2861b0629a7378805854c4f349d04f41cd987414d92bb250249c041690281880e48352340a00fc0176f1302c81e08e1a756619be0682db2570209280403420a0ae020)))) (_6 (_4 om593 om183 om124 (_2 om731 om732)) (_4 om357 (_2 om482 om733) om483 (_2 om594 om484)) (_4 (show (0<=(-1)*zmx7+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=(-1)*zmx7+(-4)*zgg+(-1)*zT) by clear*-;omega) (show bZAt zmx15 zg by clear*-;omega) (show bZGf zmx15 zgg by clear*-;omega) (_2 om725 om194)) (_4 om726 (_2 om353 om60) om24 (_2 (show 0<=1+(-1)*zd+(-1)*zg+zL+2*zA+zaz+2*zT+16*zJ+2*zdq19 by clear*-;omega) om405)) (_4 om354 om595 (show 0<=(-1)*zmx24+zM+zC by clear*-;omega) (_2 om485 om596)) (_4 om486 (_2 om734 (show bZAt zmx26 zmx25 by clear*-;omega)) om735 (_2 om487 (om40 r5))) (_4 (om99 r6) (om40 r9) (om158 r11) (_2 (om179 r12) r13)) (_4 (om3 r14) (_2 r15 (om14 r16)) (om213 r17) (_2 (show 0<=(-1)*zmx2+2*zA+zaz+2*zT+16*zJ by clear*-r21;omega) (om488 r23))) (_4 (om12 r24) (show bZBI zs zmx7 by clear*-r25;omega) r28 (_2 (show 0<=zgg by clear*-r29;omega) (om166 r37))) (_4 (show (0<=(-1)*zg\/0<=(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg) by clear*-r41;omega) (_2 r42 (om38 r43)) (om727 r48) (_2 (om736 r48) (om408 r49))) (_4 (om737 r49) r52 (om738 r54) (_2 (om110 r55) (om72 r56))) (_4 (om728 r59) (_2 (om95 r60) (om195 r67)) (om355 r69) (_2 (show (0<=zd+zg+(-1)*zL+(-4)*zA+(-2)*zaz+(-4)*zT+(-32)*zJ+(-2)*zdq19+zK+zw\/0<=(-1)*zd+(-1)*zF+(-2)*zyy+(-1)*zT+(-8)*zJ+(-1)*zL+zg+(-2)*zdq18+zw) by clear*-r70;omega) (om356 r73))) (_4 (om590 r75) (om739 r77) (om406 r80) (_2 (show (0<=zrp+(-1)*zd+(-1)*zg+(-2)*zzm\/0<=zrp+(-1)*zd+(-4)*zgg+(-1)*zyy) by clear*-r83;omega) (show (0<=(-1)*zy+4*zyy\/0<=(-1)*zg+zyy) by clear*-r88;omega))) (_4 (om407 r98) (_2 (om740 r100) mb.1) (om56 mb) (_2 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega))) (_4 (show 0<=-1+zs by clear*-r600;omega) (show bZKX zM zC zd zF zg by clear*-r601;omega) _T (_2 _T _T)) (_4 _T (_2 _T _T) _T (_2 _T _T))) (by decide+kernel)
   by_cases r602:(2*(2*zgg+0))>0;swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zmx2:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC))
    let zmx3:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
    let zdq4:ℤ:=((1+zmx3)/2)
    let zmx7:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*0-4*zgg-zT))
    let zmx13:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
    let zdq14:ℤ:=((1+zmx13)/2)
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
    let zmx24:ℤ:=(min (zdq23) (zM+zC+2*0-0))
    let zmx25:ℤ:=(max (0) (-1+2*zA+zaz+zmx24))
    let zmx26:ℤ:=(min (zmx25) (0+2*zd+zF+2*zyy))
    exact _uR (jYY zA zC zF zJ zK zL zM zT zaz zd zdq14 zdq16 zdq23 zdq4 zexc zg zgg zmx1 zmx13 zmx2 zmx24 zmx25 zmx26 zmx3 zmx7 zrp zs zw zy zyy zzm) (ef2 jVWi jVNs (l (q (a (a (a jVkm jVAX) jVAy) jVe))) (l (o (q jVkn) (q (a (a (a (a (a jVh jVAF) jVH) jVAe) jVAx) (v 1))))) (l (o jVCj jVvv)) (l jVko) (l (q (a (a jVf jVCM) (v 7)))) (l (o (q (a (a (a jVp jVCE) jVF) jVDS)) (q (a (a jVp jVCs) jVF)))) jVBo (l (q (a (a (a (a (a (a (a (a jVZ jV6) (v 2)) jVAe) (v 6)) (v 1)) jVu) jVAN) jVA))) (l (o jVCh (q (a (a (a (a (a (a (a (a jVn jVAF) jVH) jVAX) jVQ) jVe) jVz) jVAI) (v 8))))) (l jVkA) (l (q (a (a jVPl jVAe) jVAH))) (l (q (a jVIP jVAL))) (l (o (q (a jVS jVN)) jVvp)) jVCU (l (q (a (a (a jVGd jVAN) jVA) jVl))) (l (o (q (a jVO jVx)) (q (a (a (a jVO jVAF) jVH) jVCI)))) (l (q (a (a (a jVJE jVu) jVAN) jVA))) jVMa jVFf jVSO jVC4 jVKJ jVCD jVC2 (l (o (q jVdw) (q (a (a (a (a (a (a (a jVGv jVAX) jVAy) jVe) jVAN) jVA) jVAh) jVEO)))) (l (q (a (a (a (a jVi jVAI) (v 8)) jVAk) jVEM))) (l (q (a (a (a jVvw jVD0) jVL) jVJ3))) (l (o jVCv (q (a jVs jVf)))) jVCP jVCz (l (o jVED jVDX)) (l (o (q (a (a jVM jVDS) jVw)) (q jVSP))) jVCJ (l (q (a jVC jVv))) (l (q (a (a (a (a (a jVo (v 7)) jVD0) jVB) jVCG) jVC))) (l (q (a (a (a jVJq jVs) (v 0)) jVNU))) (l (q (a (a (a jVNo jVAX) jVAD) jVX))) (l (q (a (a (a (a (a jVSK jVPF) (m 6 jVv)) jVAh) jVEO) jVBt))) (l (q (a (a (a (a (a (a (a (a (m 24 (v 4)) (m (-8) (v 5))) jVBi) (m (-10) jVV)) jVAI) jVID) jVF) jVEO) jVBt))) (l (q (a (a (a (a (a (a jVdl (m (-43) jVV)) (m 34 (v 0))) (m 76 jVv)) jVdm) jVdn) (m 32 jVX)))) (l (q (a (a (a (a jVWj jVGL) jVAI) jVIk) jVBt))) (l (q (a (a (a (a (a (a jVdo (m (-9) jVV)) jVWe) jVID) jVCF) jVdp) jVNt))) (l (o (q jVMZ) (q (a (a (a (a (a (a (a jV6 jVJf) jVBu) jVAI) (v 8)) jVAy) jVe) jVb)))) jVBr jVBJ (l (q (a (a (a (a (a (a jVGu jVBl) (m (-6) jVv)) (v 7)) jVEM) jVB3) jVq))) (l jVO3) jVPp (l jVDb) (l jVdx) (l (o (q (a (a jVDV jVe) jVQ)) (q (a (a jVD (v 1)) (v 6))))) (l (o (q (a jVg (v 5))) (q (a jVG7 jVE))))) (_c 0xa49a5e9dbb32fe0a0fe775a1166c199ae841ac2efbb9dbece3ac37b2e35d4d8d325c5fb1b16566c4c8848f68d2f277ceeb7dcdf6f313d11a82310486386a0cc672d613420d1df1bfca93b8c6fb335ceeb465cc4f3eccd1b586d087474df6b972718c935e2fa6d58b2dd18ad2491df1bfd3b7210fc166eceeb422d9b7360d627335cc4f346fc58b4634846312e2f9e7c58089e79f081ed032a0e066044672d07f477d9ab4f0ca9297d3bb4ecd1cf313ceeb346d087670fc5da7c5ff2e2aaea710a07080581ca9276d1d7580d07f668d08b7d9cedf671d087670fc594d58bfe5c551cf8a2a35612392038018a77e697a3b69db9087e0b37e8c59dd6773a10e6c199afe2c4b8d031245ea8b090d020a39a1bfca9210fc17d8ccd766ed96f7d7df5b66bcee7586d9b7474d9b3473d91884e0aa27032a0e11df66ad1db4f0cee72a4ee3277fc134ad18b7d2c59f97cbc632fd78bd9146fa313d035e1a35610011066277eb03a3b65493b68ebac06fa3a0fecd3be86f9fa10e2cff231bc7c5e68ab513e33e0a396038210d7f41fdf3b587cc4f042428c340149584d0837cdca923bc6fb335d1874f1d61f473ceeb3eccd1bf16451762fc66bc579cf8a6eef76243d24f0ca923bc6fb666d187585cfab667d1cf3bad5ff474f125631baf662f91a715df3e29baf6621925b70d1ad3e66ccda7869db91de37da30eb0b9f56ad9be5e6c1abfe8e9fca318d29b317ddd38afb362985cb70d1cb010100110031108cc9a0feb03907e8ebac06695be4e76f8b3f62e31967c5e48aa91394901c7c8d99302c2186602835fdf1f7c6c310c6018afda766188430b07c5c300460e8106868473d3af146209845004) (_6 (_q om183 om124 om732) (_q om357 om167 om168) (_q (show 0<=zmx7+4*zgg+zT by clear*-;omega) (show (0<=(-1)*zmx7+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=(-1)*zmx7+(-4)*zgg+(-1)*zT) by clear*-;omega) (show 0<=zmx13 by clear*-;omega)) (_4 (show 0<=zmx13+2*zd+zF+(-2)*zg+zM+zC+zy+(-2)*zA+(-1)*zaz by clear*-;omega) om597 om598 om194) (_q om354 om485 om596) (_4 om486 om487 (om99 r6) (om71 r10)) (_q (om158 r11) (om179 r12) r13) (_4 (om3 r14) r15 (om213 r17) (om599 r20)) (_q (show 0<=(-1)*zmx2+2*zA+zaz+2*zT+16*zJ by clear*-r21;omega) (show 0<=(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+zdq4+8*zgg by clear*-r22;omega) (show bZBI zs zmx7 by clear*-r25;omega)) (_q (show 0<=zgg by clear*-r29;omega) r42 (om38 r43)) (_q (om408 r49) r52 (om110 r55)) (_4 (om741 r58) (om95 r60) (om195 r67) (om356 r73)) (_q (show 0<=24*zK+(-8)*zL+(-4)*zF+(-10)*zs+2*zA+8*zrp+(-1)*zT+(-16)*zJ+2*zw by clear*-r74;omega) (om590 r75) (om489 r76)) (_4 (om591 r82) (om740 r100) mb.1 ab.1) (_q (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show 0<=-1+zs by clear*-r600;omega) (show bZFX zM zC zd zF zg by clear*-r601;omega)) (_4 (show 0<=(-1)*zgg by clear*-r602;omega) om742 _T _T)) (by decide+kernel)
   by_cases r603:8*zJ>(2*(2*zgg+0));swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zmx13:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
    let zdq14:ℤ:=((1+zmx13)/2)
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact _uR (jYD zA zC zF zJ zK zL zM zT zaz zd zdq14 zdq16 zexc zg zgg zmx1 zmx13 zmx22 zph zrp zs zw zy zzm) (eff (l jVWk) (l (o jVDb (q (a (a (a (a (a (a (a (a jVr jVAF) jVH) jVAT) jVQ) jVe) jVb) jVAI) (v 8))))) jVdy (l (q (a (a jVPl jVAf) jVAH))) (l (o jVCk (q (a (a jVSS jVA2) jVAq)))) jVdz jVGt jVNu jVFf (l (q (a jVNq jVM))) jVd0 jVCD jVCV jVBy jVCA jVFy jVEl jVPq jVBe (l (q (a (a (a (a (a jVk (v 7)) jVD0) jVB) jVAt) jVC))) jVMc (l (q (a (a (a jVNo jVAT) jVAD) jVW))) (l (q (a (a (a (a jVWj jVE1) jVAI) jVGj) jVBX))) (l jVPr) (l (o (q (a jVZ jVBC)) (q (a (a jVU jVZ) jVAi)))) jVBr jVBJ (l (q (a jVd1 jVN))) jVKc (l jVLl) (l (q (a jVAV jVK)))) (_c 0x2c96383d0590d63f424c9b739bd647347c70b3edd63b3dce93618642a8814e38e6b424d64b1c1e82c86b1f936e737ac8e68f8e167dbb3af49b0c321538a0088f3ac86b1f9a3ecedac6eb17d04d2cfb739bd9d744300854c2800211e9eba3d63839ddf410931a7d9d34f4ced3347d63b3dcc70b58ce65186c90b6cb8537d1815048e6b424d08f4f5d1eb1c1ceefa034fb3a69e99da668fac567b98e16b19cc3e1b042d8851138021a3e9ebac5e8f3bf2f4108f673df933bbd0931a7d3d37e3d63b3dcd63758ccd0d82c2815238d1f39ad0934f5d1eb58bd1e7a08479dde34fa7a69e7bf0e7dbac567b9bf060b321501d238020000c00f6810) (_6 om124 (_2 om597 om598) (_2 om194 om600) (_2 (om99 r6) (om40 r9)) (_2 (om71 r10) (om158 r11)) (_2 (om179 r12) (om3 r14)) (_2 r15 (om14 r16)) (_2 (om213 r17) r28) (_2 (om166 r37) r52) (_2 (om110 r55) (om72 r56)) (_2 (om741 r58) (om95 r60)) (_2 (om195 r67) (om489 r76)) (_2 (om601 r92) (show bZPY zph zJ zzm zgg by clear*-r93;omega)) (_2 mb.1 ab.1) (_2 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show 0<=-1+zs by clear*-r600;omega)) (_2 (show 0<=-1+zgg by clear*-r602;omega) (show bZE8 zJ zgg by clear*-r603;omega))) (by decide+kernel)
   by_cases r604:zg>0;swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zmx5:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
    let zmx6:ℤ:=(max (2*zA+zaz+3*0) (zmx5))
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    exact _uR (jYF zA zC zF zJ zK zL zM zT zaz zd zdq16 zexc zg zgg zmx1 zmx5 zmx6 zpi zrp zs zw zy zzm) (eff (l jVvx) jVkp (l jVvy) (l (o jVvz (q (a jVkt jVx)))) (l (q (a jVc jVo))) (l jVku) (l (q jVkq)) jVPs (l jVkr) jVCU (l (o (q jVkv) (q (a (a (a (a (a (a (a jVGv jVAL) jVAy) jVe) jVAN) jVA) jVAh) jVEO)))) (l (q jVLs)) (l (q (a jVIM jVEP))) jVEc (l (o jVJx jVDJ)) (l (q (a jVC jVZ))) (l (q (a jVks jVS))) (l (q (a (a (a (a jVWj jVGH) jVAI) jVEH) jVBO))) (l (q (a (a (a (a (a (a (a (a (a jVGw jVSU) jVWo) jVKH) (m 8 (v 0))) (m 16 jVZ)) jVI8) jVBP) jVE2) jVG))) (l (q (a (a (a (a (a (a jVWd jVK0) jVDi) (m 6 jVZ)) jVAh) jVEO) jVBO))) (l (o (q (a jVH jVNv)) (q (a jVAf jVO)))) jVBr jVBJ (l (q (a jVvm jVJ))) jVST (l jVMt) (l (q (a jVSV jVk))) (l (q jVN)) (l (o (q (a (a (a (a (a jVHe (v 5)) jVh) jVZ) jVC) jVN)) (q (a (a (a (a (a (a jV2 jVGN) jVE) jVi) jVn) (v 9)) jVI)))) (l (o (q (a (a (a (a (a (a (a (a (a jVGs jVBs) jVC) jVN) jVAh) jVAu) jVi) jVHT) jVDS) jVS)) (q (a (a (a (a (a (a (a (a (a (a jV2 jVFz) jVBR) (v 9)) jVI) jVAk) jVAl) jVh) jVJU) jVD0) jVl)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVFP jVH) jVWR) (v 7)) jVJU) jVBq) jVA8) jVAt) jVj) jVEM) jVl) jVEb)) (q (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVHF) (v 2)) jVWQ) jVF) jVHT) jVBk) jVAv) jVAs) (v 0)) jVEO) jVS) jVEn))))) (_c 0x59cda1f0502199ff0641181c2ce6d01acff001acef129cbe018e32cf6d0fb42664dacfed0bb41ed05aca7129cbefffb436ffdbfeec87a65c2e79464dacfed0bb426d07b416b29c4a72fbfe6ff7921e2c60f0b3dacef12b40e769acde739bfd6c8748183a2cf664dacef12b40e72fbfceff192172060e0031673680dfdf895fdb3deced3343048287280a33fe0c8230380a0feb9efe0c04302859bd3af143003845004) (_6 om183 (_2 om124 om482) (_2 om483 om594) (_2 om484 om194) (_2 (om71 r10) (om179 r12)) (_2 r13 (om599 r20)) (_2 (om488 r23) (om12 r24)) (_2 r52 (om738 r54)) (_2 (om110 r55) (om195 r67)) (_2 (om489 r76) (show 0<=32*zK+(-12)*zL+(-5)*zF+(-16)*zs+8*zA+16*zrp+(-4)*zT+(-32)*zJ+4*zw+zexc by clear*-r79;omega)) (_2 (om406 r80) (show (0<=(-1)*zF+8*zzm\/0<=(-2)*zgg+zzm) by clear*-r89;omega)) (_2 mb.1 ab.1) (_2 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show bZFX zM zC zd zF zg by clear*-r601;omega)) (_2 (show 0<=-1+zgg by clear*-r602;omega) (show bZHD zJ zgg by clear*-r603;omega)) (_2 (show 0<=(-1)*zg by clear*-r604;omega) _T) (_2 _T _T)) (by decide+kernel)
   let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
   let zmx3:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
   let zdq4:ℤ:=((1+zmx3)/2)
   let zmx15:ℤ:=(min (zg) (2*0+4*zgg))
   let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
   let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
   let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
   let zmx24:ℤ:=(min (zdq23) (zM+zC+2*0-0))
   let zmx25:ℤ:=(max (0) (-1+2*zA+zaz+zmx24))
   let zmx26:ℤ:=(min (zmx25) (0+2*zd+zF+2*zyy))
   exact _uR (jYd zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq23 zdq4 zexc zg zgg zmx1 zmx15 zmx22 zmx24 zmx25 zmx26 zmx3 zph zrp zs zw zy zyy zzm) (b 32 (b 16 (b 8 (b 4 (b 2 jVkx (b 3 jVCH (l (o jVDJ (q (a (a (a (a (a (a (a jVb jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA)))))) (b 6 (b 5 jVd7 jVd8) (b 7 (l (q (a jVg jVDf))) (l (o (q (a jVT jVq)) (q (a jVT jVDj))))))) (b 12 (b 10 (b 9 (l (q jVkh)) (l (o jVCh (q (a (a (a jVn jVF) jVCI) jVA2))))) (b 11 (l (q (a jVWb jVAD))) (l (q (a jVIP jVAH))))) (b 14 (b 13 (l (q (a jVi jVG))) (l (o (q (a jVh jVJ)) (q jVkn)))) (b 15 jVB1 (l (q jVv4)))))) (b 24 (b 20 (b 18 (b 17 (l (o jVDa (q (a (a (a jVGU jVAI) (v 8)) jVh)))) (l (o jVj2 (q (a (a jVd9 jVH) jVBn))))) (b 19 jVCK (l (q (a (a (a jVJE jVX) jVAN) jVA))))) (b 22 (b 21 jVGx jVFf) (b 23 jVeA (l (q jVIs))))) (b 28 (b 26 (b 25 jVCD jVCV) (b 27 (l (o jVWp (q (a (a jVv5 jVAh) jVEO)))) (l (q (a (a (a jVky jVD0) jVI) jVFx))))) (b 30 (b 29 jVFy (l (o jVFV (q (a jVWg jVKD))))) (b 31 jVC4 (l (o jVFV jVC5))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (o jVkl (q (a jVv6 jVEM)))) (l (o (q (a (a jVK jVDS) jVz)) (q jVeB)))) (b 35 jVCA (l (o jVED jVDX)))) (b 38 (b 37 (l (q (a jVb9 jVf))) (l (q (a jVki jVV)))) (b 39 (l (q (a (a (a (a jVWj jVH0) jVAI) jVFY) jVBl))) (l (q (a (a (a (a (a (a jVWd jVMT) jVDi) (m 6 jVf)) jVAh) jVEO) jVBl)))))) (b 44 (b 42 (b 41 (l (o (q (a jVH jVWq)) (q (a jVAe jVd)))) jVaX) (b 43 (l (o (q (a jVU jVBC)) (q (a (a jVd jVU) jVAe)))) (l (q (a (v 9) jVIF))))) (b 46 (b 45 (l (o (q jVMZ) (q (a (a (a (a (a (a (a jV6 jVKD) jVBd) jVAI) (v 8)) jVAy) jVe) jVx)))) jVBr) (b 47 jVBJ (l (q (a (a (a (a (a (a jVGu jVCG) (m (-6) jVf)) (v 7)) jVEM) jVBp) jVk))))))) (b 56 (b 52 (b 50 (b 49 (l jVHw) jVJr) (b 51 jVLU jVMd)) (b 54 (b 53 (l jVLl) (l jVv7)) (b 55 (l (o (q (a jVEu jVl)) (q (a jVi jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVl jVAI) (v 8)) jVh) (v 4)) jVE) jV9) jVKR) jVV) jVAy) jVe) jVK)) (q (a (a (a (a (a (a (a (a (a (a (a jVH8 jVAN) jVA) jVi) jVY) (v 5)) jVv) jVLR) jVs) jVAx) (v 1)) jVq))))))) (b 60 (b 58 (b 57 (l (o (q (a (a (a (a (a (a (a (a (a jVSI jVJ) jVE) jVH) jVAu) jV9) jVKR) jVV) jVC) jVq)) (q (a (a (a (a (a (a (a (a (a jVd6 jVG) (v 5)) (v 2)) jVAl) jVv) jVLR) jVs) (v 9)) jVK)))) (l (o (q (a (a (a (a jVJA jVBs) jV6) (v 2)) jVAg)) (q (a (a (a (a (a jV2 jVWJ) jVBR) jVAF) jVH) jVAi))))) (b 59 (l (o (q (a (k 4) jVE)) (q (a jVBU (v 5))))) (l jVkz))) (b 62 (b 61 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVDi jVAE) jVAD) jVH) jVC) jVf) jVAk) jVEM) jVq) jVB) jVAe) jVd) jVU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVCt) jVAJ) jVAH) (v 2)) (v 9)) jVp) jVAh) jVEO) jVK) jVD) jVAX) jVw) jVR)))) (l (o (q (a (a (a (a (a (a jVY (v 2)) jVAx) (v 1)) jVLP) (m (-7) jVd)) jVJ)) (q (a (a (a (a (a (a jVIq jVH) jVAy) jVe) jVFx) (m 7 jVd)) jVG))))) (b 63 (l (o (q (a (a (a (a (a jVHO jVH) jVY) jVC) jVq) jVD0)) (q (a (a (a (a (a jVJ (v 2)) (v 4)) (v 9)) jVK) jVDS)))) (l (o (q (a (a (a (a (a jVv1 (v 2)) jVK) jVD) jVLO) jVDj)) (q (a (a (a (a (a jVv2 jVH) jVq) jVB) jVMW) jVDf)))))))))) (_c 0x5aad0a30a021870f223e2d374d407427d20b691e0dbf24c4f346d4d045e08841099a7214677b9a5e77da14e6e98e2e84f9a56909a836699b4f70399a3706bb4a61b05e89477bf328539ba638b9a66695a826909b517069c530679b0799b1f6cb8f4917e4b8b0e48d7f3bdd0a71c6cd2b36dcdd3832d4134f1d4172478099650f4831d0a336dd0a7374d407427d20b69fe0c3504da4b34ccd2b6a2d4d360e11fb23e447808e111622b0443bdcee36760bf82ee0b7484ce77506cfb3360e2982cd217502e11bd236c4d8b1915621a3d616077b911e771c5a6e9c15e38ba426d319cd67e19e06699b4a6a0d86cc8bc1131e70ec595d0a35abe2d374e0ab3bed407829d20b828cfc36a1cedf3c0d41b0d81128a2040e1d03f1a83428cdb75abda4f69fd0a739dcdd3480d09f69ed5b339ad41764780b1e5040068697a13e699a11704f989eb0580238c3e0d2f35fd0a73f0cd2b485fc9826e097824d407823c91e1830f034bcefb34ce08b3eccd83346e087247040c38070f500cefb35fd9d66fce77480d40f3f0fc93b9d6b3535a77485d40be454e84d129627504c70f500cefb35fd9d480e08339dd40f3f0fc93b9d6b3535a77485d40be45498c11070f500cd7f503cfc381fd217674efb34cd1973b9ce77484d6b353540b0be25c548942c0421a5e447c5ad398e36d379cd6699a41e68da9a6e98e2648bc90d9a5111f16b4bed399dee6978e36d379cd66998e2703dc0eecd39e0648941a04cf38060a8675a6b07c2183e33ad3583a10c1d1a57428d20b5abe2d34bcefb35fc71bf25203346d4d0bcd18127326bf9dc6903b4c67359a667d99cee9079a36d2dc0de6e98e2714ed3e2fd9713f4b899039a5fe64ee3696d20734ccfb339dcd831c4e06b3b7e29b27c5f32e27c9713321bbcd850d5806732771ad5677f9ba69038e2e699a11673b9b0676fc5314f8bf913ccb89a53614352150d2bf329059dc6b559dfe9039a667d99cee6c19dbf14f4b8bd913b226c4286a40914033bfe067481c21106108070efb3bdd09f693da4b4ece063346d9b3246e48c370d7f817c310861c902dc0ae020430d4589e053691cc4f03c4186c1afe7e1ac3e76f822010610028204f0c811846041a1a0e6b812cef7480d3b34ebc9188c3004) (_6 (_4 om183 om124 om358 om167) (_4 om168 (show bZAt zmx15 zg by clear*-;omega) (show bZGf zmx15 zgg by clear*-;omega) om725) (_4 om194 om600 om405 om354) (_4 om595 om485 om596 om486) (_4 om734 om487 (om40 r5) (om99 r6)) (_4 (om71 r10) (om158 r11) (om179 r12) (om3 r14)) (_4 r15 (om14 r16) (om599 r20) (show 0<=(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+zdq4+8*zgg by clear*-r22;omega)) (_4 (om166 r37) (show (0<=(-1)*zg\/0<=(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg) by clear*-r41;omega) r42 (om38 r43)) (_4 (om736 r48) (om408 r49) r52 (om738 r54)) (_4 (om728 r59) (om195 r67) (om489 r76) (om406 r80)) (_4 (show (0<=(-1)*zF+8*zzm\/0<=(-2)*zgg+zzm) by clear*-r89;omega) (om601 r92) (show bZPY zph zJ zzm zgg by clear*-r93;omega) (om407 r98)) (_4 (om740 r100) mb.1 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_4 (show 0<=-1+zs by clear*-r600;omega) (show bZFX zM zC zd zF zg by clear*-r601;omega) (show 0<=-1+zgg by clear*-r602;omega) (show bZHD zJ zgg by clear*-r603;omega)) (_4 (show 0<=-1+zg by clear*-r604;omega) om490 _T _T) (_4 _T _T om174 om98) (_4 _T _T _T _T)) (by decide+kernel)
  ·by_cases r600:zs>0;swap
   ·let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let zdq18:ℤ:=((zg-zyy)/2)
    let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact _uR (jYD zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zexc zg zgg zmx22 zph zrp zs zw zy zyy zzm) (b 17 (b 8 (efI (l (q jVkh)) (l jVkd) jVSH (l jVvk) (l (q (a (a (a jVc (v 7)) jVBD) jVAz))) jVCK (l (q jVvl)) jVGt) (b 12 (b 10 (b 9 jVFf jVdq) jVdr) (b 14 (b 13 jVBy jVCJ) (b 15 jVCY (b 16 jVFy jVCH))))) (b 26 (b 21 (b 19 (b 18 jVCA jVBo) (b 20 (l (q (a (a (a jVJq jVi) (v 0)) jVHT))) (l (q (a jVki jVS))))) (b 23 (b 22 (l (o (q (a (a (a jVWc jVK) jVE) jVS)) (q (a (a (a (a (a (a (a jVLT jVA4) jVF) jVDS) jVE) jVK) jVAP) jVS)))) (l (q (a (a (a (a (a jVSK jVWf) (m 6 jVZ)) jVAh) jVEO) jVBO)))) (b 24 (l (q (a (a (a (a (a (a jVdl (m (-43) jVh)) (m 34 (v 0))) (m 76 jVZ)) jVdm) jVdn) (m 32 jVS)))) (b 25 (l (o (q (a (a (a jVZ jVC) jVq) jVA2)) (q (a (a (a jVQx jVC) jVDj) jVb)))) (l (q (a jVh jVr))))))) (b 30 (b 28 (b 27 (l (o (q (a (a (a (a (a jVR3 jVH) jVDf) jVF) jVDS) jVn)) (q (a (a (a (a (a (a (a jVR3 jVH) jVC) jVDf) jVq) jVF) jVA2) jVAo)))) jVBr) (b 29 jVBJ (l (q (a jVvm jVk))))) (b 32 (b 31 (l jVDW) (l (o (q (a jVIP jVP)) (q (a jVNp (v 3)))))) (b 33 (l (o (q (a jVDx jVN)) (q (a jVO jVI)))) (b 34 (l (o (q (a (a (a (a (a (a (a (a (a jVIq jVAh) jVEO) jVJ) jVAF) jVH) jVE) jVi) jVHT) jVS)) (q (a (a (a (a (a (a (a (a (a jVY jVAk) jVEM) jVG) jV6) (v 2)) (v 5)) jVh) jVJU) jVl)))) (l (o (q (a (a (a (a (a (a jVNp jVFP) jV8) jVZ) jVU) jVO) jVI)) (q (a (a (a (a (a (a jVIP jVHF) jV7) jVn) jVR) jVb) jVN)))))))))) (_c 0x410ce1356ed35b3ddc873385f7d56dd8f3074a19043384d5bb4d6c8733ddde4378ff7d56dd8f756ad8e778ec10e821a38a0a88219c26adda6b67bb90e7beab6ef1bb1bead582142c60d0709b1de9a7ab4e5619eee7bda6aef19b1e6488850e94520867bf9eee537bc46ad7bc5ef15ab66f13b22228611082190e6f0fbc36f0b9221146108c75a6b6f0980618c20104363bd8eb4d3d5a74d5d5a33ddd5af783d34b56ad353638d8e7bbd587613616c2d5854f382a1efe9a7ab4ead19ef67bbbc169a5b1c6c6fb1b60bc4b850b283e060) (_6 (_2 om194 om726) (_2 om353 om24) (_2 om729 (om40 r5)) (_2 (om99 r6) (om40 r9)) (_2 (om158 r11) (om3 r14)) (_2 r15 (om14 r16)) (_2 (om213 r17) r28) (_q (om269 r29) (om166 r37) r42) (_2 r52 (om72 r56)) (_2 (om95 r60) (om195 r67)) (_2 (om355 r69) (om356 r73)) (_q (om590 r75) (om592 r83) (om730 r92)) (_2 (show (0<=2+(-1)*zL+(-1)*zF+4*zgg+(-1)*zT+(-8)*zJ+(-1)*zrp\/0<=2+(-1)*zL+(-1)*zF+(-1)*zd+4*zgg+(-1)*zg+(-1)*zT+(-2)*zzm+(-2)*zph) by clear*-r95;omega) mb.1) (_2 ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega)) (_2 (show 0<=(-1)*zs by clear*-r600;omega) _T) (_q om265 _T _T)) (by decide+kernel)
   by_cases r601:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   ·rcases lt_trichotomy zg (2*(2*zgg+1)) with g|g|g
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
      let zmx7:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
      let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact _uR (jYG zA zC zF zJ zK zL zM zT zaz zd zdq16 zexc zg zgg zmx1 zmx7 zrp zs zw zy zzm) (efZ jVkp (l (o (q (a (a (a jVo jVA7) jVF) jVDS)) (q (a (a jVQ1 jVCr) jVF)))) (l (q jVkq)) jVk0 jVFf (l jVkr) jVeF jVCD jVB1 (l (o jVCk (q jVYg))) jVFy jVEc (l (q (a jVC jVc))) jVCP (l (q (a jVks jVZ))) (l (q (a (a (a (a (a jVSK (m (-6) jVT)) jVTV) jVAh) jVEO) jVA0))) (l (q (a (a (a (a jVWj jVCa) jVAI) jVCM) jVA0))) jVBr jVBJ (l (q (a (a (a (a (a (a jVGu jVAz) (m (-6) jVc)) (v 7)) jVEM) jVAq) jVJ))) (l jVJ4) (l (q (a jVSN jVDu))) jVPt (l (o (q (a (a (a (a (a jVF (v 4)) jVg) jVFF) jVDS) jVZ)) (q (a (a (a (a (a jVFB jVY) jVT) jVHS) jVD0) jVn)))) (l (o (q (a (a (a (a (a (a jVF (v 4)) jVE) jVg) jVFF) jVDS) jVZ)) (q (a (a (a (a (a (a jVFB jVY) (v 5)) jVT) jVHS) jVD0) jVn))))) (_c 0xa23a48ea27ae06d71adfea25adf6b7ba41ed75a486ccfc406b79a886d73a3df0ffb2130413296f3511d443491d44f5c0d6ff512d6fb5bdd20f6bad2436b9e1fb47bc10641c81400017d511dadf513dae387dd443636d44b6b6e1f367ec90c02a0838b39247490e1ef04c3183005c05f56f3511d443491d243878c131860b80000243be0a023024) (_6 om124 (_2 om745 om194) (om99 r6) (_2 (om158 r11) (om179 r12)) (om3 r14) (_2 r15 (om213 r17)) (om746 r25) (_2 (om166 r37) r52) (om110 r55) (_2 (om72 r56) (om195 r67)) (om356 r73) (_2 (om489 r76) mb.1) ab.1 (_2 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show 0<=-1+zs by clear*-r600;omega)) (_2 (show bZKX zM zC zd zF zg by clear*-r601;omega) (show bZE8 zJ zgg by clear*-h;omega)) (_2 _T _T)) (by decide+kernel)
     ·exact uCgG (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) par mb ab r5 r6 r9 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r25 r28 r29 r37 r41 r42 r43 r48 r49 r52 r54 r55 r56 r58 r59 r60 r67 r69 r70 r73 r74 r75 r76 r77 r79 r80 r82 r83 r84 r88 r89 r92 r93 r94 r95 r98 r100 no r600 r601 g (lt_of_not_ge h)
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact _uR (jYH zA zF zJ zK zL zT zaz zd zdq16 zexc zg zgg zph zrp zs zw zy zyy zzm) (b 9 (b 4 jVwG jVwH) (b 14 jVwI (b 16 jVwJ (b 17 (l (q (a jVwK jVC))) (b 18 (l (q (a jVJ1 jVDm))) jVeJ))))) (_c 0x9) (_6 om194 (om40 r5) (om99 r6) (om3 r14) (om14 r16) (om213 r17) (om269 r29) (_2 r42 (om38 r43)) (om737 r49) r52 (om195 r67) (_2 (om739 r77) (show (0<=zT+2*zph+zL+zF+zd+zyy\/0<=2*zzm+2*zph+(-1)*zrp+zd+zyy) by clear*-r94;omega)) (om744 r95) ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (_2 (show 0<=-2+zg+(-4)*zgg by clear*-g;omega) (show bZE8 zJ zgg by clear*-h;omega))) (by decide+kernel)
     ·exact uCgI (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) par mb ab r5 r6 r9 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r25 r28 r29 r37 r41 r42 r43 r48 r49 r52 r54 r55 r56 r58 r59 r60 r67 r69 r70 r73 r74 r75 r76 r77 r79 r80 r82 r83 r84 r88 r89 r92 r93 r94 r95 r98 r100 no r600 r601 g (lt_of_not_ge h)
    ·by_cases h:8*zJ<=2*(2*zgg+1)
     ·let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
      exact _uR (jYH zA zF zJ zK zL zT zaz zd zdq16 zexc zg zgg zph zrp zs zw zy zyy zzm) (b 9 (b 4 jVwG jVwH) (b 14 jVwI (b 16 jVwJ (b 17 (l (q (a jVwK jVC))) (b 18 (l (q (a jVNC jVDm))) jVeJ))))) (_c 0x9) (_6 om194 (om40 r5) (om99 r6) (om3 r14) (om14 r16) (om213 r17) (om269 r29) (_2 r42 (om38 r43)) (om737 r49) r52 (om195 r67) (_2 (om739 r77) (show (0<=zT+2*zph+zL+zF+zd+zyy\/0<=2*zzm+2*zph+(-1)*zrp+zd+zyy) by clear*-r94;omega)) (om744 r95) ab.1 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (_2 (show bZH7 zg zgg by clear*-g;omega) (show bZE8 zJ zgg by clear*-h;omega))) (by decide+kernel)
     ·exact uCgK (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) par mb ab r5 r6 r9 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r25 r28 r29 r37 r41 r42 r43 r48 r49 r52 r54 r55 r56 r58 r59 r60 r67 r69 r70 r73 r74 r75 r76 r77 r79 r80 r82 r83 r84 r88 r89 r92 r93 r94 r95 r98 r100 no r600 r601 g (lt_of_not_ge h)
   by_cases r602:(2*(2*zgg+1))>0;swap
   ·exact _uR (l zgg) jVSR (_c 0x7dec01046) ⟨(om269 r29),(show 0<=-1+(-1)*zgg by clear*-r602;omega)⟩ (by decide+kernel)
   by_cases r603:8*zJ>(2*(2*zgg+1));swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zmx20:ℤ:=(min (2*zzm+zT+8*zJ) (2*1+4*zgg+zT))
    let zmx21:ℤ:=(max (0) (-zmx20))
    let zmx22:ℤ:=(max (0) (-zT-2*zzm-2*zph))
    exact _uR (jYA zA zC zF zJ zK zL zM zT zaz zd zdq16 zexc zg zgg zmx1 zmx20 zmx21 zmx22 zph zrp zs zw zy zyy zzm) (efj (l jVvx) jVkp (l (q jVkq)) (l (q (a (a (a jVo jVBS) (v 7)) jVD0))) (l (o (q (a (a jVd2 jVF) jVDS)) (q (a (a jVOe jVCr) jVF)))) (l (o jVDb (q (a jVr jVo)))) (l (q (a (a jVd3 jVBS) jVA0))) jVdz jVPs (l jVkr) jVd0 jVCD jVCV jVB5 jVEl jVCA jVFy jVBy jVEc (l (o (q jVFo) jVCW)) jVBe jVMc (l (q (a jVks jVW))) (l (o (q (a (a jVIG jVBA) jVAf)) (q (a jVl jVc)))) (l (q (a jVS jVg))) (l (o (q (a (a (a jVWl jVBS) jVF) jVi)) (q (a (a (a jVd4 jVR) jVF) jVAq)))) (l (o (q (a (a (a (a (a jVQ9 jVD0) jVh) (v 5)) (v 2)) jVCr)) (q (a (a (a (a (a jVD0 jVh) jVC) jVN) jVBN) jVAq)))) jVBJ (l (q (a jVd1 jVJ))) jVKc jVST jVPt jVJJ (l (o (q (a jVWm jVAP)) (q (a jVWn jVAL)))) (l (o (q (a (a (a (a jVF jVp) jVn) jVY) jVl)) (q (a (a (a (a jVFB jVf) jVZ) (v 4)) jVS))))) (_c 0x164f4f6dfd30103181fd098b25acd6fe7acceb2fa7969efa3aecfba12eb1bbf96cf9b3decfd8216040013ce679d3df3b1dfc7018418442cde9d78a1e020228022cd6fe1acceb31bf7e847b3d6b2fa7969efa3aecfb9d8ecf9bf76b2da3defdba7c64871319fb367bc1e0861082019db59ad9df7ebd667598d3db423d9eb679dfab597df8b4f7dfa77e8df9f596d9e37e6d1ef442ca8cb27a7b6b2b83418c1903403fa130082ca69e583a10c05164f4f6c1708607f42605c) (_6 (_2 om183 om124) (_2 om194 (show 0<=(-1)*zmx20+2*zzm+zT+8*zJ by clear*-;omega)) (_2 (show (0<=zmx20+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=-2+zmx20+(-4)*zgg+(-1)*zT) by clear*-;omega) (show bZFA zmx21 zmx20 by clear*-;omega)) (_2 om729 (om99 r6)) (_2 (om71 r10) (om179 r12)) (_2 (om3 r14) r15) (_2 (om14 r16) (om213 r17)) (_q r28 (om269 r29) (om166 r37)) (_2 r42 r52) (_2 (om743 r54) (om72 r56)) (_2 (om95 r60) (om195 r67)) (_q (show (0<=-1+zzm+4*zJ+(-2)*zgg\/0<=(-1)*zs+zmx21) by clear*-r84;omega) (om730 r92) (show (0<=(-1)*zL+(-1)*zF+2*zzm+(-1)*zT+(-1)*zrp\/0<=(-1)*zL+(-1)*zF+(-1)*zd+(-1)*zyy+(-1)*zT+(-2)*zph) by clear*-r94;omega)) (_2 (om744 r95) ab.1) (_2 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show 0<=-1+zs by clear*-r600;omega)) (_2 (show bZFX zM zC zd zF zg by clear*-r601;omega) (show bZE8 zJ zgg by clear*-r603;omega)) (_q om18 _T _T)) (by decide+kernel)
   by_cases r604:zg>0;swap
   ·let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
    let zmx3:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
    let zdq4:ℤ:=((1+zmx3)/2)
    let zmx7:ℤ:=(max (-2*zzm-zT-8*zJ) (-2*1-4*zgg-zT))
    let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
    let zdq17:ℤ:=((zK+2*0-2*zA-zaz-2*zT-16*zJ)/2)
    let zdq18:ℤ:=((zg-zyy)/2)
    exact _uR (jYB zA zC zF zJ zK zL zM zT zaz zd zdq16 zdq17 zdq18 zdq4 zexc zg zgg zmx1 zmx3 zmx7 zrp zs zw zy zyy zzm) (efs jVNs jVBo (l (o jVCh jVv0)) (l (q (a jVGr jVAf))) (l (q (a (a jVYu jVCM) (v 7)))) (l (o (q (a (a (a jVi jVB8) jVF) jVDS)) (q (a (a jVYq jVCs) jVF)))) (l jVkc) jVSH (l (q (a jVdj jVAL))) jVCK jVPm jVMa jVFf jVSO jVJp jVCV jVBv (l (q (a (a (a (a (a (a (a (a (a (k 4) jVC) jVH) jVo) jVAI) (v 8)) (v 7)) jVD0) jVL) jVJ3))) (l jVkw) jVCP jVFy jVB5 (l (o (q (a (a jVM jVDS) jVp)) (q jVSP))) jVCJ jVNn jVdk (l jVvc) (l jVve) (l (q jVvf)) (l (q jVvg)) jVBr jVNr jVBJ (l (q (a jVvh jVq))) jVPu jVPp jVSW jVPv jVIL (l (o (q (a (a (a (a (a (a jVv1 (v 2)) jVM) jVD) jVAy) jVe) (v 5))) (q (a (a (a (a (a (a jVv2 jVH) jVo) jVB) jVAx) (v 1)) jVE)))) (l (o (q (a (a (a (a jVFH (v 1)) jVAF) jVH) jVAe)) (q (a (a (a (a jVQ jVe) jV6) (v 2)) jVAX)))) jVKX (l (o (q (a (a (a (a (a (a (a (a (a (a (a jV2 jVBq) (v 0)) (v 7)) jVD0) jVAF) jV7) jVAe) (v 6)) (v 1)) jVFw) jVb)) (q (a (a (a (a (a (a (a (a (a (a jVBk jVj) jVF) jVDS) jV6) jV8) jVAX) jVQ) jVe) jVEm) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVj jVA) jVE) jVe) jVAu) jVx) jVMb) jVF) jVDS) jVO) jVQ)) (q (a (a (a (a (a (a (a (a (a (a jVJw (v 8)) (v 5)) (v 1)) jVAl) jVW) (m (-3) jVS)) (v 7)) jVD0) jVb) (v 6)))))) (_c 0x690d09b4f9f6d47cd495a6ce2b5a4d357397cfbf4ffce2f689f110b219841679cd21a3ee84da7cfb6a3e68f3a7d6d11ad36715ad269ab9cbe7dfa7fe7119c5f888590cc20b48e0290239ade569c56d1fa927df9de6b51a7eeb4f8af7288c57b8f8abd1f10c03e1dfc7c3662c0f08ac35bcad40dce2b68de04347eda3b5a8d6a73bce03f4fdd3ef15eeb362ace7c4379b0ee26c367a42901a51506b795a715b47ea49f7e779c07701ba7ef0079c47019f06c57f8f8ab89f13ea2310c86c3a6ac0f08ac069454346e63780610c2900423fe6db81610c2813fbdb51fb5a9ce2f808c57b68cc2106c10590709c2b503738ada2b68be01f5a8cef35253f73efd69f15eeb55621bf461dea7c39994e1b35231bda2fdb4e2b68ad493efcef3806d3875a7c57b9ca710d13e1dd8d872f5186cc48042d36b4ba7e6717ad06c89c1058a509c1308fba7d700b80a18c050362d1e6b7a3f684da7ce56a3e6a49c56b49a7e6779ad16b43b44e2884f1968f35bd1fb426cad47cd4938ad3f33bcd68b5a1d32f804c9a71442286cf28362d1e6b7a3f68fba13656a3e68f3a7d6d119c569f99de6b45ad0f005ad0688691180a0004fbc2204609084da7d69f3c00e12883058) (_6 (_2 om124 om358) (_q om167 om168 (show 0<=2+zmx7+4*zgg+zT by clear*-;omega)) (_q om745 om194 om353) (_q om24 (om40 r5) (om99 r6)) (_2 (om71 r10) (om158 r11)) (_q (om179 r12) (om3 r14) (om14 r16)) (_q (om213 r17) (show 0<=4+(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+zdq4+8*zgg by clear*-r22;omega) (om746 r25)) (_q (om269 r29) (om166 r37) r42) (_2 (om408 r49) r52) (_q (om110 r55) (om95 r60) (om195 r67)) (_q (om355 r69) (om356 r73) (om406 r80)) (_q mb.1 (om56 mb) ab.1) (_2 (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (show 0<=-1+zs by clear*-r600;omega)) (_q (show bZFX zM zC zd zF zg by clear*-r601;omega) (show bZHD zJ zgg by clear*-r603;omega) (show 0<=(-1)*zg by clear*-r604;omega)) (_q om18 _T _T) (_q om409 _T _T)) (by decide+kernel)
   let zdq0:ℤ:=((2*zA+zaz+0-0-2*zM-zC)/2)
   let zmx1:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg))
   let zmx3:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz))
   let zdq4:ℤ:=((1+zmx3)/2)
   let zmx5:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy))
   let zmx6:ℤ:=(max (2*zA+zaz+3*0) (zmx5))
   let zmx13:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0))
   let zdq14:ℤ:=((1+zmx13)/2)
   let zdq16:ℤ:=((zK+2*0-4*zA-2*zaz-3*zT-32*zJ+2*zd+zF+2*zg)/2)
   let zmx20:ℤ:=(min (2*zzm+zT+8*zJ) (2*1+4*zgg+zT))
   let zmx21:ℤ:=(max (0) (-zmx20))
   let zdq23:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
   let zmx24:ℤ:=(min (zdq23) (zM+zC+2*0-0))
   let zmx25:ℤ:=(max (0) (-1+2*zA+zaz+zmx24))
   let zmx26:ℤ:=(min (zmx25) (0+2*zd+zF+2*zyy))
   exact _uR (jYa zA zC zF zJ zK zL zM zT zaz zd zdq0 zdq14 zdq16 zdq23 zdq4 zexc zg zgg zmx1 zmx13 zmx20 zmx21 zmx24 zmx25 zmx26 zmx3 zmx5 zmx6 zpi zrp zs zw zy zyy zzm) (efAc (l (q (a (a (a jVSI jVAy) jVe) jVAA))) (l (q (a (a (a (a (a (k 1) jVAN) jVA) jVAx) (v 1)) jVAG))) (l (q jVvn)) (l (o jVCh (q jVvo))) (l (q (a (a (a (a (a (a (a jVv jVAF) jVH) jVAn) (v 6)) (v 1)) jVAI) (v 8)))) (l (o jVCX (q (a (a (a (a (a (a jVca (v 2)) jVAj) jVQ) jVe) jVAN) jVA)))) jVQZ jVZM (l (q (a (a jVV jVKZ) jVCO))) (l (o (q (a (a jVs jVKa) jVBY)) (q (a (a (a (a (a (a (a jVs jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jV5)))) jVNg (l (o (q (a (a jVm jVAI) (v 8))) jVR8)) jVBe (l (o jVDW (q (a (a (a (a (a (a (a (a jVi jVAF) jVH) jVAj) jVQ) jVe) jV5) jVAI) (v 8))))) (l (q (a jVId jVAD))) (l (q (a (a jVPl jVAn) jVAL))) (l (q (a (a jVUL jVCm) (v 7)))) (l (o (q (a (a (a jVS jVDY) jVF) jVDS)) (q (a (a jVQ7 jVCa) jVF)))) (l (o jVDB (q (a jVx jVl)))) (l jVke) (l jVkf) (l (q (a jVb jVL))) (l (o (q (a jVO jVk)) (q (a (a jVO jVQ) jVe)))) jVBy (l (q jVv8)) (l (o jVCj (q jVv9))) (l (q (a (a (a jVp jV6) (v 2)) jVC0))) (l (o (q (a jVf jVR)) (q (a (a (a jVf jVAF) jVH) jVDR)))) jVCK (l (q (a (a (a jVJE jV3) jVAN) jVA))) (l (q (a jVSJ jVCM))) jVFf (l (q (a jVNq jVZ))) jVDO jVKO jVCD jVCV jVEx (l (o (q (a (a (a jVGv jVAj) jVJA) jVBs)) (q (a (a (a (a (a (a (a jVGv jVAj) jVAy) jVe) jVAN) jVA) jVAh) jVEO)))) (l (q (a (a (a (a (a (a (a (a (a (k 4) jVC) jVH) jVr) jVAI) (v 8)) (v 7)) jVD0) jVK) jVMJ))) (l jVTO) (l (q (a jVHQ jVEP))) jVB2 jVFy (l (o jVDb (q (a (a (a jVwA (v 8)) jV6) jVRK)))) jVCZ (l (o jVDb jVDd)) (l (o jVkl jVvt)) jVCY (l (o (q jVFq) jVFK)) (l (q (a (a (a (a (a jVr (v 7)) jVD0) jVG) jVBu) jVC))) (l (q (a (a (a jVJq jVy) (v 0)) jVMW))) (l (q (a (a (a jVNo jVAj) jVAP) jVt))) (l (q (a (a (a (a (a jVSK jVeC) (m 6 jVd)) jVAh) jVEO) jVCL))) (l (q (a (a (a (a (a (a (a (a (a jVGw jVSU) jVWo) (m (-16) jVa)) (m 8 (v 0))) (m 16 jVd)) jVI8) jVBP) jVJm) jVM))) (l (q (a (a (a (a (a (a jVWd jVGk) jVDi) (m 6 jVd)) jVAh) jVEO) jVCL))) (l (q (a (a (a (a (a (a jVdo (m (-9) jVa)) jVWe) jVWq) jVCF) jVdp) (m 3 jVt)))) (l (o (q (a (a (a jVd jVC) jVr) jVDY)) (q (a (a (a jVeD jVC) jVCa) jV4)))) (l (o (q (a (a (a (k 1) jVAR) jVBC) jVAz)) (q (a jVy jVW)))) (l (q (a (v 9) jVNk))) (l (o (q jVMZ) (q (a (a (a (a (a (a (a (a (k 8) jV6) jVRK) jVC0) jVAI) (v 8)) jVAy) jVe) jVp)))) jVBr jVBJ jVCQ (l (q (a (a (a (a (a (a jVGu jVBf) (m (-6) jVd)) (v 7)) jVEM) jVCe) jVo))) (l jVOK) (l (q (a jVSQ jVCs))) (l (q (a jVSV jVg))) (l jVH2) jVOU (l (o jVvi jVvj)) (l (o (q (a (a (a jVNp jVk) jVO) jVR)) (q (a (a (a jVIP jVL) jVb) jVU)))) jVHG (l jVQh) (l (o jVwB jVwC)) (l (o (q (a jVCo jVd)) (q (a (a jV2 jVCi) jVw)))) (l (o (q (a (a (a (a jVQP jVAF) jVAn) (m 6 (v 3))) jVg)) (q (a (a (a (a jVD1 jV6) jVAj) jVeE) jVT)))) jVFQ (l (o (q (a (a (a (a (a jVAu jVy) jVMW) jVt) jVAy) jVe)) (q (a (a (a (a (a (a jV2 jVAl) jVa) jVLO) jV1) jVAx) (v 1))))) (l (o (q (a jVwD jVAj)) (q (a (a jVwE jVH) jVAn)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVAI) (v 8)) jVAk) jVEM) jVC) jVr) jVI) jVQ) jVe) jVAR) jVCm) jVBu)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVAN) jVA) jVAh) jVEO) (v 9)) jVc) jVN) (v 6)) (v 1)) jVAC) jVCa) jVCI)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) jVGN) jVDS) jVt) jVDY) jVe) jVE) jVy) jVIF) jVCm) jVQ)) (q (a (a (a (a (a (a (a (a (a (a jVAa jVHe) jVD0) jV1) jVDZ) (v 1)) (v 5)) jVa) jVJe) jVCa) (v 6))))) (l (o (q (a (a jVPo (v 6)) jVB)) (q (a (a (v 0) jVQ) jVD)))) (l (o (q (a (a (a jVNp jVk) jVAF) jVH)) (q (a (a (a jVIP jVL) jV6) (v 2))))) (l (o (q (a (a (a (a (a (a jVJZ jVC) jVH) jVQ) jVe) jVd) jVCm)) (q (a (a (a (a (a (a jVWH (v 9)) (v 2)) (v 6)) (v 1)) jVw) jVCa)))) (l (o (q (a (a (a jVDq jVH) (v 8)) jVe)) (q (a (a jVSM jVA) (v 1))))) (l (o (q (a (a (a (a (a (a (a jVNp jVAy) jVe) jVD) jVAF) jVH) jVF) jVY)) (q (a (a (a (a (a (a (a jVIP jVAx) (v 1)) jVB) jV6) (v 2)) (v 7)) (v 4))))) jVGX (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVE jVAh) (v 4)) jVDY) jVy) jVMW) jVEO) jVt) jVQ) jVe) jVc) jVj)) (q (a (a (a (a (a (a (a (a (a (a (a jVEJ jVAk) jVY) jVDZ) jVa) jVLO) jVEM) jV1) (v 6)) (v 1)) jVr) (v 0))))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVAa jVAN) jVA) jVAx) (v 1)) (v 4)) jVDS) (v 9)) (v 2)) jVN) jVCa)) (q (a (a (a (a (a (a (a (a (a (a (k 2) jVAI) (v 8)) jVAy) jVe) jVY) jVD0) jVC) jVH) jVI) jVCm))))) (_c 0x3cd2c521b876d433224cf0738cd22748cd42f5b0e1d73f3f52132349cd8751069c979a58a47eb73a866d5bad764499e0ed59added61a83e7e79c669199f97290a920426c4c89c8559c6e91d9b0f0e9a87e3919cf6d699c66d43a85ed55b596c964925023c38e1c9e1cf214e7b5b3d237872e1c76b1d42b870e1bf86ed41f24a6101c515c361d22f42de1b738cdaaf6b5e1b324b040c58123b316d6c742ace3786bd43f6b4dacf86ac3c2862a88559c6e393ad8f0d3added67c3470cfadbe917a6de49400130a2a0619a4766c3adc685ba87e429cf6719b59691bb58e433e25904a00900d38b20e4e71b90a915c336a819cf6a13abf691bc32e9b7b250449468f011a18906c06d4a0035a510fd33f1cd8742dcc5b3c1c8542ce1936a8d43750ad07b6afcfcb4cfd43fc8f6647c4d6640bb271e53a31bed231b738b3134165e1d45e50ecfd33f1e18f361d0b7316c8542cd22b663d503862dac3488ce7b41edabf3f2f8b2f23e16ac8d45ab20786c791cf8deb36364da0d8a1dadae7e99b0eb71a16e62da43e915a84e917a166b4b90ce73db53749001e40a0c839143b3c1cfd330ce187316d23f860e17f42cd437844c0f1650b807949c05848fcfab85ed6df4fec421461e07e99c6e58a47eb759e0e42a46ed5d8e3f0bba86e7e7f3a32053d38d2336329971674b89990e9ad12c50ecf073f4fcd6a9cb148fd6e750cdabb1c7cacb48cd6b750dd07b3f2f65c80c8d64518991385803f24a0122b86783ad7e6c3adc685ba4367e9ad96449b52eccbc2e638fa85f0b79f9ec8d2936269cd8751395c33c1fcd2c521b5b9d4336add6bb224dab338cd2273f3d2333f2d9215240b4d8990387275b6ce37361c72347fd2fb4f1c8671c7c928124a100919149036a0d6944281e6b54e91d9b0e90fa5f70adadbeb61a0f67e5c2af0a986c68c2c0c333f1cd875b6da9f5b2c9bf48be14f852d3ef5adce33489ce7b6a8d42f851e1433f3d42b4cffe5c8ff2e34a44eb1cb6b9b0e90fadb6d4fc27e42a456a13ad9e91bc2769119f9f09ba4667e5ce3e409cd8de919da274520c86199f8e58a846b699c66917a1669139cf6b1590cf099a85699fdcb91f12006c79cb6b9f8e58a43ea11ada6391c25e915a84f0959cf70939546d4da83ea9002040a0c861998b6a11ada67d5a167091a44708ff24c246260a11c236030430142483901e5270162113570c0e0862280fc9280480d210f568c3f086268855c21708383a18c530c5b5b1d0af000318a44206b5f88610c4810ab6a4e0ff6a5e0fb6a3c9210383140b121f83dc130862308ffc1e6b6185e18c2f16bf0c41186241deb5dc1d6291c140ca238a0fb5268559f56d47c1ce4908618061f8e90dc1c6088630444fbd6b71042182418b706f88410c4f0c5b4fec420861307e3a4361d0430e8) (_6 (_4 (show 0<=2*zA+zaz+(-2)*zM+(-1)*zC+(-2)*zdq0 by clear*-;omega) (show 0<=1+(-2)*zA+(-1)*zaz+2*zM+zC+2*zdq0 by clear*-;omega) om183 (_2 om124 (show 0<=zmx3+(-2)*zd+(-1)*zF+(-2)*zg+zM+zC+2*zA+zaz by clear*-;omega))) (_4 om167 (_2 om168 (show bZAz zmx3 zdq4 by clear*-;omega)) om482 (_2 om483 om594)) (_4 om484 (show 0<=zmx13 by clear*-;omega) om597 (_2 om598 om194)) (_4 (show 0<=2+(-1)*zmx20+4*zgg+zT by clear*-;omega) (_2 (show (0<=zmx20+(-2)*zzm+(-1)*zT+(-8)*zJ\/0<=-2+zmx20+(-4)*zgg+(-1)*zT) by clear*-;omega) (show bZFA zmx21 zmx20 by clear*-;omega)) om405 (_2 om354 om595)) (_4 om485 om596 om486 (_2 om734 om735)) (_4 om487 (_2 (om40 r5) (om99 r6)) (om71 r10) (_2 (om158 r11) (om179 r12))) (_4 r13 (_2 (om3 r14) r15) (om14 r16) (_2 (om213 r17) (om599 r20))) (_4 (show 0<=4+(-1)*zd+(-1)*zF+(-1)*zg+2*zA+zaz+zT+8*zJ+zdq4+8*zgg by clear*-r22;omega) (_2 (om488 r23) (om12 r24)) (om269 r29) (_2 (om166 r37) (show (0<=(-1)*zg\/0<=8+(-2)*zM+(-1)*zC+2*zA+zaz+2*zd+16*zgg) by clear*-r41;omega))) (_4 r42 (om38 r43) (om736 r48) (_2 r52 (om743 r54))) (_4 (om741 r58) (_2 (om95 r60) (om195 r67)) (om356 r73) (_2 (show 0<=32*zK+(-12)*zL+(-5)*zF+(-16)*zs+8*zA+16*zrp+(-4)*zT+(-32)*zJ+4*zw+zexc by clear*-r79;omega) (om406 r80))) (_4 (om591 r82) (om592 r83) (show (0<=1+(-1)*zzm+(-4)*zJ+2*zgg\/0<=(-1)*zs+zmx21) by clear*-r84;omega) (_2 (om407 r98) (show (0<=(-2)*zM+(-1)*zC\/0<=8+2*zd+16*zgg+2*zyy+2*zA+zaz+(-2)*zM+(-1)*zC+(-1)*zmx26) by clear*-r100;omega))) (_4 mb.1 (_2 ab.1 (om56 ab)) (show bZGo zK zL zs zrp zT zJ zw zexc by clear*-no;omega) (_2 (show 0<=-1+zs by clear*-r600;omega) (show bZFX zM zC zd zF zg by clear*-r601;omega))) (_4 (show bZHD zJ zgg by clear*-r603;omega) (show 0<=-1+zg by clear*-r604;omega) om742 (_2 _T _T)) (_4 om18 (_2 om409 _T) _T (_2 _T om8)) (_4 _T (_2 _T _T) _T (_2 _T _T)) (_4 _T (_2 _T _T) om18 (_2 _T _T))) (by decide+kernel)
theorem uBcX{zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zexc zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zth zw zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r31:((zl%2)=zF))
 (r32:(zs>=0))
 (r37:bZMG zT zk zi)
 (r38:bZLd zpi ze zR)
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r43:bZE9 zg zyy)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r52:(zexc>=0))
 (r53:(((ze=1)/\(zi=0)/\(zH=0)/\(za>0))->(zexc>=1)))
 (r54:bZE9 zg1 zzd)
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r57:(((zP+zd)%2)=0))
 (r58:bZGv zg zi zR zth zm zh zP)
 (r59:bZOf zd zg zg1 zP)
 (r60:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))
 (r62:(((zR-zT)%8)=0))
 (r66:(((zR-zT)%2)=0))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r70:((((-(zY%2))-zX)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r73:bZIJ zk zl zs zd zo zi zP zR zH zw)
 (r74:(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-(za%2))+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0))
 (r75:((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*(za%2)))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0))
 (r76:(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-(za%2))+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0))
 (r77:(((((((((((((8*zk)-(3*zl))-(8*zs))+(2*za))+(2*zd))+(1*zo))-(2*(za%2)))+(28*zi))+(4*zP))-(2*zR))+(2*zw))+(2*zexc))>=0))
 (r79:(((((((((((((((16*zk)-(6*zl))-(16*zs))+(4*za))+(6*zd))+(1*zo))-(4*(za%2)))+(57*zi))-(1*zb))+(8*zP))-(4*zR))+(1*zH))+(4*zw))+(1*zexc))>=0))
 (r80:(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*(za%2)))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0))
 (r82:(((((((((((((16*zk)-(5*zl))-(18*zs))+(5*za))+(6*zd))+(1*zo))-(5*(za%2)))+(55*zi))+(8*zP))-(6*zR))+(11*zH))+(6*zw))>=0))
 (r83:bZBU zP zd zg zzd zg1 zyy)
 (r84:bZJl zzd zR zg1 zT zs)
 (r85:((zg1%2)=0))
 (r86:((zzd%2)=0))
 (r88:bZBe ze za zh zo zyy zg)
 (r89:bZCb ze zo zd zzd zg1)
 (r90:bZCs za zh zo zyy zd zzd zP)
 (r92:(zs=(max 0 (-zoPhi2))))
 (r93:bZCU zzd zR zg1 zT zoPhi2)
 (r94:bZBv zl zo zzd zyy zT zP zd zoPhi2)
 (r95:bZAe zl zo zg1 zzd zg zyy zR zP zd zoPhi2)
 (r96:((((zoPhi2-zT)-zzd)%2)=0))
 (r98:((zd+(2*zzd))>=(-zi)))
 (r100:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))
 :0<=((((((((((((0+(2*zk))+((-1)*zl))+((-2)*zs))+(1*zd))+(1*zo))+(9*zi))+(3*zP))+((-2)*zR))+(2*zH))+(1*zT))+(2*zw))+(1*zexc)):=by
 by_contra! no
 by_cases fix:ze=0/\zi=0/\zb=0/\zH=0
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
  have eq0:(za%2)=zaz:=by clear*-;omega
  have eq1:((zm+1)/2)=(zM+zC):=by clear*-;omega
  have eq2:(zg1%4)=(2*zpf):=by clear*-r85;omega
  have eq3:zX=(zK+2*zH-za-2*zR):=by clear*-r44;omega
  have eq4:zY=(zd+zg-zL-za-2*zR):=by clear*-r45 r18 r31;omega
  have eq5:zU=(zth+zT-za-2*zR):=by clear*-r46 r8;omega
  have eq6:zZz=(zo+zg+zyy-za-zR):=by clear*-r47;omega
  have eq7:zQ=(zd+2*zg1):=by clear*-r19;omega
  have eq8:zh=(2*zo+zy-za):=by clear*-r7;omega
  have eq9:zth=(zo+2*zg):=by clear*-r8;omega
  have eq10:zo=(2*zd+zF):=by clear*-r18;omega
  have eq11:zk=(2*zK):=by clear*-r44;omega
  have eq12:za=(2*zA+zaz):=by clear*-;omega
  have eq13:zl=(2*zL+zF):=by clear*-r31;omega
  have eq14:zP=(2*zrp-zd):=by clear*-r57;omega
  have eq15:zR=(zT+8*zJ):=by clear*-r62;omega
  have eq16:zg1=(2*zpf+4*zgg):=by clear*-r85;omega
  have eq17:zzd=(2*zzm):=by clear*-r86;omega
  have eq18:zoPhi2=(zT+2*zzm+2*zph):=by clear*-r86 r96;omega
  have eq19:zm=(2*zM+zC):=by clear*-;omega
  exact uBi3 (zA:=zA) (zC:=zC) (zF:=zF) (zH:=zH) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zb:=zb) (zd:=zd) (ze:=ze) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zi:=zi) (zpf:=zpf) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzm:=zzm) st (by clear*-;omega) (by clear*-;omega) (by clear*-;omega)
   (by have u:=r5;rw[eq12] at u;exact u)
   (by have u:=r6;rw[eq8,eq10,eq12] at u;exact u)
   (by have u:=r9;rw[eq19] at u;exact u)
   (by have u:=r10;unfold bZP0 at u;rw[eq9,eq10,eq19] at u;exact u)
   (by have u:=r11;unfold bZGL at u;rw[eq1,eq11] at u;exact u)
   (by have u:=r12;unfold bZGV at u;rw[eq9,eq10,eq13,eq19] at u;exact u)
   r13
   r14
   r15
   r16
   (by have u:=r17;rw[eq17] at u;exact u)
   (by have u:=r20;rw[eq1,eq9,eq10,eq12,eq15,eq19] at u;exact u)
   (by have u:=r21;unfold bZF4 at u;rw[eq1,eq9,eq10,eq12,eq15,eq19] at u;exact u)
   (by have u:=r22;unfold bZDU at u;rw[eq1,eq7,eq9,eq10,eq12,eq15,eq16] at u;exact u)
   (by have u:=r23;unfold bZCT at u;rw[eq8,eq10,eq12,eq19] at u;exact u)
   r24
   (by have u:=r25;rw[eq15,eq16,eq17] at u;exact u)
   r28
   (by have u:=r29;rw[eq16] at u;exact u)
   (by have u:=r37;unfold bZMG at u;rw[eq11] at u;exact u)
   (by have u:=r41;rw[eq7,eq12,eq16,eq19] at u;exact u)
   r42
   r43
   (by have u:=r48;unfold bZBu at u;rw[eq3,eq4,eq12,eq15] at u;exact u)
   (by have u:=r49;unfold bZBh at u;rw[eq4,eq5,eq6,eq9,eq10,eq12,eq15] at u;exact u)
   r52
   (by have u:=r54;unfold bZE9 at u;rw[eq16,eq17] at u;exact u)
   (by have u:=r55;rw[eq14] at u;exact u)
   (by have u:=r56;rw[eq14] at u;exact u)
   (by have u:=r58;unfold bZGv at u;rw[eq1,eq8,eq9,eq10,eq12,eq14,eq15] at u;exact u)
   (by have u:=r59;unfold bZOf at u;rw[eq14,eq16] at u;exact u)
   (by have u:=r60;rw[eq0,eq10,eq11,eq12,eq13,eq14] at u;exact u)
   (by have u:=r67;rw[eq3,eq5,eq9,eq10,eq12,eq15] at u;exact u)
   (by have u:=r69;rw[eq3,eq4,eq6,eq10,eq12,eq15] at u;exact u)
   (by have u:=r70;rw[eq3,eq4,eq6,eq10,eq12,eq15] at u;exact u)
   (by have u:=r73;unfold bZIJ at u;rw[eq10,eq11,eq13,eq14,eq15] at u;exact u)
   (by have u:=r74;rw[eq0,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r75;rw[eq0,eq10,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r76;rw[eq0,eq10,eq11,eq12,eq13,eq14] at u;exact u)
   (by have u:=r77;rw[eq0,eq10,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r79;rw[eq0,eq10,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r80;rw[eq0,eq10,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r82;rw[eq0,eq10,eq11,eq12,eq13,eq14,eq15] at u;exact u)
   (by have u:=r83;unfold bZBU at u;rw[eq14,eq16,eq17] at u;exact u)
   (by have u:=r84;unfold bZJl at u;rw[eq15,eq16,eq17] at u;exact u)
   (by have u:=r88;unfold bZBe at u;rw[eq8,eq10,eq12] at u;exact u)
   (by have u:=r89;unfold bZCb at u;rw[eq10,eq16,eq17] at u;exact u)
   (by have u:=r92;rw[eq18] at u;exact u)
   (by have u:=r93;unfold bZCU at u;rw[eq15,eq16,eq17,eq18] at u;exact u)
   (by have u:=r94;unfold bZBv at u;rw[eq10,eq13,eq14,eq17,eq18] at u;exact u)
   (by have u:=r95;unfold bZAe at u;rw[eq10,eq13,eq14,eq15,eq16,eq17,eq18] at u;exact u)
   (by have u:=r98;rw[eq17] at u;exact u)
   (by have u:=r100;rw[eq1,eq10,eq12,eq16,eq17,eq19] at u;exact u)
   (by have u:=no;rw[eq10,eq11,eq13,eq14,eq15] at u;exact u)
   fix
 unfold uev at st
 rcases st with hh|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·exact fix hh
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zmx16:ℤ:=(min (zg) (zg1))
  let zdq17:ℤ:=((za)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq22:ℤ:=((zY)/2)
  let zmx23:ℤ:=(min (zzd+zR) (zg1+zT))
  let zmx24:ℤ:=(max (0) (-zmx23))
  let zmx25:ℤ:=(max (0) (-zoPhi2))
  let zdq26:ℤ:=((1+za+3*1-3*0)/2)
  let zmx27:ℤ:=(min (zdq26) (zdq1+2*1-0))
  let zmx28:ℤ:=(max (0) (-1+za+zmx27))
  let zmx29:ℤ:=(min (zmx28) (1+zo+2*zyy))
  exact uClh (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq1) (x13:=zdq13) (x14:=zdq17) (x15:=zdq19) (x16:=zdq20) (x17:=zdq21) (x18:=zdq22) (x19:=zdq26) (x20:=zdq5) (x21:=zexc) (x22:=zg) (x23:=zg1) (x24:=zh) (x25:=zk) (x26:=zl) (x27:=zm) (x28:=zmx10) (x29:=zmx11) (x30:=zmx12) (x31:=zmx16) (x32:=zmx2) (x33:=zmx23) (x34:=zmx24) (x35:=zmx25) (x36:=zmx27) (x37:=zmx28) (x38:=zmx29) (x39:=zmx3) (x40:=zmx4) (x41:=zmx6) (x42:=zmx7) (x43:=zmx8) (x44:=zmx9) (x45:=zo) (x46:=zoPhi2) (x47:=zpi) (x48:=zs) (x49:=zth) (x50:=zw) (x51:=zy) (x52:=zyy) (x53:=zzd)
   om278
   om30
   om5
   om41
   om43
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om85
   om88
   om75
   om103
   om100
   om76
   om107
   om67
   om35
   om115
   om116
   om73
   om45
   om42
   om45
   om42
   om209
   om162
   om163
   om123
   om142
   om113
   om2
   om79
   om2
   om0
   om60
   om24
   om0
   om391
   om392
   om393
   (by clear*-;omega)
   om394
   om469
   om284
   om239
   om182
   om309
   om310
   om311
   om399
   om312
   (by clear*-;omega)
   om313
   om585
   om586
   om314
   om315
   (om382 r4)
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r28
   r29
   (om118 r30)
   (om104 r30)
   (om77 r30)
   (om102 r30)
   r32
   (om61 r37)
   (om64 r38)
   (om164 r40)
   (om145 r41)
   r42
   (om38 r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om53 r48)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om171 r49)
   (om29 r49)
   r52
   (by clear*-r53;omega)
   (om38 r54)
   (om105 r55)
   (om94 r56)
   (om120 r59)
   (om187 r60)
   (om87 r67)
   (om114 r69)
   (om576 r70)
   (by clear*-r73;omega)
   (om221 r74)
   (by clear*-r75;omega)
   (om211 r76)
   (by clear*-r77;omega)
   (by clear*-r79;omega)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (om106 r83)
   (om240 r83)
   (om719 r84)
   (om568 r84)
   (om695 r84)
   (by clear*-r84;omega)
   (om471 r88)
   (om723 r88)
   (om395 r89)
   (by clear*-r90;omega)
   (om212 r92)
   (om177 r92)
   (om579 r94)
   (om569 r94)
   (om396 r95)
   (om288 r98)
   (om348 r100)
   (by clear*-no;omega)
   om6
   om349
   (by clear*-;omega)
   om237
   om682
   om252
   om128
   om69
   om175
   om721
   (by clear*-;omega)
   om686
   om69
   om747
   om119
   om186
   (by clear*-;omega)
   om261
   om343
   om343
   (by clear*-;omega)
   om481
   om134
   om175
   om175
   om18
   om387
   om18
   om235
   (by clear*-;omega)
   om233
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om8
   (by clear*-;omega)
   (by clear*-;omega)
   om134
   om235
   (by clear*-;omega)
   (by clear*-;omega)
   om557
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om236
   om748
   om236
   om666
   (by clear*-;omega)
   om279
   om455
   om379
   om181
   om175
   (by clear*-;omega)
   om602
   om603
   om464
   om236
   om306
   om451
   om306
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om455
   om235
   (by clear*-;omega)
   (by clear*-;omega)
   om174
   om604
   (by clear*-;omega)
   om341
   om236
   (by clear*-;omega)
   om175
   om749
   om386
   om387
   (by clear*-;omega)
   om481
   om750
   om491
   (by clear*-;omega)
   om491
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om692
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om337
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om257
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om385
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om693
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om492
   (by clear*-;omega)
   (by clear*-;omega)
   om751
   om751
   (by clear*-;omega)
   (by clear*-;omega)
   om453
   om453
   om456
   (by clear*-;omega)
   om386
   om452
   om130
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om148
   (by clear*-;omega)
   om98
   om148
   (by clear*-;omega)
   (by clear*-;omega)
   (by clear*-;omega)
   om342
   om694
   om588
   om18
   om119
   om464
   (by clear*-;omega)
   om752
   (by clear*-;omega)
   om279
   om343
   om236
   om605
   om236
   (by clear*-;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq17:ℤ:=((za)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq26:ℤ:=((1+za+3*1-3*0)/2)
  let zmx27:ℤ:=(min (zdq26) (zdq1+2*1-0))
  let zmx28:ℤ:=(max (0) (-1+za+zmx27))
  let zmx29:ℤ:=(min (zmx28) (1+zo+2*zyy))
  exact _uR (jYh zF zP zR zT zU zX zY zZz za zd zdq1 zdq17 zdq19 zdq20 zdq21 zdq26 zexc zg zg1 zh zk zl zm zmx27 zmx28 zmx29 zmx6 zmx7 zmx8 zo zpi zs zth zw zy zyy zzd) (efAX (l jVk6) jVPV (l (q (a jVFr jVEb))) (l (q (a (a (a jVV jVA4) jVA) jVh))) (l (o (q (a jVEg jVEn)) (q (a (a (a jVs jVBI) (v 8)) jVi)))) jVNg (l (o (q (a jVm (v 8))) jVR8)) (l jVwW) (l (o (q (a (a jVz jVAU) jVH)) jVk7)) jVJG (l (q (a (a jVG4 jVY) jVAL))) jVWv (l (q (a (a jVT jVAW) jVAi))) (l (q (a jVeT jVAg))) (l (q (a (a (k 4) (v 8)) jVAe))) (l (q (a (a jVAa jVA) jVAX))) (l (q (a jVR jVM))) (l (q (a jVIi jVB))) (l (o (q (a jVU jVo)) (q (a jVLf jVD)))) (l (q (a (a jVGl jVA) jVR))) (l (q (a (a jVQg jVd) jVDs))) (l (o (q jVUi) (q (a (a jVKr jVw) jVEo)))) jVBJ jVBe (l (q jVk8)) (l jVk9) jVCH (l (q jVeU)) jVKQ jVWw jVA9 jVBh jVFA jVZu (l jVqw) (l (q (a jVa jVm))) (l (q jVV3)) jVdN (l (o jVDA (q jVWM))) jVB2 jVBo (l (q (a (v 3) jVS))) jVD7 (l (q jVlA)) (l (q jVlB)) (l (q jVlC)) (l (q jVlD)) (l (q jVlE)) (l (q (a (a (a (a (a jVF jVd) jVT) jVAO) jVA) jVH))) jVDe jVCu jVCP (l (o jVCh jVHx)) (l jVkX) (l (q jVcf)) (l (q (a (a (a (a (a (a jVVk jVFI) jVCe) (m 11 (v 9))) jVJe) jVAH) jVBF))) (l (q (a (a jVPX jVAP) jV0))) (l (o (q (a (a (a (v 5) jVAf) (v 6)) jV0)) (q (a (a (a jVc1 jVAW) jVAi) jV0)))) (l (q (a (a (a (a (a (a (a (a (m 12 jVS) jVFI) (m (-10) jVt)) jVB0) jVAH) jVBY) jV8) (v 3)) jVC0))) (l (q (a (a (a (a (a (a (a (a (a jVIQ jVIw) (m (-8) jVt)) jV6) jVd) jVDT) jVBY) jV8) jVC0) jVAj))) (l (q (a (a (a (a (a (a (a (a (k 2) (m 5 jVS)) jVIw) (m (-6) jVt)) jVMW) jVI9) jVDz) jVBi) jVKG))) (l (o (q (a jVdh jVGB)) (q (a jVdi jVEo)))) (l (q (a (v 9) jVDw))) (l (o jVDJ (q (a (a (a (a (a (a (k 1) jV6) jVEH) jVDs) (v 8)) jVb) jV9)))) (l (q (a (a (a (a (a (a (a (a (a (a jVAa jVA7) jVW) jVCL) jVC) jVw) jVDP) jV7) jVP) jVDR) jVr))) jVGi jVE6 jVES jVEh jVJJ jVND (l jVaL) (l (o (q (a (k 3) jV5)) (q (a jVBE jV3)))) (l (o (q (a (k 5) jVz)) (q (a jVBm jVu)))) (l (o (q (a (k 29) jVs)) (q (a jVIe jVV)))) (l (o (q (a (k 3) jVF)) (q (a jVBE (v 7))))) (l (o (q jVcm) (q jVcn))) (l (o (q (a (k 7) jV1)) (q (a jVBc jVt)))) (l (o (q (a (k 40) jVm)) (q (a jVOc jVX)))) (l jVru) (l (o (q (a (k 5) jV5)) (q (a jVBm jV3)))) (l jVlF) (l jVZf) (l (o (q jVYW) (q (a jVIn jVAD)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVTu jVDp) jVAr) jVQ) jVA) (v 9)) jVD) jVT) jVZ) jVS) jVx) jVBI) jVd) jV1) jV0) jVAO)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVTv jVC6) jVAV) (v 6)) (v 8)) jVC) jVB) jVg) jVn) jVl) jVW) jVA4) jVw) jVt) jV4) jVAW))))) (_c 0x4a1eefd516fc9471d2cfeb154d37048048d892886f56482f22455248028c42250f77ea8b7e4a38e967f591e669b931e48e091b14510deac905e44b02c8e0518844a6e3d0dff55777251c74b3facc07455c134dc9201239646c61d7aab264dc556448ffe090011c8c51081903907bff547471accf0f8f549b316c97f048048c0b48f4326d74b520ce556548b6ebcfeb5e1c95f5e4eb51549201a310823ed74f5d8c9e36eec6b38f495f23ce313376c91fb2382ca5d3e521bebbdaee67ddc7a741a946a4d98b6515b7666ed8a81c1c515004148411f6ba7b76e7f9ae8f1eaec64f1b776bc98b7e62da2ae0925404727153ab76e7f9ae8f1e9ad67ddaf2662da946603a2b153b766c95051c85671c542758c3fd55ddc747301d158f4ddf316dc1648132e3f647259c34080f564891ffc120023910a21032149f1d0c8bb1accfef1cfd2673c5d78f316d7836e7d78787a720533e3fd971e1a70f41c864dae9655ba1c6a45b75e499d6a2a9240246085410521009a8c81c83f0c9b6eadba76e8d773b86f520cc55248048c64db756dd3b746bb9dc37a9066c0b238246bd4d6b522d75f5dbd76b5d9ee1255c967454937705120123d447269ca4f9c7edc7a1be6b5a916bafaedebb5aece93592ae4b3aeae39fa4ce78baf1e7f3b73ea901d1e874a1c3d0640e4326d55158c937525d0e322455248040c0b48f4203d0e3158c8331549200a30fc326d55158c937525d0e322581647040c3dfc73185c60ea49a1aedafc6069319a6ea43b71608f83b246c61caa92167f7dc2dcd9bbe53db72686daf16789aa2a49a1aedcbf4b90011e406c6db2e313d21883d080f438c56320cd81647028c3f0c9b437c563455b9b3a0d4a35d4c747526cc5b704120023930a527c74322ecfef171e2ff435cf175e3d78b498cc5b6e5fa5c8008f265c7269ca4f8e867f9c5f669bb72717bb6de42392163599fdf70c5e62e3af16789a1ae933a4c792e40047848ec918a890c41e809a8fc19039024054020437905f5ab02c8e041886f20beb51549200835ea64dd6a3ff82400472214390640189d474b5d7fd9377ef9154cf0f3c4ec1376fe5c8048eae5c7114f8d8b4817103146411f686fc5df7cc5d7eca4d678b9bbe69ba90ed4af06a07b6c62e3d66c7cc8e7f36389cd8d90487a0e405c40d59471f9caa47c72bc3b706bb1941edc3b53173b6f6a8a9367f3c5c6db5a927968c816f4e3daba71c26701324b155242cddf154d77f5d4e2df8b6e2d78b4d7575e0c98f647088d8d282a042a3f01f12103dfb6ef1c9e1e86db70ea3f9e267f99fce933a4c71679bb7c90111e87748e0e48860480314720c81d0d48f3fbdb8322eda93c5cf0fb04fe7376f89f2050a31ec23a9b4638a46e5ac04cae9671f9caac908f161fb2d49e26a89a6f15f9bb71cf90291e573e38be7c6c6a406a8c807c42410825872b6ee787b6e6db7908e741a8fe7f99a6e789d826edf240647a48f191c6236356218aa91767f78e7e9339e2e6ef9a6ea43b52931c66c81b9b1f3237d971b1690e41e8042755d6fd9377ef9154cf0f3c4ec1376fe5c8048eae5c712cf8d8a4a755d6fd9377ef9154cf13545b6b376fe5c81b9b1c4b3e3628e55652eb6babdf27f59bbe2a98b8edb3aa286bdcb90091dd239c4d8d8c48640e4030080bf735acfbb520cc07436ce5326e51266c092382c62fdcd6b3eed483301d0db394c9b944998aa0900b18c07326d55436cfe75d1d15704400e4828720c8131151c53e0b043104) (_6 (_4 om30 om5 om85 (_2 om88 om75)) (_4 om100 om76 om67 (_2 om35 om2)) (_4 om79 om0 om60 (_2 om24 om309)) (_4 om310 (_2 om311 om399) om312 (_2 om313 om314)) (_4 om315 r5 (show 0<=zh by clear*-r6;omega) (_2 (om7 r7) (om1 r8))) (_4 r9 (om10 r10) (show bZE8 zdq1 zk by clear*-r11;omega) (_2 (om3 r14) r15)) (_4 (om14 r16) r17 (om9 r18) (_2 (om20 r18) (show bZBf zpi zmx7 by clear*-r23;omega))) (_4 (show bZAt zpi zmx7 by clear*-r23;omega) (_2 (om12 r24) (om36 r25)) r28 (_2 r29 (show 0<=zT+zk by clear*-r37;omega))) (_4 r42 (om25 r45) (om26 r45) (_2 (om21 r46) (om23 r46))) (_4 (om19 r47) (om68 r47) (om46 r49) (_2 (om29 r49) r52)) (_4 (om38 r54) (om105 r55) (om94 r56) (_2 (show bZHa zk zl zs zd zo zdq17 zP by clear*-r60;omega) (om87 r67))) (_4 (om114 r69) (_2 (show bZIH zk zl zs zd zdq17 zP zR zT zw by clear*-r74;omega) (show 0<=8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*zdq17+4*zP+(-2)*zR+2*zw+2*zexc by clear*-r77;omega)) (show bZOB zk zl zs zo zdq17 zP zR zw by clear*-r80;omega) (_2 (om106 r83) (show 0<=zd+2*zzd by clear*-r98;omega))) (_4 (show bZJN zm zd zg1 zyy za zmx29 by clear*-r100;omega) (show 0<=-3+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc by clear*-no;omega) om349 (_2 om117 om74)) (_4 om181 (_2 om18 om237) om119 (_2 om134 _T)) (_4 _T om134 om251 (_2 om175 _T)) (_4 _T (_2 om233 om119) om233 (_2 _T _T))) (by decide+kernel)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq17:ℤ:=((za)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zmx25:ℤ:=(max (0) (-zoPhi2))
  let zdq26:ℤ:=((1+za+3*1-3*1)/2)
  let zmx27:ℤ:=(min (zdq26) (zdq1+2*1-1))
  let zmx28:ℤ:=(max (0) (-1+za+zmx27))
  let zmx29:ℤ:=(min (zmx28) (1+zo+2*zyy))
  exact _uR (jYN zF zP zQ zR zT zU zX zY zZz za zd zdq1 zdq17 zdq19 zdq20 zdq21 zdq26 zdq5 zexc zg zg1 zh zk zl zm zmx11 zmx2 zmx25 zmx27 zmx28 zmx29 zmx3 zmx4 zmx6 zmx7 zmx8 zo zoPhi2 zpi zs zth zw zy zyy zzd) (efAp jVbe jVCT (l (q (a (a jVV jVBN) jVAZ))) (l (o jVCv (q (a (a jVs jVBS) jVA1)))) (l (q (a (a jV1 jVAZ) jVp))) (l (o (q (a jVt jVJ)) (q (a (a jVt jVA1) jVf)))) jVDO (l (o jVEZ (q (a (a (a jV5 jVAZ) jVJ) jVC)))) (l (q (a jVKp jVAo))) (l (q (a jVWx jVGF))) (l (q (a (a (a (a jVAc jV0) jVBN) jVC) jVW))) (l (o (q (a (a (k 3) jV4) jVFY)) (q (a (a (a (a (k 2) jV4) jVBS) (v 9)) jVx)))) jVcK (l (o (q (a jVUp (v 9))) jVja)) (l (q (a (a jVAO jVS) (v 4)))) (l (o (q (a (a jVAW jVBT) jVP)) jVuD)) (l (o jVDa jVHw)) (l (o jVMH jVCX)) (l jVjE) jVRi jVVS jVPO (l (q (a (a jVIv jVA3) jVAX))) (l (q (a jVX jVAB))) (l (o jVDN (q (a jVm jVAS)))) (l (q (a jVGO jVAn))) (l (q (a jVC jVAj))) (l (q (a jVz jVc))) (l (o (q (a jVu jVr)) (q (a jVGm jVJ)))) jVCz (l (q (a (a jVHt jVC) jVz))) (l (o jVDX (q (a (a jVNN (v 9)) jVu)))) (l (q (a (a jVPU jVAK) jVG9))) (l (o jVjD (q (a (a jVIf jVAU) jVNJ)))) jVDD jVZF (l (q (a (a jVRe jVDw) jVAY))) (l (q (a (a jVAZ jVAU) jVAs))) (l (q (a jVTG jVAt))) jVB5 (l (q (a jVp jVHK))) (l (q (a jVMM jVO))) (l (q (a jVIi jVV))) jVTF jVA9 jVBh jVG0 (l (q (a (a jVAK jVAA) jVj))) (l (q (a (a jVAU jVAG) (v 0)))) jVRf (l (o (q (a (a jVAZ jVp) jVJ)) (q (a (a (a jVUr jVp) jVC) jVAV)))) (l jVuH) (l (q (a (a (a (a (a jVAU jVi) (v 9)) (v 3)) jVT) (v 2)))) (l (q (a jVAd jVAC))) (l (q (a jVOQ jVBk))) (l (o jVKF (q jVYc))) jVBe jVB1 jVRl jVMS (l jVjR) (l (q (a jVAM jVBA))) (l jVVD) jVK7 jVVE jVVF (l (q (a (a (a (a (a jVAk jVAU) jVAs) jVU) jV6) jVBA))) (l (q (a (a (a (a (a jVAh jVAK) jVAt) jVR) jVAF) jVBC))) (l (q (a (a (a (a (a (v 5) jVAU) jVAs) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a (v 8) jVAU) jVi) jVBQ) (v 9)) (v 3)))) jVJk jVI3 jVHf jVHE jVBo jVIE jVGp (l (q (a (a (a (a (a (a (a (k 28) jVPJ) jVEL) jVFv) jVFN) jVOx) jVAL) jVBF))) (l (q (a jVRm jVAb))) (l (o (q (a jVVV jVAb)) (q (a (a (a (a jVKK jVh) jVBQ) jVAe) jVAb)))) (l (q (a (a (a (a (a (a jVtd jVLB) jVD) jVDw) jVBF) jVAV) jVDH))) (l (q (a (a (a (a (a (a (a (a (a (k 130) jVVJ) jVVK) jVaw) jVJh) (m 24 jVAK)) (m 34 jVI)) jVFJ) jVKL) (m 32 jVAb)))) (l (q (a (a (a (a (a (a (a jVEF jVIH) jVA2) jVNG) jVAK) jVAL) jVBR) jVDH))) (l (q (a (a (a (a (a (a (a (a (a (a (k 28) jVNv) jVGM) (m (-8) jVAQ)) jVAG) jVAK) jVDu) jVBY) jVAV) jVDH) jVA0))) (l (q (a (a (a (a (a (a (a (a (k 20) jVIH) jVGM) jVLB) jVUT) jVFZ) jVDz) jVBC) jVUU))) (l (q (a (a (a (a (a (a (a (a (a (k 55) (m 16 jVO)) (m (-5) jVU)) (m (-18) jVAQ)) jVMf) jVAK) (m 10 jVI)) jVEp) jVeE) (m 6 jVAb)))) (l (o (q (a (a jVRg jVAA) jVYV)) (q (a (a jVAK jVAA) jVE1)))) (l (q (a jVAQ jVm))) (l (q (a jVAm jVX))) (l (o (q (a (a jVAB jVBT) jVP)) (q (a (a jVAB jVl) jVY)))) (l (o (q (a (a (a jVeO jVU) jVAK) jVGE)) (q (a (a jVeO jVNJ) jVFM)))) (l (o (q (a (a (a (a jVCc jVU) jVAK) jVGE) jVG9)) (q (a (a (a (a jVCc jVAl) jVe) jVB) jVG9)))) (l (o (q (a (a (a (a (a jVR jVAU) jVBO) jVAV) jVe) jVB)) (q (a (a (a (a jVR jVAU) jVBO) jVAs) jVFM)))) (l (o (q (a (a (a (a jVCc jVU) jVAK) jVA7) jVAt)) (q (a (a (a (a jVCc jVAV) jVe) jVB) jVAt)))) (l (o jVCW (q (a (a (a (a (a jVAG jVE2) jVG9) (v 9)) jVp) jVy)))) (l (q (a (a (a (a (a (a (a (a (a (a jVDK jVA4) jVU) jVFO) jVD) jVAU) jVDP) jVAr) jVY) jVGq) jVn))) (l jVSZ) (l (o (q (a jVJ0 jVT)) (q (a jV3 jVg)))) (l (o (q (a (a (a (a (a (a (a jVAc jVAZ) jVi) jVb) jVP) (v 1)) jVAb) jVBM)) (q (a (a (a (a (a (a (a (k 1) jVA1) jVh) jVO) (v 3)) jVe) jVBH) jVBT)))) (l (o (q (a (a jVJS jVBH) jVK)) (q (a (a (v 6) jVAb) jVq)))) (l (o (q (a (a (a (a (a (a (a jVYu jVO) jVAm) (v 1)) jVP) jVAb) jVp) jVl)) (q (a (a (a (a (a (a (a (a jVAa jVi) jVb) jVAQ) jVe) (v 3)) jVBH) jVf) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVs) jVf) jVA1) jVAK) jVh) (v 9)) jVP) jVAb) jVAm) jVO) jVB) jVBR) jVAB) jVA3)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBU jVV) jVp) jVAZ) jVAU) jVi) jVC) (v 3)) jVBH) jVAQ) jVb) jVD) jVBs) jVAS) jVBQ)))) (l (o (q (a (a (a (a (a (a (a (a (v 6) jVq) jVAK) jVh) jVD) jVBQ) jVAB) jVA7) (v 1))) (q (a (a (a (a (a (a (a (a jVJS jVK) jVAU) jVi) jVB) jVA3) jVAS) jVBO) jVe))))) (_c 0x2540952382bb90d63d1af25fd9d1ea67e4edb97ecbaf2e725af9728d616ec983ac5c129ffc94d8b0e2ebaf26959a76747a5265fd8ee7c97f65cbc097325cac4930c5bf1b162c3dc5e46f32fed2a33cac773d972fe66cbcc9737365a2922380c895804741b104e40e53c8ce93373c76b43ce3c7305d4c7b85fde8e91e1a21ee2bd8eaccb59ab2fca9b32d1e71b16879c8a30a976797e84a4cc5f8efd7f3350c5d306318033e15d70f1b5e46f334ecbfb317d7f7529d10f70eef3666e4cbb2e5e34e328660ba13c0887498ed660b8bae8839728879e4ec990818c80aef7058f9c94997f7d12a75eece8ba53665fb7bb72d7cb947cfd9938a48b8253e5ea5362c38b1678f9a763a799aae8ee7c97c12e124c2ce161c58b373dc93757938ffa17f63b9f806ecbf3fd7972d67765adf46512922380289704a7d29b3f6e17fe40197f630afb6beba20e69d9e56a67afa7932b2fdeeacbd844e568cd944f483803225601190814e7ff8570b1678f9a763af9e5666fd2797b81e63fc25fd972d025034e39fcfd162cdcf72475f2feccd1854bb3cbce3f716cf2bb4ebcbf15ab2e4275e5ae4a2724630e7f4c69fae272d2e71d7ccd5f2d7e3317cf1b2fee3bb4a9dc4f3a2fe5cc9bcf939128cc03126400512e00d88c266c5b88e37ba5462d1af8ebd598fedf59ff6e2998bf1dbb896c998d2e9e51cfe69faf866c593865ffafb6bebb7d6bdfa96648d3b31fcc5f8ecce8b24cb114e5f80465dc4d94e869c9c8ac3e0f234c939ae3a4caa74a8cf2bb8bf5e83c6cbfb531d7f7443dc5724cac979128060c266c5938722e8f95c93c7d2a3317cc9f442d4a731fdc53713dc4b9cd99b65ccbc979138ca265d70f1b711d4c7d1f2972bf99a87497d90f16511c4c69faeb878daf3f297f6be5afc662fafee887df3e66b9732321e34e3305d131227706152ecf2fd1f2972bf99a87497d90f16518c0624c82615dee0b1e5ff93d678f97f7d12a7f7606565ff75596a8d564efd461e2d22e01c0ac13c088211797710cf333f528f124cd707dc54a9d5d3a3e846dcbf4e8ca3974e50ebfb7261890aee9478922c7ce574e8f533fee6dcbf6dab2e6f3e5adf4651bcfdd930858b8178058df391fe69fb8867eaf9ebf79a76747b79e943c75e6e79baaea1cf3b4e5fe4ab6c4e4c964624412a54d3f3f5287714d3b1d3d5d439e769cbfc9575519309380603404a41e7c2a5f92264cd8eae1c9ff65fdb87feeee35e5fb8ebc9c5143700392c8bd1c68ff09226bcf8eae1c9ff65fdb87feeee35e5fb8ebc9c5941826d695bf79c64f994677fa99694ba4de6a1943e2396ab5e5fd94bcbb32e51824650afa7275de33261cd4da3b7b78e4a7193e6519dfea65a20694ba1d62394d3b32fc7cb32edcb946529ca10d56e4cbc5664639a298dc171dbc8ff27dceff10a65a4df1d58c3cbf5af2ff575e5dacd94639f28693b32618b00c0285eae43ecca31bde41442e3a7282cc7f1d6d0eb3fdc5012c41024d4a6d69497d2651afde37997f6881a52e2235f4a8f964b97fe5cbc29421364f84d930e581912b008e8444a7cbd4a6d724ff1b194fe78f9a76747893f49946e1d92709c4296e7979fee28024c10c415129a5a1531cca370ac47cae4afde87ba96e74b9a86a53af9ebe3af561cde6cbff2e5e8cd97633656a4a092c1c01912b008c844108799af866c5994660bafbf197af6ebdf9ba5fffd22110b2fed1034a5dc238e8e4b565fd3465a9f4650bdd593fdf564c4d61f05e93ef1cfa4df1cd9946e15a96e74ba4f66a1b84e21c238e5f39197f01f2d5a6ca079c63179743ecf335c947892e0fb8b20afd620ca3442cc7f1d6ce9743ae469cbf79b2a4e6ca089c5e2959a528b1267295e651c82e0d88530c75b3a5d0ebfe7cbe49531281c700c059f90fb3ccd7250ee2a1ee3a7afd6651a21663f8eb674ba1d6bd3d33e5f64abe4f9310381a174214cca3212dc1b0e4ff714c4b18a2d801c9645e8d79b705d7b75e5e695e7e7295e651c8293d97f694ba4de6a1a1d742e5f04a8282270602f4c1721ac7a3334f23327d0ef684c7f1d4f276dcbff2e51b56bca117f6e4eac2dd930b5a6db939293d1d17e7704d4cf8e4ce8bb2a733495397e5b2f2d0251dd464e2d604e4ba01ca660e931dacc17168c49441cb93c9d932103190305c58b373dc93749523a0e3f327cc7f3a5fa7806ecbf6b3bb2d6fa328d45b328460eec9c6ac9a6d914917fe4f59e3e64fe8e8bf3a9971c7fbbc44e5fc5d596a09564e827c8dce8c3c72c8fb82208c102a3ee986138e2cd8b43fcf1f43dcf1b102d18ec662fb8164f3f26644c9098a92f1e926362ce9334fc7c310d297f71c3c706791af96bf1993f1bf92663c6182d0ff1f0cf2f1d9d0ef4a2cc9f31fe37b8ddd7d324ca0990c28ca26182d0ff1dbe37325f48838fcc9f1d8cb92fee931425f34a0286613182e87f9a7f2292d05ab80e62fb8067939262306310305af5e4018f867978838fc5a331fc7632e4ff724c460c60b9a7ebd790062127b441d0ef5f3cb5701cc5f700cf2724c42e1c517a6c5c6de879b7fe60bce184417f6dfd9a861ce4eb32fc89332eee232e7251b555940d58bd362e36b49bdbff305e70c220bfb6fecd430e7275997e4499977711973928daaaca06ac483f4d2d2b7ee37b993e87b9dffca3676f2cd4343cdbf349ddbef64bfa974509972608282dfa691dbc90dee64fa1ee77fa2068799d2ea55b7e69419d1e93bb7dfc97f85cbb52e5a14a119b2622b0142485c0c41802b0111a83305c5d78d6d7db5f5c917fe401d2264f98fe74b9e56be9f13dc32fea9fc32f4335e5592f6651e34650f58dd938f682026fc60b9a562d18ec65c9e4e4990818c81740e0211be743ecf33305d28f6f0c49334bffa44c9f904bfb350e02d997f73651ef4650dfd5938e48bc02c00e4b201220d01790c14a9e6660ba516555b8aa579badf1a97ed0a9863a9e9eacbf12e51e0d943da9c9d5a97930d5894d29458922c797febe3c6a71a7a95e747b42a61957f8e8cbf92e5a24a30a8c9d794e4c39624799af8660ba516523af7e6eb7c6a5f97fed0a9863a9e56acbe4956e5ca3934e4e9d6bc9872c3e01602520f0f233a4cdcf5e6c8ff3c7d4bf5c4cdd2293d97f6795ce2acbf228cb532e5193a7271a90dca54d3f305d287714d3b1d3e912fed0e79da72ff25587464ed5464c2920680310f352ece8b13c4e0ca3184f08c10a665190961c9fee29896294429b796a5b9a861c8c27fb8a6258e50c1693faf6e791b78e8778852adbdf49dc393c9dbdb8d0d12204c714ddf8ad693f9e4719f9b9e87791465a98fe9419ff662fb7a782e5f14e1279c70ad687f9b9ea59928cecb5440d4ab4a0cc5f6f7d2775ecf25cbec950e2be149ccfd49fe3372538b5e4745b7ae74ba20693ba1cfd94e5fb972ae7a32670a3249e92f369399e6660b90d66e79ba451883cacd676f6cc7f8cce7a7765f96a72ae66ca396f6e4fecbb7221cb0ad687f9b9e451a966249ff65ab7ae6a198bede9d25f249e6140b009106846064464e2b5af5f1919146214b3245a98ff18faf5694198be7fbb26224bb093cf38c01a7e60bb4a48b552acc7f4a0cc5f8c6d7a744be58c6200e17405e43052a69fa4e67e8eafc95d439e75197d92aea3e4c20ea5456b1d5f95225fda1cf3a8cbec95619f276a3e4c1d22300309213c2d0ddfc62e04043184) (_6 (_4 om5 (_2 om41 om43) om22 (_2 om51 om44)) (_4 om33 (_2 om15 om16) om70 (_2 om80 om62)) (_4 om89 (_2 om63 om67) om35 (_2 om45 om42)) (_4 om2 (_2 om79 om2) (_2 om0 om24) (_2 om239 om182)) (_4 om317 (_2 om318 om319) om320 (_2 om321 om322)) (_4 om581 (_2 om350 om323) (_2 r5 (om50 r6)) (_2 (om7 r7) (om4 r8))) (_4 (om1 r8) (_2 r9 (om10 r10)) (om59 r11) (_2 (om90 r12) (om3 r14))) (_4 r15 (_2 (om14 r16) r17) (_2 (om9 r18) (om20 r18)) (_2 (om1 r19) (om101 r20))) (_4 (om121 r21) (_2 (om17 r22) (om65 r23)) (om12 r24) (_2 (om36 r25) r28)) (_4 r29 (_2 (om77 r30) (om102 r30)) (_2 (om112 r37) (om64 r38)) (_2 (om129 r41) r42)) (_4 (show bZES zX zk za zR by clear*-r44;omega) (_2 (show bZDu zX zk za zR by clear*-r44;omega) (om25 r45)) (om26 r45) (_2 (om21 r46) (om19 r47))) (_4 (om53 r48) (_2 (om55 r48) (om47 r48)) (_2 (om29 r49) r52) (_2 (om105 r55) (om94 r56))) (_4 (show 0<=28+6*zk+(-4)*zl+(-2)*zs+11*zd+(-4)*zo+2*zdq17+3*zP by clear*-r60;omega) (_2 (om87 r67) (om114 r69)) (show bZIo zk zl zs zd zo zP zR zw by clear*-r73;omega) (_2 (show bZK8 zk zl zs zd zo zdq17 zP zR zw by clear*-r75;omega) (show 0<=18+5*zk+(-2)*zl+(-4)*zs+zo+2*zdq17+2*zP+2*zw by clear*-r76;omega))) (_4 (show 0<=28+8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*zdq17+4*zP+(-2)*zR+2*zw+2*zexc by clear*-r77;omega) (_2 (show 0<=20+5*zk+(-3)*zl+(-6)*zs+3*zo+8*zdq17+6*zP+(-4)*zR+4*zw by clear*-r80;omega) (show 0<=55+16*zk+(-5)*zl+(-18)*zs+6*zd+zo+10*zdq17+8*zP+(-6)*zR+6*zw by clear*-r82;omega)) (_2 (om395 r89) (om212 r92)) (_2 (om177 r92) (om192 r93))) (_4 (om569 r94) (_2 (om710 r94) (om347 r95)) (om396 r95) (_2 (om351 r100) (show 0<=-10+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc by clear*-no;omega))) (_4 _T (_2 om135 _T) (_2 om570 _T) (_2 _T _T))) (by decide+kernel)
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+1))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zmx14:ℤ:=(max (0) (zth-zdq1-zh-1))
  let zdq15:ℤ:=((1+zmx14)/2)
  let zmx16:ℤ:=(min (zg) (zg1))
  let zdq17:ℤ:=((za)/2)
  let zdq18:ℤ:=((zR-zT)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq22:ℤ:=((zY)/2)
  let zmx23:ℤ:=(min (zzd+zR) (zg1+zT))
  let zmx24:ℤ:=(max (0) (-zmx23))
  let zmx25:ℤ:=(max (0) (-zoPhi2))
  let zdq26:ℤ:=((1+za+3*1-3*1)/2)
  let zmx27:ℤ:=(min (zdq26) (zdq1+2*1-1))
  let zmx28:ℤ:=(max (0) (-1+za+zmx27))
  let zmx29:ℤ:=(min (zmx28) (1+zo+2*zyy))
  exact _uR (jYU zF zP zQ zR zT zU zX zY zZz za zd zdq0 zdq1 zdq13 zdq15 zdq17 zdq18 zdq19 zdq20 zdq21 zdq22 zdq26 zdq5 zexc zg zg1 zh zk zl zm zmx10 zmx11 zmx12 zmx14 zmx16 zmx2 zmx23 zmx24 zmx25 zmx27 zmx28 zmx29 zmx3 zmx4 zmx6 zmx7 zmx8 zmx9 zo zoPhi2 zpi zs zth zw zy zyy zzd) (b 129 (efBF (l (q (a (a (v 9) jVw) jVAD))) (l (q (a (a jVEj jVd) jVAH))) (l jVit) (l (q (a jVw jVAL))) jVD7 (l (q (a (a jVAO jVCI) jVBw))) (l (q (a jVAp jVI))) (l (q (a (a jVAp jVBw) jVw))) (l (o (q (a jVAY jVN)) (q (a (a jVAY jVC7) jVd)))) jVK7 (l (q (a (a (a jVA3 jVC7) jVI) (v 9)))) (l (q (a jVQR jVA4))) (l (q (a jVBQ jVBI))) (l (q (a (a jVAa jVBM) jVJe))) (l (q (a (a (a (a jVAc jVBM) jVCI) jVC) jVV))) (l (o (q (a (a (k 3) jVBT) jVIF)) (q (a (a (a (a (k 2) jVBT) jVBu) (v 9)) jVs)))) (l (q (a (a jVAa jVA5) jVC))) (l jVkT) (l (o (q (a (a (k 3) jVBK) (v 9))) jVkU)) (l (q (a (a jVBV jVBz) (v 3)))) (l (q (a (a jVBV jVv) (v 4)))) (l (o (q (a (a jVBj jVCx) jVP)) (q (a (a jVBj jV9) jVY)))) (l (q (a (a jVBZ jVCC) jVWy))) (l (q (a (a jVBZ (v 0)) jVBk))) (l (o (q (a (a jVBg jVBb) jVa9)) (q (a (a jVBg jVj) jVBq)))) jViy (l (o jVCX (q jVJ9))) (l (o jVHw jVDA)) jVDO (l (q (a (a (a jV3 jVC7) jVI) (v 9)))) (l (q (a jVKp jVAf))) (l (q (a jV5 jVAT))) jVCZ (l (q (a (a (a jVFe jVC7) jVI) jVV))) (l (q (a jVFe jVAi))) (l (q (a jV4 jVAg))) (l (q (a jVAR jVf))) (l jVkY) jVVP jVVQ (l (q (a jVDc jVAn))) (l (q (a (a jVMe (v 4)) jVAj))) (l (q jVbp)) (l (q (a jVPI jVAz))) (l (q (a (v 6) jVAq))) jVbn (l (q (a (a jVf jVBx) jVAs))) (l (q (a (a jVHY jVBa) jVAt))) (l (q (a (v 7) jVA7))) (l (q (a jVD5 jVBO))) (l (q (a (a jVAU jVBz) (v 3)))) (l (q (a (a jVAU jVv) (v 4)))) (l (o (q (a (a jVAK jVCx) jVP)) (q (a (a jVAK jV9) jVY)))) jVEK (l (q (a jVAB jVAK))) (l (o jVFW (q (a jVAS jVAU)))) jVGZ (l (q (a jVAM jVCB))) (l (q (a jVGO jVA6))) (l (q (a jVC jVBX))) (l (q (a jVAm jVW))) (l (q (a jVRh jVI))) (l (o (q (a jVAQ jVx)) (q (a (a jV2 jVAQ) jVN)))) jVJH (l (q (a (a jVMN jVC) jVAm))) (l (o jVJv (q (a (a (a jV2 jVA1) (v 9)) jVAQ)))) (l (q (a jVBH jVAZ))) (l (q (a (a (a (k 1) jVBH) jVAw) jVIC))) (l (o (q (a jVAb jVA1)) (q (a (a jVZD jVBL) jVIy)))) jVDD (l (q jVFr)) (l (q (a (a (a (v 9) jVV) jVHA) jVE0))) (l (q (a (a (a jVC jVs) jVHa) jVC8))) (l (q (a jVa2 jVBN))) (l (q (a jVUa jVBS))) jVCz (l (q (a jVw jVLF))) (l (q (a (a (k 2) jVAP) jVX))) (l (q (a jVRV jVAO))) jVUb (l jVih) jVA9 jVBh jVUc (l jVwX) (l jVwY) (l (q (a jVRn jVB8))) (l (q (a jVJj jVCG))) (l (o (q (a (a jVBw jVw) jVN)) (q (a (a (a (a jV2 jVBw) jVw) jVC) jVAV)))) (l (q (a (a (a (k 1) jVAp) (v 9)) jVAr))) (l (q (a (a jVwZ jVO) (v 2)))) (l (q (a jVBb jVBK))) (l jVkJ) (l (q (a jVa4 jVBk))) (l jVvZ) jVB5 jVBv (l (q (a jVC8 jVy))) (l (q (a jVE0 jVa))) (l (q (a (v 0) jV1))) (l jVi1) jVUd (l (q (a jVNS jVX))) (l (q (a jVBb jVBA))) (l (q (a (a jVwZ jVL) (v 2)))) jVRF (l (q (a (a (a jVAx jVm) jV6) jVBA))) (l (q (a (a (a jVAy jVX) jVAF) jVBC))) (l (q (a (a (a (a (a jVAk jVBL) jVBN) jVu) jV6) jVBA))) (l (q (a (a (a (a (a jVAh jVAw) jVBS) jVz) jVAF) jVBC))) (l (q (a (a (a (a (a (v 5) jVBL) jVBN) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a jVE jVAw) jVBS) (v 4)) jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVBL) jVp) jVBx) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVAw) jVf) jVBa) jVC) jVP))) jVHE jVBy (l (o jVCX (q jVCx))) jVIE jVGp (l (q (a (a (a jVHY (v 3)) jVK) (v 1)))) (l (q (a (a jVD jVDY) (v 1)))) (l (q (a (a (a (a (a jVsn jVRH) jVFN) jVLo) jVAX) jVBF))) (l (q (a jVDc jVAn))) (l (q (a jVD9 jVAj))) (l (q (a jVbp jVBG))) (l (o (q (a (a (a (v 6) jVAq) (v 7)) jVBG)) (q (a (a (a (a jVKK jVf) jVBx) jVAs) jVBG)))) (l (q (a (a (a (a (a (a jVso jVRJ) jVD) jVHa) jVBF) jVAV) jVFL))) (l (q (a (a (a (a (a (a (a jVsp (m (-10) jVBW)) jVDo) jVAX) jVBY) jVAV) (v 4)) jVFL))) (l (q (a (a (a (a (a (a (a jVsq (m (-43) jVBW)) jVJh) (m 24 jVAw)) (m 34 jVM)) jVFJ) jVKL) (m 32 jVBG))))) (b 193 (b 161 (b 145 (b 137 (b 133 (b 131 (b 130 (l (q (a (a (a (a (a (a (a jVC3 jVUv) jVBn) (m (-4) jVBW)) jVAw) jVAX) jVBR) jVFL))) (l (q (a (a (a (a (a (a (a (a (a (a (k 28) jVSa) jVJi) (m (-8) jVBW)) jVAG) jVAw) jVDf) jVBY) jVAV) jVFL) jVBD)))) (b 132 (l (q (a (a (a (a (a (a (a (a (a (a (k 56) (m 16 jVX)) jVdv) (m (-16) jVBW)) jVMf) jVAw) jVFx) jVEp) jVBC) jVNL) jVU))) (l (q (a (a (a (a (a (a (a (a (k 19) jVUv) jVJi) jVRJ) (m 3 jVAw)) jVFx) jVDz) jVBC) jVNL))))) (b 135 (b 134 (l (q (a (a (a (a (a (a (a (a (a (k 55) (m 16 jVX)) (m (-5) jVu)) (m (-18) jVBW)) jVMf) jVAw) (m 10 jVM)) jVEp) jVeE) (m 6 jVBG)))) (l (o (q (a (a jVII jVBN) jVJd)) (q (a (a jVII jVB8) jVIy))))) (b 136 (l (q (a jVBW jVAd))) (l (q (a jVB4 jVAM)))))) (b 141 (b 139 (b 138 (l (q (a jVLy jVHb))) (l (o jVDX (q (a (a (a (a (a jVAG jVIk) jVIC) (v 9)) jVw) jVBH))))) (b 140 (l (q (a (a (a (a (a (a (a (a (a (a jVDK jVB3) jVu) jVSB) jVD) jVBL) jVDP) jVAr) jVY) jVMY) jVR))) jVCb)) (b 143 (b 142 (l jVq5) (l jVZn)) (b 144 (l jVpq) (l jVUj))))) (b 153 (b 149 (b 147 (b 146 jVEY jVMU) (b 148 (l (o (q (a jVCN jVg)) (q (a (k 6) jVT)))) (l jVaK))) (b 151 (b 150 jVHj jVEf) (b 152 (l (o (q (a jVQ jVA0)) (q (a jVFH jVAq)))) jVJg))) (b 157 (b 155 (b 154 jVIc (l jVRp)) (b 156 (l jVhZ) jVM7)) (b 159 (b 158 (l (o (q jVSb) (q jVSc))) jVJX) (b 160 jVIa (l (o (q (a (a jVp jVBa) jVAt)) (q (a (a jVIG jVBx) jVAs))))))))) (b 177 (b 169 (b 165 (b 163 (b 162 jVlG (l jVeS)) (b 164 (l jVao) (l jVcv))) (b 167 (b 166 (l jVeV) (l (o (q (a jVBU jVg)) (q (a (k 4) jVT))))) (b 168 jVOi (l (o (q jVcX) (q jVcW)))))) (b 173 (b 171 (b 170 (l jVTX) (l (o (q (a jVBU jVJ)) (q (a (k 4) jVG))))) (b 172 (l jVkQ) (l jVeW))) (b 175 (b 174 (l jVZe) (l jVZo)) (b 176 (l jVq8) (l jVaj))))) (b 185 (b 181 (b 179 (b 178 (l jVsG) (l jVpr)) (b 180 (l jVhn) (l (o (q (a jVBc jVJ)) (q (a (k 7) jVG)))))) (b 183 (b 182 (l (o (q (a (k 4) jV9)) (q (a jVBU jVv)))) (l jVwS)) (b 184 (l (o (q (a jVD3 jVz)) (q (a jVD4 jVu)))) (l jVwQ)))) (b 189 (b 187 (b 186 jVHz (l jVvB)) (b 188 (l (o (q (a (k 5) jVAR)) (q (a jVBm jVAC)))) (l (o (q (a jVDv jVAd)) (q (a jVFR jVAM)))))) (b 191 (b 190 (l (o (q (a (k 9) jVH)) (q (a jVDK (v 2))))) (l (o (q (a jVEF jVp)) (q (a jVE8 jVf))))) (b 192 (l (o (q (a (k 16) jVAd)) (q (a jVFn jVAM)))) (l (o (q (a jVD3 jVH)) (q (a jVD4 (v 2))))))))))) (b 225 (b 209 (b 201 (b 197 (b 195 (b 194 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) (v 1)) (m (-5) (v 3))) (v 4)) jVQ) jVF) jVAF) jVB) jVf) jVv) jVX) jVz) jVd) jVAw) jVB4) jVBG) jVBa)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBU jVe) (m 5 (v 3))) jVY) (v 6)) (v 7)) jV6) jVD) jVp) jV9) jVm) jVu) jVw) jVBL) jVBW) jVB6) jVBx)))) (l jVeR)) (b 196 (l jVq9) jVKx)) (b 199 (b 198 (l (o (q (a (k 6) jVr)) (q (a jVCN jVc)))) (l (o (q (a (k 9) jVk)) (q (a jVDK jVL))))) (b 200 jVjr (l (o (q (a jVBc jVg)) (q (a (k 7) jVT))))))) (b 205 (b 203 (b 202 (l (o (q (a jVD3 jVb)) (q (a jVD4 jVO)))) (l (o (q (a jVEU jVp)) (q (a jVE7 jVf))))) (b 204 (l (o (q (a jVCS jVn)) (q (a (k 8) jVZ)))) (l jVrA))) (b 207 (b 206 (l jVwa) (l (o (q (a jVD4 jVg)) (q (a jVD3 jVT))))) (b 208 (l (o (q (a (k 7) jVi)) (q (a jVBc jVh)))) (l (o (q (a jVET jVn)) (q (a jVEN jVZ)))))))) (b 217 (b 213 (b 211 (b 210 (l (o (q (a (a (a (a jVBE jVP) jVI) jVn) jVBL)) (q (a (a (a jVJC jVN) jVZ) jVAw)))) (l (o (q (a jVBm jVg)) (q (a (k 5) jVT))))) (b 212 (l (o (q (a (k 9) jVr)) (q (a jVDK jVc)))) (l (o (q (a jVDK jVg)) (q (a (k 9) jVT)))))) (b 215 (b 214 (l (o (q (a (k 16) jVk)) (q (a jVFn jVL)))) (l (o (q (a (k 16) jVq)) (q (a jVFn jVK))))) (b 216 (l (o (q (a jVEU jVr)) (q (a jVE7 jVc)))) (l (o (q (a jVFm jVg)) (q (a (k 13) jVT))))))) (b 221 (b 219 (b 218 jVhs (l (o (q (a jVD2 jVn)) (q (a jVC3 jVZ))))) (b 220 (l jVwb) (l (o (q (a jVFR jVg)) (q (a jVDv jVT)))))) (b 223 (b 222 (l (o (q (a (k 23) jVp)) (q (a jVGY jVf)))) jVhH) (b 224 (l (o (q (a jVF7 jVn)) (q (a (k 17) jVZ)))) (l jVrE)))))) (b 241 (b 233 (b 229 (b 227 (b 226 (l (o (q (a jVEV jVq)) (q (a jVFS jVK)))) (l (o (q (a jVEU jVi)) (q (a jVE7 jVh))))) (b 228 (l (o (q (a (a (a (a (a jVLN jVGN) jVZ) jVw) jVAw) jVBb)) (q (a (a (a (a (a jVP jVHe) jVn) jVd) jVBL) jVCC)))) (l jVq2))) (b 231 (b 230 (l (o (q (a (k 8) jVb)) (q (a jVCS jVO)))) (l (o (q jVWF) (q (a jVBE jVv))))) (b 232 (l (o (q (a jVD3 jVr)) (q (a jVD4 jVc)))) (l jVwc)))) (b 237 (b 235 (b 234 (l (o (q (a jVE7 jVg)) (q (a jVEU jVT)))) (l (o (q (a jVEF jVP)) (q (a jVE8 (v 3)))))) (b 236 (l (o (q (a jVFn jVn)) (q (a (k 16) jVZ)))) (l jVq1))) (b 239 (b 238 (l (o (q (a (k 28) jVp)) (q (a jVLg jVf)))) (l (o (q (a jVE8 jVg)) (q (a jVEF jVT))))) (b 240 (l jVwd) (l (o (q (a jVEF jVr)) (q (a jVE8 jVc)))))))) (b 249 (b 245 (b 243 (b 242 (l (o (q (a jVG2 jVn)) (q (a (k 20) jVZ)))) (l (o (q (a jVDv jVi)) (q (a jVFR jVh))))) (b 244 (l (o (q (a jVah jVg)) (q (a jVai jVT)))) (l (o (q (a jVDv jVr)) (q (a jVFR jVc)))))) (b 247 (b 246 (l jVZw) (l (o (q (a jVC3 jVi)) (q (a jVD2 jVh))))) (b 248 (l (o (q (a jVEV jVP)) (q (a jVFS (v 3))))) (l (o (q (a jVJz jVn)) (q (a (k 19) jVZ))))))) (b 253 (b 251 (b 250 (l (o (q (a (k 33) jVp)) (q (a jVOg jVf)))) jVhL) (b 252 (l (o (q (a jVJM jVg)) (q (a (k 21) jVT)))) (l jVq4))) (b 255 (b 254 (l (o (q (a jVFS jVg)) (q (a jVEV jVT)))) (l (o (q (a (k 26) jVP)) (q (a jVHP (v 3)))))) (b 256 (l (o (q (a jVGY jVn)) (q (a (k 23) jVZ)))) (b 257 (l (o (q (a (k 37) jVp)) (q (a jVL0 jVf)))) (l (o (q (a (a (a (v 3) (v 6)) jVn) jV9)) (q (a (a (a jVHV jVQ) jVZ) jVv))))))))))))) (_c 0x3e3b8c6229cb6653b056b48efe4b04145727220ebc3e3b8c6229cb6653ad23bfb2c1051572e7220e2206c9c9a88bc0720ce5b329ce9b3ffed223e6cb955ea7fa00f4b0513b12723ce60843bfeab48bb742b2c12514294705eb81694df320d2affd4d97722d4fb23ad1609144a1813e1893043ceea1545e44b911c78b58490f4b3d69176e85b9760d28afcd8f8c3af10eee3db066653ad22edd0b72ec1a51449008387c0b977801808a59bc6a6f97e6e43994e6cbb916a7d91d68b0413e0ec71cc108803c04b4d93a04e9f30511753afd1166c9f081924025b409d3e60fa537c5db71adc6764e040c9201e2284b2cd93cf52c7229c787402d2bb22dc943327c24a4b0c7d363c5cb608cf122dc943327c03473832215e6c78b97221c87e641a55695fb036a798b66c099bc6959b02f42c876889df6ad176e8d0343ab3e247259679f9b26b759c2e6c7b04e6afa58e653a57673d116e4a1993e1c525863ea57e6c78b9670bfa22de9435cb9f192c1070642c00f10c0f8e5ff994e74d88a641c86e6cb8efecc0765ce449429998a789166c9f041a81304bff114f3760ec77fc4e4358e52488081205eb363c82353ace9b90ccfff8f3e42f80801d0a47590309f313b0986a42f59b1e716eb385e42b3afe4271ddce9b378cfff400e85908d1138517c9f2e5cec81c0802a0fae79d9bc68019c1f50122cc93e1031781f1ce1722ac99f329ce9b114c8332ad1339f4960a28b2ca00477ba848ab329c4532ad1339f4c83658250c0f05333158233c4512516068a51b2679d8ef660a22ea759a8e3c39956e2fc83e46582c122cc292410ee655feab4cfacb049450a55e21dccab71ed833329d699f6e5d834a2892010711014cce9f317d0a24a2c518f3b1dece9ff4609956899cfacb04819242280783e0e0bd700cabb4641a55ffa9b2e803a9fea73a2c1251645128631239780180655da2fcdc87329cd97401d4ff539d160928b1d875352221269d3f0101b488f99566cba00ea7fa9ce8b049459652286086c9fe2629e7e88b994ec119e2403828b04fa069270ef651d9b2679da55e8a59bc62f9a9ae72d9e6e8998a6ee3f8fa3e1c5248fc4d933cee0390672da2966f19b2f20d990688fa55ee39a2cee37a236c01b2c11f07248e60800a15e567fea89397e6899c82e29bafffcb06945327d28e1f4f3b3a6d4e360acde716ce413604cde32fccf3760ee40f14dd7ff658249f502a02002453b05700f37365c983b4c17a9f790f2c1851609f4b398200ea01a9c760d82322477a4d603ff9379cf1188ce9b60dcbf3735945927d64e261c891de935807fe493f379cf37405837178c9459632540d09907c00ea01a802857a9c7fc994e893da535cbf317ccde7365e40b14dd7ffe6024b0413e9e71c77794ef379c5b3243cf3760ec9833a6e40760bd4db60dcbf3658249f4f2a02264bc009c80311c8071ff994e6cbda60bd4fbc86f36c1e9745a27d0ecd49820f8607ce0035091563c5a59e22b01724c7f6e699064a5c9459286120d48035bdfcda17ccde7535f214b3d13371dc53771fc7d1f0c2af1a8ffcc0b46cbb8ef90a59ee39a2cee37a236c01b2c11f07238e6089907c25c448c1b0460d01b0881e7ff89d3fe980f602e49320d11f734945b27128a3cfff13a7d4f33163ef4add117329c45201c145827d2caa04e9f305807f479ba2cee35b8cec9c0919242544500f0fa01921500290154fa17838ec1b0464b2cd93cf52c7229c787402d2bb144c8325164a18a2809d0a8961a25e3ee7a895a24ea7199566a397e701003604cde3267e3cb178c1458ba8940808540c801497803a4fa225e6c7a2566a39bce95ba0164a7a566c0b8f0688d919e5f9c92a7be66d164a10941a07259679f9b279ea58e6539c24fcde7385d8274aec51320c9459286130e3809d0a8961a25e3ea57f9ea256893a9c66559a8e5f99c2fe85e3a516c960e281010a81900292f08979b1e8959a8f50b04eb0a5662cb8f06641a9a6bfddaaad1739ab436a6d0b09b409a91f42c00f034303eb2914e3c3a01695d8a2641928b250c414c0f9c24fcde7402ccab8facc838f9c5e32516ca24a281e1c76b2a9de411fda74d9ffe955995695fb036803a9e64e39196889f28b2502c9f21367641238ed6553bc823fb5014aaccab4afd81b401d4f3271c8cb444f945928164f879c0f02a01d28579b1e6a39bce95ba0164a7a566c0b8b2e3c1a9b65f9a9ef99b459284250671c8579b1e6a3d42805ac29598b2e3c197e6a69aff76ad7a2f59f42c33e818a7cb06245801e1f438ec7d7378d4ef400ce0fa808a20a2c9180553e85e112306c1183406c43029998a788a24a2c41a813040153acf11449458c3248594e17fe3bbac249199573ea2ef1eda2277a4e8b3501568cf9392b3b16905400a4bc1e7ff898a95b943622900e0a2c13e8e51e7e2d99abe5039a8ec07b01724990688fb9a4a2d93896550260b00e52594465ff9e6ee2fa236c01919ea738a8b1f0c292a24803242a00aa5e165351cbff1ddd61165cfff4aad4d35fefb1568b927d0ba9b40cb75e762924307d0241c8) (_6 (_6 om250 om276 om30 om5 om41 om43 om54 om51 om44 om33 om28 om16 om81 om70 om80 om62) (_6 om97 om89 om63 om107 om67 om35 om115 om116 om73 om42 om45 om42 om606 om401 om289 (show bZAz zmx12 zdq13 by clear*-;omega)) (_6 om388 om389 om260 (show bZAz zmx14 zdq15 by clear*-;omega) om123 om142 om2 om0 om60 om24 om285 om79 om2 om0 om60 om24) (_6 om2 om0 om391 om392 om393 (show 0<=zmx24 by clear*-;omega) om394 om469 om284 om239 om317 om318 om319 om713 om320 om321) (_6 om322 om581 om714 om350 om323 r5 (show 0<=1+zh by clear*-r6;omega) (om32 r7) (om7 r7) (om4 r8) (om1 r8) r9 (om10 r10) (show bZIQ zdq1 zk by clear*-r11;omega) (show bZIx zl zmx2 by clear*-r12;omega) r13) (_6 (om3 r14) r15 (om14 r16) r17 (om9 r18) (om20 r18) (om4 r19) (om1 r19) (show bZCJ zth zm zdq1 za zR by clear*-r20;omega) (show bZC3 zmx3 za zR by clear*-r21;omega) (om17 r22) (show bZBf zpi zmx7 by clear*-r23;omega) (show bZAt zpi zmx7 by clear*-r23;omega) (om12 r24) (om36 r25) r28) (_6 r29 (show bZBf zy zmx10 by clear*-r30;omega) (show bZAt zy zmx10 by clear*-r30;omega) (show bZBf zF zmx11 by clear*-r30;omega) (show bZAt zF zmx11 by clear*-r30;omega) r32 (show 0<=3+zT+zk by clear*-r37;omega) (show 0<=zpi+4*zR by clear*-r38;omega) (show bZCr zo zg za zR zdq13 zQ by clear*-r40;omega) r42 (show bZES zX zk za zR by clear*-r44;omega) (show bZDu zX zk za zR by clear*-r44;omega) (om25 r45) (om26 r45) (om21 r46) (om23 r46)) (_6 (om19 r47) (om68 r47) (om29 r49) r52 (om38 r54) (om105 r55) (om94 r56) (show 0<=1+(-1)*zg+zR+zdq15+zP by clear*-r58;omega) (om120 r59) (show bZOC zk zl zs zd zo zdq17 zP by clear*-r60;omega) (om712 r66) (om82 r66) (om87 r67) (om114 r69) (show bZIo zk zl zs zd zo zP zR zw by clear*-r73;omega) (_2 (show 0<=41+12*zk+(-4)*zl+(-10)*zs+4*zd+2*zdq17+4*zP+(-2)*zR+zT+2*zw by clear*-r74;omega) (show bZK9 zk zl zs zd zo zdq17 zP zR zw by clear*-r75;omega))) (_6 (show 0<=14+5*zk+(-2)*zl+(-4)*zs+zo+2*zdq17+2*zP+2*zw by clear*-r76;omega) (show 0<=28+8*zk+(-3)*zl+(-8)*zs+2*zd+zo+4*zdq17+4*zP+(-2)*zR+2*zw+2*zexc by clear*-r77;omega) (show 0<=56+16*zk+(-6)*zl+(-16)*zs+6*zd+zo+8*zdq17+8*zP+(-4)*zR+4*zw+zexc by clear*-r79;omega) (show bZNy zk zl zs zo zdq17 zP zR zw by clear*-r80;omega) (show 0<=55+16*zk+(-5)*zl+(-18)*zs+6*zd+zo+10*zdq17+8*zP+(-6)*zR+6*zw by clear*-r82;omega) (om106 r83) (om212 r92) (om177 r92) (show 0<=1+zd+2*zzd by clear*-r98;omega) (show bZH2 zm zd zg1 zyy za zmx29 by clear*-r100;omega) (show 0<=-10+(-2)*zk+zl+2*zs+(-1)*zd+(-1)*zo+(-3)*zP+2*zR+(-1)*zT+(-2)*zw+(-1)*zexc by clear*-no;omega) om577 _T _T om694 om341) (_6 om6 om18 _T om258 om18 om74 om69 om74 _T om186 _T _T _T om341 om259 om604) (_6 om588 om257 om607 om98 om687 _T _T om753 om134 _T om251 om233 om233 _T _T om119) (_6 om281 _T _T _T om174 om754 om281 om235 om560 om608 _T _T om235 om279 _T om281) (_6 _T om258 _T om237 _T _T om175 _T _T om343 _T _T om608 _T _T _T) (_6 _T _T om755 _T _T _T _T _T om605 _T om386 _T om756 _T _T _T) (_6 _T _T _T _T om563 om134 om605 om609 _T om279 _T om609 om757 _T _T _T) (_6 _T om493 _T om493 om754 _T om337 _T om558 _T _T om698 _T om455 _T (_2 _T _T))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uhf

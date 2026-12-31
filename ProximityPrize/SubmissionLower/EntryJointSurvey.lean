import ProximityPrize.SubmissionLower.EntryAutoPort
import ProximityPrize.SubmissionLower.EntryGroupPart30
import ProximityPrize.SubmissionLower.EntryGroupPart88
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryPlainFloor
import ProximityPrize.SubmissionLower.EntryDualCut
import ProximityPrize.SubmissionLower.EntryAutoPort
import ProximityPrize.SubmissionLower.EntryReachFinal
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.Entry
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
section
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
def groupRows31:List GroupList:=[[(9,[(43,groupWindows 12 132 0x8560ab7b3f164690937a606a1145d2824561b9bb282a1047e9dd3cd9014208eafa731f1fc8411bd9567f53f108234a5de1c27d2104663e43bf0f94208c660b1f81f08091680f86423d4e1220bc5c214769823f71087ea4d5),(111,groupWindows 10 132 0x12847192ea7577c20244dc21da98f138480d56f3339b4708f5213cd34328e61da6b381686018c3a1b0be5d0ba3187302693de96e630e4698f4832d4c11c3fe2f4b2591823678c8ecfca8),(160,groupWindows 3 132 0x109e6344b4aaad0c11bbe7ee0ee5698231b6fffcec91)]),(10,[(8,groupWindows 6 132 0x214868e45273902d23db6ceecd9085ac78b2d59c8a06b48f0aff939d409471dbb17157a7f24238ca993fd0ef),(12,groupWindows 6 132 0x2147e42660158dad23db6ceecd9085ac78b2d59c8a06a48f0aff939d409671dd1d363867fa4238ca993fd0ef),(15,groupWindows 5 132 0x428ef37e664b175a47b6d9dd9b210b48f165ab39140d661dd1d363867fa42389ceb8dfcee),(18,groupWindows 6 132 0x214558fda0898a2d23d8956513d075ac78b2d59c8a06b48f0aff939d409661dbb17157a7f242386f3a45e4ed),(20,groupWindows 6 132 0x214954dd8bff88c9a7929c02c7b0a948ecdb9bef7606b48f0aff939d409461dbb17157a7f242386f3a45e4ed),(22,groupWindows 5 132 0x2907e324aaf130f944ed3ec6380e09171d8f0d2b2ec09661dbb17157a7f242386f3a45e4ed),(25,groupWindows 6 132 0x2148ba370a8b86c5a7929c02c7b0a944ecdb9bef7607271d82a5cd73c05661d8d99d10c7e2423813cccfd8eb),(28,groupWindows 4 132 0x830f2538058f615269d9b737deec0e293a89224b5b7e24237e6109014ea),(32,groupWindows 5 132 0x2107c9e7070cb07940ed3ec6380e09169d82a5cd73c06293a7046d4297dbcc712cac0722e8),(39,groupWindows 7 132 0x1069d9b737deec0e303ad3a7d78d7fca47543f738fefd8c0ea24892d6df9169d2bb49a17bea0939c2097f757a20236a5806fb8e3),(50,groupWindows 6 132 0x20c3a89224b5b7e45e73b5e89de2f58c0e640b49f85e5169caf23e359bc20938e1622d9f75a0235642cc79cdc),(66,groupWindows 6 132 0x10839773b99f778c167226bd1e26ed838e12cd1c73dcb071bfffe9118b89461af6fdde2c6fa023397b37ff8d2),(94,groupWindows 9 132 0x20e6fcdcb9c96e1828dc7745163db2940cced8f9e3341281941451b9a6625231f7b21944c94a46336100eb18e940c5b2ac195319261887f06476622022f6d3a95c0bb),(130,groupWindows 9 132 0x20e6a487a28d6c54985e1fe1720172838b4eff2a6c2bd071610f5463a54a0e2b654839aca539c560d8f59a946840ab5decc88288e7155413383e509c22a19f56ab49e),(160,groupWindows 5 132 0x14a631504a08aa13945492c752713e7309eb858013244e61316a3a488449cc256bcc6abc85)]),(15,[(8,groupWindows 5 132 0x4290d1c8a4e7205247b6d9dd9b210b48f165ab39140d471dd1d363867fa423925ea0314f1),(12,groupWindows 5 132 0x428fc84cc02b1b5a47b6d9dd9b210b48f165ab39140d471dd1d363867fa4238f8436400f0),(15,groupWindows 5 132 0x428ef37e664b175a47b6d9dd9b210b48f165ab39140d461dd1d363867fa4238ca993fd0ef),(18,groupWindows 7 132 0x10a4751dbb5ac524e3c7c012aa384ad63c596ace45035287857fc9cea04a48effa3b478405461dbb17157a7f242389ceb8dfcee),(21,groupWindows 6 132 0x214954dd8bff88c5a7929c02c7b0a944ecdb9bef7607171d82a5cd73c05661da4593b2e7ea42386f3a45e4ed),(24,groupWindows 5 132 0x2507dffdf89330e8c0ed3ec6380e09169d8f0d2b2ec0a2a3a89224b5b7e2423813cccfd8eb),(28,groupWindows 6 132 0x21486ce2352f85c5a7929c02c7b0a940ecdb9bef7607269d82a5cd73c062a3a7046d4297da4237b8509660e9),(32,groupWindows 4 132 0x6b0f128f418760f269d9b737deec0e293a89224b5b7e3cc715eb8dc7ee9),(38,groupWindows 5 132 0x41a766dcdf7bb038c0eb4e9f5e35ff169d50fdce3fbf6293a0cc343bf7bbcc709668e39ee5),(47,groupWindows 6 132 0x1cb3aa1fb9c7f7ec5e744b4edd8af88c0e76bd13bc5eb069cd48e39b3bce29392c594443773cc6f04df644edd),(59,groupWindows 6 132 0x1eb39c2097f757a41c71f4c3111aec840e2bd71b8fdd3069c4b2b01c8ba20938322470ad722023422077840d5),(74,groupWindows 7 132 0x739c4b2b01c8ba20a3864420889733da6f04df644edd840dcdbf2d12db4f69b8ee8a2c7b660a36d23f79cb6b2023225ff47a4ca),(93,groupWindows 7 132 0xd49b8ee8a2c7b65cc3608468c1b672503225ff47a4ca4a46392bf66c190940c66c201d631d26189f2450a462a022f9bd65438bc),(115,groupWindows 7 132 0xd49a9ecf5eceb192717b69d4ae05da102e83d2e9f8b64205beef5ca6166840b667260772c50716b5734780581c22c50fff57caa),(135,groupWindows 6 132 0x107330c890a4f5820c2c50fff57caa41c560d8f59a946838a9258ea4e27d0714f53f39c24e9c8295be40d609a),(150,groupWindows 5 132 0x20c29bafea5dc9c398507b66c031287389df888f0d240e7138f0d6d08471ca26ee06ed748d),(160,groupWindows 4 132 0x3144ddc0ddae91a73099762144c228e712ce1ea6ca431ce253b4f1c4c84)]),(18,[(60,groupWindows 10 132 0x2149fcc4c8bb8f45477970f41e3095207413eee8a9ec940e32a64ff43bd291c09e667ec75a5237b8509660e94a46f1519b321d0948dd731541339d271b977cf8907320235c01049f8de),(111,groupWindows 8 132 0x294e1f534e03dcef41b8ee8a2c7b65061870b9b6da61a0e2f6d3a95c0bb4205d651bc4596e840b95445e8f2d507171324bfa65a1c82d3bfca9b0af),(145,groupWindows 7 132 0x7319b97df5fbad106158363d66a519cc292c4904309939c50dafcac212a738a03779b4e24ce713eeffacc2491ca27ae16004c91),(160,groupWindows 3 132 0x7397d1391ec0a48e5138f0d6d08471cc259c3d4d9486)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady31:groupGrid 31 31 groupRows31=true:=Kq

end
section
def groupRows32:List GroupList:=[[(9,[(30,groupWindows 7 132 0x1095888524bd48d212687c9751484a524b48568911044a0962a3215ca0690929ece8f0940101246fe2dc627c18244027b7358e0),(89,groupWindows 14 132 0x16a4a73d47fad82a424a47e30464ff4048e1d9a7e31de809127c771a038d07217e606e146d9ce41c185815cd539c81dd43c389a2739014041502338e71ff313c874661ce3fb123c5c8cb39c7ef82b23e194738fd1bf36ce324e11f3917657c629823b83bce4b4b7),(152,groupWindows 8 132 0x85057e8a051594708fd1bf36ce324c11c97a7743e5618a3587d664009b31467219cc2e124628cabd23964238c6191f05a3204618a32054ccb1c8b),(160,groupWindows 1 132 0x1cc6f4c5ce0168b)]),(10,[(6,groupWindows 6 132 0x2152ae93d471904567ff79fc783115ac7f3076ae1208b50fd9fd764940d471f53618ba67fa423c0110ffacf1),(8,groupWindows 6 132 0x2156212c57e78ec5480f5495d37165ac7f3076ae1208b50fd9fd764940d671f6b8a134a802423c0110ffacf1),(10,groupWindows 6 132 0x215693f1e5338dc548127f84693175ac7f3076ae1208b50fd9fd764940d471f53618ba67fa423c0110ffacf1),(11,groupWindows 4 132 0x7a5031a934b7e33179e5646ca14c11671f6b8a134a802423c0110ffacf1),(13,groupWindows 5 132 0x412815aa307c718944f2b23650a609179e3d2582bdc09671f53618ba67fa423bd0909774f0),(15,groupWindows 4 132 0x72501ea92ba6e2d171e5646ca14c122a3c2ed7c3bd7fa423ba00cc92cef),(18,groupWindows 5 132 0x20e84848c491b14944f316af366e0b271e49b6a925c0e2a3bfc80873f7ea423b3efad910ed),(22,groupWindows 5 132 0x20e83ea1b59c711944f316af366e0b271e49b6a925c0e2a3bfc80873f7ebcc746bd4ffaeeb),(27,groupWindows 5 132 0x1ce831bed53670d8c0f316af366e0b169e49b6a925c0e2a3bfc80873f7ebcc746bd4ffaeeb),(34,groupWindows 6 132 0xe6410ce3c8f38445e798b579b37058c0f1e92c15ee05169e24002063c02293bb0eddeeb7d3cc73d3c034e6e8),(45,groupWindows 5 132 0x35678c24d5653018b8ef288382a5f7169db2a3ffc2bde093acdc172cf78bcc727040406ae1),(62,groupWindows 7 132 0x841da606319bbda2b3ae7080ecf7941c740676728ee9840e6dc8b5995cd069ccee0557db960a393820203570a42364bad9f34d3),(86,groupWindows 8 132 0x620e67702abedcaf59c1cb1a61ab5dee37a011cfd168a523587b80f60cf5286aad5de1a19c948d496841cf335271a7a4722ac662023308bc32ecc2),(120,groupWindows 8 132 0x59cdce69ba2e59a938c8482676e2f527185bd9e9e85b2102fbf96a6f8b14205e54d199715c840bb1b498292b107174a7e4680559c22d9b61a2aca6),(153,groupWindows 6 132 0xc633cbe73fcf55a0a2d375511e4a439855b8ad11d130730a5e8f743f244e7145784aa64469cc28492ee5988b),(160,groupWindows 1 132 0x14a281631131c8a)]),(15,[(6,groupWindows 5 132 0x42aeb85b00db208a9024ff08d262eb50fe60ed5c2411671f83b123c080a423c6207beb8f3),(8,groupWindows 5 132 0x42aee3562f531d8a503e515167637281e5646ca14c11671f83b123c080a423c6207beb8f3),(11,groupWindows 7 132 0x10ab90b966cec6e4940dff612a38d4a479591b2853048c4f24db5492e07181e3d2582bdc09671f53618ba67fa423c0110ffacf1),(14,groupWindows 4 132 0x72502b5460f8e31171e5646ca14c122b3c2ed7c3bd7fa423bd0909774f0),(18,groupWindows 5 132 0x20e84b7fdef0f158c0f316af366e0b271e49b6a925c0e0a3bfc80873f7ea423b3efad910ed),(23,groupWindows 5 132 0x20e83ea1b59c711944f316af366e0b271e49b6a925c0e2a3bfc80873f7ebcc746bd4ffaeeb),(29,groupWindows 5 132 0x2927ef98b585b0c8c0f2b23650a609169e3d2582bdc0a0a3be351c28b7e40c746bd4ffaeeb),(37,groupWindows 5 132 0x49c79bd90024f06944f12001031e01269e0ad698b7bfa2a3b7e8171137c3cc73a1054a5ae7),(48,groupWindows 5 132 0x2d4782b5a62defe938ee5ee2ea85f3069d8cc74fa1bd2093a9b2d84e777bcc720a82b962df),(63,groupWindows 6 132 0x1493b004c720379c58749e7d5b42ec8bce6dc8b5995cd069cc22e0fe8b91e9391eb1f6517038c6f734bcffad2),(81,groupWindows 7 132 0x739cc22e0fe8b920a391eb1f651703da703fb85e1ad67bcdf4cdd81a5a6f69bdcd2f3feb49ea376ce1b1b367a02336b4348acc4),(101,groupWindows 8 132 0x41cdee6979ff5a4e51b69886f45b25cd361f1f9e3b6125232a61f398cc04a464e990bec97e948c90daf6ec2f927190904cedc5ea0230b7b3d3d0b6),(122,groupWindows 7 132 0x941adc06f93faf907182a442ec25a20e2f5c2991d4af4205d8da4c14958840b98c7e1d02a90717189d9c0854a022d695f3c6ca5),(140,groupWindows 6 132 0xe73397d6a75154a0c2d695f3c6ca541c5814de5b293c838ad04b4303268e7156e2b44744c1ca2a775b11d896),(153,groupWindows 5 132 0x1cc2aa9dd7c409739852f47ba1f922738a2bc25532234e714249772cc459cc281631131c8a),(160,groupWindows 3 132 0x528a058c44c7228e613f193fb0a449ce27168f23a485)]),(18,[(58,groupWindows 8 132 0x85390e3362963d149ebaa3a2abc31481e6178a3627aa523ba00cc92cef524761cd94c79d8948eab5167f53a9281d3e565d4874a42392816a394e2),(108,groupWindows 6 132 0xc63a033b394774bd26f0cf6288ad041c65aee0f54982840c6bcceba52ed07188d63103c5c1c83022e90228b3),(142,groupWindows 5 132 0x20c6a067b3462b73985a6eaa23c948730adce2b0a426ce71554eebe204b9ca2a44cf281c95),(160,groupWindows 4 132 0x41cc580d76fe52a730a3879910e238e613be7996a8439ce26e34af1d884)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady32:groupGrid 32 32 groupRows32=true:=Kq

end
section
def groupRows33:List GroupList:=[[(9,[(24,groupWindows 8 132 0x856a8b52e7ae46909540477b4345d2827a847afee83a944e2a83ced1044a49be900c0aa0690936219c8da405212606a441527d1c247264fca28e3),(67,groupWindows 14 132 0x12127d1fa6f9085a424d88672369014849741786f51f0939288fedc653c52824899816427621048386ed7b4e84208f281ad389ca8411c993f28a38d082377b27b407121046b8720768e14208d02edd3d9c08391929ce2b537ce1229b7213006d18241875ba354c9),(129,groupWindows 9 132 0x28e8c22c5bf0ee0384853bfad7519c708fab8544302f0e61e0303cdb45818c3a75ea6344a931873201885594a630e4730b72828cc61c71837a0e5118237874eb0549c),(160,groupWindows 2 132 0xa53c607ca8f55118236d891172499)]),(10,[(4,groupWindows 5 132 0x42ae22c76c2b2092d044bf6d65e2b179f043c4016c124c3da29b3951802823f56d28014f3),(6,groupWindows 6 132 0x21555b40e0318fc5681bfb9701313944f821e200b609179eeac6f363c096720df80ec0a7fa423eeff4c29cf1),(9,groupWindows 7 132 0x10aa855a9009c764b40dfdcb80989ca47c10f1005b048c4f7bc10d2f607279eeac6f363c0a2b3d561fe3757ea823ebc810a98f0),(13,groupWindows 6 132 0x215491defa5d8d45681bfb9701313944f821e200b609171eeac6f363c0a2b3d561fe3757ea423e558fbfe4ee),(18,groupWindows 5 132 0x25086506505d7168c0f887ab2e360b171ef7821a5ec0e2a3d6fa063af7f3cc7779eed75eed),(25,groupWindows 5 132 0x416815967638f11944f821e200b609171eeac6f363c0a2a3d561fe3757ec0c7746a4a396ec),(34,groupWindows 6 132 0x21478402b3098545c7cdc6b8b9f088c0f7bc10d2f607171ede0ac9e7c062a3d3c9d51857e3cc76e002b4a2ea),(49,groupWindows 7 132 0x949ede0ac9e7c062c3d6fa063af7f45e7946c3bfbaf68c0f15a9d88cde7071e11bac51abc60a3bbcf76baf76bcc7476b281fade),(70,groupWindows 5 132 0x352787a1f1b9af2830ebbe3bc265cb069d2a8f77beb7dea39edf9a66d6db8c713b59697ace),(97,groupWindows 6 132 0x1c83a219127776ebd6709fa61e3ecb7b8decf5cb0c58a948d686f28cc30d271a9ca8d11860a0233cb2ee0a8ba),(132,groupWindows 9 132 0x20c6ecb6844f6c2728d7deedce4568838c2dae86482ad0717d74c483a532102f0fc54ca0a34205d4b7903a142840b9c2b0dd928107171dc9ed4a4f9ca2d9c193bb89c),(160,groupWindows 4 132 0x318cf3966f2c53e828b2468350825ce61522146c70461cc29008be2bc86)]),(16,[(5,groupWindows 7 132 0x10aac1c2eda6c822b40dfdcb80989ca47c10f1005b048c4f7bc10d2f607279eeac6f363c096720c5dc6d727f2423eeff4c29cf1),(7,groupWindows 5 132 0x42ad8127f1db1e92d044bf6d65e2b279f043c4016c122b3d891ed4c97fa823eeff4c29cf1),(10,groupWindows 6 132 0x2155a9fe39c18e49681f2dc6d6f14944f821e200b609171eeac6f363c0a0b3d561fe3757ea823e890a0c60ef),(14,groupWindows 7 132 0x10aa34cb302bc664b40dfdcb80989ca47c10f1005b048c0f7bc10d2f607171ede0ac9e7c060b3d3c9d51857e40c7779eed75eed),(19,groupWindows 7 132 0x10a97fbd1e4bc562b40c649372f894a47c10f1005b048c0f7bc10d2f607171ede0ac9e7c062a3d3c9d51857e3cc7746a4a396ec),(25,groupWindows 5 132 0x3d68126384ad710944f821e200b609271eeac6f363c0a2a3d3c9d51857e40c7746a4a396ec),(32,groupWindows 6 132 0x16a3ff963c103854a47c10f1005b048c4f7bc10d2f607271eeac6f363c0a2a3d3c9d51857e3cc771355ef4aeb),(42,groupWindows 6 132 0x1cc3def0434bd81c5e7aac3fc6eafd8c4f42647b8adf5171e78048bc1be62a3c703d0a2d7a3cc75abaf03b2e4),(55,groupWindows 5 132 0x25279e0122f06f98b0f2274221edeb169deb4d2419bba0a3b565576e374b8c73a85470ceda),(71,groupWindows 5 132 0x2507746a4a396ec830ebbe3bc265caf71d1daca07eb7a0a39edf9a66d6dbcc713b59697ace),(89,groupWindows 5 132 0x3d2740f8d3f62dc7b4e2de6a8ff59ef69c27e9878fb2dea3801e1589f6434c6dc682b6c6bd),(106,groupWindows 5 132 0x310706bb5078aca730dbf57818557ce69b4a6cfbc2ae9ca36608662a75c20231f2c93358b1),(122,groupWindows 6 132 0x148367ab1a7115cb966b1d7fd2a2b04a061d6f085c958840c207d3c412a90718269459d254a022f79af1080a5),(136,groupWindows 5 132 0x31269ad1eb492a941c5db589aa8144840b819cd3db2790716ce0c9ddc4e20a2cfc51e97899),(146,groupWindows 5 132 0x2d466c89751c29b41c598dfbbee130738afc549898250e715c3220038491ca2b50ae2c3491),(153,groupWindows 4 132 0x39856a15c586922738a9e7c79d8234e715072a8aa8459cc29d87673648a),(157,groupWindows 3 132 0x630a761d9cd9228e714d1466474449cc293697ad0c87),(160,groupWindows 2 132 0xe7148045f15e431ce289450efcc84)]),(18,[(69,groupWindows 7 132 0x10aa34b85cb8c7a483f6c06e0df892903e22121ce8ed4a0790b51b8a1ca948eedc77544385281da7e0d8466fa423a4d16d1b0da),(122,groupWindows 6 132 0xa53a3b5940fd6f390706bb5078aca41c6520f017e168838c480be1342b5071840fa7882551c82fe37a9b50a7),(153,groupWindows 4 132 0x49cd35a3d692552830b170ea9c2258e71557d834a8471cc2a0e5515508b),(160,groupWindows 1 132 0x18a29d87673648a)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady33:groupGrid 33 33 groupRows33=true:=Kq

end
section
def groupRows34:List GroupList:=[[(9,[(17,groupWindows 7 132 0x10ac760458c5c8d412ae882342288a9251d5f4a37d064a4a2450d32f208a0943a68627440d2127c9e336747e9c24ae0270410e8),(33,groupWindows 8 132 0x485444866597e24a49483b673d241d4a2891434cbc8229450e9a189d103528a1616d3cca04a4141df172b3405212790d0ff787d9c24a33382a30e5),(74,groupWindows 13 132 0x252998374c59f024849eb56ea1b1f8909356045a703cd2725e329cf0e762504a6ce49ecce6420930c09e119c484123622dbda37d0824325e8a4c6ea1047f0ce01a4db4208f6d940311b48391df2f65d736501234a1b155c6a9c2432721587cc6),(133,groupWindows 9 132 0x1c28c8a786a1ad94048823b0b9f994708ffb19b4a12e0e61e90495076561cc3b7b89d1fca5318751363875142630e841a692027cc61ce9d6f3084f18238a30e67dc99),(160,groupWindows 2 132 0x213ceba3d2754f18238e01c6c589a)]),(11,[(5,groupWindows 5 132 0x3d289bfa7814320944fdf5321f3e0b179fa4e07aadc0e2b3ec8c143f97f28241bc32ce68f0),(8,groupWindows 6 132 0x2150ca53b9138f45a81ba540f7b0c8c4fd8e1ee9ae09279fa4e07aadc0e2b3ec8c143f97f40c7a891adb1aef),(12,groupWindows 5 132 0x35288bb4e4dff1b944fdf5321f3e0b171fa4e07aadc0e2b3ec8c143f97f40c7a891adb1aef),(18,groupWindows 7 132 0x10a76aab5710c5e2d40c35501db85ca47ec70f74d704944fd2703d56e07171f8b16bd43c062b3e9519ae897e3cc7a214d0836ed),(25,groupWindows 5 132 0x429f21edc57f1193103dbf4583e1b171fb1c3dd35c122a3ee29203e37fc0c7a891adb1aef),(35,groupWindows 6 132 0x214667689cef8549c7f61a08a3307944fcbfe0d8ce05171f7e305ff4c022a3e7b42d3fb7dc0c79b96d9a1eeb),(51,groupWindows 7 132 0x941f7e305ff4c024c3eaeee7db37ec5e7b8c51866af48c0f5e1ae7ebde3071ea246b6c6bbe0a3cdcb6cd0f75bcc76e05574dadd),(73,groupWindows 6 132 0xe73d5e7d9c257841479b96d9a1eeb834ee916a7085bf071d9df8a67ab6dea3aed890b296c38c7366102abecc),(99,groupWindows 6 132 0xe73b21d0f9e76d3d47403953fa6cf734e38235ed3d88f71c48b97bb1b05ca385ca8ce375fa023580b39890b7),(129,groupWindows 8 132 0x294e1dc3d1c6d80f41c211fc465af92719aa6c044256a50323df753d4a84a0632c9fa6714a840c499994a028d0718773329de5120830463824b09f),(156,groupWindows 6 132 0x188355a0976495120c2e138860909541c590f1c0bb11c738ae91b1f8d228e715994deb64441cc2af9a2f63487),(160,groupWindows 1 132 0x2926387abce5a87)]),(17,[(16,groupWindows 5 132 0x42a585fcdf9320935044338bca61d179fb1c3dd35c122b3ee29203e37fc0c7af0d73f5ef1),(31,groupWindows 4 132 0x5210e33d5503627171fbea643e7c162b3efc60bfe9803cc7abcfb384af0),(51,groupWindows 5 132 0x2907ec70f74d7048b0f985a7ade5f5071ec92bbd72bca0a3d2a9b1121773cc777cde00c2e0),(75,groupWindows 6 132 0xc63d5e7d9c257845479ed5f8762ec834edc0aae9b5bb071d83d71d30b65ea3ab937509b6b38c7331841326cb),(98,groupWindows 4 132 0x5a0ebb6242ca5b0f59ca4f00d96b21ca38abd3e2f36134c6f7c0d4cd6b9),(118,groupWindows 6 132 0xe6389172f76360b946f7c0d4cd6b96b0db3d3bf13d60948ce32299c42b92719aa6c044256a02323df753d4a8),(134,groupWindows 5 132 0x2506cff0c839ead41c62bcbd93a948840c1f93d5e12810718070c7fce4f20a2f658ac88c9b),(145,groupWindows 4 132 0x524d3507eca053a838baf2c3f752610716ed89b3504a20a2d6a0d7ff892),(152,groupWindows 3 132 0x730b5a835ffe2490716601e5ab447a0c2c161220188c),(156,groupWindows 2 132 0x10715eea24d76459cc2b329bd6c888),(159,groupWindows 3 132 0x738abe68bd8d21ce71543c79eca429ce2a4e7409f484),(160,groupWindows 1 132 0x1ce2a4e7409f484)]),(18,[(79,groupWindows 7 132 0x10aa089f3c17c7a484098422121882903f2d2d0b20e44a07a81394e31b6948f1953979735d291dfbc7864c6aa483b52d0dd9cd2),(133,groupWindows 5 132 0x1cc7509b75ff2d44186866f55c6162838c6593f4ce29507183f27abc25020a300e18ff9c9e),(160,groupWindows 3 132 0x831a77776251a78e61643c702ec471ce2ac09ed23c86)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady34:groupGrid 34 34 groupRows34=true:=Kq

end
section
def groupRows54:List GroupList:=[[(9,[(15,groupWindows 5 132 0x42e4dde87a6b238b99e626968d6290832e19f5306c2e0e65a28f1b67853c2c9398e348302),(42,groupWindows 7 132 0xc0b3748705dfc520d651fbc06e7833dec7f1c91fb6fd7bd8e59d6894df4f7b1bad0c96bbe5ed6354cb4a357c382c51f2cd41af2),(83,groupWindows 4 132 0x7258dd6864b5df2e5afcc4ad5bfb6dac5e6e3364136934ebbd2a5b36ece),(126,groupWindows 5 132 0x42bc5790b7dad06a1759120369d94c52c1426e851ab16b56f7fe9d07532d0acbfad7baaa3),(156,groupWindows 3 132 0x93ab62a35697a954a520401bee546a905caffd8ffc88),(160,groupWindows 1 132 0x14aa1a75cdd6687)]),(17,[(33,groupWindows 5 132 0x42e5d441773f209b57531b827963d38ad4ed77be4c22515a0142a7b181c90b3080d66faff),(72,groupWindows 3 132 0x942cf0fadcd3c0a2d56f11782017544eaaafc6db56dd),(109,groupWindows 3 132 0x62aa8c6bbfc1b6e0a537e6a2575673d0a1ca02e966b9),(135,groupWindows 4 132 0x3994216c2dc9d6ce5a73423860fa95cd4d68b361e14eb929a51727cda9b),(148,groupWindows 2 132 0xe64d48b763bf4e35298d12d1ffe95),(154,groupWindows 1 132 0x31297504755868f),(157,groupWindows 1 132 0x31495cebc48ee89),(159,groupWindows 2 132 0x14a4a86db9c95432d4550f374c9485),(160,groupWindows 1 132 0x2945485e84e4084)]),(18,[(92,groupWindows 3 132 0x52aea63704f2c7a2b578e35773377c14a5ffcfa12eca),(145,groupWindows 3 132 0x42295079ebbab1de94fc6db986958354989112186694),(160,groupWindows 1 132 0x18c9810ce948e92)])],[(9,[(15,groupWindows 4 132 0x85e9250f474647163556f9ab1fc7a2e67005c1d4b86402cc3446a44b05),(42,groupWindows 4 132 0x7ada01bffc346290732dbacf107c09ee64d08fbd957dbc2c814d4bceaf5),(84,groupWindows 5 132 0x42c91d17e65af972989701f61cdd0d62ff21ee66bb55ac5f3d6864db6834ebdb2609eaacd),(127,groupWindows 4 132 0x41d7c700bb1ad9ec52d3ab1a2b9ac56b58423ff28b532d0afb7b8151ea4),(157,groupWindows 3 132 0xb3abedee0547a916a52dbf014fd45a905e8c1a084087),(160,groupWindows 1 132 0x14aa3b7e2d89286)]),(17,[(34,groupWindows 4 132 0x85ca97f3bd264136aee5826af2c5e515b944ea0b982c90b62c4b902701),(75,groupWindows 4 132 0x5216c5897204e0316abd04c01b6b963056437582e96d410abc83943b2d7),(113,groupWindows 4 132 0x6a1580f9a1705b0f6a913b41003ae5ee516751739759bd0a24e75c736b1),(137,groupWindows 2 132 0x1075147471e41593909e0a8066d6a0),(150,groupWindows 2 132 0x1694e44016f2f4d35499c1e1b81a8f),(156,groupWindows 2 132 0x1284ca045823946b56983da7222e89),(159,groupWindows 2 132 0x16a4bde0ccb4f43ad457671d714c85),(160,groupWindows 1 132 0x2945702815ba884)]),(18,[(92,groupWindows 2 132 0x1275ea6fa96c18f414ab096a96e2d4),(145,groupWindows 2 132 0xe653e69f0e0d63b949c8802de5e9a),(160,groupWindows 1 132 0x18c9a83c2390292)])],[(9,[(16,groupWindows 5 132 0x42f17317e32f238b5ab446402963318b40e9ffb77c322f67fc32ab7985c02ce6b72db9f05),(45,groupWindows 5 132 0x42d208cd5df3138319e63fbec2610f732f526fb76bedee656582a5d77bbc2c97ea99fc2f2),(88,groupWindows 4 132 0x52195112a300decd5b0cf54fe1cb69ad600c5c08556734ebf4f225f3ecb),(130,groupWindows 3 132 0x60afd3c897cfb2d895cfc12d5d35bad0b24cc4585aa4),(159,groupWindows 3 132 0xa3ac45afe98ca856a53b33dc1cd44a925fd355a1b885),(160,groupWindows 1 132 0x14aa561bb474684)]),(17,[(36,groupWindows 4 132 0x85a2b7b229be41372f22f46d72c42715c896b2cbb81490b8147a4246fe),(78,groupWindows 3 132 0x942e150550d4bfe2d58cd78ad8172410ae5b47b23ed7),(116,groupWindows 4 132 0x5a15bb64d1405aaf62994c098efaddee5247ab40d158390a40e288f2aae),(140,groupWindows 4 132 0x319489d82d2c55ee5a83141de29a85ad4f3e955e7f4c3529e3c366e3e97),(152,groupWindows 3 132 0x52a78f0d9b8fa5daa4efd9ef53b4b3549b709cd6f68c),(157,groupWindows 2 132 0xe74d97ba567945b569aee480d268a),(160,groupWindows 2 132 0x16b4cf4b44169432d658f301049c84)]),(18,[(93,groupWindows 2 132 0x1a8600172be758f414ac5a767f7ecf),(146,groupWindows 2 132 0x127550c48d8a3633949e3c366e3e97),(160,groupWindows 1 132 0x18a9cb62384f691)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady54:groupGrid 56 54 groupRows54=true:=Kq

end
section
def groupRows57:List GroupList:=[[(9,[(16,groupWindows 3 132 0x110b6f5b395edc8e2f695bd2a5f786c02d128a6b82307),(46,groupWindows 5 132 0x42d4461b7b6313835a2514d70460f07b37191c841be9ee665d9565d17b3c2cb6cea518ef1),(90,groupWindows 4 132 0x72598f0b2d985ead5b0f478a7f6b51ad60b947fb0565b4ec0a7c7a64ac8),(132,groupWindows 3 132 0x62b03ad92bbbb25895dcfad232d5aad0b413af5112a2),(160,groupWindows 3 132 0x52acb6b54213a7d6956c78b1d5d492926243d6a09885)]),(17,[(38,groupWindows 5 132 0x42eaa3b6336f209b583f0ae98463728aefe9528d0c0e515d5d049ddd7f490b9f9bca766fb),(81,groupWindows 3 132 0x732e9e7c95b6bf62c5abaf8f43d74c10b06d7b648ed5),(118,groupWindows 2 132 0x1c857d5e6ec79693d0a792ba20b6b2),(141,groupWindows 2 132 0x1075326c67dff56b92a1b7db853a9b),(153,groupWindows 4 132 0x29540e1e37a2d2cd527fb844472a51ad4ed026b74f45b569d5eb06ea28a),(158,groupWindows 2 132 0x1084eaf583751453569c99bf1a3687),(160,groupWindows 1 132 0x3189c165d642e85)]),(18,[(94,groupWindows 3 132 0x10b0aded9911c7a4a5e7d3159fb83c14ada6c907caca),(147,groupWindows 2 132 0x1a856319e55a962b949fee1111ca94),(160,groupWindows 1 132 0x18a9ee81d8ff690)])],[(9,[(17,groupWindows 4 132 0x85ced022dc3e4717b5bc0f6ebfc4a2f6a5862bab386402d362625e3f07),(48,groupWindows 4 132 0x605ac831e9a6e2506b46367dd62c020e6777566e8f7b3c2cd9e9df49af1),(93,groupWindows 4 132 0x6a59c4a2cf8a5e6d5b14b8292edb45ad616590ea396434ec2432b8172c6),(135,groupWindows 3 132 0xa3b090cae05cb198a5bf3b13b8552ad0b49d98fcf29d),(160,groupWindows 2 132 0xc55a1a2f8dbb4e2d2aedc5fd95a8f)]),(17,[(39,groupWindows 3 132 0x115b17b3b5671c82505f7165727782490bd1f179d2afd),(84,groupWindows 5 132 0x42bcde861152fc929783983be95f3072cd042d1dab5a1058dd72c4b968410b138c0457ace),(121,groupWindows 3 132 0x10ac5e751d98b3e09587bd479a966b90a90f7862aeae),(143,groupWindows 2 132 0x1075404ab22fb55392a3ee774b069a),(154,groupWindows 2 132 0x1085131b151b34a354a053b7d9128c),(159,groupWindows 2 132 0x16a4fc6c94d1944b165d4cd4aaa085),(160,groupWindows 1 132 0x2949e42fe760a84)]),(18,[(94,groupWindows 2 132 0x12762b63861038f414b27e0631bed3),(147,groupWindows 2 132 0xe657773e087962b94a3aca8836a99),(160,groupWindows 1 132 0x14aa15bae6b4690)])],[(9,[(17,groupWindows 3 132 0x10b8c3de7c09c8e306bdb6abc9787c42d6238fc4d309),(49,groupWindows 4 132 0x82db100904be62507349d257524bedee684e00ebd17a3c2cf8da040def0),(95,groupWindows 5 132 0x42d014d8f87ef272996a3227bedc0d6315dff9fc1b29ad621138867b62b4ec399b1183ec3),(137,groupWindows 4 132 0x39987bc26e51d88c52f0b511c22aa58b5b649cce894e2d0b5f4e64e9a9a),(160,groupWindows 2 132 0x845afa73274d4d2d0b4b667da1e97)]),(17,[(41,groupWindows 5 132 0x42eddbf5792720a358e3c4d80563528b021d7777dc02525fa1200cab7dc90bec02275c2f9),(87,groupWindows 5 132 0x42bf01328e62fa9297cfe1f99bdf1072d43fc1a24b4e1059c36cc67b66c10b3454b0deecc),(124,groupWindows 3 132 0x52acd152c37bb31ea585a8702e3613d0aa88d5797aaa),(145,groupWindows 2 132 0xe754e160c6b953b92a5e269c93698),(155,groupWindows 2 132 0xe6522a43d4c349354a30887cc228d),(160,groupWindows 2 132 0x16b50de10a39d443185edbc40ac484)]),(18,[(95,groupWindows 2 132 0x1a964108e7ce98f414b386d98cf6cd),(148,groupWindows 2 132 0x106589c33643b62394a55dd8ddb296),(160,groupWindows 1 132 0x14aa38d60b99a8f)])],[(9,[(18,groupWindows 4 132 0x85e8735d06264727b75b7e1d23c5e306cb71d084386c42d81c36f48f08),(52,groupWindows 5 132 0x42da7c64313711835ad0c48e14e0507b4b428caa4bd20f68e068e87d783c2d0b0c2672aec),(99,groupWindows 5 132 0x42d17cd3d17aef72999649eae3dbad631a2d66adbb19ad6299df8ee560b50c4aa2d8ddebf),(140,groupWindows 3 132 0x93b13bbe2b6eb018a5dbbfd9f2350ad2b7b425ee9a98),(160,groupWindows 1 132 0x24eb7490d086e97)]),(17,[(42,groupWindows 3 132 0x115b2d607eeb0c825061b7c6cff580c90c1a52a8cf2fa),(89,groupWindows 5 132 0x42c163a4c216f992981c1234315ef072dc7907538b46105ac929d97165c10b5504c223eca),(126,groupWindows 3 132 0x62ad5413088fb29ea5875f742c75cb92ac416224f2a7),(147,groupWindows 2 132 0x1c955de313e9352b94a6ca0789fa92),(156,groupWindows 2 132 0xc6532235436d48394a601961a928f),(160,groupWindows 1 132 0x356a3ea6239ca87)]),(18,[(96,groupWindows 3 132 0x10b2b570bf29c7a4b6134d67b317ec16b48a231b6ec7),(149,groupWindows 3 132 0x10ace07048e7b0e08593c9678055fb56a6873affbe91),(160,groupWindows 1 132 0x14aa5bebdb61a8e)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady57:groupGrid 60 57 groupRows57=true:=Kq

end
section
def groupRows72:List GroupList:=[[(9,[(25,groupWindows 5 132 0x43151504c16723a3df2bd8d947e3d393d4a4517e3c3e737a04aab5d385cc2f3c15f7a7b0a),(70,groupWindows 3 132 0xf53cf057de9ec2a2e753a7ddfbd74c10e7a15b7d1adf),(121,groupWindows 3 132 0x10b9c41fceabb75ea708e50906964392d9b64f41a6ae),(156,groupWindows 2 132 0x1076c4909d0f955354d0d77f2cf28f),(160,groupWindows 1 132 0x14ace8b21e86287)]),(18,[(54,groupWindows 3 132 0x115baf87ec02cc82717025bba6737b4d4de14f13c82ee),(106,groupWindows 3 132 0x10b77385dcfcbb64a6e594df7bd74c12d0c29d19eebe),(139,groupWindows 2 132 0xe667af16d0a75cbd2c8f35f0d4aa2),(155,groupWindows 2 132 0x1696313b05adb4c398c23b1b4ac68a),(160,groupWindows 1 132 0x294c1ab74186288)])],[(9,[(25,groupWindows 3 132 0x10c16d781eb0c8e917c9254a4478acc2f69a4d7f470c),(70,groupWindows 3 132 0x10bd826b411ac2a2d77e81beea17a450ea6c12f532e1),(121,groupWindows 3 132 0x10ba52416a3eb760973ca0e0a7b6bb92dc71c6858ab0),(156,groupWindows 2 132 0xe66d5cc7186355354d3402b210290),(160,groupWindows 1 132 0x14ad0a78918fa87)]),(18,[(55,groupWindows 3 132 0x1363ba6570509c827171316d48ed7a4d4e07029efc6ed),(107,groupWindows 2 132 0x1887014721f8776412d3e0c4b76ac0),(140,groupWindows 2 132 0xe668d1a3878b5c3d4cae71172baa0),(155,groupWindows 2 132 0xa5642f7b13294bb94c73ea1f32693),(160,groupWindows 1 132 0x292c424cdd8a688)])],[(9,[(26,groupWindows 4 132 0x863bd6383a8e4747bfb607b23bc86927cdf133d6f87cc2f852de2dff0a),(72,groupWindows 3 132 0x10be028bc519c262d78bfeb022179450ec14b36896df),(123,groupWindows 3 132 0x10babc0c0a22b6de974c126b1496b392de08cc5366ae),(158,groupWindows 3 132 0x10b7139e05bdaa1c96db890495952b58d30f13d3fe88),(160,groupWindows 1 132 0x14ad2306088d285)]),(18,[(55,groupWindows 2 132 0x26c78a8815ba9904d4e4c0971edaf3),(108,groupWindows 3 132 0x10b8b2bde406bb24a70d61441dd74412d550abb16abc),(141,groupWindows 2 132 0xe769f40ef5415bbd4ccd9c02b2a9e),(156,groupWindows 2 132 0xc6654b30abf54b396c8525375f68e),(160,groupWindows 1 132 0x250c65632feca87)])],[(9,[(27,groupWindows 5 132 0x43166daa890723a41ff7c5163263949bede00d5e2c36947d29f44bd984cc2fa0adc2e8b08),(74,groupWindows 3 132 0xa0be82b70ba2c222d78e03433e975c10ed735a074edc),(125,groupWindows 3 132 0x10bb25b71431b660975b85c9c956ab92df9f651a3aac),(159,groupWindows 2 132 0x1486ef17b8aa953356d57824e78a89),(160,groupWindows 1 132 0x14ad4036e936284)]),(18,[(56,groupWindows 3 132 0x10c2019dbb68c82ac7998d8e1518ecd4e6d5da6102f1),(109,groupWindows 2 132 0x1887292af93eb75c52d870bffababe),(142,groupWindows 2 132 0x1076b165b16cd5b3d4cecb71039a9c),(157,groupWindows 2 132 0x1286666d2cdef4ab98c96282f66a89),(160,groupWindows 1 132 0x210c8877bae0a86)])],[(9,[(27,groupWindows 4 132 0x8642a24ee16e4747c0df6934e8c86927f06b3ee19874c2fc9e856aef09),(75,groupWindows 4 132 0x85f8aa3c88f611263ddcf9fa47bde2f7820f4e6936f452eed0c5d3fad9),(126,groupWindows 2 132 0x1c9774374f9b36c392e1ca4fac42ac),(160,groupWindows 3 132 0x52b7f05fe7c4a95aa6e46ea4f434d358d66c8cbeae85)]),(18,[(57,groupWindows 3 132 0x10c26bf0417bc82ac7ad0422f178e4d4e9325b5352f0),(111,groupWindows 3 132 0x93b9dfd96311baa2e6dc978535d60414d87113a786b5),(143,groupWindows 2 132 0xc66c141040c35a3d4d22a0b39069f),(157,groupWindows 2 132 0xa56782630f894a3d6ce723ac1de92),(160,groupWindows 1 132 0x210cb021514ce86)])],[(9,[(28,groupWindows 5 132 0x4319cd23457323ac208c3a4096e3949bff1cf58b2c32947f5021cdc9844c2fe567fbfa707),(76,groupWindows 3 132 0x10bf959fefe9c1e4c7c929f0a297ac52f1ea23b29adc),(128,groupWindows 3 132 0xc43c1dcc6515b5dcd71fb13de1b56394e1a04d4ecea4),(160,groupWindows 2 132 0xc570aac2099f51b54dc1139985e91)]),(18,[(58,groupWindows 3 132 0x10bff6ac5f33c82ad7b0942358f8a4d4eb459897faee),(112,groupWindows 3 132 0x10ba7643d81bba64a735b38b2d16f414db913a527ab7),(144,groupWindows 2 132 0xe66d35f007df59bd4d3d2491bc29c),(158,groupWindows 2 132 0xc6689de2f5f349bd8cf81a5dfc68d),(160,groupWindows 1 132 0x1cecd3391c0fe85)])],[(9,[(28,groupWindows 3 132 0xf0c22e9ca89cc8e9281e8832ed589503013667f57b09),(77,groupWindows 3 132 0xe540288b73cac1e2e7b181a9e5571c52f2fccedea2d8),(129,groupWindows 3 132 0xc43c99ecdd17b59cd72ebf4a76155b94e37f603072a3),(160,groupWindows 2 132 0xa5719a20bfa351394e04464d19698)]),(18,[(59,groupWindows 3 132 0x10bf0ca7a1e2c828e7b1a6e109585cd4ed57a6ea3eec),(113,groupWindows 2 132 0x1a97619308bd974454deb37eeefeb9),(145,groupWindows 2 132 0x1076e57b653cb593d6d578c41d2a99),(159,groupWindows 2 132 0x12869b953f6074939ad04380dace87),(160,groupWindows 1 132 0x1cecf64f9a14a84)])]]

set_option maxHeartbeats 50000000 in
theorem groupReady72:groupGrid 78 72 groupRows72=true:=Kq

end
section
theorem small_group{b u r t:ℕ}(hb:132≤b)(hu:15≤u)(hv:u≤92)
  (hdeg:b+r≤292)(hi:t≤3*r)
  (ht:(3≤t∧t≤9)∨(10≤t∧t≤18)):
  GroupClaim b u r t:=by
 by_cases h15:u≤18
 · exact groupGrid.sound groupReady15 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h19:u≤20
 · exact groupGrid.sound groupReady19 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h21:u≤21
 · exact groupGrid.sound groupReady21 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h22:u≤22
 · exact groupGrid.sound groupReady22 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h23:u≤23
 · exact groupGrid.sound groupReady23 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h24:u≤24
 · exact groupGrid.sound groupReady24 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h25:u≤25
 · exact groupGrid.sound groupReady25 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h26:u≤26
 · exact groupGrid.sound groupReady26 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h27:u≤27
 · exact groupGrid.sound groupReady27 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h28:u≤28
 · exact groupGrid.sound groupReady28 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h29:u≤29
 · exact groupGrid.sound groupReady29 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h30:u≤30
 · exact groupGrid.sound groupReady30 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h31:u≤31
 · exact groupGrid.sound groupReady31 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h32:u≤32
 · exact groupGrid.sound groupReady32 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h33:u≤33
 · exact groupGrid.sound groupReady33 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h34:u≤34
 · exact groupGrid.sound groupReady34 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h35:u≤35
 · exact groupGrid.sound groupReady35 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h36:u≤36
 · exact groupGrid.sound groupReady36 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h37:u≤37
 · exact groupGrid.sound groupReady37 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h38:u≤38
 · exact groupGrid.sound groupReady38 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h39:u≤39
 · exact groupGrid.sound groupReady39 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h40:u≤40
 · exact groupGrid.sound groupReady40 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h41:u≤41
 · exact groupGrid.sound groupReady41 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h42:u≤42
 · exact groupGrid.sound groupReady42 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h43:u≤44
 · exact groupGrid.sound groupReady43 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h45:u≤46
 · exact groupGrid.sound groupReady45 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h47:u≤48
 · exact groupGrid.sound groupReady47 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h49:u≤50
 · exact groupGrid.sound groupReady49 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h51:u≤53
 · exact groupGrid.sound groupReady51 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h54:u≤56
 · exact groupGrid.sound groupReady54 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h57:u≤60
 · exact groupGrid.sound groupReady57 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h61:u≤65
 · exact groupGrid.sound groupReady61 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h66:u≤71
 · exact groupGrid.sound groupReady66 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h72:u≤78
 · exact groupGrid.sound groupReady72 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 by_cases h79:u≤87
 · exact groupGrid.sound groupReady79 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)
 exact groupGrid.sound groupReady88 hb hu hdeg hi (by omega) (by omega) (by omega) (by omega)

end
end
section
variable{D G:Form k}{j i n:ℕ}
open JointSeed.Ordinary
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
theorem more_tight(g:MidConcrete k f jets)(fit:Fits f 132125)
  (s:RawSeed ρ f F)(hd:D∣F)
  (hl:292+(fee c).price (min (128-Raw.index D) (3*(292-D.totalDegree)))<(Raw.rest f jets D).card):
  ∃H,Excess f jets F D H (fee c):=by
 let W:=fee c
 obtain⟨G,rfl⟩:=hd
 have hn:=s.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:locus jets (Raw.rest f jets D) G=Raw.rest f jets D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=s.hits (E:=E) fit hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(degree_factor hn (dvd_mul_left G D)).trans s.degree
 have hi:=s.order
 rw[index_mul (left_ne_zero_of_mul hn) ht] at hi
 have hh:=s.degree
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) ht] at hh
 have hu:=W.price_mono (show Raw.index G≤ min (128-Raw.index D) (3*(292-D.totalDegree)) by
  have hg:=Raw.index_le_degree G
  omega)
 by_contra! hh
 have ht':∀H,Atom G H→(locus jets (Raw.rest f jets D) H).card≤W.price (Raw.index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=Raw.spread (T:=Raw.rest f jets D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

theorem Leading.spill(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (h:(hits f jets H).card+1350*min (128-Raw.index H) (3*(292-H.totalDegree)) *
   1000000000000+292<264940000000000000):
  ∃G,Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350):=by
 have hx:=sum_rest f jets H
 have ht:292+(fee 1350).price (min (128-Raw.index H) (3*(292-H.totalDegree))) <
   (Raw.rest f jets H).card:=by
  change 292+1350*min (128-Raw.index H) (3*(292-H.totalDegree))*1000000000000<(Raw.rest f jets H).card
  omega
 obtain⟨G,e⟩:=more_tight g fit s a.divides ht
 exact⟨G,prime_early g s e.toAtom le_rfl (e.large.trans_le (card_le_card (sites_subset ..))),e⟩

theorem scaled_spread {R:Form k} {y:K→ Coord→E} (a b:ℕ) (hr:R≠0)
  (hj:Set.InjOn (fun z => y z 0) (T:Set K))
  (h : ∀ H,Atom R H→(locus y T H).card*b≤a*(Raw.index H)) :
  (locus y T R).card*b≤R.totalDegree*b+a*(Raw.index R):=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => exact False.elim (hr rfl)
 | h₂ F hF => simp [locus_unit hF]
 | h₃ F H hF hp ih =>
  have h₀:(locus y T H).card*b≤H.totalDegree*b+a*(Raw.index H):=by
   rcases Nat.eq_zero_or_pos (Raw.index H) with he|he
   · exact (Nat.mul_le_mul_right b (locus_zero hp he hj)).trans (Nat.le_add_right ..)
   exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
  have h₁:=ih hF (fun G hG =>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,
   index_mul hp.ne_zero hF,add_mul,mul_add]
  apply (Nat.mul_le_mul_right b (card_union_le ..)).trans
  rw [add_mul]
  omega

theorem more_ratio(g:MidConcrete k f jets)(fit:Fits f 132125)
  (s:RawSeed ρ f F)(hd:D∣F)
  (h:292+c*min (128-Raw.index D) (3*(292-D.totalDegree))*1000000000000 <
    (Raw.rest f jets D).card):
  ∃G,Excess f jets F D G (fee c) ∧
   ((Raw.rest f jets D).card-293)*Raw.index G≤(sites f jets D G).card *
    min (128-Raw.index D) (3*(292-D.totalDegree)):=by
 let U:=min (128-Raw.index D) (3*(292-D.totalDegree))
 let T:=Raw.rest f jets D
 let n:=T.card-293
 have hn:c*U*1000000000000≤n:=by unfold n T U;omega
 obtain⟨G,rfl⟩:=hd
 have nd:=s.ne
 have ng:=right_ne_zero_of_mul nd
 have hx:locus jets T G=T:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=s.hits (E:=E) fit hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hi:=s.order
 have hb:=s.degree
 have nn:=left_ne_zero_of_mul nd
 rw[index_mul nn ng] at hi
 rw[totalDegree_mul_of_isDomain nn ng] at hb
 have hu:Raw.index G≤U:=by
  have hg:=Raw.index_le_degree G
  unfold U
  omega
 have hp:0<U:=by
  obtain⟨H₁,e⟩:=more_tight (c:=c) g fit s (dvd_mul_right D G) h
  have h₁:=(index_factor nd e.joint).trans s.order
  have h₂:=(degree_factor nd e.joint).trans s.degree
  rw[index_mul nn e.prime.ne_zero] at h₁
  rw[totalDegree_mul_of_isDomain nn e.prime.ne_zero] at h₂
  have h₃:=Raw.index_le_degree H₁
  have h₄:=e.positive
  unfold U
  omega
 by_contra! hh
 have pay:∀H,Atom G H→(locus jets T H).card*U≤n*Raw.index H:=by
  intro H hH
  apply le_of_not_gt
  intro he
  have hx':c*Raw.index H*1000000000000<(locus jets T H).card:=by
   apply lt_of_mul_lt_mul_right _ (Nat.zero_le U)
   rw[show c*Raw.index H*1000000000000*U=c*U*1000000000000*Raw.index H by ring]
   exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) he
  exact(hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,hx'⟩).not_ge he.le
 have hz:=scaled_spread (T:=T) n U ng (g.jets.values.mono (filter_subset _ _)) pay
 rw[hx] at hz
 have hs:T.card≤292+n:=by
  apply Nat.le_of_mul_le_mul_right _ hp
  rw[add_mul]
  exact hz.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hu))
 unfold n T at hs
 omega
theorem Leading.spill_ratio(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (h:(hits f jets H).card+1350*min (128-Raw.index H) (3*(292-H.totalDegree)) *
   1000000000000+292<264940000000000000):
  ∃G,Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350) ∧
   (264939000000000000-(hits f jets H).card)*Raw.index G ≤
    (sites f jets H G).card*min (128-Raw.index H) (3*(292-H.totalDegree)):=by
 have hx:=sum_rest f jets H
 obtain⟨G,e,hG⟩:=more_ratio (c:=1350) g fit s a.divides (by omega)
 refine⟨G,prime_early g s e.toAtom le_rfl (e.large.trans_le (card_le_card (sites_subset ..))),e,?_⟩
 exact le_trans (Nat.mul_le_mul_right _ (by omega)) hG

end
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
def clusterRoom(H:Form k):ℕ:=
 min (128-Raw.index H) (3*(292-H.totalDegree))

def smallSpend(j:ℕ):ℕ:=2069*j*1000000000000

def clusterRatio(fam:Family)(y:K→ Coord→E)(H G:Form k)(j:ℕ):Prop:=
 (264939000000000000-(hits fam y H).card-smallSpend j)*Raw.index G ≤
  (sites fam y H G).card*(clusterRoom H-j)

private theorem index_prod(S:Finset (Form k))(hne:∀G∈S,G≠0):
  Raw.index (∏G∈S,G)= ∑G∈S,Raw.index G:=by
 induction S using Finset.induction_on with
 | empty=>simp[Raw.index,weightedTotalDegree,support_one,Finsupp.weight_apply]
 | @insert G S hg ih=>
  have hs:∀P∈S,P≠0:=fun P hp=>hne P (mem_insert_of_mem hp)
  rw[prod_insert hg,sum_insert hg,index_mul (hne G (mem_insert_self _ _))
   (Finset.prod_ne_zero_iff.mpr hs),ih hs]

private theorem degree_prod(S:Finset (Form k))(hne:∀G∈S,G≠0):
  (∏G∈S,G).totalDegree= ∑G∈S,G.totalDegree:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert G S hg ih=>
  have hs:∀P∈S,P≠0:=fun P hp=>hne P (mem_insert_of_mem hp)
  rw[prod_insert hg,sum_insert hg,totalDegree_mul_of_isDomain (hne G (mem_insert_self _ _))
   (Finset.prod_ne_zero_iff.mpr hs),ih hs]

private theorem hits_prod(S:Finset (Form k)):
  (hits f jets (∏G∈S,G)).card≤ ∑G∈S,(hits f jets G).card:=by
 induction S using Finset.induction_on with
 | empty=>rw[prod_empty,sum_empty,hits,locus_unit isUnit_one,card_empty]
 | @insert G S hg ih=>
  rw[prod_insert hg,sum_insert hg]
  unfold hits at *
  rw[locus_mul]
  exact(card_union_le ..).trans (Nat.add_le_add_left ih _)

private theorem sites_mono_left{D G:Form k}(h:H∣D):
  sites f jets D G⊆sites f jets H G:=by
 obtain⟨Q,rfl⟩:=h
 intro z hz
 obtain⟨⟨hz,hd⟩,hg⟩:=site_mem.mp hz
 rw[map_mul,map_mul] at hd
 exact site_mem.mpr ⟨⟨hz,left_ne_zero_of_mul hd⟩,hg⟩

theorem cluster_geometry{S:Finset (Form k)}(hH:H≠0)(hne:∀G∈S,G≠0):
  Raw.index (H*(∏G∈S,G))=Raw.index H+∑G∈S,Raw.index G ∧
  (H*(∏G∈S,G)).totalDegree=H.totalDegree+∑G∈S,G.totalDegree ∧
  (∑G∈S,Raw.index G)≤3*(∑G∈S,G.totalDegree):=by
 have hp:(∏G∈S,G)≠0:=Finset.prod_ne_zero_iff.mpr hne
 refine⟨by rw[index_mul hH hp,index_prod S hne],
  by rw[totalDegree_mul_of_isDomain hH hp,degree_prod S hne],?_⟩
 rw[Finset.mul_sum]
 exact sum_le_sum fun G _=>Raw.index_le_degree G

private theorem pairwise_add{ι:Type} [DecidableEq ι]{p:ι→ι→ Prop}{S:Finset ι}{G:ι}
  (symm:∀{a b},p a b→p b a)(old:(S:Set ι).Pairwise p)
  (fresh:∀P∈S,p P G):((insert G S:Finset ι):Set ι).Pairwise p:=by
 intro P hp Q hq hn
 change P∈insert G S at hp
 change Q∈insert G S at hq
 rcases Finset.mem_insert.mp hp with hPE|hPS
 · rcases Finset.mem_insert.mp hq with hQE|hQS
   · exact False.elim (hn (hPE.trans hQE.symm))
   · simpa only[hPE] using symm (fresh Q hQS)
 · rcases Finset.mem_insert.mp hq with hQE|hQS
   · simpa only[hQE] using fresh P hPS
   · exact old hPS hQS hn

private theorem cluster_next{lim:ℕ}{S:Finset (Form k)}(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (hsmall:∀G:Form k,Leading ρ f E F G 2069→lim<Raw.index G)
  (hS:∀G∈S,Leading ρ f E F G 1350∧Raw.index G≤lim)
  (hD:H*(∏G∈S,G)∣F)
  (j:ℕ)(hj:j= ∑G∈S,Raw.index G)(hhi:j≤lim)
  (hfront:∀j≤lim,j≤clusterRoom H →
   (hits f jets H).card+smallSpend j+1350*(clusterRoom H-j)*1000000000000+292 <
    264940000000000000):
  ∃G:Form k,G∉S∧Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350) ∧
   j+Raw.index G≤clusterRoom H∧clusterRatio f jets H G j ∧
   (∀P∈S,IsRelPrime (toE P) (toE G))∧H*(∏P∈insert G S,P)∣F:=by
 let D:=H*(∏G∈S,G)
 have hDH:H∣D:=dvd_mul_right ..
 have hD₀:D≠0:=ne_zero_of_dvd_ne_zero s.ne hD
 have hH₀:=a.prime.ne_zero
 obtain⟨hdi,hdd,hsum⟩:=cluster_geometry (S:=S) hH₀ (fun G hg=>(hS G hg).1.prime.ne_zero)
 rw[←hj] at hdi hsum
 have hdi:Raw.index D=Raw.index H+j:=hdi
 have hdd:D.totalDegree=H.totalDegree+∑G∈S,G.totalDegree:=hdd
 have hd₁:=(index_factor s.ne hD).trans s.order
 have hd₂:=(degree_factor s.ne hD).trans s.degree
 have hjR:j≤clusterRoom H:=by unfold clusterRoom;omega
 have hroom:clusterRoom D≤clusterRoom H-j:=by unfold clusterRoom;omega
 have hcap:∀G∈S,(hits f jets G).card≤ smallSpend (Raw.index G):=by
  intro G hg
  apply le_of_not_gt
  intro hG
  exact(Nat.not_lt_of_ge (hS G hg).2)
   (hsmall G (prime_leading g s (hS G hg).1.toAtom Dp hG))
 have hpaid: ∑G∈S,(hits f jets G).card≤ smallSpend j:=by
  calc
   _≤ ∑G∈S,smallSpend (Raw.index G):=sum_le_sum hcap
   _=_:=by simp only[smallSpend,←sum_mul,←mul_sum,←hj]
 have hspent:(hits f jets D).card≤(hits f jets H).card+smallSpend j:=by
  change (locus jets f.labels (H*(∏G∈S,G))).card≤_
  rw[locus_mul]
  exact(card_union_le ..).trans (Nat.add_le_add_left ((hits_prod S).trans hpaid) _)
 have hcount:=sum_rest f jets D
 have hcash:=hfront j hhi hjR
 have hready:292+1350*clusterRoom D*1000000000000<(Raw.rest f jets D).card:=by omega
 obtain⟨G,e,hG⟩:=more_ratio (c:=1350) g fit s (D:=D) hD hready
 have hsub:sites f jets D G⊆sites f jets H G:=
  sites_mono_left (E:=E) (ρ:=ρ) (f:=f) (G:=G) hDH
 have hG₁:Leading ρ f E F G 1350:=
  prime_early g s e.toAtom le_rfl (e.large.trans_le (card_le_card (sites_subset ..)))
 have hG₂:Excess f jets F H G (fee 1350):=
  ⟨e.toAtom,(mul_dvd_mul_right hDH G).trans e.joint,e.large.trans_le (card_le_card hsub)⟩
 have hrd:(264939000000000000-(hits f jets H).card-smallSpend j) ≤
   (Raw.rest f jets D).card-293:=by omega
 have hratio:clusterRatio f jets H G j:=
  (Nat.mul_le_mul_right _ hrd).trans (hG.trans (Nat.mul_le_mul (card_le_card hsub) hroom))
 have hβ:=(index_factor s.ne e.joint).trans s.order
 have hγ:=(degree_factor s.ne e.joint).trans s.degree
 rw[index_mul hD₀ e.prime.ne_zero,hdi] at hβ
 rw[totalDegree_mul_of_isDomain hD₀ e.prime.ne_zero,hdd] at hγ
 have hG₃:=Raw.index_le_degree G
 have hjG:j+Raw.index G≤clusterRoom H:=by unfold clusterRoom;omega
 have hDS (P:Form k) (hp:P∈S):P∣D:=by
  have hv:P∣ ∏Q∈S,Q:=Finset.dvd_prod_of_mem id hp
  exact hv.trans (dvd_mul_left (∏Q∈S,Q) H)
 have hcopr:∀P∈S,IsRelPrime (toE P) (toE G):=by
  intro P hp
  exact e.coprime.of_dvd_left (map_dvd toE (hDS P hp))
 have hG₀:G∉S:=fun hg=>
  e.typeCap.prime.not_unit ((hcopr G hg).isUnit_of_dvd (dvd_refl (toE G)))
 have hjoint:H*(∏P∈insert G S,P)∣F:=by
  rw[prod_insert hG₀,←mul_assoc,mul_right_comm H G]
  exact e.joint
 exact⟨G,hG₀,hG₁,hG₂,hjG,hratio,hcopr,hjoint⟩

theorem Leading.cluster(a:Leading ρ f E F H 2069)(lim:ℕ)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (hsmall:∀G:Form k,Leading ρ f E F G 2069→lim<Raw.index G)
  (hfront:∀j≤lim,j≤clusterRoom H →
   (hits f jets H).card+smallSpend j+1350*(clusterRoom H-j)*1000000000000+292 <
    264940000000000000):
  (∃(G:Form k)(j:ℕ),j≤lim∧lim+1≤Raw.index G∧j+Raw.index G≤clusterRoom H ∧
   Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350)∧clusterRatio f jets H G j) ∨
  (∃S:Finset (Form k),(S:Set (Form k)).Pairwise (fun P Q=>IsRelPrime (toE P) (toE Q)) ∧
   (∀G∈S,Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350) ∧
    Raw.index G≤lim∧ ∃j≤lim,j+Raw.index G≤clusterRoom H∧clusterRatio f jets H G j) ∧
   lim+1≤(∑G∈S,Raw.index G)∧(∑G∈S,Raw.index G)≤2*lim∧H*(∏G∈S,G)∣F):=by
 let item:Form k→ Prop:=fun G=>Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350) ∧
  Raw.index G≤lim∧ ∃j≤lim,j+Raw.index G≤clusterRoom H∧clusterRatio f jets H G j
 let joined (S:Finset (Form k)):=(S:Set (Form k)).Pairwise
  (fun P Q=>IsRelPrime (toE P) (toE Q))
 let target:=(∃(G:Form k) (j:ℕ),j≤lim∧lim+1≤Raw.index G∧j+Raw.index G≤clusterRoom H ∧
   Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350)∧clusterRatio f jets H G j) ∨
  (∃S:Finset (Form k),joined S∧(∀G∈S,item G) ∧
   lim+1≤(∑G∈S,Raw.index G)∧(∑G∈S,Raw.index G)≤2*lim∧H*(∏G∈S,G)∣F)
 change target
 have walk:∀fuel:ℕ, ∀S:Finset (Form k),fuel=lim+1-(∑G∈S,Raw.index G) →
   (∑G∈S,Raw.index G)≤2*lim→(∀G∈S,item G)→joined S→H*(∏G∈S,G)∣F→target:=by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih=>
   intro S hFuel hsum hS hpair hD
   by_cases ht:lim+1≤ ∑G∈S,Raw.index G
   · exact Or.inr ⟨S,hpair,hS,ht,hsum,hD⟩
   let j:= ∑G∈S,Raw.index G
   have hj:j≤lim:=by change ¬ lim+1≤j at ht;omega
   obtain⟨G,hnew,hG,he,hjG,hr,hcopr,hnext⟩:=
    cluster_next a g fit s hc hsmall (fun P hp=>⟨(hS P hp).1,(hS P hp).2.2.1⟩)
     hD j rfl hj hfront
   by_cases hb:lim+1≤Raw.index G
   · exact Or.inl ⟨G,j,hj,hb,hjG,hG,he,hr⟩
   have hGsmall:item G:=⟨hG,he,by omega,⟨j,hj,hjG,hr⟩⟩
   have hS':∀P∈insert G S,item P:=by
    intro P hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hGsmall
    · exact hS P hp
   have hpair':joined (insert G S):=
    pairwise_add (p:=fun P Q=>IsRelPrime (toE P) (toE Q))
     (fun hh=>hh.symm) hpair hcopr
   have hsum':(∑P∈insert G S,Raw.index P)≤2*lim:=by
    rw[sum_insert hnew]
    change Raw.index G+j≤2*lim
    omega
   have hlt:lim+1-(∑P∈insert G S,Raw.index P)<fuel:=by
    rw[sum_insert hnew]
    have hpos:=he.positive
    change lim+1-(Raw.index G+j)<fuel
    change fuel=lim+1-j at hFuel
    omega
   exact ih (lim+1-(∑P∈insert G S,Raw.index P)) hlt (insert G S) rfl hsum' hS' hpair' hnext
 exact walk (lim+1) ∅ (by simp) (by simp) (by simp) (by simp[joined,Set.Pairwise])
  (by simpa using a.divides)

end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{b u i n r t z B c:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
structure RoomWindow where
 channel:ℕ
 price:ℕ
 W:Window

def RoomPrice(b u:ℕ):Prop:=
 ∃n:ℕ,0<n∧n+1350*min (128-u) (3*(292-b))*1000000000000+292 <
   264940000000000000 ∧
  (DeepLicensed 144500 63000 b u 0 0 0 n 7729500000 midLongSum ∨
   ThinLicensed 144500 63000 b u 0 0 0 n 6160000000 midLongSum)

def roomCover(u:ℕ):ℕ→ List RoomWindow→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>
  let n:=D.price*u*1000000000000
  decide (D.W.lo≤ i∧0<n ∧
   n+1350*min (128-u) (3*(292-i))*1000000000000+292<264940000000000000 ∧
   (if D.channel=1 then deepWindowI D.W u 0 0 0 n 7729500000
   else thinWindowI D.W u 0 0 0 n 6160000000)) && roomCover u (D.W.hi+1) Ds

theorem roomCover.sound{R:List RoomWindow}(ht:roomCover u i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):RoomPrice b u:=by
 induction R generalizing i with
 | nil=>rw[roomCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  simp only[roomCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hp,hx,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.W.hi with he|he
  · have hb':=Nat.mul_le_mul_left 3 (Nat.sub_le_sub_left hi 292)
    have ht':=Nat.mul_le_mul_right 1000000000000 (Nat.mul_le_mul_left 1350
     (min_le_min (le_refl (128-u)) hb'))
    have hx':=lt_of_le_of_lt (Nat.add_le_add
     (Nat.add_le_add (le_refl _) ht') (le_refl 292)) hx
    refine⟨_,hp,hx',?_⟩
    split at hg
    · exact Or.inl (hg.sound hu (hl.trans hi) he)
    · exact Or.inr (hg.sound hu (hl.trans hi) he)
  exact ih hn he

def baseRoom(u:ℕ):=if u<66 then 151 else (u+2)/3

def roomGrid:ℕ→ List (List RoomWindow)→Bool
 | i,[]=>decide (92< i)
 | i,R::Rs=>decide (coupledLight (baseRoom i) i 0 0 0) &&
   roomCover i (baseRoom i) R && roomGrid (i+1) Rs

theorem roomGrid.sound{R:List (List RoomWindow)}(ht:roomGrid i R=true)
  (hi:i≤u)(hb:b≤292)(hu:15≤u)(hu':u≤92)(hl:baseRoom u≤b):
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum∧RoomPrice b u:=by
 induction R generalizing i with
 | nil=>rw[roomGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[roomGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound hl,roomCover.sound ht.1.2 hl hb (by omega)⟩
  exact ih ht.2 hlt


def roomRows:List (List RoomWindow):=[
[⟨1,7492,⟨151,292,6000,11640,44965412203,1,1⟩⟩],
[⟨1,7108,⟨151,292,6000,11640,47139073204,1,1⟩⟩],
[⟨1,6769,⟨151,292,6000,11640,49343298548,1,1⟩⟩],
[⟨1,6468,⟨151,292,6000,11640,51588055796,1,1⟩⟩],
[⟨1,6199,⟨151,292,6000,11640,53880888499,1,1⟩⟩],
[⟨1,5956,⟨151,292,6000,11640,56223807082,1,1⟩⟩],
[⟨1,5737,⟨151,292,6000,11640,58630362168,1,1⟩⟩],
[⟨1,5538,⟨151,292,6000,11640,61103087697,1,1⟩⟩],
[⟨1,5356,⟨151,292,6000,11640,63645369248,1,1⟩⟩],
[⟨1,5189,⟨151,292,6000,11640,66262609343,1,1⟩⟩],
[⟨1,5035,⟨151,290,6000,11560,68666340523,1,1⟩⟩,⟨1,10435,⟨291,292,11600,11640,93045285123,1,1⟩⟩],
[⟨1,4893,⟨151,284,6000,11320,70500723039,1,1⟩⟩,⟨1,9099,⟨285,292,11360,11640,91868996444,1,1⟩⟩],
[⟨1,4762,⟨151,278,6000,11080,72313484595,1,1⟩⟩,⟨1,7862,⟨279,292,11120,11640,90492708023,1,1⟩⟩],
[⟨1,4640,⟨151,273,6000,10880,74270181424,1,1⟩⟩,⟨1,6858,⟨274,292,10920,11640,89655869391,1,1⟩⟩],
[⟨1,4527,⟨151,268,6000,10680,76217500206,1,1⟩⟩,⟨1,5923,⟨269,292,10720,11640,88698616670,1,1⟩⟩],
[⟨1,4421,⟨151,263,6000,10480,78144740196,1,1⟩⟩,⟨1,5051,⟨264,292,10520,11640,87634119706,1,1⟩⟩],
[⟨1,4322,⟨151,259,6000,10320,80258929131,1,1⟩⟩,⟨1,4365,⟨260,292,10360,11640,87304847928,1,1⟩⟩],
[⟨1,4229,⟨151,255,6000,10160,82369449424,1,1⟩⟩,⟨1,4229,⟨256,291,10200,11600,90163740391,1,1⟩⟩,⟨1,8279,⟨292,292,11640,11640,114092772008,1,1⟩⟩],
[⟨1,4142,⟨151,251,6000,10000,84476370118,1,1⟩⟩,⟨1,4142,⟨252,283,10040,11280,91794200762,1,1⟩⟩,⟨1,7046,⟨284,292,11320,11640,111835987750,1,1⟩⟩],
[⟨1,4059,⟨151,247,6000,9840,86566140875,1,1⟩⟩,⟨1,4059,⟨248,275,9880,10960,93322092378,1,1⟩⟩,⟨1,5886,⟨276,292,11000,11640,109361375224,1,1⟩⟩],
[⟨1,3982,⟨151,243,6000,9680,88650910262,1,1⟩⟩,⟨1,3982,⟨244,268,9720,10680,95007885114,1,1⟩⟩,⟨1,4908,⟨269,292,10720,11640,107439250096,1,1⟩⟩],
[⟨1,3909,⟨151,239,6000,9520,90716002975,1,1⟩⟩,⟨1,3909,⟨240,261,9560,10400,96605529706,1,1⟩⟩,⟨1,3984,⟨262,271,10440,10800,99799533881,1,1⟩⟩,⟨1,5109,⟨272,292,10840,11640,113207549874,1,1⟩⟩],
[⟨1,3840,⟨151,236,6000,9400,93042071816,1,1⟩⟩,⟨1,3840,⟨237,255,9440,10160,98389786210,1,1⟩⟩,⟨2,3840,⟨256,261,5920,5920,178457682275,1,1⟩⟩,⟨2,3876,⟨262,266,5920,5920,180594796644,1,1⟩⟩,⟨2,4424,⟨267,292,5920,5920,195328577075,1,1⟩⟩],
[⟨1,3774,⟨151,233,6000,9280,95365421891,1,1⟩⟩,⟨2,3774,⟨234,254,5920,5920,178940139808,1,1⟩⟩,⟨2,3774,⟨255,262,5920,5920,181808098686,1,1⟩⟩,⟨2,3881,⟨263,274,5920,5920,187223497697,1,1⟩⟩,⟨1,5160,⟨275,292,10960,11640,122705266163,1,1⟩⟩],
[⟨2,3712,⟨151,235,5920,5920,175018883350,1,1⟩⟩,⟨2,3712,⟨236,256,5920,5920,182641587549,1,1⟩⟩,⟨2,3712,⟨257,264,5920,5920,185544777254,1,1⟩⟩,⟨2,3989,⟨265,292,5920,5920,198643439516,1,1⟩⟩],
[⟨2,3653,⟨151,239,5920,5920,179388257466,1,1⟩⟩,⟨2,3653,⟨240,259,5920,5920,186734951595,1,1⟩⟩,⟨2,3653,⟨260,266,5920,5920,189305824283,1,1⟩⟩,⟨2,4092,⟨267,292,5920,5920,203585616140,1,1⟩⟩],
[⟨2,3597,⟨151,242,5920,5920,183430720196,1,1⟩⟩,⟨2,3597,⟨243,262,5920,5920,190863889157,1,1⟩⟩,⟨2,3597,⟨263,269,5920,5920,193465113663,1,1⟩⟩,⟨2,4288,⟨270,292,5920,5920,209555416396,1,1⟩⟩],
[⟨2,3543,⟨151,245,5920,5920,187500193100,1,1⟩⟩,⟨2,3543,⟨246,264,5920,5920,194643325974,1,1⟩⟩,⟨2,3704,⟨265,287,5920,5920,205104456978,1,1⟩⟩,⟨1,5922,⟨288,292,11480,11640,147642735751,1,1⟩⟩],
[⟨2,3492,⟨151,248,5920,5920,191609604444,1,1⟩⟩,⟨2,3492,⟨249,267,5920,5920,198833798128,1,1⟩⟩,⟨2,3900,⟨268,292,5920,5920,212996382638,1,1⟩⟩],
[⟨2,3444,⟨151,251,5920,5920,195761027683,1,1⟩⟩,⟨2,3444,⟨252,269,5920,5920,202443306695,1,1⟩⟩,⟨2,3996,⟨270,292,5920,5920,217914794838,1,1⟩⟩],
[⟨2,3397,⟨151,254,5920,5920,199932652357,1,1⟩⟩,⟨2,3397,⟨255,272,5920,5920,205565417596,1,1⟩⟩,⟨2,4177,⟨273,292,5920,5920,223838019748,1,1⟩⟩],
[⟨2,3353,⟨151,257,5920,5920,203932367390,1,1⟩⟩,⟨2,3353,⟨258,274,5920,5920,208457897349,1,1⟩⟩,⟨2,4262,⟨275,292,5920,5920,228693313678,1,1⟩⟩],
[⟨2,3310,⟨151,260,5920,5920,207058395542,1,1⟩⟩,⟨2,3310,⟨261,277,5920,5920,211604826572,1,1⟩⟩,⟨2,4430,⟨278,292,5920,5920,234543518905,1,1⟩⟩],
[⟨2,3269,⟨151,263,5920,5920,210201733874,1,1⟩⟩,⟨2,3269,⟨264,279,5920,5920,214501394228,1,1⟩⟩,⟨2,4507,⟨280,292,5920,5920,239363706708,1,1⟩⟩],
[⟨2,3230,⟨151,266,5920,5920,213365631678,1,1⟩⟩,⟨2,3340,⟨267,292,5920,5920,223259115351,1,1⟩⟩],
[⟨2,3192,⟨151,268,5920,5920,216254851801,1,1⟩⟩,⟨2,3435,⟨269,292,5920,5920,229202644248,1,1⟩⟩],
[⟨2,3156,⟨151,271,5920,5920,219440731234,1,1⟩⟩,⟨2,3606,⟨272,292,5920,5920,237172265196,1,1⟩⟩],
[⟨2,3121,⟨151,274,5920,5920,222628192369,1,1⟩⟩,⟨2,3770,⟨275,292,5920,5920,244999050111,1,1⟩⟩],
[⟨2,3088,⟨151,277,5920,5920,225847005370,1,1⟩⟩,⟨2,3929,⟨278,292,5920,5920,251601513023,1,1⟩⟩],
[⟨2,3056,⟨151,279,5920,5920,228794542519,1,1⟩⟩,⟨2,4006,⟨280,292,5920,5920,256447849662,1,1⟩⟩],
[⟨2,3025,⟨151,282,5920,5920,232025445994,1,1⟩⟩,⟨2,4154,⟨283,292,5920,5920,262254325186,1,1⟩⟩],
[⟨2,2995,⟨151,284,5920,5920,234985595994,1,1⟩⟩,⟨2,4224,⟨285,292,5920,5920,267063550038,1,1⟩⟩],
[⟨2,2966,⟨151,287,5920,5920,238235004103,1,1⟩⟩,⟨2,4363,⟨288,292,5920,5920,272817721937,1,1⟩⟩],
[⟨2,2938,⟨151,289,5920,5920,241214159740,1,1⟩⟩,⟨2,4428,⟨290,292,5920,5920,277611942690,1,1⟩⟩],
[⟨2,2911,⟨151,292,5920,5920,244488489638,1,1⟩⟩],
[⟨2,2885,⟨151,292,5920,5920,246922223960,1,1⟩⟩],
[⟨2,2860,⟨151,292,5920,5920,249364480435,1,1⟩⟩],
[⟨2,2836,⟨151,292,5920,5920,251816827819,1,1⟩⟩],
[⟨2,2812,⟨151,292,5920,5920,254247471108,1,1⟩⟩],
[⟨2,2789,⟨151,292,5920,5920,256690342195,1,1⟩⟩],
[⟨2,2767,⟨151,292,5920,5920,259146992260,1,1⟩⟩],
[⟨2,2746,⟨22,246,5920,5920,248015156191,1,1⟩⟩,⟨2,2746,⟨247,292,5920,5920,261618964364,1,1⟩⟩],
[⟨2,2725,⟨23,259,5920,5920,254276436379,1,1⟩⟩,⟨2,2725,⟨260,292,5920,5920,264072485082,1,1⟩⟩],
[⟨2,2704,⟨23,266,5920,5920,258756214248,1,1⟩⟩,⟨2,2704,⟨267,292,5920,5920,266507625087,1,1⟩⟩],
[⟨2,2685,⟨23,273,5920,5920,263307589084,1,1⟩⟩,⟨2,2783,⟨274,292,5920,5920,272529464613,1,1⟩⟩],
[⟨2,2666,⟨24,287,5920,5920,269967129956,1,1⟩⟩,⟨2,3553,⟨288,292,5920,5920,302327588380,1,1⟩⟩],
[⟨2,2647,⟨24,292,5920,5920,273926973392,1,1⟩⟩],
[⟨2,2629,⟨24,292,5920,5920,276405386440,1,1⟩⟩],
[⟨2,2612,⟨25,292,5920,5920,278906862263,1,1⟩⟩],
[⟨2,2595,⟨25,292,5920,5920,281394206783,1,1⟩⟩],
[⟨2,2578,⟨25,292,5920,5920,283867475537,1,1⟩⟩],
[⟨2,2562,⟨26,292,5920,5920,286366374435,1,1⟩⟩],
[⟨2,2546,⟨26,292,5920,5920,288852260813,1,1⟩⟩],
[⟨2,2531,⟨26,292,5920,5920,291365791914,1,1⟩⟩],
[⟨2,2516,⟨27,292,5920,5920,293867362782,1,1⟩⟩],
[⟨2,2501,⟨27,292,5920,5920,296357019717,1,1⟩⟩],
[⟨2,2487,⟨27,292,5920,5920,298876841430,1,1⟩⟩],
[⟨2,2473,⟨28,292,5920,5920,301385787347,1,1⟩⟩],
[⟨2,2460,⟨28,292,5920,5920,303926877890,1,1⟩⟩],
[⟨2,2446,⟨28,292,5920,5920,306414671030,1,1⟩⟩],
[⟨2,2433,⟨29,292,5920,5920,308935633741,1,1⟩⟩],
[⟨2,2421,⟨29,292,5920,5920,311491217972,1,1⟩⟩],
[⟨2,2409,⟨29,292,5920,5920,314038007181,1,1⟩⟩],
[⟨2,2397,⟨30,292,5920,5920,316576038109,1,1⟩⟩],
[⟨2,2385,⟨30,292,5920,5920,319105345607,1,1⟩⟩],
[⟨2,2373,⟨30,292,5920,5920,321625962714,1,1⟩⟩],
[⟨2,2362,⟨31,292,5920,5920,324184651666,1,1⟩⟩],
[⟨2,2351,⟨31,292,5920,5920,326735647854,1,1⟩⟩]]


set_option maxHeartbeats 68000000 in
theorem roomReady:roomGrid 15 roomRows=true:=Kq

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
section
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
private theorem clean_scale{x R j t m n:ℕ}
  (hx:264939000000000000-2069*R*1000000000000≤x)
  (hj:j≤9)(hR:27≤R)(hR₁:R≤128)
  (hcap:m≤2069*t*1000000000000)
  (hratio:(264939000000000000-x-2069*j*1000000000000)*t≤n*(R-j)):
  (m-n)*18≤(x-(264939000000000000-2069*R*1000000000000))*t:=by
 have hr:=Nat.mul_le_mul_right t (show 2069*(R-j)*1000000000000 ≤
  x-(264939000000000000-2069*R*1000000000000)+
  (264939000000000000-x-2069*j*1000000000000) from by omega)
 by_cases hs:m≤n
 · simp[Nat.sub_eq_zero_of_le hs]
 have he:m*(R-j)≤2069*(R-j)*1000000000000*t:=by
  refine(Nat.mul_le_mul_right (R-j) hcap).trans_eq ?_
  ring
 have hle:=Nat.mul_le_mul_left (m-n) (show 18≤R-j by omega)
 rw[add_mul] at hr
 rw[Nat.sub_mul m n (R-j)] at hle
 omega

private theorem clean_total{ι:Type}(S:Finset ι){x R w:ℕ}{t m n:ι→ℕ}
  (hx:264939000000000000-2069*R*1000000000000≤x)
  (hR₁:R≤128)(ht: ∑G∈S,t G≤18)
  (hcap:∀G∈S,m G≤2069*t G*1000000000000)
  (hsite:∀G∈S,1350*t G*1000000000000<n G)
  (hratio:∀G∈S, ∃j≤9,(264939000000000000-x-2069*j*1000000000000)*t G≤n G*(R-j))
  (h:x≤w + ∑G∈S,(m G-n G)):
  min 195000000000000000 (264939000000000000-2069*R*1000000000000)≤w:=by
 by_cases hR:27≤R
 · have hb:(∑G∈S,(m G-n G))*18≤(x-(264939000000000000-2069*R*1000000000000))*18:=by
    refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
    rw[Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro G hG
    obtain⟨j,hj,hr⟩:=hratio G hG
    exact clean_scale hx hj hR hR₁ (hcap G hG) hr
   omega
 have hb: ∑G∈S,(m G-n G)≤719000000000000*18:=by
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  rw[Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro G hG
  have:=hcap G hG
  have:=hsite G hG
  omega
 omega

private theorem clean_short{ι:Type}(S:Finset ι){x R w:ℕ}{t m n:ι→ℕ}
  (hx:264939000000000000-1350*R*1000000000000-719*9*1000000000000≤x)
  (ht: ∑G∈S,t G≤9)
  (hcap:∀G∈S,m G≤2069*t G*1000000000000)
  (hsite:∀G∈S,1350*t G*1000000000000<n G)
  (h:x≤w + ∑G∈S,(m G-n G)):
  264939000000000000-1350*R*1000000000000-719*18*1000000000000≤w:=by
 have hb: ∑G∈S,(m G-n G)≤719000000000000*9:=by
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  rw[Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro G hG
  have:=hcap G hG
  have:=hsite G hG
  omega
 rw[show 719*18*1000000000000=719*9*1000000000000+719000000000000*9 by decide, ←Nat.sub_sub]
 exact Nat.sub_le_iff_le_add.mpr (hx.trans (h.trans (Nat.add_le_add_left hb _)))

theorem cleanHits_cluster(S:Finset (Form k))
  (hx:264939000000000000-smallSpend (clusterRoom H)≤(hits f jets H).card)
  (hsum:(∑G∈S,Raw.index G)≤18)
  (hcap:∀G∈S,(hits f jets G).card≤ smallSpend (Raw.index G))
  (hs:∀G∈S,Excess f jets F H G (fee 1350) ∧
   ∃j≤9,j+Raw.index G≤clusterRoom H∧clusterRatio f jets H G j):
  min 195000000000000000 (264939000000000000-smallSpend (clusterRoom H)) ≤
   (cleanHits f jets H S).card:=by
 refine clean_total (t:=Raw.index) (m:=fun G=>(hits f jets G).card)
  (n:=fun G=>(sites f jets H G).card) S (R:=clusterRoom H) hx
  (by unfold clusterRoom;omega) hsum hcap (fun G hG=>(hs G hG).1.large) ?_
  (cleanHits_lower S)
 intro G hG
 obtain⟨j,hj,_,hr⟩:=(hs G hG).2
 exact⟨j,hj,hr⟩

theorem cleanHits_short(S:Finset (Form k))
  (hx:264939000000000000-1350*clusterRoom H*1000000000000-719*9*1000000000000 ≤
   (hits f jets H).card)
  (hsum:(∑G∈S,Raw.index G)≤9)
  (hcap:∀G∈S,(hits f jets G).card≤ smallSpend (Raw.index G))
  (hs:∀G∈S,Excess f jets F H G (fee 1350)):
  264939000000000000-1350*clusterRoom H*1000000000000-719*18*1000000000000 ≤
   (cleanHits f jets H S).card:=by
 exact clean_short (t:=Raw.index) (m:=fun G=>(hits f jets G).card)
  (n:=fun G=>(sites f jets H G).card) S (R:=clusterRoom H) hx hsum hcap
  (fun G hG=>(hs G hG).large) (cleanHits_lower S)

end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.room(a:Leading ρ f E F H 2069)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(h:151≤H.totalDegree∨66≤Raw.index H):
  (hits f jets H).card+1350*min (128-Raw.index H) (3*(292-H.totalDegree)) *
   1000000000000+292<264940000000000000:=by
 have hu:15≤Raw.index H:=by
  by_contra! hlo
  by_cases hl:5≤Raw.index H
  · have:=(a.plain_floor g fit hl (by omega) (by omega)).1
    omega
  have:=a.deep_early g fit Dp (by omega)
  omega
 have hhi:Raw.index H≤92:=by
  by_cases hq:65≤Raw.index H
  · exact(a.ridge_bound g fit hq).1
  omega
 have hl:baseRoom (Raw.index H)≤H.totalDegree:=by
  have:=a.incidence.index_le
  unfold baseRoom
  split<;>omega
 obtain⟨hs,n,hn,ht,he⟩:=roomGrid.sound roomReady hu a.degree hu hhi hl
 have hx:(hits f jets H).card<n:=by
  rcases he with he|he
  · exact a.plain_cost g fit hn hs he
  exact a.ridge_cost g fit (by omega) hs hn he
 omega

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
private theorem gather_pair(s:RawSeed ρ f F)
  (hH:H≠0)(hG:G≠0)(hdiv:H*G∣F):
  H.totalDegree+G.totalDegree≤292∧Raw.index G≤clusterRoom H:=by
 have hd:=(degree_factor s.ne hdiv).trans s.degree
 have hi:=(index_factor s.ne hdiv).trans s.order
 rw[totalDegree_mul_of_isDomain hH hG] at hd
 rw[index_mul hH hG] at hi
 have hg:=Raw.index_le_degree G
 exact⟨hd,by unfold clusterRoom;omega⟩

private theorem gather_product(s:RawSeed ρ f F)(S:Finset (Form k))
  (hH:H≠0)(hs:∀G∈S,G≠0)(hdiv:H*(∏G∈S,G)∣F):
  H.totalDegree+(∑G∈S,G.totalDegree)≤292 ∧
  Raw.index H+(∑G∈S,Raw.index G)≤128 ∧
  (∑G∈S,Raw.index G)≤3*(∑G∈S,G.totalDegree) ∧
  ∀r t:ℕ,r≤(∑G∈S,G.totalDegree)→t≤(∑G∈S,Raw.index G) →
   DoubleCap (∏G∈S,toE G) r t:=by
 let P:= ∏G∈S,G
 have hn:P≠0:=Finset.prod_ne_zero_iff.mpr hs
 obtain⟨hi,hd,hidx⟩:=cluster_geometry hH hs
 change Raw.index (H*P)=_ at hi
 change (H*P).totalDegree=_ at hd
 have hdeg:=(degree_factor s.ne hdiv).trans s.degree
 have hord:=(index_factor s.ne hdiv).trans s.order
 rw[hd] at hdeg
 rw[hi] at hord
 rw[index_mul hH hn] at hi
 rw[totalDegree_mul_of_isDomain hH hn] at hd
 refine⟨hdeg,hord,hidx,?_⟩
 intro r t hr ht
 have hι:=IsFractionRing.injective (Polynomial k) E
 have hinj:=MvPolynomial.map_injective (σ:=Coord) _ hι
 have hsup:=support_map_of_injective P hι
 have hP₀:toE P≠0:=by
  intro he
  exact hn (hinj (he.trans (map_zero toE).symm))
 have hdegP:(toE P).totalDegree=P.totalDegree:=by
  simp only[MvPolynomial.totalDegree,hsup]
 have hidxP:idx (toE P)=Raw.index P:=by
  simp only[idx,Raw.index,weightedTotalDegree,hsup]
 rw[←map_prod]
 change DoubleCap (toE P) r t
 exact⟨hP₀,by rw[hdegP];omega,by rw[hidxP];omega⟩

private theorem ridge_ge{u:ℕ}(hl:66≤u)(hu:u≤92):131≤Aster71.Tests.ridgeTop u:=by
 interval_cases u<;>decide

private theorem gather_no_small(a:Leading ρ f E F H 2069)(s:RawSeed ρ f F)
  (hu:15≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150):
  ∀G:Form k,Leading ρ f E F G 2069→9<Raw.index G:=by
 intro G hG
 by_contra! hlow
 have hd:151≤G.totalDegree:=(hall G hG).resolve_right (by omega)
 rcases hchoose with hb|hb
 · have hcop:IsRelPrime H G:=a.prime.irreducible.isRelPrime_iff_not_dvd.mpr (by
    intro hdiv
    have:=index_factor hG.prime.ne_zero hdiv
    omega)
   have hprod:=hcop.mul_dvd a.divides hG.divides
   have hdeg:=(gather_pair s a.prime.ne_zero hG.prime.ne_zero hprod).1
   omega
 · exact(Nat.not_le_of_lt (by omega:150<G.totalDegree)) (hb G hG)

private theorem gather_group_deny(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hb:132≤H.totalDegree)(hu:15≤Raw.index H)(hhi:Raw.index H≤92)
  (S:Finset (Form k))(hpair:(S:Set (Form k)).Pairwise (fun P Q=>IsRelPrime (toE P) (toE Q)))
  (hs:∀G∈S,Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350)∧Raw.index G≤9)
  (hdiv:H*(∏G∈S,G)∣F)
  (ht:(3≤(∑G∈S,Raw.index G)∧(∑G∈S,Raw.index G)≤9) ∨
   (10≤(∑G∈S,Raw.index G)∧(∑G∈S,Raw.index G)≤18))
  (hclean:cleanQuota H.totalDegree (Raw.index H) (∑G∈S,Raw.index G) ≤
   (cleanHits f jets H S).card):False:=by
 let r:= ∑G∈S,G.totalDegree
 let t:= ∑G∈S,Raw.index G
 obtain⟨hdeg,_,hindex,hcap⟩:=gather_product (E:=E) s S a.prime.ne_zero
  (fun G hG=>(hs G hG).1.prime.ne_zero) hdiv
 obtain⟨rr,tt,n,hr,ht',hn,hquota,hcost⟩:=small_group hb hu hhi hdeg hindex ht
 have hmember:∀G∈S, ∃m:ℕ,0< m∧m≤(hits f jets G).card ∧
   DualCost G.totalDegree (Raw.index G) 0 0 m
    (occupancy 144500 63000 G.totalDegree (Raw.index G) 0 0 0 144500 +
     ((G.totalDegree+2*Raw.index G:ℕ):ℚ)*clusterFee):=by
  intro G hg
  obtain⟨lead,he,hug⟩:=hs G hg
  have hlow:3≤Raw.index G:=lead.incidence.mem_index lead.active
  have hbg:G.totalDegree≤r:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hg
  have hm:1350*Raw.index G*1000000000000≤(hits f jets G).card:=
   he.large.le.trans (card_le_card (sites_subset ..))
  exact⟨_,by omega,hm,small_member (by change H.totalDegree+r≤292 at hdeg;omega)
   hlow hug lead.incidence.index_le⟩
 refine a.group_deny g fit S (fun G hG=>(hs G hG).1) (fun P hp Q hq hne=>hpair hp hq hne)
  (hcap rr tt hr ht') hn (hquota.trans hclean) clusterFee hmember hcost ?_
 rw[Finset.sum_add_distrib,←Finset.mul_sum]
 change midLongSum-((r+2*t:ℕ):ℚ)*clusterFee+((r+2*t:ℕ):ℚ)*clusterFee≤ midLongSum
 exact(sub_add_cancel ..).le

private theorem cluster_front{x R j:ℕ}(hj:j≤9)(hjR:j≤R)
  (h:x+1350*R*1000000000000+719*9*1000000000000<264939000000000000):
  x+smallSpend j+1350*(R-j)*1000000000000+292<264940000000000000:=by
 have hspend:2069*j+1350*(R-j)≤1350*R+719*9:=by
  calc
   _=1350*(j+(R-j))+719*j:=by ring
   _≤_:=by rw[Nat.add_sub_of_le hjR];exact Nat.add_le_add_left (Nat.mul_le_mul_left 719 hj) _
 calc
  _=x+(2069*j+1350*(R-j))*1000000000000+292:=by simp only[smallSpend,add_mul,add_assoc]
  _≤x+(1350*R+719*9)*1000000000000+292:=
   Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right 1000000000000 hspend) x) 292
  _=(x+1350*R*1000000000000+719*9*1000000000000)+292:=by simp only[add_mul,add_assoc]
  _<264939000000000000+292:=Nat.add_lt_add_right h 292
  _≤_:=by decide

private theorem cluster_quota_compare(R:ℕ):
  min 195000 (264939-2069*R)*1000000000000≤ min 195000000000000000 (264939000000000000-smallSpend R):=by
 unfold smallSpend
 omega

private theorem short_open{x R:ℕ}
  (h:¬ x+1350*R*1000000000000+719*9*1000000000000<264939000000000000):
  264939000000000000-1350*R*1000000000000-719*9*1000000000000≤x:=by omega

private theorem short_quota_compare(R:ℕ):
  (264939-1350*R-719*18)*1000000000000≤264939000000000000-1350*R*1000000000000-719*18*1000000000000:=by omega

private theorem ample_rest{x R y:ℕ}(hcount:x+y=264940000000000000)
  (h:¬ 264939000000000000-smallSpend R≤x):292+2069*R*1000000000000<y:=by
 unfold smallSpend at h
 omega

private theorem rest_margin{x y:ℕ}(hcount:x+y=264940000000000000):
  264939000000000000-x≤y-293:=by omega

theorem Leading.gather_large(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (h:151≤H.totalDegree∨66≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150):
  ∃(G:Form k) (j:ℕ),j≤9∧10≤Raw.index G∧j+Raw.index G≤clusterRoom H ∧
   Leading ρ f E F G 1350∧Excess f jets F H G (fee 1350)∧clusterRatio f jets H G j:=by
 have hu:15≤Raw.index H:=by
  by_contra! hlo
  have hb:151≤H.totalDegree:=h.resolve_right (by omega)
  by_cases hl:5≤Raw.index H
  · exact(Nat.not_le_of_lt hlo) (a.plain_floor g fit hl (by omega) hb).1
  have hd:=a.deep_early g fit Dp (by omega)
  omega
 have hhi:Raw.index H≤92:=by
  by_cases hq:65≤Raw.index H
  · exact(a.ridge_bound g fit hq).1
  omega
 have hb:132≤H.totalDegree:=by
  rcases h with hb|hi
  · omega
  exact Nat.succ_le_of_lt ((ridge_ge hi hhi).trans_lt (a.ridge_bound g fit (by omega)).2)
 have hsmall:=gather_no_small a s hu hall hchoose
 by_cases hx:264939000000000000-smallSpend (clusterRoom H)≤(hits f jets H).card
 · by_cases hready:(hits f jets H).card+1350*clusterRoom H*1000000000000+719*9*1000000000000 <
     264939000000000000
   · have hfront:∀j≤9,j≤clusterRoom H →
       (hits f jets H).card+smallSpend j+1350*(clusterRoom H-j)*1000000000000+292 <
        264940000000000000:=fun _ hj hjR=>cluster_front hj hjR hready
     rcases a.cluster 9 g fit s hc hsmall hfront with hlarge|⟨S,hpair,hs,ht₀,ht₁,hdiv⟩
     · exact hlarge
     have hcap:∀G∈S,(hits f jets G).card≤ smallSpend (Raw.index G):=by
      intro G hG
      apply le_of_not_gt
      intro hpay
      exact(not_lt_of_ge (hs G hG).2.2.1) (hsmall G
       (prime_leading g s (hs G hG).1.toAtom Dp hpay))
     have hclean:=cleanHits_cluster (E:=E) (ρ:=ρ) (f:=f) (F:=F) S hx ht₁ hcap
      (fun G hG=>⟨(hs G hG).2.1,(hs G hG).2.2.2⟩)
     have hquota:cleanQuota H.totalDegree (Raw.index H) (∑G∈S,Raw.index G) ≤
       (cleanHits f jets H S).card:=by
      refine le_trans ?_ hclean
      unfold cleanQuota
      rw[if_neg (by omega:¬ (∑G∈S,Raw.index G)≤9)]
      change min 195000 (264939-2069*clusterRoom H)*1000000000000≤_
      exact cluster_quota_compare (clusterRoom H)
     exact False.elim (gather_group_deny a g fit s hb hu hhi S hpair
      (fun G hG=>⟨(hs G hG).1,(hs G hG).2.1,(hs G hG).2.2.1⟩) hdiv
      (Or.inr ⟨ht₀,ht₁⟩) hquota)
   · obtain⟨G,hG,he,hr⟩:=a.spill_ratio g fit s hc (a.room g fit h)
     have hroomG:=(gather_pair s a.prime.ne_zero he.prime.ne_zero he.joint).2
     by_cases hlarge:10≤Raw.index G
     · exact⟨G,0,by decide,hlarge,by simpa using hroomG,hG,he,by simpa[clusterRatio,smallSpend,clusterRoom] using hr⟩
     have ht:Raw.index G≤9:=by omega
     have hcap:(hits f jets G).card≤ smallSpend (Raw.index G):=by
      apply le_of_not_gt
      intro hpay
      exact(not_lt_of_ge ht) (hsmall G (prime_leading g s hG.toAtom Dp hpay))
     have hclean:=cleanHits_short (E:=E) (ρ:=ρ) (f:=f) (F:=F) (H:=H) {G} (short_open hready)
      (by simpa using ht) (by simpa using hcap) (by simpa using he)
     have hquota:cleanQuota H.totalDegree (Raw.index H) (∑P∈({G}:Finset (Form k)),Raw.index P) ≤
       (cleanHits f jets H {G}).card:=by
      refine le_trans ?_ hclean
      unfold cleanQuota
      simp only[sum_singleton,if_pos ht]
      change (264939-1350*clusterRoom H-719*18)*1000000000000≤_
      exact short_quota_compare (clusterRoom H)
     have hmin:3≤Raw.index G:=hG.incidence.mem_index hG.active
     exact False.elim (gather_group_deny a g fit s hb hu hhi {G} (by simp[Set.Pairwise])
      (by simpa using And.intro hG (And.intro he ht)) (by simpa using he.joint)
      (Or.inl (by simpa using And.intro hmin ht)) hquota)
 · have hcount:=(sum_rest f jets H).trans hc
   have hready:=ample_rest hcount hx
   obtain⟨G,he,hr⟩:=more_ratio (c:=2069) (D:=H) g fit s a.divides hready
   have hpay:2069*Raw.index G*1000000000000<(sites f jets H G).card:=he.large
   have hG:=prime_leading (c:=2069) g s he.toAtom Dp
    (hpay.trans_le (card_le_card (sites_subset f jets H G)))
   have hpair:=gather_pair s a.prime.ne_zero he.prime.ne_zero he.joint
   have ht:66≤Raw.index G:=by
    apply(hall G hG).resolve_left
    rcases hchoose with hb'|hb'
    · have:=hpair.1
      omega
    · have:=hb' G hG
      omega
   have hmin:=Nat.mul_le_mul_right 1000000000000 (Nat.mul_le_mul_right (Raw.index G)
    (by decide:1350≤2069))
   have he':Excess f jets F H G (fee 1350):=⟨he.toAtom,he.joint,hmin.trans_lt hpay⟩
   refine⟨G,0,by decide,(by decide:10≤66).trans ht,by simpa using hpair.2,
    prime_early (c:=1350) g s he'.toAtom le_rfl
     (he'.large.trans_le (card_le_card (sites_subset f jets H G))),he',?_⟩
   have hrem:=rest_margin hcount
   unfold clusterRatio smallSpend
   simp only[mul_zero,zero_mul,Nat.sub_zero]
   exact(Nat.mul_le_mul_right _ hrem).trans hr

end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
def clusterDelta(R t κ:ℕ):=(2069-κ)*min 9 (R-t)

private theorem cluster_margin{R t j x off κ:ℕ}
  (ht:0<t)(hj:j≤9)(hr:j+t≤R)
  (ratio:(264939000000000000-x-2069*j*1000000000000)*t≤off*(R-j))
  (hκ:off≤κ*t*1000000000000):
  264939000000000000≤x+off+(κ*(R-t)+clusterDelta R t κ)*1000000000000:=by
 have h₀:264939000000000000*t≤x*t+2069*j*1000000000000*t+off*(R-j):=by
  rw[Nat.sub_mul,Nat.sub_mul] at ratio
  omega
 have hδ:2069*j≤κ*j+clusterDelta R t κ:=by
  have he:=Nat.mul_le_mul_right j (show 2069≤κ+(2069-κ) by omega)
  rw[add_mul] at he
  exact he.trans (Nat.add_le_add_left
   (Nat.mul_le_mul_left _ (le_min hj (by omega:j≤R-t))) _)
 have ht':2069*j+κ*(R-j-t)≤κ*(R-t)+clusterDelta R t κ:=by
  have hz:κ*(R-t)=κ*j+κ*(R-j-t):=by rw[←mul_add];congr 1;omega
  omega
 apply le_of_mul_le_mul_right _ ht
 apply h₀.trans
 have hu:=Nat.mul_le_mul_right (R-j-t) hκ
 have hq:off*(R-j)=off*t+off*(R-j-t):=by rw[←mul_add];congr 1;omega
 rw[hq]
 calc
  _≤x*t+2069*j*1000000000000*t+(off*t+κ*t*1000000000000*(R-j-t)):=
   Nat.add_le_add_left (Nat.add_le_add_left hu _) _
  _=(x+off+(2069*j+κ*(R-j-t))*1000000000000)*t:=by ring
  _≤_:=Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht') _)

theorem cluster_pair{R t j x off y x' κ lam:ℕ}
  (ht:0<t)(hj:j≤9)(hr:j+t≤R)
  (ratio:(264939000000000000-x-2069*j*1000000000000)*t≤off*(R-j))
  (hκ:off≤κ*t*1000000000000)(hlam:y≤lam*t*1000000000000)
  (heq:x+off=x'+y):
  (264939-(κ*R+clusterDelta R t κ))*1000000000000≤x ∧
  (264939-(κ*(R-t)+lam*t+clusterDelta R t κ))*1000000000000≤x':=by
 have h:=cluster_margin ht hj hr ratio hκ
 have hv:κ*R=κ*(R-t)+κ*t:=by rw[←mul_add,Nat.sub_add_cancel (by omega:t≤R)]
 rw[heq] at h
 constructor
 · rw[Nat.sub_mul,hv]
   omega
 · rw[Nat.sub_mul]
   omega

theorem cluster_pair_common{R t j x off y x' κ:ℕ}
  (ht:0<t)(hj:j≤9)(hr:j+t≤R)
  (ratio:(264939000000000000-x-2069*j*1000000000000)*t≤off*(R-j))
  (hκ:off≤κ*t*1000000000000)(hκ':y≤κ*t*1000000000000)
  (heq:x+off=x'+y):
  (264939-κ*R-(2069-κ)*9)*1000000000000≤x ∧
  (264939-κ*R-(2069-κ)*9)*1000000000000≤x':=by
 obtain⟨hx,hx'⟩:=cluster_pair ht hj hr ratio hκ hκ' heq
 rw[←mul_add,Nat.sub_add_cancel (by omega:t≤R)] at hx'
 have hd:clusterDelta R t κ≤(2069-κ)*9:=
  Nat.mul_le_mul_left _ (min_le_left _ _)
 rw[Nat.sub_mul,Nat.sub_mul]
 rw[Nat.sub_mul] at hx hx'
 omega


theorem hits_sites_exchange(f:Family)(y:K→ Coord→E)(H G:Form k):
  (hits f y H).card+(sites f y H G).card=(sites f y G H).card+(hits f y G).card:=by
 have hr (A B:Form k):sites f y A B=hits f y B \ hits f y A:=by
  ext z
  simp only[site_mem,mem_sdiff,hits,locus,mem_filter,ne_eq]
  tauto
 rw[hr,hr]
 have hs:=Finset.card_sdiff_add_card_inter (hits f y H) (hits f y G)
 have ht:=Finset.card_sdiff_add_card_inter (hits f y G) (hits f y H)
 rw[inter_comm] at ht
 omega

theorem cluster_pair_sites{G:Form k}{j κ lam:ℕ}(h:clusterRatio f jets H G j)
  (hj:j≤9)(hr:j+Raw.index G≤clusterRoom H)(ht:0<Raw.index G)
  (hκ:(sites f jets H G).card≤κ*Raw.index G*1000000000000)
  (hlam:(hits f jets G).card≤lam*Raw.index G*1000000000000):
  (264939-(κ*clusterRoom H+clusterDelta (clusterRoom H) (Raw.index G) κ))*1000000000000 ≤
   (hits f jets H).card ∧
  (264939-(κ*(clusterRoom H-Raw.index G)+lam*Raw.index G+
    clusterDelta (clusterRoom H) (Raw.index G) κ))*1000000000000 ≤
   (sites f jets G H).card:=
 cluster_pair ht hj hr h hκ hlam (hits_sites_exchange f jets H G)

theorem cluster_pair_sites_common{G:Form k}{j κ:ℕ}(h:clusterRatio f jets H G j)
  (hj:j≤9)(hr:j+Raw.index G≤clusterRoom H)(ht:0<Raw.index G)
  (hκ:(hits f jets G).card≤κ*Raw.index G*1000000000000):
  (264939-κ*clusterRoom H-(2069-κ)*9)*1000000000000≤(hits f jets H).card ∧
  (264939-κ*clusterRoom H-(2069-κ)*9)*1000000000000≤(sites f jets G H).card:=
 cluster_pair_common ht hj hr h ((Finset.card_le_card (sites_subset ..)).trans hκ) hκ
  (hits_sites_exchange f jets H G)
end
end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
theorem ridge_exception{b u:ℕ}(hl:66≤u)(hu:u≤92)
  (hr:ridgeTop u<b)(hb:b≤141):
  132≤b∧u≤67 ∧
   (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
   ThinLicensed 144500 63000 b u 0 0 0 (2095*u*1000000000000) 6160000000 midLongSum:=by
 have h67:u≤67:=by
  by_contra! hx
  have hi:143≤ridgeTop u:=by interval_cases u<;>decide
  omega
 interval_cases u
 · change 131<b at hr
   have hm:coupledLight 132 66 0 0 0:=by decide+kernel
   have hw:ridgeWindowI ⟨132,141,5920,5920,194400669789,1,1⟩
     66 0 0 0 (2095*66*1000000000000) 6160000000:=by decide+kernel
   exact⟨hr,h67,hm.sound hr,hw.sound Dp hr hb⟩
 · change 137<b at hr
   have hm:coupledLight 138 67 0 0 0:=by decide+kernel
   have hw:ridgeWindowI ⟨138,141,5920,5920,197060895910,1,1⟩
     67 0 0 0 (2095*67*1000000000000) 6160000000:=by decide+kernel
   exact⟨by omega,h67,hm.sound hr,hw.sound Dp hr hb⟩

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
section
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{f:Family}
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
theorem Leading.gather_lambda2095(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (h:151≤H.totalDegree∨66≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150)
  (b:Leading ρ f E F G 1350)(e:Excess f jets F H G (fee 1350)):
  (hits f jets G).card≤2095*Raw.index G*1000000000000 ∧
   ((hits f jets G).card≤2069*Raw.index G*1000000000000 ∨
    (132≤G.totalDegree∧G.totalDegree≤141∧66≤Raw.index G ∧
     Raw.index G≤67∧H.totalDegree≤160)):=by
 by_cases hsmall:(hits f jets G).card≤2069*Raw.index G*1000000000000
 · exact⟨hsmall.trans (by omega),Or.inl hsmall⟩
 have x:Leading ρ f E F G 2069:=
  ⟨b.toAtom,b.incidence,b.degree,b.weight,b.box,b.active,b.short,lt_of_not_ge hsmall⟩
 have hdeg:=(degree_factor s.ne e.joint).trans s.degree
 have hw:=(index_factor s.ne e.joint).trans s.order
 rw[totalDegree_mul_of_isDomain a.prime.ne_zero b.prime.ne_zero] at hdeg
 rw[index_mul a.prime.ne_zero b.prime.ne_zero] at hw
 have ht:66≤Raw.index G:=(hall G x).resolve_left (by
  rcases hchoose with h₁|h₁
  · omega
  have:=h₁ G x
  omega)
 have hr:G.totalDegree≤141:=by omega
 obtain⟨hu,hb⟩:=x.ridge_bound g fit (by omega)
 obtain⟨h₁,h₂,h₃,h₄⟩:=Tests.ridge_exception ht hu hb hr
 have hcost:=x.ridge_cost g fit (by omega) h₃ (n:=2095*Raw.index G*1000000000000)
  (by omega) h₄
 exact⟨hcost.le,Or.inr ⟨h₁,hr,ht,h₂,by omega⟩⟩



end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
variable{b u r t n m i:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
def lambdaNeed(u:ℕ):=(264939-2095*(128-u))*1000000000000

def lambdaBook(d:JointOffer)(t:ℕ):ℕ→ List JointOffer→Bool
 | i,[]=>decide (128<t+i)
 | i,e::es=>decide (e.gate.win.lo≤151∧292-d.gate.win.lo≤e.gate.win.hi ∧
    d.pair e t i (2069*t*1000000000000) (lambdaNeed i)) && lambdaBook d t (i+1) es

theorem lambdaBook.sound{d:JointOffer}{es:List JointOffer}
  (h:lambdaBook d t i es=true)(h₁:d.gate.win.lo≤r)(h₂:r≤d.gate.win.hi)
  (hb:151≤b)(hd:b+r≤292)(hi:i≤u)(hu:t+u≤128):
  DualGrant r t b u (2069*t*1000000000000) (lambdaNeed u):=by
 induction es generalizing i with
 | nil=>simp only[lambdaBook,decide_eq_true_eq] at h;omega
 | cons e es ih=>
  simp only[lambdaBook,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases hi.eq_or_lt with he|he
  · subst i
    exact JointOffer.pair_sound h.1.2.2 h₁ h₂ (h.1.1.trans hb)
     (le_trans (by omega) h.1.2.1)
  exact ih h.2 he

def lambdaRows66_132:List JointOffer:=[
⟨⟨1,⟨151,160,6000,6360,51548144901,8,9⟩⟩,56509897493274563548⟩,
⟨⟨1,⟨151,160,6000,6360,53814500453,9,9⟩⟩,56903261444731835912⟩,
⟨⟨1,⟨151,160,6000,6360,56130892044,9,9⟩⟩,57287336009249972028⟩,
⟨⟨1,⟨151,160,6000,6360,58497577798,9,10⟩⟩,57663245968242424626⟩,
⟨⟨1,⟨151,160,6000,6360,60914780638,9,10⟩⟩,58032019664404858237⟩,
⟨⟨1,⟨151,160,6000,6360,63382690575,10,10⟩⟩,58412518663362469352⟩,
⟨⟨1,⟨151,160,6000,6360,65901466856,10,11⟩⟩,58802388240613058544⟩,
⟨⟨1,⟨151,160,6000,6360,68471239973,10,11⟩⟩,59188878813021149125⟩,
⟨⟨2,⟨151,160,5920,5920,133903208363,15,15⟩⟩,59571538255285267733⟩,
⟨⟨2,⟨151,160,5920,5920,136569352389,15,15⟩⟩,59868050800913804779⟩,
⟨⟨2,⟨151,160,5920,5920,139235472897,15,15⟩⟩,60163960673411455387⟩,
⟨⟨2,⟨151,160,5920,5920,141901756673,15,15⟩⟩,60459187886197523960⟩,
⟨⟨2,⟨151,160,5920,5920,144568376724,15,15⟩⟩,60753658613988349083⟩,
⟨⟨2,⟨151,160,5920,5920,147235493521,15,15⟩⟩,61047304723222810481⟩,
⟨⟨2,⟨151,160,5920,5920,149903256111,15,16⟩⟩,61340063346852945738⟩,
⟨⟨2,⟨151,160,5920,5920,152571803109,15,16⟩⟩,61631876499006350801⟩,
⟨⟨2,⟨151,160,5920,5920,155241263587,15,16⟩⟩,61922690725584864017⟩,
⟨⟨2,⟨151,160,5920,5920,157911757878,15,16⟩⟩,62212456787316616137⟩,
⟨⟨2,⟨151,160,5920,5920,160583398289,15,16⟩⟩,62501129372029432972⟩,
⟨⟨2,⟨151,160,5920,5920,163256289755,15,16⟩⟩,62788666833504100720⟩,
⟨⟨2,⟨151,160,5920,5920,165930530422,15,16⟩⟩,63075030954293152857⟩,
⟨⟨2,⟨151,160,5920,5920,168606212177,15,16⟩⟩,63360186730346632653⟩,
⟨⟨2,⟨151,160,5920,5920,171283421132,15,16⟩⟩,63644102175453332826⟩,
⟨⟨2,⟨151,160,5920,5920,173962238061,15,16⟩⟩,63926748143655581188⟩,
⟨⟨2,⟨151,160,5920,5920,176642738792,16,16⟩⟩,64208098164281387653⟩,
⟨⟨2,⟨151,160,5920,5920,179324994575,16,16⟩⟩,64488128267960151166⟩,
⟨⟨2,⟨151,160,5920,5920,182009072412,16,16⟩⟩,64767813833210620354⟩,
⟨⟨2,⟨151,160,5920,5920,184695035355,16,16⟩⟩,65046210990060496682⟩,
⟨⟨2,⟨151,160,5920,5920,187382942787,16,16⟩⟩,65323268191991416308⟩]
set_option maxHeartbeats 35000000 in
theorem lambdaReady66_132:lambdaBook ⟨⟨2,⟨132,137,5920,5920,192303202408,1,1⟩⟩,609709798040103903917⟩ 66 34 lambdaRows66_132=true:=Kq

def lambdaRows66_138:List JointOffer:=[
⟨⟨1,⟨151,154,6000,6120,50139566469,8,8⟩⟩,54179166690912546662⟩,
⟨⟨1,⟨151,154,6000,6120,52327841187,9,9⟩⟩,54585665127532827545⟩,
⟨⟨1,⟨151,154,6000,6120,54563684464,9,9⟩⟩,54983326875065484824⟩,
⟨⟨1,⟨151,154,6000,6120,56847344447,9,9⟩⟩,55373251773502640091⟩,
⟨⟨1,⟨151,154,6000,6120,59179035118,9,10⟩⟩,55756447610392163708⟩,
⟨⟨1,⟨151,154,6000,6120,61558938454,10,10⟩⟩,56133839635617342592⟩,
⟨⟨1,⟨151,154,6000,6120,63987206459,10,10⟩⟩,56527294442342065577⟩,
⟨⟨1,⟨151,154,6000,6120,66463963071,11,11⟩⟩,56926635808338409595⟩,
⟨⟨1,⟨151,154,6000,6120,68989305945,11,11⟩⟩,57323600331802257398⟩,
⟨⟨1,⟨151,154,6000,6120,71563308122,11,11⟩⟩,57718832367092733868⟩,
⟨⟨1,⟨151,154,6000,6120,74186019584,11,12⟩⟩,58112929293093178976⟩,
⟨⟨1,⟨151,154,6000,6120,76857468707,12,12⟩⟩,58506446207264097646⟩,
⟨⟨1,⟨151,154,6000,6120,79577663615,12,12⟩⟩,58911110412106521162⟩,
⟨⟨1,⟨151,154,6000,6120,82346593435,13,13⟩⟩,59320916359876124900⟩,
⟨⟨2,⟨151,154,5920,5920,148370151136,15,15⟩⟩,59730013933795831099⟩,
⟨⟨2,⟨151,154,5920,5920,151026322305,15,15⟩⟩,60025172799644498400⟩,
⟨⟨2,⟨151,154,5920,5920,153683550175,15,15⟩⟩,60319237158861690466⟩,
⟨⟨2,⟨151,154,5920,5920,156341949197,15,15⟩⟩,60612162100341235716⟩,
⟨⟨2,⟨151,154,5920,5920,159001626144,15,15⟩⟩,60903906379049057591⟩,
⟨⟨2,⟨151,154,5920,5920,161662680734,15,15⟩⟩,61194432157297777440⟩,
⟨⟨2,⟨151,154,5920,5920,164325206191,15,16⟩⟩,61483704769772670439⟩,
⟨⟨2,⟨151,154,5920,5920,166989289759,15,16⟩⟩,61771692510125876921⟩,
⟨⟨2,⟨151,154,5920,5920,169655013158,15,16⟩⟩,62058366437044293522⟩,
⟨⟨2,⟨151,154,5920,5920,172322453007,15,16⟩⟩,62343700198128858916⟩,
⟨⟨2,⟨151,154,5920,5920,174991681205,16,16⟩⟩,62627669869903698432⟩,
⟨⟨2,⟨151,154,5920,5920,177662765276,16,16⟩⟩,62910253812527033138⟩,
⟨⟨2,⟨151,154,5920,5920,180335768690,16,16⟩⟩,63191432537958066994⟩,
⟨⟨2,⟨151,154,5920,5920,183010751147,16,16⟩⟩,63471188589760477642⟩,
⟨⟨2,⟨151,154,5920,5920,185687768846,16,16⟩⟩,63749506422937711633⟩]
set_option maxHeartbeats 35000000 in
theorem lambdaReady66_138:lambdaBook ⟨⟨2,⟨138,141,5920,5920,193467447432,1,1⟩⟩,613941981399992801731⟩ 66 34 lambdaRows66_138=true:=Kq

def lambdaRows67_132:List JointOffer:=[
⟨⟨1,⟨151,160,6000,6360,51548144901,8,9⟩⟩,55519688455992694424⟩,
⟨⟨1,⟨151,160,6000,6360,53814500453,9,9⟩⟩,55911170435972985617⟩,
⟨⟨1,⟨151,160,6000,6360,56130892044,9,9⟩⟩,56293741842166257875⟩,
⟨⟨1,⟨151,160,6000,6360,58497577798,9,10⟩⟩,56668493227784236632⟩,
⟨⟨1,⟨151,160,6000,6360,60914780638,10,10⟩⟩,57036421656617431078⟩,
⟨⟨1,⟨151,160,6000,6360,63382690575,10,10⟩⟩,57416142886879132565⟩,
⟨⟨1,⟨151,160,6000,6360,65901466856,10,11⟩⟩,57804630746609569961⟩,
⟨⟨1,⟨151,160,6000,6360,68471239973,11,11⟩⟩,58189942998036637888⟩,
⟨⟨1,⟨151,160,6000,6360,71092113541,11,11⟩⟩,58572763141985124884⟩,
⟨⟨2,⟨151,160,5920,5920,136569352389,15,15⟩⟩,58915316941294480053⟩,
⟨⟨2,⟨151,160,5920,5920,139235472897,15,15⟩⟩,59213094446664344985⟩,
⟨⟨2,⟨151,160,5920,5920,141901756673,15,15⟩⟩,59510085543943041464⟩,
⟨⟨2,⟨151,160,5920,5920,144568376724,15,15⟩⟩,59806222027661808773⟩,
⟨⟨2,⟨151,160,5920,5920,147235493521,15,16⟩⟩,60101441045001137262⟩,
⟨⟨2,⟨151,160,5920,5920,149903256111,15,16⟩⟩,60395684698654580984⟩,
⟨⟨2,⟨151,160,5920,5920,152571803109,15,16⟩⟩,60688899687015175231⟩,
⟨⟨2,⟨151,160,5920,5920,155241263587,15,16⟩⟩,60981036978011930980⟩,
⟨⟨2,⟨151,160,5920,5920,157911757878,15,16⟩⟩,61272051513350622763⟩,
⟨⟨2,⟨151,160,5920,5920,160583398289,15,16⟩⟩,61561901940134437369⟩,
⟨⟨2,⟨151,160,5920,5920,163256289755,15,16⟩⟩,61850550367399637898⟩,
⟨⟨2,⟨151,160,5920,5920,165930530422,15,16⟩⟩,62137962145111154726⟩,
⟨⟨2,⟨151,160,5920,5920,168606212177,15,16⟩⟩,62424105663607542088⟩,
⟨⟨2,⟨151,160,5920,5920,171283421132,15,16⟩⟩,62708952171620523171⟩,
⟨⟨2,⟨151,160,5920,5920,173962238061,15,16⟩⟩,62992475607555914765⟩,
⟨⟨2,⟨151,160,5920,5920,176642738792,16,16⟩⟩,63274652422444555674⟩,
⟨⟨2,⟨151,160,5920,5920,179324994575,16,16⟩⟩,63555556416790368362⟩,
⟨⟨2,⟨151,160,5920,5920,182009072412,16,16⟩⟩,63835981275923321205⟩,
⟨⟨2,⟨151,160,5920,5920,184695035355,16,16⟩⟩,64115040034551482184⟩]
set_option maxHeartbeats 35000000 in
theorem lambdaReady67_132:lambdaBook ⟨⟨2,⟨132,141,5920,5920,196116248487,1,1⟩⟩,611145011466511847395⟩ 67 34 lambdaRows67_132=true:=Kq


private theorem lambda_grant(hl:132≤r)(hr:r≤141)(ht:66≤t)(ht':t≤67)
  (hb:151≤b)(hd:b+r≤292)(hi:34≤u)(hu:t+u≤128):
  DualGrant r t b u (2069*t*1000000000000) (lambdaNeed u):=by
 interval_cases t
 · by_cases h:r≤137
   · exact lambdaBook.sound lambdaReady66_132 hl h hb hd hi hu
   exact lambdaBook.sound lambdaReady66_138 (show 138≤r by omega) hr hb hd hi hu
 exact lambdaBook.sound lambdaReady67_132 hl hr hb hd hi hu

private theorem lambda_floor(hb:151≤b)(h₁:b≤160)(h₂:5≤u)
  (h:u≤39→15≤u∧plainTop u<b):34≤u:=by
 by_contra! he
 have hi:160≤plainTop u:=by interval_cases u<;>decide
 exact(h₁.trans hi).not_gt (h (by omega)).2

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{f:Family}
local notation "jets" => fieldJet E ρ f

theorem Leading.tilt_lambda{j:ℕ}(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (h:151≤H.totalDegree∨66≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150)
  (d:Leading ρ f E F G 1350)(e:Excess f jets F H G (fee 1350))
  (hj:j≤9)(hr:j+Raw.index G≤clusterRoom H)
  (hx:clusterRatio f jets H G j):
  (hits f jets G).card≤2069*Raw.index G*1000000000000:=by
 obtain⟨hw,hb⟩:=a.gather_lambda2095 g fit s h hall hchoose d e
 rcases hb with h₀|⟨hl,hg,ht,ht',hu'⟩
 · exact h₀
 have hi:Raw.index G+Raw.index H≤128:=by
  unfold clusterRoom at hr
  omega
 have hb:151≤H.totalDegree:=h.resolve_right (by omega)
 have hu:34≤Raw.index H:=by
  by_cases hv:5≤Raw.index H
  · exact lambda_floor hb hu' hv (fun hx=>a.plain_floor g fit hv hx hb)
  have:=a.deep_early g fit Dp (by omega)
  omega
 have hd:=(degree_factor s.ne e.joint).trans s.degree
 rw[totalDegree_mul_of_isDomain a.prime.ne_zero d.prime.ne_zero] at hd
 have hcost:=lambda_grant hl hg ht ht' hb hd hu hi
 have hn:lambdaNeed (Raw.index H)≤(sites f jets G H).card:=by
  have hh:=(cluster_pair_sites_common hx hj hr (by omega) hw).2
  refine le_trans ?_ hh
  change lambdaNeed (Raw.index H)≤(264939-2095*clusterRoom H-0)*1000000000000
  rw[Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2095 (min_le_left _ _)) _)
 by_contra! hbad
 exact d.grant_deny a g fit Dp Dp (by omega)
  (by unfold lambdaNeed;omega) hbad.le hn hcost

end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{b u i n:ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
def shortReach(u:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (141< i)
 | i,D::Ds=>decide (D.lo≤ i∧reachWindowI D u 0 0 0 (1830*u*1000000000000) 6112100000) &&
   shortReach u (D.hi+1) Ds

theorem shortReach.sound{R:List Window}(ht:shortReach u i R=true)
  (hi:i≤b)(hb:b≤141)(hu:3≤u):
  ReachLicensed 144500 63000 b u 0 0 0 (1830*u*1000000000000) 6112100000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[shortReach,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[shortReach,Bool.and_eq_true,decide_eq_true_eq] at ht
  by_cases he:b≤D.hi
  · exact ht.1.2.sound hu (ht.1.1.trans hi) he
  exact ih ht.2 (by omega)

def reachSheet:ℕ→ List (List Window)→Bool
 | i,[]=>decide (113< i)
 | i,R::Rs=>decide (coupledLight ((i+2)/3) i 0 0 0) && shortReach i ((i+2)/3) R &&
   reachSheet (i+1) Rs

theorem reachSheet.sound{R:List (List Window)}(ht:reachSheet i R=true)
  (hi:i≤u)(hb:b≤141)(hu:3≤u)(hu':u≤113)(hl:u≤3*b):
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
  ReachLicensed 144500 63000 b u 0 0 0 (1830*u*1000000000000) 6112100000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[reachSheet,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[reachSheet,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),shortReach.sound ht.1.2 (by omega) hb hu⟩
  exact ih ht.2 hlt

def reachRowsUpper:List (List Window):=[
[⟨35,85,6040,6040,265099255418,1,1⟩,⟨86,141,6040,6040,285216669847,1,1⟩],
[⟨35,91,6040,6040,269880214914,1,1⟩,⟨92,141,6040,6040,287916723266,1,1⟩],
[⟨35,98,6040,6040,275044939449,1,1⟩,⟨99,141,6040,6040,290620101548,1,1⟩],
[⟨36,108,6040,6040,281325493507,1,1⟩,⟨109,141,6040,6040,293326807343,1,1⟩],
[⟨36,115,6040,6040,286542695978,1,1⟩,⟨116,141,6040,6040,296036843094,1,1⟩],
[⟨36,122,6040,6040,291784009844,1,1⟩,⟨123,141,6040,6040,298750211041,1,1⟩],
[⟨37,132,6040,6040,298153945551,1,1⟩,⟨133,141,6040,6040,301466913234,1,1⟩],
[⟨37,140,6040,6040,303817367478,1,1⟩,⟨141,141,6040,6040,304186951541,1,1⟩],
[⟨37,141,6040,6040,306910327655,1,1⟩],
[⟨38,141,6040,6040,309637043100,1,1⟩],
[⟨38,141,6040,6040,312367099240,1,1⟩]]

set_option maxHeartbeats 15000000 in
theorem shortReady:reachSheet 103 reachRowsUpper=true:=Kq

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{f:Family}
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
theorem Leading.short_reach(a:Leading ρ f E F G 1350)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hb:G.totalDegree≤141)
  (ht:103≤Raw.index G)(ht':Raw.index G≤113):
  (hits f jets G).card≤1830*Raw.index G*1000000000000:=by
 have h:=a.incidence
 obtain⟨cheap,bound⟩:=reachSheet.sound shortReady ht hb (by omega) ht' h.index_le
 have hn:0<1830*Raw.index G*1000000000000:=by omega
 exact(h.reach_clear g (Prior.none _ _ _ _ _) (fun _ _=>by simp)
  (a.strip_access g fit Dp) a.box le_rfl hn a.active a.degree a.weight
  (no_frobenius_stop (H:=G) g h.inside) cheap bound).le

end
section
open Finset Census Aster71.Tests Aster71.Layers
variable{u t l h a c n n' m:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace TiltPost

def rect(d:TiltPost)(u t n n' m l h a c:ℕ):=
 h≤292∧c≤292∧d.ready u t n n' m l a ∧
 d.point u t n n' m l a∧d.point u t n n' m h a ∧
 d.point u t n n' m l c∧d.point u t n n' m h c

instance {d:TiltPost}:Decidable (d.rect u t n n' m l h a c):=by
 unfold rect;infer_instance

end TiltPost

namespace Auto

def minDegree(u:ℕ):=
 if u<66 then plainTop u+1 else ridgeTop u+1

def maxRate(t:ℕ):=if 103≤t then 1830 else 2069
def room(u b:ℕ):=min (128-u) (3*(292-b))

structure Cell where
 b:ℕ
 h:ℕ
 r:ℕ
 s:ℕ
 i:ℕ
 j:ℕ
 l:ℕ
 o:ℕ

namespace Cell

def clip(q:Cell):Cell:=
 ⟨q.b,min q.h (292-q.r),q.r,min q.s (292-q.b),q.i,min q.j q.o,max q.l q.i,q.o⟩

def start(u t:ℕ):=
 clip ⟨minDegree u,292,(t+2)/3,160,1350,maxRate t,1350,maxRate t⟩

def low(q:Cell)(k:ℕ):=
 clip (if k=0 then { q with h:=(q.b+q.h)/2 }
  else if k=1 then { q with s:=(q.r+q.s)/2 }
  else if k=2 then { q with j:=(q.i+q.j)/2 }
  else { q with o:=(q.l+q.o)/2 })

def high(q:Cell)(k:ℕ):=
 clip (if k=0 then { q with b:=(q.b+q.h)/2+1 }
  else if k=1 then { q with r:=(q.r+q.s)/2+1 }
  else if k=2 then { q with i:=(q.i+q.j)/2 }
  else { q with l:=(q.l+q.o)/2 })

def total(q:Cell)(u t:ℕ):=
 let R:=room u q.b
 max (2069*u) (264939-(q.j*R+clusterDelta R t q.j))*1000000000000

def pure(q:Cell)(u t:ℕ):=
 let R:=room u q.b
 max (2069*u-(q.o-q.i)*t) (264939-(q.j*(R-t)+q.o*t+clusterDelta R t q.j))*1000000000000

def full(q:Cell)(t:ℕ):=q.l*t*1000000000000
def off(q:Cell)(t:ℕ):=q.i*t*1000000000000
def shared(q:Cell)(t:ℕ):=(q.l-q.j)*t*1000000000000

def corner(b h u r s t x y m z:ℕ):Prop:=
 let d:=Quote.offer h u s t x y m (z%16) (z/16)
 if s=292-b then d.check u t x y m b h r else d.rect u t x y m b h r s

instance {b h u r s t x y m z:ℕ}:Decidable (corner b h u r s t x y m z):=by
 unfold corner;dsimp only;infer_instance

def test(q:Cell)(u t k z:ℕ):Prop:=
 if k=4 then dual q.b q.h u q.r q.s t (q.total u t) (q.off t) z
 else if k=5 then dual q.r q.s t q.b q.h u (q.full t) (q.pure u t) z
 else if k=6 then zip q.b q.h u q.r q.s t (q.pure u t) (q.off t) z
 else if z%2=0 then corner q.b q.h u q.r q.s t (q.pure u t) (q.off t) (q.shared t) (z/2)
 else corner q.r q.s t q.b q.h u (q.off t) (q.pure u t) (q.shared t) (z/2)

-- Joint arithmetic evaluators. atomN uses the Nat.casesOn technique
-- suggested by the description of public submission #1005 to evaluate
-- integer arguments before sharing them. Each shortcut is proved equal
-- to its reference definition below. The certificates remain unchanged.

section
set_option maxHeartbeats 200000
set_option maxRecDepth 40000
set_option linter.all false
namespace JEval

local infix:50 " ≤ᵇ " => Nat.ble
local infix:50 " <ᵇ " => Nat.blt
local infix:50 " =ᵇ " => Nat.beq

theorem jcond_eq {α:Type} (b:Bool) (x y:α) :
 (bif b then x else y)=(if b=true then x else y):=by cases b <;> rfl
theorem jif_eq (p:Prop)[Decidable p](x y:Bool) :
 ((if p then x else y)=true)=(if p then x=true else y=true):=by split <;> rfl
def jGuard (m l:ℕ)(b:Bool) := (l <ᵇ m) || b
theorem jGuard_eq (m l:ℕ)(b:Bool) : (jGuard m l b=true) ↔ (m≤l → b=true):=by
 by_cases h:m≤l
 · simp [jGuard,Nat.blt_eq,Nat.not_lt_of_ge h,h]
 · simp [jGuard,Nat.blt_eq,Nat.lt_of_not_ge h,h]

variable {a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ} {D:Window}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
def atomN {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def jflipN(x:PairN):PairN:=(x.2,x.1)

def jplusN(x y:PairN):PairN:=(x.1 +ₙ y.1,x.2 +ₙ y.2)

def jtimesN(x y:PairN):PairN:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)

def jbin(n k:ℕ):=n.descFactorial k /ₙ k.factorial

def jseries(n:ℕ)(f:ℕ→ PairN):PairN:=
 atomN n fun n =>
 bif n =ᵇ 0 then (0,0) else
 let b:=(((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2)
 let c:=(((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6)
 let d:=(((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24)
 let e:=(((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120)
 jplusN (jtimesN (n +ₙ c +ₙ e,b +ₙ d) (f 0))
  (jplusN (jtimesN (b +ₙ 3 *ₙ d,2 *ₙ c +ₙ 4 *ₙ e) (f 1))
   (jplusN (jtimesN (c +ₙ 6 *ₙ e,3 *ₙ d) (f 2))
    (jplusN (jtimesN (d,4 *ₙ e) (f 3)) (jtimesN (e,0) (f 4)))))

def jlane(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m

def jgrouped(n m:ℕ)(f:ℕ→ PairN):=
 bif n =ᵇ 0 then (0,0) else
  totalN (fun r=>jseries (jlane n m r) (fun i=>f (r +ₙ m *ₙ i))) m



def jadjOne(x:ℕ):PairN:=
 (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4) +ₙ 54 *ₙ (x %ₙ 2),0)

def jadjTwo(x:ℕ):PairN:=
 (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2 +ₙ 27 *ₙ (x %ₙ 2) *ₙ (1 +ₙ 2 *ₙ x),18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)

def jadjThree(x:ℕ):PairN:=
 (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x +ₙ coefPlus (x %ₙ 6),8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2 +ₙ 32 *ₙ (x %ₙ 3) *ₙ x +ₙ 54)

def jadjust(f:ℕ→ PairN)(x y:ℕ):PairN:=
 bif y ≤ᵇ x then f (x -ₙ y) else (0,0)







def jsourceN(a b:ℕ):PairN:=
 let r:=b %ₙ 6
 (a *ₙ (24 *ₙ b ^ₙ 3 +ₙ 252 *ₙ b ^ₙ 2 +ₙ 792 *ₙ b +ₙ gradeA r) +ₙ b *ₙ gradeB r +ₙ gradeC r,11 *ₙ b ^ₙ 4 +ₙ 94 *ₙ b ^ₙ 3 +ₙ 132 *ₙ b ^ₙ 2)

def jenter(a b p q:ℕ):=
 bif q <ᵇ p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0

def jleave(a b p q n:ℕ):=
 bif p <ᵇ q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
  else bif p =ᵇ q && a <ᵇ b then 0 else n

def jclipped(f:ℕ→ PairN)(m a b p q n:ℕ):PairN:=
 let lo:=jenter a b p q
 let hi:=jleave a b p q n
 jgrouped (hi -ₙ lo) m (fun i=>f (a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)))

def jrunning(a w b u n:ℕ):PairN:=
 atomN a fun a => atomN w fun w => atomN b fun b => atomN u fun u => atomN n fun n => 
 jplusN (jplusN (jgrouped n 6 (fun i=>jsourceN (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (jclipped jadjOne 2 w (a +ₙ 1) b u n))
  (jplusN (jflipN (jclipped jadjTwo 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (jclipped jadjThree 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))

def jrubric(a b:ℕ):PairN:=
 jplusN (jplusN (jsourceN a b) (jadjust jadjOne b (a +ₙ 1)))
  (jplusN (jflipN (jadjust jadjTwo b (2 *ₙ (a +ₙ 1)))) (jadjust jadjThree b (3 *ₙ (a +ₙ 1))))

def jdebitI(a w c d:ℕ):PairN:=
 bif c ≤ᵇ a && d ≤ᵇ w then jrubric (a -ₙ c) (w -ₙ d) else (0,0)

def jtailI(a w b u n:ℕ):=
 jrunning (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))

def jheadI(a w b u z:ℕ):PairN:=
 bif z ≤ᵇ 24 then totalN (fun i=>jdebitI a w ((i +ₙ 1) *ₙ b) ((i +ₙ 1) *ₙ u)) z
 else jtailI a w b u z

def jfloorN(a w b u r t z:ℕ):PairN:=
 jplusN (jheadI a w b u z)
  (jtailI (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))

def joccI(a w b u r t z:ℕ):=
 let x:=atomN b fun b => atomN u fun u => atomN r fun r => atomN t fun t => jfloorN a w b u r t z
 (x.1 -ₙ x.2) /ₙ 864


def jBase(a w:ℕ):PairN :=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
  11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def jGrade(a w b u n r:ℕ):PairN :=
 let i := jlane n 6 r
 let x := a -ₙ r *ₙ b
 let y := w -ₙ r *ₙ u
 let v := y %ₙ 6
 let g := b *ₙ gradeA v +ₙ u *ₙ gradeB v
 (i *ₙ (x *ₙ gradeA v +ₙ y *ₙ gradeB v +ₙ gradeC v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
def jBulk(a w b u n:ℕ) :=
 jplusN (jseries n (fun i=>jBase (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (totalN (jGrade a w b u n) 6)

def jAOne(x:ℕ):PairN := (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def jATwo(x:ℕ):PairN := (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def jAThree(x:ℕ):PairN := (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def jROne(x p q n:ℕ):PairN := (n *ₙ 54 *ₙ (x %ₙ 2),0)
def jRTwo(x p q n:ℕ):PairN :=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)), r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def jRThree(x p q n:ℕ):PairN :=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (coefPlus (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
  n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def jCut(f:ℕ→PairN)(g:ℕ→ℕ→ℕ→ℕ→PairN)(m a b p q n:ℕ): PairN :=
 let lo:=jenter a b p q
 let n0:=jleave a b p q n -ₙ lo
 if n0=0 then (0,0) else
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 jplusN (jseries n0 (fun i=>f (x i))) (totalN (fun i=>g (x i) p q (jlane n0 m i)) m)
def jQuick(a w b u n:ℕ):PairN:=
 atomN a fun a => atomN w fun w => atomN b fun b => atomN u fun u => atomN n fun n => 
 jplusN (jplusN (jBulk a w b u n)
  (jCut jAOne jROne 2 w (a +ₙ 1) b u n))
  (jplusN (jflipN (jCut jATwo jRTwo 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (jCut jAThree jRThree 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))


def jOracle (b u r t : ℕ) :=
 let c:=b +ₙ r
 let d:=u +ₙ t
 let n:=min 144500 (min (144500 /ₙ c) (63000 /ₙ d))
 let x:=jQuick (144500 -ₙ c) (63000 -ₙ d) c d n
 (x.1 -ₙ x.2) /ₙ 864

def jfourthPos(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3

def jfourthNeg(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x

def jthirdPos(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2

def jthirdNeg(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3

def jpowerI(z k n m:ℕ):=
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 bif m =ᵇ 4 && 0 <ᵇ k then
  (jfourthPos k x +ₙ jfourthNeg k y -ₙ (jfourthNeg k x +ₙ jfourthPos k y)) /ₙ (30 *ₙ k)
 else bif m =ᵇ 3 && 0 <ᵇ k then
  (jthirdPos k x +ₙ jthirdNeg k y -ₙ (jthirdNeg k x +ₙ jthirdPos k y)) /ₙ (4 *ₙ k)
 else
  let g:=jseries (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2

def jnormI(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2

def jgrossI(h z k n:ℕ):=jpowerI z k n 4 /ₙ jnormI h

def jrawI(h z k f q n:ℕ):=
 jpowerI z k n 4 *ₙ f /ₙ (jnormI h *ₙ q)

def jcenterI(h z k f q n:ℕ):=
 jpowerI (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (jnormI h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)

def jpremI(h z k n:ℕ):=
 (z *ₙ jpowerI z k n 3 -ₙ jpowerI z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1

def jpremiumOK(b p t q d:ℕ):=
 p ≤ᵇ t || p ^ₙ 2 *ₙ q ≤ᵇ 4 *ₙ b *ₙ t *ₙ d



def jinsideI(a h k c z d f n t e:ℕ):=
 d *ₙ (a +ₙ 1) ≤ᵇ d *ₙ (e *ₙ jrawI h z (k +ₙ e *ₙ c) f (c *ₙ f +ₙ e *ₙ d) n) +ₙ t *ₙ c *ₙ e *ₙ (e -ₙ 1) *ₙ f

def joutsideI(h k c z d f n t e:ℕ):=
 d *ₙ (jgrossI h z (k +ₙ c) n +ₙ 1)  ≤ᵇ 
  d *ₙ jgrossI h z (k +ₙ e *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ e *ₙ (e -ₙ 1)




def jdepthBound(a r z L:ℕ):=(a +ₙ z *ₙ r) /ₙ (L +ₙ r) +ₙ 1

def jvRate(u:ℕ):=2 *ₙ u -ₙ 5

def jhv(b u s:ℕ):=
 let v:=jvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2

def jmv(b u s a w:ℕ):=
 let v:=jvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)

def jThinvRate(_:ℕ):=123

def jThinhv(b u s:ℕ):=
 let v:=jThinvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2

def jThinmv(b u s a w:ℕ):=
 let v:=jThinvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)

def jcoupledBudget:=763360751926234954250

def jcoupledLight(l u r t z:ℕ):=
 0 <ᵇ l && 0 <ᵇ u  && 
  (bif z *ₙ l ≤ᵇ 7619 && z *ₙ u ≤ᵇ 3284 then joccI 7619 3284 l u r t z
   else joccI 7619 3284 l u 0 0 0) *ₙ 46180 <ᵇ 13268297451725276013




-- Thresholds for the width of the lightweight test. Only the first
-- eighteen indices need a separate 6-bit width. The checked upper
-- range is 128. Other inputs still call the full checker.
def jLightBound(u:ℕ) :=
 if u<18 then (0x25161e8e7aeec32d77e3af3efc0 >>> (6*u))%64 else 1
def jLight(l u:ℕ) :=
 ((0 <ᵇ u) && (u ≤ᵇ 128) && (jLightBound u ≤ᵇ l)) || jcoupledLight l u 0 0 0

set_option maxHeartbeats 5000000 in
theorem jLight_checked :
 check (fun i=>jcoupledLight (jLightBound (i+1)) (i+1) 0 0 0) 128=true := by
 decide +kernel

def jportPay(A a κ d f B:ℕ):=(B -ₙ A -ₙ a -ₙ 2) *ₙ d /ₙ (κ *ₙ f)

def jportCenteredI(A h k c z d f κ n B:ℕ):=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=jcenterI h z g f q n
 A +ₙ b +ₙ 2 ≤ᵇ B && jpremiumOK b (jpremI h z g n) (jportPay A b κ d f B) q d



def jportSplitI(A h k c z d f κ n m l B:ℕ):=
 let b:=jrawI h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 let t:=jportPay A b κ d f B
 0 <ᵇ c && 2 ≤ᵇ  m && A +ₙ b +ₙ 2 ≤ᵇ B  && 
  check (fun i=>(jinsideI b h k c z d f n t (i +ₙ 2))) (m -ₙ 2)  && 
  jGuard m l (joutsideI h k c z d f n t m)



def jportEndpointI(A h k c z d f κ n m B j:ℕ):=
 bif j ≤ᵇ 2 then jportCenteredI A h k c z d f κ n B
 else jportSplitI A h k c z d f κ n (j -ₙ 2) m B



def jportValidI(mode A h k c z d f κ n m B j:ℕ):=
 0 <ᵇ h && 0 <ᵇ k && 0 <ᵇ d && 0 <ᵇ f  && 
  (bif mode =ᵇ 2 then jportEndpointI 0 h (k +ₙ c) 0 z d f κ (jdepthBound 144500 0 0 1) m B j
   else jportEndpointI (bif mode =ᵇ 0 then A else 0) h k c z d f κ n m B j)



def jportSmallI(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ):=
 let k:=jmv b u s b u
 let c:=jmv b u s r t
 let y:=jmv b u s 144503 63003
 0 <ᵇ b && 0 <ᵇ u  && 
  33 *ₙ jvRate u ≤ᵇ  s && 40 *ₙ b ≤ᵇ  s +ₙ 40 && k ≤ᵇ κ  && 
  0 <ᵇ q && 144503 *ₙ 20 *ₙ q ≤ᵇ p *ₙ s && 63003 *ₙ q ≤ᵇ p *ₙ jvRate u  && 
  117768 *ₙ y *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ κ *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ κ *ₙ f) ≤ᵇ ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 6 *ₙ f)  && 
  jportValidI mode (jOracle b u r t) (jhv b u s) k c (y +ₙ ε) (720 *ₙ n) f κ
   (jdepthBound 144500 r 0 L₀) m B j



def jportSmallWindowI(mode:ℕ)(D:Window)(u r t n f B:ℕ):=
 let κ:=max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=jvRate u
 let p:=max (144503 * 20 * v) (63003 * s)
 let q:=s * v
 D.hi ≤ᵇ 292 && 0 <ᵇ D.eps  && 
  jportSmallI mode D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first  && 
  jportSmallI mode D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last



def jportThinI(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ):=
 let k:=jThinmv b u s b u
 let c:=jThinmv b u s r t
 let y:=jThinmv b u s 144503 63003
 0 <ᵇ b && 0 <ᵇ u  && 
  33 *ₙ jThinvRate u ≤ᵇ  s && 5920 ≤ᵇ  s && k ≤ᵇ κ  && 
  0 <ᵇ q && 144503 *ₙ 20 *ₙ q ≤ᵇ p *ₙ s && 63003 *ₙ q ≤ᵇ p *ₙ jThinvRate u  && 
  194000 *ₙ y *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ κ *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ κ *ₙ f) ≤ᵇ ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 6 *ₙ f)  && 
  jportValidI mode (jOracle b u r t) (jThinhv b u s) k c (y +ₙ ε) (720 *ₙ n) f κ
   (jdepthBound 144500 r 0 L₀) m B j



def jportThinWindowI(mode:ℕ)(D:Window)(u r t n f B:ℕ):=
 let κ:=max (jThinmv D.lo u D.left D.lo u) (jThinmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=jThinvRate u
 let p:=max (144503 * 20 * v) (63003 * s)
 let q:=s * v
 D.hi ≤ᵇ 292 && 0 <ᵇ D.eps  && 
  jportThinI mode D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first  && 
  jportThinI mode D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last



def jtiltCorrI(h k c z p n:ℕ):=
 let g:=k +ₙ p *ₙ c
 jpowerI z (k +ₙ c) n 4 /ₙ (jnormI h *ₙ c) +ₙ 1  -ₙ 
  jpowerI z g n 4 /ₙ (jnormI h *ₙ c) -ₙ (p -ₙ 1) *ₙ (jpremI h z g n -ₙ 1)

def jtiltShiftI(h z k f d γ N:ℕ):=
 jrawI h (z *ₙ f) (k *ₙ f +ₙ γ *ₙ d) 1 (d *ₙ f ^ₙ 3) N

def jtiltDiscountI(h z k f d γ N n m:ℕ):=
 min (jrawI h z k f d N /ₙ 4) (jtiltShiftI h z k f d γ N *ₙ m /ₙ (n +ₙ m))

def jtiltSharedI(h g z n m γ κ σ:ℕ):=
 let d:=720 *ₙ n
 let a:=jrawI h z g 6160000000 d 144500
 let b:=σ +ₙ jtiltDiscountI h z g 6160000000 d γ 144500 n m
 a +ₙ 2 ≤ᵇ b && jpremI h z g 144500 ^ₙ 2 ≤ᵇ 2 *ₙ a *ₙ jportPay 0 a κ d 6160000000 b



def junlevI(mode h k c z n m γ p κ σ:ℕ):=
 0 <ᵇ h && 0 <ᵇ k && 0 <ᵇ c && 0 <ᵇ n && 0 <ᵇ p  && 
 (bif mode =ᵇ 0 then jportCenteredI 0 h (p *ₙ k +ₙ c) 0 (p *ₙ z) (720 *ₙ n *ₙ p) 6160000000 (κ *ₙ p) 144500 (σ *ₙ p ^ₙ 3)
  else
   let r:=jtiltCorrI h k c z p 144500
   r ≤ᵇ σ  && 
   (bif mode =ᵇ 1 then jportCenteredI 0 h (k +ₙ p *ₙ c) 0 z (720 *ₙ n) 6160000000 κ 144500 (σ -ₙ r)
   else jtiltSharedI h (k +ₙ p *ₙ c) z n m γ κ (σ -ₙ r)))



def jtiltStopI(mode b u r t n m γ p κ ε σ:ℕ):=
 let k:=jThinmv b u 5920 b u
 let c:=jThinmv b u 5920 r t
 let y:=jThinmv b u 5920 144503 63003
 k ≤ᵇ κ  && 
 194000 *ₙ y *ₙ 63003 *ₙ min (6 *ₙ (720 *ₙ (n +ₙ m)) +ₙ 3 *ₙ κ *ₙ 6160000000) (12 *ₙ (720 *ₙ (n +ₙ m)) +ₙ κ *ₙ 6160000000)  ≤ᵇ 
  ε ^ₙ 2 *ₙ 6160000000 *ₙ (123 *ₙ 6 *ₙ 6160000000)  && 
 junlevI mode (jThinhv b u 5920) k c (y +ₙ ε) n m γ p κ σ



def jtiltCharge(j γ p m κ κ':ℕ):=
 0 <ᵇ j && j ≤ᵇ γ  && 
 (κ +ₙ p *ₙ κ') *ₙ 6160000000 +ₙ j *ₙ ((p +ₙ 1) *ₙ (j +ₙ 1)) *ₙ 720 *ₙ m ≤ᵇ j *ₙ (2 *ₙ γ +ₙ 2) *ₙ 720 *ₙ m



def jtiltTotal(b v σ σ':ℕ):=
 0 <ᵇ b && 0 <ᵇ v  && 
 (jOracle b v 0 0 +ₙ σ +ₙ σ') *ₙ 46180 ≤ᵇ 35251999523953530187297928



def jportValid(D:Port)(mode u r t n B:ℕ):=
 bif D.kind =ᵇ 0 then jportSmallWindowI mode D.win u r t n (117768 ^ₙ 2) B
 else jLight D.win.lo u  && 
  bif D.kind =ᵇ 1 then jportSmallWindowI mode D.win u r t n 7729500000 B
  else u ≤ᵇ 102 && jportThinWindowI mode D.win u r t n 6160000000 B


def jup(a b:ℕ):=(a +ₙ b -ₙ 1) /ₙ b

def jnear(n:ℕ):=
 let x:=2 ^ₙ ((n.log2 +ₙ 2) /ₙ 2)
 let y:=(x +ₙ n /ₙ x) /ₙ 2
 let z:=(y +ₙ n /ₙ y) /ₙ 2
 let u:=(z +ₙ n /ₙ z) /ₙ 2
 let v:=(u +ₙ n /ₙ u) /ₙ 2
 let w:=(v +ₙ n /ₙ v) /ₙ 2
 (w +ₙ n /ₙ w) /ₙ 2

def jroot(n d:ℕ):=jnear ((n -ₙ 1) /ₙ d) +ₙ 1

def jcenter(h k c z d f κ N:ℕ):=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=jcenterI h z g f q N
 let p:=jpremI h z g N
 let a:=bif b =ᵇ 0 then p else min p (jup (p ^ₙ 2 *ₙ q) (4 *ₙ b *ₙ d))
 b +ₙ 2 +ₙ jup (a *ₙ κ *ₙ f) d

def jshared(h g z n m γ κ:ℕ):=
 let d:=720 *ₙ n
 let a:=jrawI h z g 6160000000 d 144500
 let t:=jup (jpremI h z g 144500 ^ₙ 2) (2 *ₙ a)
 a +ₙ 2 +ₙ jup (t *ₙ κ *ₙ 6160000000) d -ₙ jtiltDiscountI h z g 6160000000 d γ 144500 n m

def jtilt(mode b u r t n m γ p κ ε:ℕ):=
 let h:=jThinhv b u 5920
 let k:=jThinmv b u 5920 b u
 let c:=jThinmv b u 5920 r t
 let z:=jThinmv b u 5920 144503 63003 +ₙ ε
 bif mode =ᵇ 0 then jup (jcenter h (p *ₙ k +ₙ c) 0 (p *ₙ z) (720 *ₙ n *ₙ p) 6160000000 (κ *ₙ p) 144500) (p ^ₙ 3)
 else
  let g:=k +ₙ p *ₙ c
  jtiltCorrI h k c z p 144500  +ₙ 
  bif mode =ᵇ 1 then jcenter h g 0 z (720 *ₙ n) 6160000000 κ 144500 else jshared h g z n m γ κ

def jslack(b u n κ:ℕ):=
 let y:=jThinmv b u 5920 144503 63003
 let f:=6160000000
 jroot (194000 *ₙ y *ₙ 63003 *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ κ *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)) (f *ₙ (123 *ₙ 6 *ₙ f))

def joffer(h u s t n n' m p j:ℕ):TiltPost:=
 atomN h fun h => atomN u fun u => atomN s fun s => atomN t fun t => atomN n fun n => atomN n' fun n' => atomN m fun m => atomN p fun p => atomN j fun j => 
 let k:=jThinmv h u 5920 h u
 let d:=jThinmv s t 5920 s t
 let e:=jslack h u (n +ₙ m) k
 let f:=jslack s t (n' +ₙ bif p =ᵇ 1 then m else 0) d
 let γ:=bif m =ᵇ 0 then 0 else
  max j (jup ((k +ₙ p *ₙ d) *ₙ 6160000000 +ₙ j *ₙ ((p +ₙ 1) *ₙ (j +ₙ 1) -ₙ 2) *ₙ 720 *ₙ m) (j *ₙ 1440 *ₙ m))
 ⟨p,j,γ,k,e,d,f⟩

variable {d:TiltPost}
def jpoint(d:TiltPost)(u t n n' m b r:ℕ):=
 let x:=jtilt (d.left m) b u r t n m d.γ d.p d.κ d.ε
 let y:=jtilt (d.right m) r t b u n' (d.extra m) d.γ d.p d.κ' d.ε'
 jtiltStopI (d.left m) b u r t n m d.γ d.p d.κ d.ε x  && 
 jtiltStopI (d.right m) r t b u n' (d.extra m) d.γ d.p d.κ' d.ε' y  && 
 jtiltTotal (b +ₙ r) (u +ₙ t) x y



def jready(d:TiltPost)(u t n n' m l a:ℕ):=
 3 ≤ᵇ u && u ≤ᵇ 102 && 3 ≤ᵇ t && t ≤ᵇ 102 && 0 <ᵇ n && 0 <ᵇ n' && 0 <ᵇ d.p && 0 <ᵇ d.ε && 0 <ᵇ d.ε'  && 
 (m =ᵇ 0 || jtiltCharge d.j d.γ d.p m d.κ d.κ')  && 
 jLight l u && jLight a t



def jcheckTilt(d:TiltPost)(u t n n' m l h a:ℕ):=
 h +ₙ a ≤ᵇ 292 && jready d u t n n' m l a  && 
 jpoint d u t n n' m l a && jpoint d u t n n' m h a  && 
 jpoint d u t n n' m l (292 -ₙ l) && jpoint d u t n n' m h (292 -ₙ h)



def jrect(d:TiltPost)(u t n n' m l h a c:ℕ):=
 h ≤ᵇ 292 && c ≤ᵇ 292 && jready d u t n n' m l a  && 
 jpoint d u t n n' m l a && jpoint d u t n n' m h a  && 
 jpoint d u t n n' m l c && jpoint d u t n n' m h c



def jgate(l h u n code i j:ℕ):Port:=
 atomN l fun l => atomN h fun h => atomN u fun u => atomN n fun n => atomN code fun code => atomN i fun i => atomN j fun j => 
 let v:=bif code =ᵇ 4 then 123 else jvRate u
 let q:=code %ₙ 5
 let s:=bif q =ᵇ 4 then 5920 else max ((bif q =ᵇ 1 then 40 else bif q =ᵇ 2 then 46 else 33) *ₙ v)
  (40 *ₙ ((bif q =ᵇ 3 then h else l) -ₙ 1))
 let w:=bif q =ᵇ 4 then s else max s (40 *ₙ (h -ₙ 1))
 let k:=bif code =ᵇ 4 then jThinmv h u w h u else jmv h u w h u
 let y:=bif code =ᵇ 4 then jThinmv h u w 144503 63003 else jmv h u w 144503 63003
 let f:=bif code =ᵇ 4 then 6160000000 else bif code <ᵇ 4 then 7729500000 else 117768 ^ₙ 2
 let curve:=bif code =ᵇ 4 then 194000 else 117768
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let e:=jroot (curve *ₙ y *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ k *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ k *ₙ f)) (f *ₙ (s *ₙ v *ₙ 6 *ₙ f))
 ⟨(bif code =ᵇ 4 then 2 else bif code <ᵇ 4 then 1 else 0),⟨l,h,s,w,e,i,j⟩⟩

def jprice(P:Port)(mode u r t n:ℕ):=
 let D:=P.win
 let K:=bif P.kind =ᵇ 2 then jThinmv D.hi u D.right D.hi u else jmv D.hi u D.right D.hi u
 let f:=bif P.kind =ᵇ 2 then 6160000000 else bif P.kind =ᵇ 1 then 7729500000 else 117768 ^ₙ 2
 let N:=bif mode =ᵇ 2 then 144501 else 144500 /ₙ (D.lo +ₙ r) +ₙ 1
 let stop:=fun b s=>
  let d:=bif P.kind =ᵇ 2 then jThinhv b u s else jhv b u s
  let v:=bif P.kind =ᵇ 2 then jThinmv b u s else jmv b u s
  jcenter d (v b u +ₙ v r t) 0 (v 144503 63003 +ₙ D.eps) (720 *ₙ n) f K N
 max (stop D.lo D.left) (stop D.hi D.right)

def jdual(l h u a c t n m z:ℕ):=
 let P:=jgate l h u n (z %ₙ 10) 1 1
 let Q:=jgate a c t m (z /ₙ 10 %ₙ 10) (z /ₙ 100 %ₙ 512) (z /ₙ 51200)
 let v:=jprice P 1 u 0 0 n
 0 <ᵇ n && 0 <ᵇ m && v ≤ᵇ jcoupledBudget && jportValid P 1 u 0 0 n v  && 
  jportValid Q 0 t l u m (jcoupledBudget -ₙ v)



def jzip(l h u a c t n m z:ℕ):=
 let P:=jgate l h u n (z %ₙ 10) 1 1
 let Q:=jgate a c t m (z /ₙ 10) 1 1
 let v:=jprice P 2 u a t n
 let w:=jprice Q 2 t l u m
 0 <ᵇ n && 0 <ᵇ m && jportValid P 2 u a t n v && jportValid Q 2 t l u m w && jtiltTotal (a +ₙ l) (t +ₙ u) v w



def jcorner(b h u r s t x y m z:ℕ):=
 let d:=joffer h u s t x y m (z %ₙ 16) (z /ₙ 16)
 bif s =ᵇ 292 -ₙ b then jcheckTilt d u t x y m b h r else jrect d u t x y m b h r s



def jcelltotal(q:Cell)(u t:ℕ):=
 let R:=room u q.b
 max (2069 *ₙ u) (264939 -ₙ (q.j *ₙ R +ₙ clusterDelta R t q.j)) *ₙ 1000000000000
def jcellpure(q:Cell)(u t:ℕ):=
 let R:=room u q.b
 max (2069 *ₙ u -ₙ (q.o -ₙ q.i) *ₙ t) (264939 -ₙ (q.j *ₙ (R -ₙ t) +ₙ q.o *ₙ t +ₙ clusterDelta R t q.j)) *ₙ 1000000000000
def jcelloff(q:Cell)(t:ℕ):=q.i *ₙ t *ₙ 1000000000000
def jcellfull(q:Cell)(t:ℕ):=q.l *ₙ t *ₙ 1000000000000
def jcellshared(q:Cell)(t:ℕ):=(q.l -ₙ q.j) *ₙ t *ₙ 1000000000000

def jtest(q:Cell)(u t k z:ℕ):=
 bif k =ᵇ 4 then jdual q.b q.h u q.r q.s t (jcelltotal q u t) (jcelloff q t) z
 else bif k =ᵇ 5 then jdual q.r q.s t q.b q.h u (jcellfull q t) (jcellpure q u t) z
 else bif k =ᵇ 6 then jzip q.b q.h u q.r q.s t (jcellpure q u t) (jcelloff q t) z
 else bif z %ₙ 2 =ᵇ 0 then jcorner q.b q.h u q.r q.s t (jcellpure q u t) (jcelloff q t) (jcellshared q t) (z /ₙ 2)
 else jcorner q.r q.s t q.b q.h u (jcelloff q t) (jcellpure q u t) (jcellshared q t) (z /ₙ 2)





theorem atomN_eq {α:Type} (x:ℕ)(f:ℕ→α):atomN x f=f x:=rfl
theorem jflipN_eq : jflipN = flipN := rfl
theorem jplusN_eq : jplusN = plusN := rfl
theorem jtimesN_eq : jtimesN = timesN := rfl
theorem jseries_eq : jseries = series := by unfold jseries; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, atomN_eq, jplusN_eq, jtimesN_eq] <;> rfl
theorem jlane_eq : jlane = lane := rfl
theorem jgrouped_eq : jgrouped = grouped := by unfold jgrouped; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jlane_eq, jseries_eq] <;> rfl
theorem jadjOne_eq : jadjOne = adjOne := rfl
theorem jadjTwo_eq : jadjTwo = adjTwo := rfl
theorem jadjThree_eq : jadjThree = adjThree := rfl
theorem jadjust_eq : jadjust = adjust := by unfold jadjust; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true] <;> rfl
theorem jsourceN_eq : jsourceN = sourceN := rfl
theorem jenter_eq : jenter = enter := by unfold jenter; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true] <;> rfl
theorem jleave_eq : jleave = leave := by unfold jleave; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true] <;> rfl
theorem jclipped_eq : jclipped = clipped := by unfold jclipped; simp only [jenter_eq, jgrouped_eq, jleave_eq] <;> rfl
theorem jrunning_eq : jrunning = running := by unfold jrunning; simp only [atomN_eq, jadjOne_eq, jadjThree_eq, jadjTwo_eq, jclipped_eq, jflipN_eq, jgrouped_eq, jplusN_eq, jsourceN_eq] <;> rfl
theorem jrubric_eq : jrubric = rubric := by unfold jrubric; simp only [jadjOne_eq, jadjThree_eq, jadjTwo_eq, jadjust_eq, jflipN_eq, jplusN_eq, jsourceN_eq] <;> rfl
theorem jdebitI_eq : jdebitI = debitI := by unfold jdebitI; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jrubric_eq] <;> rfl
theorem jtailI_eq : jtailI = tailI := by unfold jtailI; simp only [jrunning_eq] <;> rfl
theorem jheadI_eq : jheadI = headI := by unfold jheadI; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jdebitI_eq, jtailI_eq] <;> rfl
theorem jfloorN_eq : jfloorN = floorN := by unfold jfloorN; simp only [jheadI_eq, jplusN_eq, jtailI_eq] <;> rfl
theorem joccI_eq : joccI = occI := by unfold joccI; simp only [atomN_eq, jfloorN_eq] <;> rfl

section
set_option maxHeartbeats 1000000
-- Separate the polynomial part from the periodic affine remainder.
theorem affineLaneSum (c d:ℤ) (n:ℕ) :
 (∑i∈range n, (c+2*(i:ℤ)*d)) = n*(c+n*d-d) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring

theorem affineSplit {f g w:ℕ→PairN} (hm:0<m)
 (hg : Fourth n (fun i=> amt (g i)))
 (hr : ∀ r:ℕ, r<m → ∃ c d:ℤ,
  amt (w r)=(lane n m r:ℤ)*(c+lane n m r*d-d) ∧
  ∀ i:ℕ, r+m*i<n → amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d) :
 amt (plusN (series n g) (totalN w m)) = ∑i∈range n, amt (f i) := by
 rw [amt_plus,amt_series hg,amt_total,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw [←by_lane hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr' => ?_
 obtain ⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw [hw,←affineLaneSum]
 exact sum_congr rfl fun i hi => (h i ((lane_lt hm).mp (mem_range.mp hi))).symm

theorem affineMod {x y m:ℕ} {t:ℤ} (h : (y:ℤ)=x+(m:ℤ)*t) : y%m=x%m := by
 rw [lane_mod (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]

theorem baseAmount (a w:ℕ) : amt (jBase a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2) := by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only [amt]
 push_cast
 rfl

theorem baseFourth {x y:ℕ→ℕ} (a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u) :
 Fourth n (fun i=>amt (jBase (x i) (y i))) := by
 apply Fourth.transfer (g:=fun i=>
  let v:=w+i*u
  (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw [baseAmount,hx i hi,hy i hi]

theorem bulkAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jBulk a w b u n) =
 amt (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u))) := by
 let x:=fun i:ℕ=>a-i*b
 let y:=fun i:ℕ=>w-i*u
 have hx : ∀i:ℕ,i<n→(x i:ℤ)=(a:ℤ)+i*(-(b:ℤ)) := by
  intro i hi
  rw [show x i=a-i*b from rfl,Nat.cast_sub (ha _ hi)]
  push_cast
  ring
 have hy : ∀i:ℕ,i<n→(y i:ℤ)=(w:ℤ)+i*(-(u:ℤ)) := by
  intro i hi
  rw [show y i=w-i*u from rfl,Nat.cast_sub (hw _ hi)]
  push_cast
  ring
 change amt (jplusN (jseries n (fun i=>jBase (x i) (y i))) (totalN (jGrade a w b u n) 6)) =
  amt (grouped n 6 (fun i=>sourceN (x i) (y i)))
 rw [jplusN_eq,jseries_eq,grouped_source _ _ _ _ hx hy]
 apply affineSplit Dp (baseFourth _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*gradeA v+(y r:ℤ)*gradeB v+gradeC v,
  -3*((b:ℤ)*gradeA v+(u:ℤ)*gradeB v),?_,?_⟩
 · change amt (lane n 6 r*(x r*gradeA v+y r*gradeB v+gradeC v+3*(b*gradeA v+u*gradeB v)),
    3*lane n 6 r^2*(b*gradeA v+u*gradeB v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [amt_source,baseAmount,show y (r+6*i)%6=v from affineMod he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring

theorem quickClip {F f:ℕ→PairN} {g:ℕ→ℕ→ℕ→ℕ→PairN}
 (hm:0<m) (hF:Regular m F)
 (hp:∀(l:ℕ) (x:ℕ→ℕ) (z t:ℤ), (∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
  Fourth l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃ c d:ℤ,
  amt (g x p q l)=l*(c+l*d-d) ∧
  ∀ i y:ℕ, (y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q) → amt (F y)-amt (f y)=c+2*i*d) :
 amt (jCut f g m a b p q n) = amt (clipped F m a b p q n) := by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx : ∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q) := by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p :=
   ((Census.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw [Nat.cast_sub h]
  push_cast
  ring
 simp only [jCut,jenter_eq,jleave_eq,jplusN_eq,jseries_eq,jlane_eq]
 change amt (if len=0 then (0,0) else
  plusN (series len (fun i=>f (x i))) (totalN (fun r=>g (x r) p q (lane len m r)) m))
   =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw [if_pos he,grouped,if_pos he]
 rw [if_neg he,hF.group hm z _ hx]
 apply affineSplit hm (hp len x z _ hx)
 intro r _
 obtain ⟨c,d,hw,h⟩:=hr (x r) (lane len m r)
 refine ⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw [hx _ hi,hx r (by omega)]
 push_cast
 ring

theorem partOne (a b p q n:ℕ) :
 amt (jCut jAOne jROne 2 a b p q n)=amt (clipped adjOne 2 a b p q n) := by
 apply quickClip Dp reg_one
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    18*y*(y+2)^2*(y+4))
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (18*x i*(x i+2)^2*(x i+4),0) =_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨54*(x%2:ℕ),0,?_,?_⟩
 · change amt (l*54*(x%2),0)=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjOne y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw [amt_one,he]
 simp only [amt]
 push_cast
 ring

theorem partTwo (a b p q n:ℕ) :
 amt (jCut jATwo jRTwo 2 a b p q n)=amt (clipped adjTwo 2 a b p q n) := by
 apply quickClip Dp reg_two
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    9*y*(y-2)*(y+2)^2)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (9*x i^2*(x i+2)^2,18*x i*(x i+2)^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨27*(x%2:ℕ)*(1+2*(x:ℤ)),54*(x%2:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt ((27*(x%2))*l*(1+2*x+2*(p*l+q)),(27*(x%2))*l*2*(q*l+p))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjTwo y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw [amt_two,he]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem partThree (a b p q n:ℕ) :
 amt (jCut jAThree jRThree 6 a b p q n)=amt (clipped adjThree 6 a b p q n) := by
 apply quickClip Dp reg_three
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    2*y^4-8*y^3-12*y^2+72*y)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (2*x i^4+72*x i,8*x i^3+12*x i^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨(coefPlus (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(coefPlus (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= affineMod (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (adjThree y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw [amt_three,he,hd,←plus_eq]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem quickAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jQuick a w b u n)=amt (running a w b u n) := by
 simp only [jQuick,atomN_eq,jplusN_eq,jflipN_eq,running,amt_plus,amt_flip,
   bulkAmount ha hw,partOne,partTwo,partThree] <;> rfl

theorem jOracle_eq (b u r t:ℕ) :
 jOracle b u r t = occI 144500 63000 b u r t 0 := by
 let c:=b+r
 let d:=u+t
 let n:=min 144500 (min (144500/c) (63000/d))
 have ha (i:ℕ) (hi:i<n) : i*c≤144500-c := by
  have he : (i+1)*c≤144500 :=
   Nat.le_trans (Nat.mul_le_mul_right c (lt_min_iff.mp (lt_min_iff.mp hi).2).1)
    (Nat.div_mul_le_self ..)
  rw [Nat.succ_mul] at he
  omega
 have hw (i:ℕ) (hi:i<n) : i*d≤63000-d := by
  have he : (i+1)*d≤63000 :=
   Nat.le_trans (Nat.mul_le_mul_right d (lt_min_iff.mp (lt_min_iff.mp hi).2).2)
    (Nat.div_mul_le_self ..)
  rw [Nat.succ_mul] at he
  omega
 have eq:=quickAmount ha hw
 unfold amt at eq
 simp only [occI,floorN,headI,show 0≤24 by decide,if_true,totalN,plusN,
   Nat.zero_mul,Nat.sub_zero,Nat.zero_add,tailI]
 apply congrArg (fun q:ℕ=>q/864) (show
   (jQuick (144500-c) (63000-d) c d n).1-(jQuick (144500-c) (63000-d) c d n).2 =
   (running (144500-c) (63000-d) c d n).1-(running (144500-c) (63000-d) c d n).2 from by omega)

end
theorem jfourthPos_eq : jfourthPos = fourthPos := rfl
theorem jfourthNeg_eq : jfourthNeg = fourthNeg := rfl
theorem jthirdPos_eq : jthirdPos = thirdPos := rfl
theorem jthirdNeg_eq : jthirdNeg = thirdNeg := rfl
theorem jpowerI_eq : jpowerI = powerI := by unfold jpowerI; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jfourthNeg_eq, jfourthPos_eq, jseries_eq, jthirdNeg_eq, jthirdPos_eq] <;> rfl
theorem jnormI_eq : jnormI = normI := rfl
theorem jgrossI_eq : jgrossI = grossI := by unfold jgrossI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jrawI_eq : jrawI = rawI := by unfold jrawI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jcenterI_eq : jcenterI = centerI := by unfold jcenterI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jpremI_eq : jpremI = premI := by unfold jpremI; simp only [jpowerI_eq] <;> rfl
theorem jpremiumOK_eq(b p t q d:ℕ) : jpremiumOK b p t q d=true ↔ premiumOK b p t q d := by
 unfold jpremiumOK premiumOK
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] <;> rfl
theorem jinsideI_eq(a h k c z d f n t e:ℕ) : jinsideI a h k c z d f n t e=true ↔ insideI a h k c z d f n t e := by
 unfold jinsideI insideI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jrawI_eq] <;> rfl
theorem jinside_dec(a h k c z d f n t e:ℕ) : jinsideI a h k c z d f n t e=decide (insideI a h k c z d f n t e) := by
 apply Bool.eq_iff_iff.mpr
 rw [jinsideI_eq,decide_eq_true_iff]
theorem joutsideI_eq(h k c z d f n t e:ℕ) : joutsideI h k c z d f n t e=true ↔ outsideI h k c z d f n t e := by
 unfold joutsideI outsideI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jgrossI_eq] <;> rfl
theorem jdepthBound_eq : jdepthBound = depthBound := rfl
theorem jvRate_eq : jvRate = vRate := rfl
theorem jhv_eq : jhv = hv := by unfold jhv; simp only [jvRate_eq] <;> rfl
theorem jmv_eq : jmv = mv := by unfold jmv; simp only [jvRate_eq] <;> rfl
theorem jThinvRate_eq : jThinvRate = ThinvRate := rfl
theorem jThinhv_eq : jThinhv = Thinhv := by unfold jThinhv; simp only [jThinvRate_eq] <;> rfl
theorem jThinmv_eq : jThinmv = Thinmv := by unfold jThinmv; simp only [jThinvRate_eq] <;> rfl
theorem jcoupledBudget_eq : jcoupledBudget = coupledBudget := rfl
theorem jcoupledLight_eq(l u r t z:ℕ) : jcoupledLight l u r t z=true ↔ coupledLight l u r t z := by
 unfold jcoupledLight coupledLight
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,joccI_eq] <;> rfl

theorem jLight_wide {l b u:ℕ} (h:coupledLight l u 0 0 0)(hl:l≤b) :
 coupledLight b u 0 0 0 := by
 obtain ⟨hs,hu,hh⟩ := h
 have hb:=Nat.lt_of_lt_of_le hs hl
 refine ⟨hb,hu,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hh⟩
 have hz:∀x:ℕ,0*x≤7619∧0*u≤3284:=by simp
 rw [if_pos (hz b),if_pos (hz l),occI_eq hb hu (hz b).1 (hz b).2,
     occI_eq hs hu (hz l).1 (hz l).2]
 exact occupancy_width hl ..

theorem jLight_eq(l u:ℕ) : jLight l u=true ↔ coupledLight l u 0 0 0 := by
 simp only [jLight,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,jcoupledLight_eq]
 refine ⟨?_,Or.inr⟩
 rintro (⟨⟨hu,hi⟩,hl⟩|hh)
 · have hx := Aster71.Tests.checked jLight_checked (show u-1<128 by omega)
   rw [Nat.sub_add_cancel hu] at hx
   exact jLight_wide ((jcoupledLight_eq ..).mp hx) hl
 · exact hh

theorem jportPay_eq : jportPay = portPay := rfl
theorem jportCenteredI_eq(A h k c z d f κ n B:ℕ) : jportCenteredI A h k c z d f κ n B=true ↔ portCenteredI A h k c z d f κ n B := by
 unfold jportCenteredI portCenteredI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jcenterI_eq,jportPay_eq,jpremI_eq,jpremiumOK_eq] <;> rfl
theorem jportSplitI_eq(A h k c z d f κ n m l B:ℕ) : jportSplitI A h k c z d f κ n m l B=true ↔ portSplitI A h k c z d f κ n m l B := by
 unfold jportSplitI portSplitI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jinside_dec,joutsideI_eq,jportPay_eq,jrawI_eq] <;> rfl
theorem jportEndpointI_eq(A h k c z d f κ n m B j:ℕ) : jportEndpointI A h k c z d f κ n m B j=true ↔ portEndpointI A h k c z d f κ n m B j := by
 unfold jportEndpointI portEndpointI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jportCenteredI_eq,jportSplitI_eq] <;> rfl
theorem jportValidI_eq(mode A h k c z d f κ n m B j:ℕ) : jportValidI mode A h k c z d f κ n m B j=true ↔ portValidI mode A h k c z d f κ n m B j := by
 unfold jportValidI portValidI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jdepthBound_eq,jportEndpointI_eq] <;> rfl
theorem jportSmallI_eq(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ) : jportSmallI mode b u r t n m L₀ s f κ ε p q B j=true ↔ portSmallI mode b u r t n m L₀ s f κ ε p q B j := by
 unfold jportSmallI portSmallI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jdepthBound_eq,jhv_eq,jmv_eq,jOracle_eq,jportValidI_eq,jvRate_eq] <;> rfl
theorem jportSmallWindowI_eq(mode:ℕ)(D:Window)(u r t n f B:ℕ) : jportSmallWindowI mode D u r t n f B=true ↔ portSmallWindowI mode D u r t n f B := by
 unfold jportSmallWindowI portSmallWindowI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jmv_eq,jportSmallI_eq,jvRate_eq] <;> rfl
theorem jportThinI_eq(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ) : jportThinI mode b u r t n m L₀ s f κ ε p q B j=true ↔ portThinI mode b u r t n m L₀ s f κ ε p q B j := by
 unfold jportThinI portThinI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jThinhv_eq,jThinmv_eq,jThinvRate_eq,jdepthBound_eq,jOracle_eq,jportValidI_eq] <;> rfl
theorem jportThinWindowI_eq(mode:ℕ)(D:Window)(u r t n f B:ℕ) : jportThinWindowI mode D u r t n f B=true ↔ portThinWindowI mode D u r t n f B := by
 unfold jportThinWindowI portThinWindowI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jThinmv_eq,jThinvRate_eq,jportThinI_eq] <;> rfl
theorem jtiltCorrI_eq : jtiltCorrI = tiltCorrI := by unfold jtiltCorrI; simp only [jnormI_eq, jpowerI_eq, jpremI_eq] <;> rfl
theorem jtiltShiftI_eq : jtiltShiftI = tiltShiftI := by unfold jtiltShiftI; simp only [jrawI_eq] <;> rfl
theorem jtiltDiscountI_eq : jtiltDiscountI = tiltDiscountI := by unfold jtiltDiscountI; simp only [jrawI_eq, jtiltShiftI_eq] <;> rfl
theorem jtiltSharedI_eq(h g z n m γ κ σ:ℕ) : jtiltSharedI h g z n m γ κ σ=true ↔ tiltSharedI h g z n m γ κ σ := by
 unfold jtiltSharedI tiltSharedI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jportPay_eq,jpremI_eq,jrawI_eq,jtiltDiscountI_eq] <;> rfl
theorem junlevI_eq(mode h k c z n m γ p κ σ:ℕ) : junlevI mode h k c z n m γ p κ σ=true ↔ unlevI mode h k c z n m γ p κ σ := by
 unfold junlevI unlevI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jportCenteredI_eq,jtiltCorrI_eq,jtiltSharedI_eq] <;> rfl
theorem jtiltStopI_eq(mode b u r t n m γ p κ ε σ:ℕ) : jtiltStopI mode b u r t n m γ p κ ε σ=true ↔ tiltStopI mode b u r t n m γ p κ ε σ := by
 unfold jtiltStopI tiltStopI
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jThinhv_eq,jThinmv_eq,junlevI_eq] <;> rfl
theorem jtiltCharge_eq(j γ p m κ κ':ℕ) : jtiltCharge j γ p m κ κ'=true ↔ tiltCharge j γ p m κ κ' := by
 unfold jtiltCharge tiltCharge
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] <;> rfl
theorem jtiltTotal_eq(b v σ σ':ℕ) : jtiltTotal b v σ σ'=true ↔ tiltTotal b v σ σ' := by
 unfold jtiltTotal tiltTotal
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jOracle_eq] <;> rfl
theorem jportValid_eq(D:Port)(mode u r t n B:ℕ) : jportValid D mode u r t n B=true ↔ Port.valid D mode u r t n B := by
 unfold jportValid Port.valid
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jLight_eq,jportSmallWindowI_eq,jportThinWindowI_eq] <;> rfl
theorem jup_eq : jup = Quote.up := rfl
theorem jnear_eq : jnear = Quote.near := rfl
theorem jroot_eq : jroot = Quote.root := by unfold jroot; simp only [jnear_eq] <;> rfl
theorem jcenter_eq : jcenter = Quote.center := by unfold jcenter; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jcenterI_eq, jpremI_eq, jup_eq] <;> rfl
theorem jshared_eq : jshared = Quote.shared := by unfold jshared; simp only [jpremI_eq, jrawI_eq, jtiltDiscountI_eq, jup_eq] <;> rfl
theorem jtilt_eq : jtilt = Quote.tilt := by unfold jtilt; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jThinhv_eq, jThinmv_eq, jcenter_eq, jshared_eq, jtiltCorrI_eq, jup_eq] <;> rfl
theorem jslack_eq : jslack = Quote.slack := by unfold jslack; simp only [jThinmv_eq, jroot_eq] <;> rfl
theorem joffer_eq : joffer = Quote.offer := by unfold joffer; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, atomN_eq, jThinmv_eq, jslack_eq, jup_eq] <;> rfl
theorem jpoint_eq(d:TiltPost)(u t n n' m b r:ℕ) : jpoint d u t n n' m b r=true ↔ TiltPost.point d u t n n' m b r := by
 unfold jpoint TiltPost.point
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jtilt_eq,jtiltStopI_eq,jtiltTotal_eq] <;> rfl
theorem jready_eq(d:TiltPost)(u t n n' m l a:ℕ) : jready d u t n n' m l a=true ↔ TiltPost.ready d u t n n' m l a := by
 unfold jready TiltPost.ready
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jLight_eq,jtiltCharge_eq] <;> rfl
theorem jcheckTilt_eq(d:TiltPost)(u t n n' m l h a:ℕ) : jcheckTilt d u t n n' m l h a=true ↔ TiltPost.check d u t n n' m l h a := by
 unfold jcheckTilt TiltPost.check
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jpoint_eq,jready_eq] <;> rfl
theorem jrect_eq(d:TiltPost)(u t n n' m l h a c:ℕ) : jrect d u t n n' m l h a c=true ↔ TiltPost.rect d u t n n' m l h a c := by
 unfold jrect TiltPost.rect
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jpoint_eq,jready_eq] <;> rfl
theorem jgate_eq : jgate = gate := by unfold jgate; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, atomN_eq, jThinmv_eq, jmv_eq, jroot_eq, jvRate_eq] <;> rfl
theorem jprice_eq : jprice = price := by unfold jprice; simp only [jcond_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, jThinhv_eq, jThinmv_eq, jcenter_eq, jhv_eq, jmv_eq] <;> rfl
theorem jdual_eq(l h u a c t n m z:ℕ) : jdual l h u a c t n m z=true ↔ dual l h u a c t n m z := by
 unfold jdual dual
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jcoupledBudget_eq,jgate_eq,jportValid_eq,jprice_eq] <;> rfl
theorem jzip_eq(l h u a c t n m z:ℕ) : jzip l h u a c t n m z=true ↔ zip l h u a c t n m z := by
 unfold jzip zip
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jgate_eq,jportValid_eq,jprice_eq,jtiltTotal_eq] <;> rfl
theorem jcorner_eq(b h u r s t x y m z:ℕ) : jcorner b h u r s t x y m z=true ↔ corner b h u r s t x y m z := by
 unfold jcorner corner
 simp only [jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jcheckTilt_eq,joffer_eq,jrect_eq] <;> rfl
theorem jcelltotal_eq : jcelltotal = Cell.total := rfl
theorem jcellpure_eq : jcellpure = Cell.pure := rfl
theorem jcelloff_eq : jcelloff = Cell.off := rfl
theorem jcellfull_eq : jcellfull = Cell.full := rfl
theorem jcellshared_eq : jcellshared = Cell.shared := rfl
theorem jtest_eq(q:Cell)(u t k z:ℕ) : jtest q u t k z=true ↔ test q u t k z := by
 unfold jtest test
 simp only [jcelltotal_eq,jcellpure_eq,jcelloff_eq,jcellfull_eq,jcellshared_eq,jGuard_eq,and_assoc,or_assoc,Bool.and_eq_true,Bool.or_eq_true,jcond_eq,jif_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,jcorner_eq,jdual_eq,jzip_eq] <;> rfl
end JEval
instance {q:Cell} {k z:ℕ}:Decidable (q.test u t k z):=
 decidable_of_iff (JEval.jtest q u t k z = true) (JEval.jtest_eq q u t k z)
end


-- At a leaf, store the index into the sorted list of distinct quote
-- parameters used in this survey. These are ordinary unsigned fields,
-- least significant first. Every parameter is still checked by Cell.test.
-- 629 primary parameters, 24 bits each
private def quoteValue4:ℕ:=0x27e67427e61027e5ac27e54827e4e4271f3c271dac271d48271ce42657a02656d82656102655482654e4259004258f3c258e74258dac258d4824c6d824c61024c5ac23ffa023fd482338cc23373c2336742335ac227068226ed8226e10226dac226d4821a80421a67421a5ac21a54820dfa020de1020ddac20dd4820173c2015ac1f4ed81f4e101f4dac1f4d481e86741e85ac1dbe101dbdac1a9a8c19d228190af0190a281842f01841c41841601840fc184034177a8c177a281779601778fc1778341777d017776c17770816b1c416b0fc16b09816afd016af6c16af0816aea415e96015e89815e83415e76c15e70815e6a415e64015228c1521601520fc152034151fd0151f6c151f08151ea4151e40151ddc145a281458fc1458981458341457d014576c1457081456a41456401455fa1455dc1455961391c4139160139098138fd0138f6c138f08138ea4138e40138ddc138d96138d7812c96012c83412c7d012c76c12c70812c6a412c64012c5dc12c59612c57812c5321200fc12009811ffd011ff9411ff0811fecc11fea411fe6811fe4011fe0811fe0411fddc11fda411fda011fd7811fd4011fd3611fd3211fd1411fcdc11fc6411389811383411379411376c1137301137081136d01136cc1136a411366c1136681136401136041135dc1135a41135a011357811354011353c1135361135321135221135141134dc1134ce1134b0113478113464113414113400106fd0106f08106ecc106ea4106e6c106e68106e40106e08106e04106dea106ddc106da4106da0106d86106d78106d40106d3c106d36106d32106d22106d14106cdc106cd8106cd2106cce106cbe106cb0106c78106c64106c14106c00106bb0106b9c106b4c0fa7d00fa76c0fa7300fa7080fa6cc0fa6a40fa66c0fa6680fa6400fa6080fa6040fa5ea0fa5dc0fa5a40fa5a00fa5860fa5780fa5400fa53c0fa52c0fa5220fa5180fa5140fa4dc0fa4d80fa4d20fa4ce0fa4c40fa4be0fa4ba0fa4b40fa4b00fa4780fa4740fa46e0fa46a0fa4640fa4600fa4100fa4000fa39c0edf6c0edf080edecc0edea40ede680ede4e0ede400ede080ede040eddea0edddc0edda40edda00edd860edd780edd400edd3c0edd220edd180edd140edcdc0edcd80edcd20edcc80edcbe0edcb40edcb00edc780edc740edc6e0edc6a0edc640edc600edc5a0edc500edc4c0edc100edc000edbfc0edbac0edb9c0edb380e17080e16cc0e16a40e16680e16400e16080e16040e15e00e15dc0e15a40e15a00e15860e157c0e15780e15400e153c0e15220e15180e15140e14dc0e14d80e14c80e14be0e14b40e14b00e14740e146e0e146a0e14640e14600e145a0e14500e144c0e14000e13fc0e13ac0e139c0e13980e13480e13380d4ea40d4e6c0d4e680d4e540d4e400d4e080d4e040d4dfa0d4df00d4ddc0d4da40d4da00d4d860d4d7c0d4d780d4d400d4d3c0d4d220d4d180d4d140d4cdc0d4cd80d4cc80d4cbe0d4cb40d4cb00d4c780d4c740d4c6e0d4c6a0d4c640d4c5a0d4c500d4c4c0d4c140d4c100d4c0a0d4c060d4c000d4bfc0d4bf60d4bf20d4bec0d4be80d4b9c0d4b980d4b380d4ad40c865e0c86400c86040c85fe0c85fa0c85f40c85f00c85dc0c85a00c859a0c85960c85900c858c0c857c0c85780c85400c853c0c85360c85320c852c0c85220c85180c85140c84dc0c84be0c84b40c84b00c84780c84740c84640c845a0c84500c844c0c84100c840a0c84060c84000c83fc0c83f60c83f20c83ec0c83e80c83ac0c83a60c83a20c839c0c83980c838e0c83380c83340c82d40bbddc0bbd9a0bbd960bbd8c0bbd780bbd400bbd360bbd320bbd2c0bbd280bbd140bbcd20bbcce0bbcc80bbcc40bbcbe0bbcb40bbcb00bbc640bbc600bbc5a0bbc500bbc4c0bbc000bbbfc0bbbf60bbbec0bbbe80bbba60bbba20bbb9c0bbb980bbb920bbb8e0bbb880bbb840bbb380bbb340bbad40bbad00af5780af5320af5220af5180af5140af4d20af4ce0af4c80af4be0af4b40af4b00af46e0af4640af4600af45a0af4500af44c0af4000af3fc0af3f60af3ec0af3e80af3a60af3a20af39c0af3980af3920af38e0af3880af3840af3380af3340af32e0af2d40af2d00af2700a2d140a2cbe0a2cb00a2c640a2c5a0a2c500a2c4c0a2c000a2bfc0a2bf60a2bec0a2be80a2ba60a2ba20a2b9c0a2b980a2b920a2b880a2b840a2b420a2b3e0a2b380a2b340a2b2e0a2b2a0a2b240a2ad40a2ad00a2a700a2a6c0964b009645009644c0963f60963ec0963e809639c09639809639209638809638409634209633e09633809633409632e09632a0963240963200962de0962d40962d00962c009627009626c089c50089c4c089bec089be8089b88089b38089b34089b24089ade089ad4089ad0089aca089ac0089a70089a6c089a0c07d3e807d38407d32007d2c007d2bc07d27007d26c07d25c07d25807d20c07d208070b88070b84070b20070a70070a6c070a5c070a58070a0c070a080642bc06426606425c06425806420c064208057abc057a5c057a58057a0c057a080579f80579f404b25804b23e04b23a04b20c04b20804b1f804b1f403ea3e03ea3a03ea3403ea3003ea2a03ea2603ea0803e9f803e9f4
-- 339 secondary parameters, 24 bits each
private def quoteValue5:ℕ:=0x1138c81138c71138c61138c21138c111386411386311385e11385d1138001137ff1137fa11379c11379b1137981137341136d011366c10705e10705d107000106fff106ffc106ffb106ffa106f9c106f98106f97106f96106f38106f37106f34106f33106f32106ed4106ed3106ed0106e70106e6f106e6c106e6b106e0c106e08106e07106da8106da70fa79c0fa7980fa7970fa7960fa7950fa7380fa7340fa7330fa7320fa7310fa7300fa6d40fa6d00fa6cf0fa6ce0fa66d0fa66a0fa60c0fa6070fa5a80edf980edf950edf380edf370edf350edf340edf330edf320edf310edf300eded40eded10eded00edecf0edece0edecd0edecc0ede700ede6f0ede6d0ede6c0ede6b0ede6a0ede690ede680ede090ede040edda50edda30edda20edda00edd440edd430edd410e17380e17370e17350e17340e17320e17310e16d40e16d10e16d00e16cf0e16ce0e16cd0e16cc0e16700e166f0e166d0e166c0e166b0e166a0e16690e16680e16090e16080e16070e16060e16040e15a30e15a20e15a00e15440e15430e15410e153e0e153c0d4ed40d4ed30d4ed10d4ed00d4ecf0d4ece0d4ecd0d4ecc0d4e700d4e6f0d4e6d0d4e6c0d4e6b0d4e6a0d4e690d4e680d4e0c0d4e080d4e070d4e060d4e050d4e040d4da80d4da30d4da20d4da00d4d430d4d410d4d400d4d3e0d4d3c0c86700c866f0c866c0c866b0c86690c86680c860c0c860b0c86090c86080c86070c86060c86050c86040c85a80c85a50c85a30c85a20c85a00c857c0c85440c853f0c853e0c853c0c847c0bbe0c0bbe0b0bbe090bbe080bbe070bbe060bbe050bbe040bbda80bbda70bbda50bbda40bbda30bbda20bbda10bbda00bbd440bbd430bbd410bbd3f0bbd3e0bbd3c0bbd180bbcda0bbc7c0bbc790bbc760bbc180af5a80af5a70af5a40af5a30af5a20af5a10af5a00af5440af5410af53f0af53e0af53c0af5180af5160af4e00af4db0af4da0af4b40af4790af4760af4740af4180af4170af4150af4100a2d440a2d410a2d3e0a2d3c0a2d180a2ce00a2cdd0a2cdb0a2cda0a2cd80a2cb80a2cb40a2cb30a2cb20a2c770a2c740a2c500a2c180a2c170a2c150a2c100a2bb40964e00964df0964b409645009644f0963ec0963eb096388089c54089c53089c51089c4f089bf0089bef089bed089beb089b8c089b8707d3f007d3ef07d3ed07d3eb07d3e807d38c07d38b07d38907d38707d38407d32807d323070b8c070b8b070b89070b87070b84070b28070b27070b25070b23070b22070b20070ac4070abf0643280643270643250643230643220643200642c40642c30642c10642bf0642be0642bc06425b057ac4057ac3057ac1057abf057abe057abc057a60057a5f057a5d057a5b057a5a057a5804b26004b25f04b25b04b25a04b1f603e9f7
-- 14 joint parameters, 7 bits each
private def quoteValue6:ℕ:=0x25466cc96284478c141c28200
-- 53 corner parameters, 14 bits each
private def quoteValue7:ℕ:=0x26607201c406a01680598164052014605101280498125049012204201060414104040c10203a00e603940e4038c0e203200c603100c303080a802980a4028c0a20218084020c0820198064018c0620108008001c0060014004000c002

def pack(k:ℕ):=if k=4 then 1024 else if k=5 then 512 else if k=6 then 16 else 64

def quoteValue(k i:ℕ):ℕ:=
 if k=4 then (quoteValue4 >>> (24*i))%16777216 else
 if k=5 then (quoteValue5 >>> (24*i))%16777216 else
 if k=6 then (quoteValue6 >>> (7*i))%128 else
 (quoteValue7 >>> (14*i))%16384

def run(u t:ℕ):ℕ→ Cell→ℕ→ℕ
 | 0,_,_=>0
 | d+1,q,z=>
  let k:=z%8
  let v:=z/8
  if k<4 then
   let w:=run u t d (q.low k) v
   if w=0 then 0 else run u t d (q.high k) w
  else if q.test u t k (quoteValue k (v%pack k)) then v/pack k else 0

def done(u t z:ℕ):=run u t 42 (start u t) z=1
instance {z:ℕ}:Decidable (done u t z):=by unfold done;infer_instance

end Cell
end Auto
end
end Aster71.Contact.Entry
end
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.Contact.Entry.Auto
def Page(l h:ℕ):Prop:=
 ∀u t:ℕ,0<u→10≤t→t≤room u (minDegree u)→l≤u*128+t→u*128+t<h →
  ∃z,Cell.done u t z

theorem Page.join{l h i:ℕ}(a:Page l i)(b:Page i h):Page l h:=by
 intro u t hu ht ht' hl hh
 rcases lt_or_ge (u*128+t) i with ha|ha
 · exact a u t hu ht ht' hl ha
 exact b u t hu ht ht' ha hh

def successor(u t:ℕ):=
 if room u (minDegree u)≤t then (u+1)*128+10 else u*128+t+1

theorem Page.single{u t z:ℕ}(h:Cell.done u t z)(ht:10≤t)(ht':t<128):
  Page (u*128+t) (successor u t):=by
 intro x y hx hy hy' hl hh
 have h₀:y<128:=by unfold room at hy';omega
 have eq:x=u:=by unfold successor at hh;split at hh<;>omega
 subst x
 have ey:y=t:=by unfold successor at hh;split at hh<;>omega
 exact⟨_,ey.symm ▸ h⟩

def sweep(h:ℕ):ℕ→ List ℕ→Bool
 | l,[]=>decide (l=h)
 | l,k::ks=>
  let i:=k%16384
  let u:=i/128
  let t:=i%128
  decide (l=u*128+t∧10≤t∧t<128∧Cell.done u t (k/16384)) &&
   sweep h (successor u t) ks

theorem Sweep{l h:ℕ}{ks:List ℕ}(p:sweep h l ks=true):Page l h:=by
 induction ks generalizing l with
 | nil=>
  rw[sweep,decide_eq_true_eq] at p
  exact fun _ _ _ _ _ hi hj=>False.elim (by omega)
 | cons k ks ih=>
  rw[sweep] at p
  rw[Bool.and_eq_true,decide_eq_true_eq] at p
  obtain⟨⟨rfl,h₁,h₂,hq⟩,hs⟩:=p
  exact(Page.single hq h₁ h₂).join (ih hs)

end Aster71.Contact.Entry.Auto
end

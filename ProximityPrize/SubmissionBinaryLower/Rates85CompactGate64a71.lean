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
namespace ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
open GCell73
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def w0:Int:=0x4fd1139b2a22060e8f4b07
def w2:Int:=0x78e421173e713ca
def wM:Int:=0x20a62f43814c68ce2e98276646e47c
def wN:Int:=0x804435a2b9f22f3fc38f1fa6eca1b
def wO:Int:=0x7a174dcdf51774a711a763c17e9
def wP:Int:=0x259e0bd97d9ec1764918dc36d1c4c1
def wZ:Int:=0x16e45e969df465df534f62b447bb
def w01:Int:=0x61f28dca83e53a6a8bc87632d4ad74
def w02:Int:=0x180cca0e82dd68dbf4aad5ef4c5e51
def w03:Int:=0x70da238c78dc4462db4a94a4754e43
def w0a:Int:=0x366c76b7bd182ed077d703d79108000
def w0h:Int:=0x17388492a96d4e003321b68bc30000
def w0i:Int:=0x24484f2528bac9e04fe4ad3a60b0000
def w0v:Int:=0x1554acb67f342ad8bfc39c82e4f4800
def w0A:Int:=0x37bd5b3b080748750c195b38bfa59e0
def w0B:Int:=0x12242792945d64f027f2569d3058000
def w0M:Int:=0xa73811b11815d95f244c11aa3ef0da0
def w0N:Int:=0x6cd8ed6f7a305da0efae07af2210000
def w0P:Int:=0x1bdead9d8403a43a860cad9c5fd2cf0
def w0U:Int:=0x45a98db7fc47ea00996523a3490000
def w0V:Int:=0x741a96dd4f228600ffa890bacf0000
def w1c:Int:=0x13c0f9940f3ed51755afeb17b806c00
def w1d:Int:=0x5ab4c5dce5d2f8b0c7bbb111f1b8000
def w1p:Int:=0x25e52126a39c3a077da241b4e85ec00
def w1w:Int:=0x116b2c82728246a493c7ec81bbe3c160
def w1x:Int:=0xa33eec51867e0c06e8f8c4ff62766c
def w1y:Int:=0x262748505c97547435844f2c778d
def w1z:Int:=0xbc163b3f7419c74f6d7c4d1218d7c5
def w1D:Int:=0x2781f3281e7daa2eab5fd62f700d800
def w1E:Int:=-0xa3b8597f37b67b87d64ad72cdcc584
def w1F:Int:=0x281550c2da1baec3ed1cb9e429f287
def w1G:Int:=0x539c08d88c0aecaf922608d51f786d0
def w1Q:Int:=0xb9c424954b6a7001990db45e18000
def w1R:Int:=0x79ad3fbd3b63aa0ed646e564aa04000
def w23:Int:=0xaf90a1207e4b8f4ccc998fe64bd600
def w24:Int:=0x522b4c951ce5ffe02ae70f3539f6800
def w2C:Int:=0xb5698bb9cba5f1618f776223e370000
def w2W:Int:=-0x1eb290c7da723729782e0858696508c
def w3o:Int:=0x7685d9785b78fe8c021f828e5028800
def w3p:Int:=0x9711f74978f6650aff094214ca1d800
def w3q:Int:=0x20eb1e3617ae2ade665ccafb2e38200
def w3r:Int:=0x71af6373ead4ae1678e6c51eb91c400
def w3s:Int:=0x3b42ecbc2dbc7f46010fc1472814400
def w3t:Int:=0x8bda862edaad2964c1e31f11351d000
def w3u:Int:=0x117b50c5db55a52c983c63e226a3a000
def w44:Int:=0x1f71e852601f1a0b4261160234e8800
def w45:Int:=0x7275d8f115c5fd5ca08ced8566a7
def w46:Int:=-0x33299bf7c169069a72f7633e04fdb94
def w47:Int:=0x1abb22ac3142f0c523b9b611ea511700
def w48:Int:=0xcd2b85da25ea657fcf39a9492dfcf00
def w49:Int:=0x18fea04c7499596e8b6ac418162d800
def w4M:Int:=0x339a402f5c2e04e5b7b28f50f5d800
def w4N:Int:=0x344185875786d3edbb57c58533ab4420
def w4O:Int:=0x1e9bcc4f4937a2414baea4efe276344
def w4P:Int:=0x783ff2488e530c4bc7562dac7dd795
def w4Q:Int:=0x23442b1be5c4d55ee4874e7364a874f
def w4R:Int:=0x2203ca32d62f1d424ae66266baa50000
def w4S:Int:=0x22d4c6dbfe23f5004cb291d1a48000
def w4T:Int:=0x7a56bc81223407d73d4cbfbc4f05380
def w5Z:Int:=0x4bca424d4738740efb448369d0bd800
def w60:Int:=0x1101e5196b178ea1257331335d528000
def w61:Int:=0x5ce2124aa5b53800cc86da2f0c000
def w62:Int:=0x8c5ba84a21481da4e586da148b1bf50
def w63:Int:=0x2a9a9a3a2bafb3c72d37bd8b16ba00
def w64:Int:=0x9a50cbec171b7f1875a04a2c3539d00
def w65:Int:=0x85673e28ef2768c80aeccd271662000
def w66:Int:=0x3261670284ef889cd77458112a8a800
def w67:Int:=0x256a32aa468d0ae231fb8c6d22c7310
def w68:Int:=0x11db28fcb7377c12907cda6ac52a118
def w7h:Int:=0xae27e24bf6b3c9017f7cd918368000
def w7i:Int:=0xa7b4d70cab508ae6b75b200bc4d800
def w7j:Int:=-0x997cd3e7443b13cf58e629ba0ef92bc
def w7k:Int:=0x62c4dfe44c3a2974ac6f97769821c00
def w7l:Int:=0x14e3792e76015a0c92ece5a58d01d00
def w7m:Int:=0x1bcc1dce3fe576317a3610c0fe5374
def w7n:Int:=0xd5dc771ad7de3726662683d35a23800
def w7o:Int:=0x4a01f0ebfd310dc1a44364c22506800
def w7p:Int:=0x1f2f7257f9f1add62a7dc735fb8f9900
def w7q:Int:=0x118609203c7c71e7be38ead6e7f13a00
def w7r:Int:=0x41d89542dd7c1ba31d9fba4f1016800
def w7s:Int:=0x1a345977f5c4c335f260d196f8ad86c
def w7t:Int:=0x3dbfede7b7b655a69b5eb7366aa6d0
def w7u:Int:=0xa35c12d29c9a7404ba962636d8466d0
def w9L:Int:=-0xbe770a87a24fd61b5a8919c8371610
def w9M:Int:=0x29462037f551368ba64241bc1202a00
def w9N:Int:=0x82a0c0863f82f4bab0026f9a476fd00
def w9O:Int:=0x1468ac84e6e9118e2cf0a170d6630000
def w9P:Int:=0x125d7a95f8bafaf3fa35962987e085c
def w9Q:Int:=0x48265e2b88983a93de0081cde51af3
def w9R:Int:=0x44ad1bc3d9dd319df9ee281cd731
def w9S:Int:=0x1528e6aa56a94cd2891dfbded5feac9
def w9T:Int:=0x3b760a432f29094bccf0ff2b7cd600
def w9U:Int:=0x6b87feb67b4972ca9f2a0bcebc7d800
def w9V:Int:=0x4afbe0e55dcc0c4ba2404c484288800
def w9W:Int:=0xe8352dba9e450c01ff5121759e0000
def w9X:Int:=0x2e71092552da9c0066436d1786000
def w9Y:Int:=0x7a0b5192252dc38abf1f1de6165d800
def w9Z:Int:=0x23d7ff9229187b98dfb8ae9a3ed4800
def wa0:Int:=0x15c4fc497ed679202fef9b2306d0000
def wa1:Int:=0x5717de8c3c8b6136e2e79e88ab72c6e0
def wa2:Int:=0x1c587dd507d1edb73e6aa7559b898000
def wa3:Int:=0x3303a9d97a0763c228cdbd8fcec501c
def wa4:Int:=0xc86a93ce428a69d3a18fa174d1bca3
def wa5:Int:=0xbec46991cef4a6450b958bde55c1
def wa6:Int:=0x3ac6f283d4480e48d236d815a7c36d9
def wa7:Int:=0x38b0fbaa0fa3db6e7cd54eab37130000
def wa8:Int:=-0xffd00bd6c70d21043ed4f03618f49e4
def wa9:Int:=0x11fd7a4943981e2ed79b8420d6ff4700
def waa:Int:=0x193876d05954df66c768d0356a041e00
def wab:Int:=0xa1d8afa940b1b205e8ac95ebbf12b80
def wac:Int:=0x96d3c0e050f2d770a1b0ae661831f0
def wad:Int:=0x6f307738ff95d8c5e8d84303f94dd0
def wae:Int:=0x11bc65878f76e1adb7ebf4017ed17380
def waf:Int:=0x6bc08ee9b90e2603fdcc452f66fb4a0
def wag:Int:=0x3e9accee748561646605de3ef6f7200
def wah:Int:=0x1eb290c7da723729782e0858696508c
def wai:Int:=0x117d2f05c86d90188d5f367e7abc584
def waj:Int:=0x68d165dfd7130cd7c983465be2b61b0
def wdE:Int:=0xb683df9bd9157f16416a5816ff06000
def wdF:Int:=0xbbd066cb5d90242d32119abce4e5600
def wdG:Int:=0x61312cc1dc44d3b3425be60b6b34000
def wdH:Int:=0x2aa9596cfe6855b17f873905c9e9000
def wdI:Int:=0x5a4d76c5a10b838e23cf4912541400
def wdJ:Int:=0xe1c2227b52e1cde7372f68692c5800
def wdK:Int:=0x2b19a8fffe0aa3f8efb337a5ebc4800
def wdL:Int:=0x17c8fefeee6e1d290a2f4b2e5599400
def wdM:Int:=0x48909e4a517593c09fc95a74c160000
def wdN:Int:=0x76ec14865e52129799e1fe56f9ac0
def wdO:Int:=0x329e8a2641ac21d706362877f7e540
def wdP:Int:=0x2d92c0bfa819335427ea55192c31700
def wdQ:Int:=0x40dea5497ce11d191fa2d2c8f294800
def wdR:Int:=0x485c20c1c5ef85815d347144602600
def wdS:Int:=0x8f8e04b345bb92106921243605e6600
def wdT:Int:=0xa0a31aa5cebd9714ae901945a323a00
def wdU:Int:=0x5992499df302d1377963197edb89400
def wdV:Int:=0xe271429fd09d965b812702968a90d1e0
def wdW:Int:=0x933e5ad36e4ed0f2333dc71ea2c100
def wdX:Int:=0x49b2e0c37abb6a0fa2487fde94658000
def wdY:Int:=0x84a320023d4669c59d4a200f800037c
def wdZ:Int:=0x2091519e51367dff30a7570962150db
def we0:Int:=0x1effeac14b3af49e6b7b805421229
def we1:Int:=0x98d210238e54f1f088f4fe9eb42f501
def we2:Int:=0x9365c186f576d41f4490ffbd28cb0000
def we3:Int:=-0x2991ceb94d25555d7d6900a2640e2684
def we4:Int:=0x6d159dad54fda189fce8a6b8b14800
def we5:Int:=0x53da6b8655a845735bad9005e26c00
def we6:Int:=0x2509d3f59c95cf8bc0a9d8cc790ca800
def we7:Int:=0x36dd325a27779cc7ffeffcf7f7b2e00
def we8:Int:=0x1ec7e4035251da9e009a1eaf3b2e00
def we9:Int:=0x130696894f216b62151e060f5f618880
def wea:Int:=0x159af88cce767ecacf822a2b2081b280
def web:Int:=0x3c656c56947f043b3e4cbbd4fd0f500
def wec:Int:=0xb8480cabafe90b733c4cc3a3a0fb200
def wed:Int:=0x26bf10247e462558e61ce56bb734800
def wee:Int:=0x7839b77410ccd52ed314c9fbedd4000
def wef:Int:=0x21b3d203742256ae9e97688c7f4d800
def weg:Int:=0x397e5bc43f515a7b37e8850384af500
def weh:Int:=0x89d703865d0e6f72d609568c1afb200
def wei:Int:=0x23275a4c9eb92b8ea1c983f53b7d800
def wej:Int:=0x5da82e6eb75974b69f5e676f34696f4
def wek:Int:=0x1b363b5bde8c17683beb81ebc884000
def wel:Int:=0x6d5f59b145db3dc89ed52672a9d07200
def wem:Int:=0x73016b56529330c7d033226534da7b00
def wen:Int:=0x78753eea76efa54184f4092c6ed4c00
def weo:Int:=0x35f33d9cb925db8f4ff9c2b897495400
def wep:Int:=0x1f357f35ae17b71d6e0a21f7fe9022b0
def weq:Int:=0xbcc68f26916eaec9d5ad75b04efaa800
def wer:Int:=0x5e0f89f39d8c4a45846ac9efc3677aa0
def wes:Int:=0x93051d5130baa53eb81348e91eb49800
def wet:Int:=0x3d3a058eb4bb34aa86d1e45283290000
def weu:Int:=0x108dcc68c2c9802f33ea2d698fec1800
def wev:Int:=0x37186fc1ea30f0dbeea0c27c97a1914
def wew:Int:=0xd8731a8299c8afbb9a018569af50d9
def wex:Int:=0xce07534b8d9794d9edca78568593
def wey:Int:=0x3f7ab3ff03fbe6779b59f39c81fc05b
def wez:Int:=0xbf9245b9f5c5c381a5d6220108c000
def weA:Int:=0x34af330fb346a3662341c207cf5e00
def weB:Int:=0x121b08b389714a8a6448738dd597000
def weC:Int:=0x19997220f8abdc1c7d752ed90cf7a700
def weD:Int:=0x27e004fd0847c3aa94380eb0dc67000
def weE:Int:=0x753e72beaca5d2b974e4f2a6272000
def weF:Int:=0x5d16e998e73d56d60688bfd6181f800
def weG:Int:=0x135bb078a0d6aca073efa070b24b4d14
def weH:Int:=0xa6c8b2d57f60c528dd446485f5f4b8
def weI:Int:=0xc7cd5c1e53246bd4987ac2622468bcc
def weJ:Int:=0x1cae8e126ada93209dee584d1a9bc8c
def weK:Int:=0xfe19281cb6cf63b39581705379563a0
def weL:Int:=0x22f6a18bb6ab4a593078c7c44d47400
def wif:Int:=0x490c6c419a4cc4f5a3b69f72b897800
def wig:Int:=0x39945444a5362fc50c4bd0278ed8500
def wih:Int:=0x147136c3397370504f06d27a82adb00
def wii:Int:=0x59413d93bb3c23d0c48995a93588000
def wij:Int:=0x1397afdbbef439d02b247205ec88000
def wik:Int:=0x24af1896de6c03e92e3c89eddb5f043
def wil:Int:=0x91213c94a2eb27813f92b4e982c000
def wim:Int:=0x13fa5f1c13c3c051a4426eea47d07400
def win:Int:=0xf5b301925f32323476a7b81df8a4600
def wio:Int:=0x315819b7a80845c06ca7a3e8fe60000
def wip:Int:=0x7c72f5b3ac0e6ea98dbdd48c7458c00
def wiq:Int:=0x1f5a8351348418c1d6ce434febcd28e0
def wir:Int:=0x16dc521d5ccec3608b845f90f7f51400
def wis:Int:=0x158633501af42bdb54ff6ffeff564600
def wit:Int:=0x846e6346164c01799f516b4c7f60c00
def wiu:Int:=0x3fdb6c9351ec96808c9cb600584000
def wiv:Int:=-0x7d78f0ea62e3c59cb20a8f72247f1a4
def wiw:Int:=0x7dc773b48862864b9664e56291d3c00
def wix:Int:=0x24863620cd26627ad1db4fb95c4bc00
def wiy:Int:=0x71eed9c80d33a59641c44467bdf2e00
def wiz:Int:=-0x3d35652c63bda80c27f5cfd1eefc68c
def wiA:Int:=0x3e9bc4436eb1a0ed14b92f3ecf93500
def wiB:Int:=0x242e1060e2f7c2c0ae9a38a2301300
def wiC:Int:=0x3f5e0803f83e3b836cbcdc7d04c7800
def wiD:Int:=0x2850549007ea11f204640d50fe42800
def wiE:Int:=0x51db0fe4d0d3fd3477cf02538ce1700
def wiF:Int:=0x381b0f2f459e7e516c9af4f72a43f00
def wiG:Int:=0x66a5d3210af009f9598907be052080
def wiH:Int:=0x3655eaca749eb26bc305386aafb2a0
def wiI:Int:=0x10875591197bf4c8fa34c222a8a9400
def wiJ:Int:=0x7dbca13d2fb0466153e6fda86fe00
def wiK:Int:=0x26b429b0c56788b0276f1d38128800
def wiL:Int:=0x750ca394a3e9edb8de23cd9556d8e00
def wiM:Int:=0xc1810409d8dd8351d7e2043d8b7800
def wiN:Int:=0x5805fddd50214c389e39a966a318e00
def wiO:Int:=0x81bd4a92f9c23a323f45a591e52900
def wiP:Int:=0x2dd3b1c9b38ebeaf7eaa173b1a551500
def wiQ:Int:=0x2c6a97b8fcf18ecf40373386515700
def wiR:Int:=0x16354bdc7e78c767a01b99c328ab80
def wiS:Int:=0x5e1c09542e208abe7732af3e48f3e400
def wiT:Int:=0x6b272ccae1db2c3608f3a2fef4edc600
def wiU:Int:=0x2356a986406863736a3f4bb3da149e00
def wiV:Int:=0x4f480daee98c0c6511415439fbc80
def wiW:Int:=0x3518ca93b8f8823a2ec03319c7c380
def wiX:Int:=0xbd79a5c1320d2225742b488889d9c00
def wiY:Int:=0x1037a9525f38474647e8b4b23ca5200
def wiZ:Int:=0xadbe0a977010dc26a6e6e04c236d2800
def wj0:Int:=0xb2969ffccdc29f04b9960fa8ed8c4a00
def wj1:Int:=0x3dbb0beeafa459e8ebc5beaa1f151800
def wj2:Int:=0x4358180ffcf0a034f68806f340630800
def wj3:Int:=0xf63f201a928ed4f004d0f579d9700
def wj4:Int:=0x332538b2b8f7b022d0b2fec28048310
def wj5:Int:=0x19cd2017ae170272dbd947a87aec00
def wj6:Int:=0x1a2b22baefd87b4e48fc59f27c00c00
def wj7:Int:=0x2378cb0f1eedc35b6fd7e802fda2e700
def wj8:Int:=0x7bd260a7dff3a3a2f2c6c5343607e00
def wj9:Int:=0x50979972acf0aa1ec0d35dca0d08c00
def wja:Int:=0x9acec08e148a0eb12717adf2e18800
def wjb:Int:=0x2a0171adc3f832b6f70cc7a828829680
def wjc:Int:=-0x1c3a601cc74936980ccc6d357b60864
def wjd:Int:=0x25b4f038143cb5dc286c2b99860c7c
def wje:Int:=0x5e0ecbc73b6e91873ce5b38993c584
def wjf:Int:=0x93fd1e655ed4b988b7d522fc3ad7700
def wjg:Int:=0x45ed43176d5694b260f18f889a8e800
def wjh:Int:=0x107ace6d6baa0cd07b4a9e4456b24e00
def wji:Int:=0xc4190385294f6619f1a0354d4ac1930
def wjj:Int:=0x8e90b8ebb165041b6933cb0a3705d00
def wjk:Int:=0x296a64ac81db2ed448f674c66f7bdc0
def wjl:Int:=0x28762bea502c6c817a2b257aefc4ae0
def wjm:Int:=0x1bbba504a0ee892140ab7bafba426900
def wjn:Int:=0xa40543ec598e3f4a86f17cd939ec900
def wjo:Int:=0x185abdbc1b370fdef45b590671c06980
def wjp:Int:=0xf0155679f558775c3f3323025ead030
def wjq:Int:=-0xa1d8afa940b1b205e8ac95ebbf12b80
def wjr:Int:=-0x10343a699ad8df181ba19fa0586145e0
def wjs:Int:=0x12440e4d14694be7374482c4d5504f20
def wjt:Int:=0x877145f1cd9a4ddec75334d1500c7e0
def wju:Int:=0x1b2eb445acf10f653e20deb35ecb04f0
def wjv:Int:=0x2cf2b2f680eb54f8b6a7b56250e89c4
def wjw:Int:=-0x8bda862edaad2964c1e31f11351d000
def wjx:Int:=0x30b57b78366e1fbde8b6b20ce380d300
def wjy:Int:=-0x227848b6af422aff52e622652db19500
def wjz:Int:=0x3fb6d0dfd5c3a733aca9e43d096ba330
def wjA:Int:=0x6526f46ea59be6f96f8780035344800
def wjB:Int:=0x2a6200792de7f4faa601bfb3b9b2cf0
def wjC:Int:=0xd5b5ac1da1f537a66179b8505f2cf0
def wjD:Int:=0x50b7c44bf24f2b0027b4f3cc7dc6800
def wjE:Int:=0x28f57b7149147f0eae91f1982c3d800
def wjF:Int:=0x7cc8e15e0f969a5ce82a9825a14c7c
def wjG:Int:=0x7fb6d926a3d92d0119396c00b08000
def wjH:Int:=0x687e5493fa6bdf00e617b574ed8000
def wjI:Int:=0x1ea143877d5cf5c0e2fc272a488d3470
def wjJ:Int:=0x2f2adc7b902ea710e391a1034f5cc00
def wjK:Int:=0xe819e04f25895d7130089e7ef901c00
def wjL:Int:=0xb93fc9b7272300f3d21c25a33ff470
def wjM:Int:=0x2b20c26fbc8ccbb97abc250da34f4400
def wjN:Int:=0x66bb1566cdf8ac2e88950dcc3aa80b00
def wjO:Int:=0x1550e2a5bc07e0a436ab44f5c2b54c00
def wjP:Int:=0xb1c8c63489357dd2032f43d5783cc00
def wjQ:Int:=0x1a1fc2f0cd002f1a1e1352967877cb00
def wjR:Int:=0x247d3cf9563ea05e21cb969108738800
def wjS:Int:=-0x5c17b2578f56a57c688a19093c2f1a4
def wjT:Int:=-0x117d2f05c86d90188d5f367e7abc584
def wjU:Int:=0x1786ad2bf28ab50d6161fae566d7d4ec
def wjV:Int:=0xaaa565b3f9a156c5fe1ce41727a400
def wjW:Int:=0x15379d394ec1f42a6bff28f6c7190b40
def wjX:Int:=0x1dde49189c25f71719b543fecd3f9c0
def wjY:Int:=0x138a85f99cb817f56f2e4d26a05499c0
def wjZ:Int:=0x3da50146871e3ccac427a9d3e337000
def wk0:Int:=0xa32a078a16843d401c876258a2d5000
def wk1:Int:=0x9249053860ecc047720783fc701d380
def wk2:Int:=0x17f248b73eb8b87034bac4402118000
def wk3:Int:=0xc56066dea0211701b29e8fa3f98000
def wk4:Int:=0x167d2c2c0da20c6c3f34dfb42a95970
def wk5:Int:=0x720290c7eae614226ef4f99b4b988b0
def wk6:Int:=0x7efd15020e8dc29117a05e4c5268000
def wk7:Int:=0x1694108aa44000d21e882f16dedd520
abbrev C80:List FQ.C:=[_c [r24,r1o] [1,1],_c [rbC,rsX] [1,1],_c [ryI,rsX] [1,1],_c [rbC,r2] [1,1]]
theorem Qw:ucx.ucv 1 C80=true:=by decide +kernel
abbrev C81:List FQ.C:=[_c [r5X,rsE,rh6] [1,1,4],_c [r5X,rsF,rh6] [1,1,4],_c [rfu,rps,rpt] [1,1,1],_c [r5X,rsG,rh6] [1,1,4]]
theorem Q07:ucx.ucv 2 C81=true:=by decide +kernel
abbrev C82:List FQ.C:=[_c [r5L,r5M] [1,1],_c [r5U,r5V] [1,1],_c [r0s,r7C] [1,-1],_c [r0s,rbq] [1,1],_c [r8T,r0s] [-1,1],_c [r8T,r7C] [1,-1],_c [r8T,rbq] [1,1],_c [r0s,rbr] [1,1],_c [r8U,rbr] [1,1],_c [r0s,r8V] [1,1],_c [r8U,r8V] [1,1],_c [r7C,r8V] [1,1],_c [r0s,r8W] [1,1],_c [r8U,r8W] [1,1],_c [r7C,r8W] [1,1]]
theorem Qr:ucx.ucv 3 C82=true:=by decide +kernel
abbrev C83:List FQ.C:=[_c [reB,rkj,rdW,rkk,rfE,rkl] [4,8,-4,4,8,1]]
theorem Q0w:ucx.ucv 5 C83=true:=by decide +kernel
abbrev C84:List FQ.C:=[_c [r2,r6u,r6v,r43,r3B,r47] [1,1,1,2,-3,1]]
theorem Q0x:ucx.ucv 6 C84=true:=by decide +kernel
abbrev C85:List FQ.C:=[_c [r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY] [22,17,62,1,-62,2,2,-4]]
theorem Q0n:ucx.ucv 7 C85=true:=by decide +kernel
abbrev C86:List FQ.C:=[_c [r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ] [2,4,1,1,43,2,1,51,-1],_c [r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G] [5,-1,2,6,14,2,1,1,2],_c [r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u] [14,1,6,1,2,5,2,-1,2]]
theorem Q06:ucx.ucv 8 C86=true:=by decide +kernel
abbrev C87:List FQ.C:=[_c [rmk,rhZ,rml,rmm,rc6,ra,r1r,rmn,rfG,ri0] [16,2,-6,6,6,14,2,1,12,6],_c [r44,r9v,rg,rkn,rko,r1,r9M,rkp,ras,rkq] [-4,24,56,20,8,8,4,24,8,-1]]
theorem Q0o:ucx.ucv 9 C87=true:=by decide +kernel
abbrev C88:List FQ.C:=[_c [r4q,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0] [1,w9L,w0v,w1D,w0A,w9M,w0h,w0B,w4M,wM,wN,wO,wP,w0i],_c [r4q,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN] [1,w9L,w0v,w1D,w0A,w9M,w0h,w0i,w5Z,wM,wN,wO,wP,w0B],_c [r4q,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1S,r0] [1,w9L,w0v,w1D,w0A,w9M,w0h,w0B,w4M,wM,wN,wO,wP,w0i],_c [r4q,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1S] [1,w9L,w0v,w1D,w0A,w9M,w0h,w0i,w5Z,w0B,wM,wN,wO,wP],_c [r4q,ru,rc,r1,ri,re,r6,rb,r1e,r0h,r4G,r1U,r1S,rk,r0,rO] [3,w9N,w44,w0M,wif,wig,wih,wii,w0h,w01,w02,wZ,w03,w9N,wij,-0x1770e75a05800ec968337f4cbc7508c],_c [r4q,r1e,ru,rc,r1,ri,re,r6,rb,r0h,r4G,r7Y,r2u,rk,r0,rbs] [3,w0h,w9N,w44,w0M,wif,wig,wih,wii,w01,w02,wZ,w03,w9N,wij,0x1770e75a05800ec968337f4cbc7508c],_c [r4q,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,rR,r1T,r0a,r0J,r0,r8H] [3,w0v,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w01,w02,wZ,w03,wdH,w0a,wik],_c [r4q,rk,r0n,r1,r2,r5,ri,rb,r0b,r0h,r4G,r1T,r1S,r0J,r0,r8H] [3,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w0v,w01,w02,wZ,w03,wdH,w0a,wik],_c [r4q,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,r4G,r1T,r77,r0J,r0,rc8] [3,w0v,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w01,w02,wZ,w03,wdH,w0a,0x1da1765e16de3fa30087e0a3940a200]]
theorem QF:ucx.ucv 16 C88=true:=by decide +kernel
abbrev C89:List FQ.C:=[_c [r4q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r4G,r1U,r0D,r20,rO] [9,wil,wim,win,wio,wip,wiq,wir,wis,w9O,wit,w9P,w9Q,w9R,w9S,wiu,wiv],_c [r4q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r4G,r1U,r0D,r2,r0,rO] [3,w0h,w3p,w3p,w44,w3p,w0M,w3p,wiw,wix,w01,w02,wZ,w03,wiy,w0N,wiz],_c [r4q,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [1,w1Q,0x1e91b142c105324da6a15c0429e1900,w7h,0x25869809b19ecb19d47c9fb9d810700,w0A,0x17a0ac9b984fc16a8e57231c62b6b00,0x1dbb0521979484a5e6787f95be6b00,w0B,0x15a16f5d638cba6ca1e2e1d8e3b5a00,wM,wN,wO,wP,w23,w0i,w1E],_c [r4q,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0h,r4G,r1U,r0D,rn,r0,rO] [1,w1Q,wiA,w23,w0A,wiB,w7i,0x260d7389f9ba95c5f97a69c6db41500,w1p,w1c,wM,wN,wO,wP,w0V,w0i,w1E],_c [r4q,r7K,r6,re,r1,r4,rn,r1a,rc,rg,r0h,r4G,r1U,r0D,r3,r0,rO] [15,0x2be428481f92e3d3332663f992f580,0x1abed94dc198004651bf24119bf0dc00,0x6dba64b44eef398fffdff9efef65c00,w4N,w60,0xa3b61fc9a1a7fa68ef9e04a719c2e00,0x8243ba03d720e52e4c56751ea38a80,0x1adc896d4fc73da422b317a61445d600,0x10af3ee502f8abbc84bc567faf7f0400,w4O,w4P,w45,w4Q,0x10fad95f447197c1acf1a1a156e7d200,w4R,w7j],_c [r4q,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,r0h,r4G,r1U,r0D,re,r0,rO] [1,w1Q,wdI,w9T,wdJ,w7h,w0A,wdK,0x20a77a6e3e41b5b047e768b48a38000,wdL,wM,wN,wO,wP,w23,w0i,w1E],_c [r4q,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0h,r4G,r1U,r0D,rn,r0,rO] [3,w61,w3q,w9U,w44,w0M,wdM,w3q,w9V,w0a,w01,w02,wZ,w03,w9W,w0N,w2W],_c [r4q,r1y,re,rn,r6,r7,r1,r3,rg,r4,r0h,r4G,r1U,r0D,rc,r0,rO] [3,w9X,w3q,w0V,w9Y,0x3df1c3ed6b76cc5ea646ef29e1f8200,w0M,0x5713f125fb59e480bfbe6c8c1b40000,w44,w0a,w01,w02,wZ,w03,w9V,w0N,w2W],_c [r4q,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0h,r4G,r1U,r0D,rK,r0,rO] [5,wdN,wiC,0xf24540aed7be701abc4080db1785440,0x11f2f740572ebebae3e177e718ee0c00,w1w,w7k,wdO,w1d,0x64403c718342adaedde7fe430612700,w1x,w1F,w1y,w1z,wdP,w2C,w46],_c [r4q,r1x,r6,r3,r8,r1,rn,r7,r4,r9,r0h,r4G,r1U,r0D,re,r0,rO] [1,w1Q,wdQ,wiD,w7i,w0A,w0V,wdR,w1p,w1c,wM,wN,wO,wP,w23,w0i,w1E],_c [r4q,r00,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [5,wdN,wdO,0x613bdf6e5afa59d021a6f5d8a3ae340,wiE,w1w,wdS,wdT,w1d,wdU,w1x,w1F,w1y,w1z,wdP,w2C,w46],_c [r4q,rn,r1a,r6,r1,rc,re,r3,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO] [1,w0V,w1Q,w9Z,w0A,0x13821b4370a6fcf42505f798e3ced00,w23,0x104877407ae41ca5c98acea3d471500,0x126305e332f53d13589c4a1c048ff00,0x3ede509e97d82330a9f37ed437f00,wM,wN,wO,wP,0x57c850903f25c7a6664cc7f325eb00,w0i,w1E],_c [r4q,r00,r1p,r6,r1,rc,r8,r3,r4,rg,r0h,r4G,r1U,r0D,re,r0,rO] [1,w61,w61,w9Z,w0A,0x1722effa5b2011242d033c1eba46d00,0x91d59bfee6b70aa6e62110508d6b00,0x1218e19bf020a6bdcd8970e6bfad500,w0B,0x6c3eccc97c27819aea6a20e0480200,wM,wN,wO,wP,w9T,w0i,w1E],_c [r4q,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [65,0x653d144c835843ae0c6c50efefca80,0x36a4d488f247e5cc3be38067c45d7000,0x51f7efa1e7c47ef4b4b4d41f0c83f900,0x7a9bc010bdb7257734dc9e35d5d12000,wdV,0x7c8c2967a2eb4bf6ee6363bea3870000,wdW,wdX,0x589866fc49f814904491715c8fd72800,wdY,wdZ,we0,we1,0x2112d9d0bb73070f93f229fb148a4200,we2,we3],_c [r4q,r1k,r6,r3,re,r1,rc,rn,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO] [3,w61,w9U,wiF,w3q,w0M,0x3a8651ca51f4f6dc6f11e6caab6c700,w9W,0x372911a998dfb73a09d4de540dafd00,0xbc9af1dbc7886991fdda7c7ca7d00,w01,w02,wZ,w03,0x10758f1b0bd7156f332e657d971c100,w0N,w2W],_c [r4q,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [35,0x194f451320d610eb831b143bfbf2a0,0x1fdb74291e3b4c2227ee55db2e44b800,wiG,0x298d190d88852aa1db99fcc46fc4bc80,0x79ee3791218fee800a77778c233a49a0,0x3ece220e6e820fe72dfe7fd7a294ca00,0x46475ba88a72f2190c5f0b0e775f9600,0x27af1690a48c4ccd57621d77d9c08000,0x273000351a513b88451b5b27800c0c00,0x476b8763aad7254305ecd62fbb13cf4,0x118953553f6c1c75b7bc9153d25a1b1,0x10b12fa3288234f2d769e2a3744db,0x5249b9ebc2cb4732bfe661b7eade663,0xffbd188dc6993d004fa4a11a3f7b800,0x4f5e2d214918999aaec43aefb3810000,-0x1662343c649df2e3924c3b6b222f010c],_c [r4q,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO] [3,w9X,w9Y,w0V,wiF,w0M,0x2c02feeea810a61c4f1cd4b3518c700,w3q,0x45ac648542c407fa29c9f06b678fd00,0xf3fedcd85abd929b1f2ec93d687d00,w01,w02,wZ,w03,0x1ef8e1f6b5bb662f53237794f0fc100,w0N,w2W],_c [r4q,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r0h,r4G,r1U,r0D,r2,r0,rO] [1,w1Q,wa0,we4,w1D,w0A,0x6c0a8c0790c3f5dd96a9d08d93db000,w7h,w1p,w1c,wM,wN,wO,wP,0x194f451320d610eb831b143bfbf2a00,w0i,w1E],_c [r4q,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0h,r4G,r1U,r0D,r0r,r0,rO] [1,w1Q,0x530bebbb1c2a9c6f0b3f0c757dad800,0x3264714cdde8e6bec357a3c0f375800,we4,w0A,0x8559d11ab19a06c919c4e4c98fcda00,0x39a61abab2db0f1ed3522ccca065800,w1p,w1c,wM,wN,wO,wP,wa0,w0i,w1E],_c [r4q,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0h,r4G,r1U,r0D,r7,r0,rO] [1,w1Q,wdI,w23,wdJ,w7h,w0A,wdK,w23,wdL,wM,wN,wO,wP,w9T,w0i,w1E],_c [r4q,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0h,r4G,r1U,r0D,rK,r0,rO] [5,0x3b760a432f29094bccf0ff2b7cd60,w1d,0xcceb7eaa853eea429654488bec4e060,w7k,w1w,0x3917f36ca12825ee50f83d089baa4c0,wiH,0xef61f23351222f33c524e947beb7e40,wiC,w1x,w1F,w1y,w1z,0x348a95f387a0026b09ee930044d2840,w2C,w46],_c [r4q,rn,r1x,r8,r7,r1,r3,re,r4,r9,r0h,r4G,r1U,r0D,r6,r0,rO] [1,w0V,w1Q,w7i,wdR,w0A,wiD,w23,w1p,w1c,wM,wN,wO,wP,wdQ,w0i,w1E],_c [r4q,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [5,wdO,wdT,wdN,w0N,w1w,wiE,wdS,w1d,wdU,w1x,w1F,w1y,w1z,wdP,w2C,w46],_c [r4q,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0h,r4G,r1U,r0D,re,r0,rO] [1,w1Q,w9Z,we5,wiI,w0A,w0V,w1c,w0B,wiJ,wM,wN,wO,wP,w23,w0i,w1E],_c [r4q,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO] [11,w4S,0x5ce2124aa5b53800cc86da2f0c0000,0x54415f73aa3bf6d3195b12b8fc73800,0x62ee727cd7fd79649cb9f7cb4d53200,0x26522eb8958501d078516eb703c1dca0,0x1c45546b66b9e92921cc3c8fe1aa1800,0x112f0e3490296d7bffd966d08f3f4800,0x14ed8bd37de0db01a5eca518bcb95e00,0x1a0d86ca907b67e5265f8d2c5fc12400,0xd94ab95ca7b32800ae8f1a04e84a400,0x1672407e68e4880dc0089b1650bd154,0x582ee4dfdfd6807bd67265c2c2af29,0x53f0057d98802032dc2314950703,0x19dca825865d250152411765b03744b,0x18f1b6698c006aca36ed371822790000,-0x708ebd87764d74ed635373eed7c7cac],_c [r4q,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [125,0xd957ab29d27ac9af0c14e1aabeca80,0x71eee1df243f005263c9d4beee7b9800,0xacacb57ecd9777a57c708530fe3bf900,0xea040043ce96a44ea3cf85db77ffd800,0x1b37758bd2eb8e6126e8618ab593de260,0xf148c0b76166abfb51356a35c01fc800,wdW,0x8dba75292719a494381544ac09af8000,0xadea45c55497966a078e1b18e4d61800,0xff12513f6224f2cacc04b3cf09d908c,0x3ea14e3074cb4112227ce274818af2f,0x3b9d60fd90ac73f5939ebbb57acc5,0x125e2bc932568476c1b12386c46d123d,0x4ff92f209b5bd0cf09e6917c40abf400,0x11b74ea524e334928702a8958135f0000,-0x4ff103b31e341a5153a28b10e7cc7174],_c [r4q,r1k,re,rx,r8,r1,r6,rn,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO] [3,w61,w3q,wiK,wdM,w0M,w9U,w9W,wiL,w3r,w3s,w01,w02,wZ,w03,w0N,w2W],_c [r4q,r1t,r8,r02,r3,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [65,wiH,0x420984b8dc4e32a145de15ae0f69cc00,wiG,0x56e77bfbfb6ea6fa3f77d54d68a0bc80,wdV,0x74a363d1a8a866ad556aed6be4cb2e00,0x828485a6b7fa0ac0cdd51488948cf200,wdX,0x48c6dbd0557249fd12a084b7125f8400,wdY,wdZ,we0,we1,0x28913ea9f5a3cefec273a33c0d0e1100,we2,we3],_c [r4q,r1y,re,rn,r3,r1,r6,r8,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO] [3,w9X,w3q,w0V,wiM,w0M,w9Y,w9V,wiN,w3r,w3s,w01,w02,wZ,w03,w0N,w2W],_c [r4q,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [15,wiO,0x250f3cb3fe494aa442c3a4ca0b4c4600,0x19e35c087452d1371c92989ea9146200,wiP,w4N,0x3ab15319d5da69878b958816a9af3300,wiQ,0x369d8f9dca87add33caa55a9bb9d8200,w60,w4O,w4P,w45,w4Q,0x2a47513b27ee21c3cc47ebc0d6ca3600,w4R,w7j],_c [r4q,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [5,0x23d7ff9229187b98dfb8ae9a3ed480,wiR,0x9f7ecdab95fef2bdd0ef856c98aa780,0x19ad87ee9907dff60d6834c0a21d0800,w1w,0x1ff2bbc07800a8c62fe6f26b2d606e00,0x23b7b998f5f3b96758513654fc4f4200,0xc589bfc8987452e958df2eed3043800,w1d,w1x,w1F,w1y,w1z,0xc1194d449c85e69d22aca91d3391b00,w2C,w46],_c [r4q,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [15,wiO,wiQ,wiP,wiS,w4N,wiT,0x1f34e6021788e132a98e8706cc020300,we6,w60,w4O,w4P,w45,w4Q,wiU,w4R,w7j]]
theorem Qf:ucx.ucv 17 C89=true:=by decide +kernel
abbrev C90:List FQ.C:=[_c [r4q,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [15,0xb1aa5ee3f3c63b3d00dcce19455c0,wiS,0x2e42bc4502071a9484caa13bea206e80,0x1ec5db86c910854da36dfd05fc36a980,w4N,0x6a4917d444ea746bfcb28efd55571300,0x6b87feb67b4972ca9f2a0bcebc7d80,we6,w60,w4O,w4P,w45,w4Q,wiU,w4R,w7j],_c [r4q,r1t,r02,rk,r1,r2,re,r0r,ri,r4,r0h,r4G,r1U,r0D,r0j,r0,rO] [65,wiR,0x1e82d464894b70e2afc7c7798597600,0xcaebc090701e26956226735d900cda00,wdV,0x1d0546cc47d606a3f7c1fc250d0065a00,0x82e4268d554838e94c243a6aab6c8e00,0x9c0679d1223c13959feb35661a4fac00,0xa07febd2fbde835d98355620b736d800,wdX,wdY,wdZ,we0,we1,0x19d975ed8de27227c5638276e0eb83000,we2,we3],_c [r4q,r09,r4,r3,rc,r1,r1v,r6,r8,ru,r0h,r4G,r1U,r0D,rK,r0,rO] [5,wiV,w1d,0xc8a95fee6033a49828a70645cf08080,w7k,w1w,wiW,0xee9bbe111bda5114c879c5f52dc2700,0x458fa915a27d2c7b5215f7118c73200,0x36c5570601508b915af6d310e8c9f00,w1x,w1F,w1y,w1z,we7,w2C,w46],_c [r4q,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0h,r4G,r1U,r0D,r6,r0,rO] [1,w0V,w1Q,w23,wdR,w0A,0x33495ea20fcecae6d12da64f62ffe00,w7i,w1p,w1c,wM,wN,wO,wP,wdQ,w0i,w1E],_c [r4q,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [5,wiV,wiW,0x651ae4196561b06b10fea6757879780,0x5b25817f503266a84fd4aa325862e00,w1w,wdS,wdT,w1d,wdU,w1x,w1F,w1y,w1z,we7,w2C,w46],_c [r4q,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0h,r4G,r1U,r0D,re,r0,rO] [1,w1Q,wiI,we5,w0V,w0A,w1c,w9Z,w0B,wiJ,wM,wN,wO,wP,w23,w0i,w1E],_c [r4q,r09,r1p,rr,re,r1,r6,r8,r4,r9,r0h,r4G,r1U,r0D,r3,r0,rO] [5,0x116a636dff11fa80265948e8d24000,0x28a2e800a87f4880597aff74954000,0x7a84725815104dc8d272518424b4200,we7,w1w,0xd7804cfff63533dcae80163d9ad6800,0x7cf9217e46febf28b915d4786ee3800,wiX,w7k,w1x,w1F,w1y,w1z,0x2bbd81bb4fff6b90ba6b1dd705e8800,w2C,w46],_c [r4q,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [95,0x9f4a5fbb2ae986ae8c40994d574a80,0xb24fe02a4626e4e2ec561208a6e87c00,0x7f5252905aadfb4d1892aca8055ff900,0x5fcaba4c8fe19b623bd77e21be239800,0x14af44dae7fab3e36f7d68da0f1e75a20,0xb6ea750f8228fbf91fcc66fa31d36400,wdW,0x6bb6aaf650ea8751ed2ee2454f0a8000,0x83415660cf47d57d260fc63aba56a000,0xc1dab8a0cfb5ae4834a769ef44eca04,0x2f994fe76300df88a9921cbef1d0005,0x2d4ea5df6df3b449ff8d1e04cdf77,0xdf5a665b59de9cae52039b857d8039f,0x4126abcb0ede0a2d7fecfc6676246a00,0xd76d55eca1d50ea3da5dc48a9e150000,-0x3cc1693635acb7d76885c5d9a5ed4bfc],_c [r4q,r1k,r8,rr,re,r1,r6,rn,r4,r9,r0h,r4G,r1U,r0D,rx,r0,rO] [3,w61,wdM,wiL,w3q,w0M,w9U,w9W,w3r,w3s,w01,w02,wZ,w03,wiK,w0N,w2W],_c [r4q,r1t,r3,r09,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO] [25,0x13e94bf7655d30d5d1881329aae950,0x201d254260fcf46706c4748476195e40,0x3352e990857804fcacc483df029040,0x1c7bb877c90fc01498f2752fbb9ee600,wa1,0x2cdc617805ca9da520da5b50e1d7fe00,0x3232f853d09b3f36768d07e5c2fb2200,wa2,0x1bfdb7015bf0e16155eef7f7a49ae400,wa3,wa4,wa5,wa6,0x11251fbc2c5560fe7ffaff0d7d67e600,wa7,wa8],_c [r4q,r1y,rr,rn,re,r1,r6,r8,r4,r9,r0h,r4G,r1U,r0D,r3,r0,rO] [3,w9X,wiN,w0V,w3q,w0M,w9Y,w9V,w3r,w3s,w01,w02,wZ,w03,wiM,w0N,w2W],_c [r4q,r09,r2,r3,rc,r1,r4,r1v,r0j,rg,r0h,r4G,r1U,r0D,r0r,r0,rO] [25,wiY,0x370233f45578095f26a51cb1243a5200,0xc483e5a850cc582fe9cd7a8c4d26200,0x604328b3f79d0f65c36d68697d22ec00,wa1,wa2,we8,0x54b1bb543fbefbfdeb9d9713b8290400,0x82cb45793f95c4e29b151228db30c000,wa3,wa4,wa5,wa6,0x482753b081cd6a5da6a01bbea1a23800,wa7,wa8],_c [r4q,r09,r1K,rk,r0j,r1,r2,r3,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [15,0x8f5ffe48a461ee637ee2ba68fb5200,we8,0x4d0897cbcb179fe228389e41e6571800,0x683ed327a9a3b74a6424202daedb1800,w4N,wiT,0x1a67ae9ae61c6971a953dff74c7d3600,we6,w60,w4O,w4P,w45,w4Q,0x28680e6ffe29f9b960b8042b8d083800,w4R,w7j],_c [r4q,r09,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [25,wiY,we8,0x53faea59729049e2c4d090c0b8508a00,wiZ,wa1,wj0,0x2c68bd4f8a9715eb7e38770272409e00,wj1,wa2,wa3,wa4,wa5,wa6,wj2,wa7,wa8],_c [r4q,r1w,re,rk,r0j,r1,r2,r09,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [45,wj3,0x506adab8d38c6edf2801a518bdc76e00,0x96aeecaa8dba70c750a835acf53dda00,0x13654dba6ba7cc0cad46056235bf1b000,0x9cc4909606947bc93207508f9b01cc60,0x14041b778845a5217eed4e3ca06798600,0x1ae1ffad9ed25cb2a7ca82f3af1f600,0x6f1d7be0d5c16ea341fd8a656b25f800,0x3305af4c4146abe37059939a17f78000,0x5bd364eddba6e6c3e30beecfa7629cc,0x168bfd6d9aaf924e3560289057986bf,0x157618ad34151f815e1a6c89033f5,0x69cc8153b14e801cad95eb5a2df95ed,0x78045c67d946baa1f622074fcec8dc00,0x660b5e98828d57c6e0b327342fef0000,-0x1cc767bb5ccb13b6e0ab27d2e2ceb834],_c [r4q,r1t,rk,r09,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO] [25,0x3d8fc806a4a3b53c01343d5e765c0,0x5447de137ade16854fd2120d6e647d00,0xf416a3244a5b87157e3e3bcc2cbb00,wiZ,wa1,wj0,0x2c1bc99582494948f336f5b5bc2cab00,wj1,wa2,wa3,wa4,wa5,wa6,wj2,wa7,wa8],_c [r4q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r4G,r7p,r2u,r20,r3V] [9,wil,wim,win,wio,wip,wiq,wir,wis,w9O,wit,w9P,w9Q,w9R,w9S,wiu,wiv],_c [r4q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r4G,r7p,r2u,r2,r0,r3V] [3,w0h,w3p,w3p,w44,w3p,w0M,w3p,wiw,wix,w01,w02,wZ,w03,wiy,w0N,wiz],_c [r4q,r2x,r6,r3,re,r1,ru,r8,r4,r9,r0h,r4G,r7p,r2u,rn,r0,r3V] [1,w1Q,wiA,0x565f91bbb78e015b19301125109500,w23,w0A,wiB,w7i,w1p,w1c,wM,wN,wO,wP,w0V,w0i,w1E],_c [r4q,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0h,r4G,r7p,r2u,rn,r0,r3V] [1,w1Q,w1D,0x1d06a5b753c8a1803fea242eb3c0000,we4,w0A,0x2090ee80f5c8394b93159d47a8e2a00,w0B,w1D,w0B,wM,wN,wO,wP,wa0,w0i,w1E],_c [r4q,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0h,r4G,r7p,r2u,r7,r0,r3V] [1,w1Q,wdI,w23,wdJ,w7h,w0A,wdK,w23,wdL,wM,wN,wO,wP,w9T,w0i,w1E],_c [r4q,r02,r1e,rk,rc,r4,r1,rn,ri,r3,r0h,r4G,r7p,r2u,r2,r0,r3V] [75,0x25c47dd25e3d9942bfc250853287600,0xb1aa5ee3f3c63b3d00dcce19455c00,0x178d6fa884808d4a3ed10bda050732800,0x60579847abfd9845076a9709f1d48000,0x65b1726476505eb37354a953311d2000,0x105479ba4b5a223a4a8b6db9a025854a0,0xbcd6751bd733fe4dbecb9299fca4e000,0xd5efaf665f27f790866793a8d69800,0xc7cdecbe2e48163b0a31e42ff3989600,0x990afd8c6e162b467a6938af6c4f054,0x2593fbb6ac79f3d7ae4aee45e7535e9,0x23c4d3cb56cddf2cf22c0a39b0143,0xb054d78b7cd82ada76a48840f74a48b,0x112c0344df70b56afa59ce8a687d29e00,0xaa12f2fe2eeb924b767fec01a5390000,-0x2c7eae5dd18f97089ac39d03a65311ac],_c [r4q,r09,r1e,rk,rc,r4,r1,rn,rg,r3,r0h,r4G,r7p,r2u,r2,r0,r3V] [15,0x9711f74978f6650aff094214ca1d80,wj3,0x46d06bea70b37f5d278c56f9bebdd400,0x15a0ffeb7b7cf80860ab100a5052f600,0x127343c992f364e08d7a6aa39418a800,w4N,0x294ee99e17135fa101bc8811af441100,0x57f7c89467635654ca8aa900c363000,0x265b8fc9a7b68fa7cac159c747517d80,w4O,w4P,w45,w4Q,0x36182c52d798f6c7a26f2221a16e2d00,w4R,-0x94ad9846bf5e49a6a8ce14eeadb9fbc],_c [r41,r1c,rf,r0b,r1,r2,r3,r5,rb,rR,r11,rha,rfN,r0d,r0,r0V] [1,w1D,w1R,w0v,w0A,0x7b716ccd1237366bd12950f14bf9200,w7l,w0h,w0B,wM,wN,wO,wP,0x122d46719f497f55eb9c39ac8b19000,w0B,wj4],_c [r41,rd,r2i,r3,r78,r1,ra,r2,rf,r5,rb,rR,r11,rha,r3o,r0d,r0,r05] [3,w0v,0x1b8770b27c0b98ffdc3c2298e17c43,wa9,w3t,w1G,w0v,waa,w3u,w0U,w0a,w01,w02,wZ,w03,w3o,w0a,w1G],_c [r41,rd,rO,r3,r78,r1,ra,r2,rf,r5,rb,rR,r11,rdA,r3o,r0d,r0,r05] [3,w0v,w7m,wa9,w3t,w1G,w0v,waa,w3u,w0U,w0a,w01,w02,wZ,w03,w3o,w0a,w1G],_c [r41,r5,rd,rf,r78,r1,ra,r3,r05,r2,rb,rh,r11,riB,r3o,r0d,r0,rbD] [1,w0h,0x285a6c9c064ca1d9b372e677c121f8,0x61d2ec3cfbcab5187b4c1a7a48fd608,0x2d7888082e63e76c421e88ea084f27e,w0P,0x5f694e00fe63d3d96beb2ba9841a7e,0x5da742cd337fa98f2b8dbdcd12871fc,w0P,0x8b190c74f11beba4218e5c365b00008,w0B,wM,wN,wO,wP,w1D,w0B,0x370ee164f81731ffb8784531c2f886],_c [r41,rf,rq,rpu,rkL,r1,ra,r5,rb,rdu,r05,ri,rb4,r2k,rd,r7,r0,ra9] [1,we9,-0x70e980731d24da603331b4d5ed82190,wea,wN,w0P,w4T,w0h,w0B,wab,w0P,w1D,wM,wP,w4T,0x2c7990e045e00d59e1c2c50b1f836e80,w0B,wO],_c [r41,r2z,rq,r3,r1,r2,rf,r5,r8,ry,rsY,r05,r8I,rmO,r1n,r0,ra9] [1,w0v,wac,w7l,w0P,0x7d0e3ece8d18a692fee6e56bd3a7e00,w1R,w0h,wj5,w0B,wN,w0P,wP,wM,w1p,w0i,wO],_c [r41,r2z,rq,r3,rN,r1n,r1,r2,rf,r5,rb,rsY,r05,r8I,rmO,r8,ra9] [1,w0v,wac,w7l,w0B,wj5,w0P,0xa1568df3b5d370734ecb92a63457e00,w1R,w0h,w0i,wN,w0P,wP,wM,w1p,wO],_c [r41,rf,rdZ,r2,r3,r05,r1,ra,r6i,r5,ry,rU,rR,r11,r2u,r2d,rd,r0] [3,w3u,w3t,waa,wa9,w1G,w1G,w0v,w7m,w0U,w0a,0xe35ec6e7d5a95c2cf1cd8a3d7238800,w01,w02,wZ,w03,w0v,w0N],_c [r41,r05,ri,r0I,ri3,r5,r1,ra,r6i,rd,r2,ry,rR,r11,r2u,r2d,rmr,r0] [3,w1G,w3u,wj6,wj7,w0U,w1G,w0v,w7m,w0v,wj8,wj9,w01,w02,wZ,w03,w47,w0N]]
theorem Qg:ucx.ucv 17 C90=true:=by decide +kernel
abbrev C91:List FQ.C:=[_c [r41,r3,rms,r05,r0I,r2,r1,ra,r6i,ri,rd,ry,rR,r11,r2u,r2d,r5,r0] [3,wj7,w3t,w1G,wj6,wj8,w1G,w0v,w7m,w3u,w0v,wj9,w01,w02,wZ,w03,w0U,w0N],_c [r41,rN,rdZ,r2,r3,rb,r1,ra,r6i,r5,rU,rf,rR,r11,r2u,r2d,rd,r05] [3,w0a,w3t,waa,wa9,w0N,w1G,w0v,w7m,w0U,wja,w3u,w01,w02,wZ,w03,w0v,w1G],_c [r41,r9w,rU,r5,rf,r1,ra,r6Z,rd,r05,ry,rR,rF,r1S,r2k,r7,r0,r4c] [1,wea,w5Z,w0h,we9,w0P,w4T,wab,w4T,w0P,w0B,wM,wN,wO,wP,wjb,w0i,wjc],_c [r41,rf,r6Z,ry,r5,r3,r1,r05,r2,rU,rR,rF,r1S,r2k,r8o,r0,r4c] [1,w1R,w1D,w0B,w0h,web,w0P,w0P,wec,w5Z,wM,wN,wO,wP,w0v,w0i,wjd],_c [r41,r9w,rU,r5,rf,r1,ra,r6Z,rd,rN,rb,rR,rF,r1S,r2k,r7,r05,r4c] [1,wea,w4M,w0h,we9,w0P,w4T,wab,w4T,w0B,w0i,wM,wN,wO,wP,wjb,w0P,wjc],_c [r41,rf,rb,r6Z,rU,r5,r3,r1,rN,r2,r05,rR,rF,r1S,r2k,r8o,r4c] [1,w1R,w0i,w1D,w4M,w0h,web,w0P,w0B,wec,w0P,wM,wN,wO,wP,w0v,wjd]]
theorem QS:ucx.ucv 17 C91=true:=by decide +kernel
abbrev C92:List FQ.C:=[_c [r41,r2i,r1O,rf,rd,rX,r1,ra,r3,r2,r5,rp,rb,rR,r11,rha,rfN,r0,r0V] [5,0xe6bce666f71ca6125bf03f6fec9a00,w3t,w7n,w24,w7o,w1w,w24,w7p,w7q,w0V,w7r,w1d,w1x,w1F,w1y,w1z,w1d,w62],_c [r41,r1q,r0q,rf,r78,r1,r3,r05,r2,rp,rb,rR,r11,riB,r3o,r0d,r0,rbs] [1,wed,w0h,wee,wef,w0P,weg,w0P,weh,w0h,w0B,wM,wN,wO,wP,wei,w0B,0x5e25b025d20c85ed1c3902ec480d3f],_c [r41,r1q,r0q,rf,r3,r78,r1,rb,r05,rp,r2,rR,r11,r3N,r3o,r0d,r0,rh2] [1,wed,w0h,wee,weg,wef,w0P,w0B,w0P,w0h,weh,wM,wN,wO,wP,wei,w0B,wje],_c [r41,r1q,r0q,rf,r3,r78,r1,rp,r05,r2,rb,rR,r11,rdA,r3o,r0d,r0,r5G] [1,wed,w0h,wee,weg,wef,w0P,w0h,w0P,weh,w0B,wM,wN,wO,wP,wei,w0B,wje],_c [r41,rd,rq,r3,rT,r1,ra,r2,rf,r5,rb,rh3,r25,rkM,r2d,rcK,r0d,r0,r0V] [3,w0v,wad,wjf,wjg,w0M,w0v,wjh,w3u,w0U,w0a,0x3fce1a3ac518410bb83508256d43a8c,w02,wZ,w03,w01,w3o,w0a,wji],_c [r41,rd,rq,r3,rT,r1,ra,r2,rf,r5,rb,rkN,rkr,r0V,r2k,rmP,r0d,r0,rb4] [3,w0v,wad,wjf,wjg,w0M,w0v,wjh,w3u,w0U,w0a,wZ,0x446c76768528be24a1a6e229a5c89af,wji,w03,w02,w3o,w0a,w01],_c [r41,rq,rf,rd,rkL,r1,ra,rcd,rpu,r5,r4,r9,r05,rT,rb4,r2k,r7,r0,ra9] [1,-0x1ffd289e7ccc015d3edb69e00df8bd0,wjj,wjk,wN,w0P,wjk,wjl,0x66ea814f065d61a41b1fc1d0697f140,w0h,w1p,w1c,w0P,wjl,wM,wP,0xba8d0be07d6e155db6c6b8bf4af1400,w0i,wO],_c [r41,r0d,rq,re,rcd,rkL,r1,ra,r7,rd,r5,r05,rT,rb4,r2k,rb,rsZ,r0,ra9] [3,w3o,wad,wjm,wae,w02,w1G,w0v,wjn,w0v,w0U,w1G,wae,w01,w03,w0a,w47,w0a,wZ],_c [r41,rq,re,rsZ,rkL,r1,ra,r7,r5,rcd,r0d,r05,rT,rb4,r2k,rd,rb,r0,ra9] [3,wad,wjm,w47,w02,w1G,w0v,wjn,w0U,wae,w3o,w1G,wae,w01,w03,w0v,w0a,w0a,wZ],_c [r41,rt0,rq,r3,r4,rks,r1,r2,rf,r5,r9,r0V,rT,rmP,r2k,rcK,r0,ra9] [1,w0v,wac,w7l,w1p,0x1136526a34701c5b3302d981acabd69,w0A,0x90c61983916b614490eced7430eda00,w1R,w0h,w1c,wj4,w1c,wN,wP,wM,w0i,wO],_c [r41,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0V,rm,r5,rh,r11,rt1,r3o,r0,r3V] [3,wjo,0x39ada761c182b4e53a10d2c44cf06b00,w0a,w1D,w47,w48,w0M,w48,w4T,wjp,wjq,w0U,w01,w02,wZ,w03,w0a,wej],_c [r41,rd,rm,rfK,rf,rp,r1,ra,r5,r0V,rX,ry,r7,rR,r11,r2u,r2d,r0,r6i] [3,waf,wjr,wjs,wjt,w5Z,w0M,waf,w0U,wju,0xb779644c66557d72bed5769bb556de0,w0a,0x1153604ae46e05bd136f41ccabeab260,w01,w02,wZ,w03,w0N,wjv],_c [r41,rN,rm,rfK,rf,rb,r1,ra,r5,r0V,rX,r7,rd,rR,r11,r2u,r2d,rp,r6i] [3,w0a,wjr,wjs,wjt,w0N,w0M,waf,w0U,wju,0x1000a0296b7cb11335e9ed11076b6de0,0xcca56663f56ac810972ac255fd4b260,waf,w01,w02,wZ,w03,w4M,wjv],_c [r41,r3,rd,rm,r3w,rN,r1,ra,r6i,r0V,r63,ri,rR,r11,r2u,r2d,rb,r5,r2] [5,0x2c8d39c9a76f914890e02f733131d100,w24,wjw,w3t,w1d,w1w,w24,w7s,w62,0x10794d84ee88bf141ba5e71591d66800,w3u,w1x,w1F,w1y,w1z,w2C,w0V,0x42841ae8efe8e7557d68299b24f0200],_c [r41,ra,rm,rd,r3,r2,r1,rf,r5,r0V,rp,rb,rg,rh,r25,r0D,r1f,r0,r7o] [5,w24,wjw,w24,0x23cf9166b9c4beb244c1fd821de00100,0xce5ea117ca9610ba3f4b48ac5a0d200,w1w,w3t,w0V,w62,w3t,w1d,0xde05d2c3f7932944ecca2e466f13800,w1x,w1F,w1y,w1z,w1d,w7s],_c [r41,r7,rd,rdX,rX,rm,r1,ra,r5,r0V,rf,rp,ry,rR,rF,r1S,r2k,r0,r4c] [3,0x3bf22c54140e61833f0f1d97f2fb6b00,w48,wjx,0x1dbba491dacea3be6331da2e90a5bd00,wjy,w0M,w48,w0U,wjz,w47,w5Z,w0a,w01,w02,wZ,w03,w0N,wej],_c [r41,re1,rm,re,re0,rp,r1,ra,r1E,r0V,r5,ry,rd,rR,rF,r1S,r2k,r0,r4c] [15,0x80744bc31b0e4d1db9494ec878ef2d00,-0x25d4b23885ff4f1a2b1d38501f062d00,0xd4871846fc0d6ccbbd6e9eedbeeac00,0x93cd2add560c5eaf2f385d98a1606800,0x17af34b82641a444ae856911113b3800,w4N,0x216c2ee1942867ec9c395842aa596c00,0xe257d805fbdaad57c97cf3f0dcaf500,0x3188a1ad603b343d788e8ddda436b7f0,wa0,w60,0x52133e0d4ad1241a309b9c48ec38200,w4O,w4P,w45,w4Q,w4R,0x6d91a491d94b328a93d42611f78a8c4],_c [r41,rm,r8p,r5,ra,ri,r9w,r1,rd,r3w,r0d,ry,rR,rF,r1S,r2k,r0V,r0,r4c] [3,-0x5a90533367ff2ff83412b066a38fd00,w47,w0U,wag,0x729c8b7de015789aeabd3732222f800,0x21420d7477f473aabeb414cd9278100,w0M,wag,0x5a90533367ff2ff83412b066a38fd00,0x70c23b69f593e3920710530b5009000,w0a,w01,w02,wZ,w03,0x61849d8e43f37340d5ff57f827a7330,w0N,0xe0f4e9bc0a9d5be3b177cb6b448834],_c [r41,r1C,rkt,r8o,rm,r2,r05,r1,rku,rr,ri,r4c,rR,rF,r1S,r2k,rb,ry] [1,w0h,0xaed102a5faf085ea0499182dfa23500,wjA,w0V,wag,wjB,wjC,0x95d2625986572c7b792e5415e3f5d00,wjD,wjE,wjF,wM,wN,wO,wP,w0i,wjG],_c [r41,r1C,r2,rm,rkv,rf,r1,r3,r05,ri,rb,rR,rF,r1S,r2k,r8o,ry,r4c] [1,w0h,0x8f52913a66d48c648dbad20b74bda00,w0V,w49,wjD,wjC,0x5e193e5a08a15ae9dce424617c5cd00,wjB,wjE,w0i,wM,wN,wO,wP,wjA,wjG,wjF],_c [r41,r7,rd,rb,rX,rm,r1,ra,r5,r0V,rN,rp,rf,rR,rF,r1S,r2k,rdX,r4c] [3,0x3769226f6ef70847351287f0a6e56b00,w48,w0N,0x2244ae767fe5fcfa6d2e6fd5dcbbbd00,wjy,w0M,w48,w0U,wjz,w0a,w4M,w47,w01,w02,wZ,w03,wjx,wej],_c [r41,re1,rm,re,rb,rp,r1,ra,r1E,r0V,rN,rg,r5,rR,rF,r1S,r2k,re0,r4c] [5,0x2c872a8bfa93ca751ec6582f0290e500,-0xc9c3b682caa6fb363b4681ab5020f00,0x6233721c179f85a1fa036912390ba00,w2C,0x62f559d1b31860103d3e51980d29200,w1w,0xcd9cb9622f1d364bfc10602685efa00,0x66ce5cb1178e9b25fe08301342f7d00,0x1082e08f2013bc147d84d9f48c123d50,w1d,0x118bfd9664c7abea8ee5327fedaa7e00,w0V,w1x,w1F,w1y,w1z,0x32fa1f94b8e87afaf0c0b27465614e00,0x2485e185f31910d8dbf16205fd2e2ec],_c [r41,rm,rf,rN,ra,r7,r9w,r1,rd,r3w,r0d,r5,rR,rF,r1S,r2k,rb,r0V,r4c] [3,wjq,w47,w0a,w48,0x3735882f3f9ada424f5ad56155ef9300,wjo,w0M,w48,wab,wja,w0U,w01,w02,wZ,w03,w0N,wjp,-0x3c2c881b582cac5320efcaa929836c],_c [r41,rN,rm,r8o,r3w,ri,r1,r5,r0V,r63,r3,rR,rF,r1S,r2k,rb,r2,r4c] [1,w0B,-0x13c0f9940f3ed51755afeb17b806c00,0x2915a64a8e72fff01573879a9cfb400,w1c,w1R,w0A,w0h,0xba3458a9a7a05f425532893103ab10,0x76739bba45a0c9c07acbbc6f9aa6800,wjj,wM,wN,wO,wP,w0i,wag,0x74b8d68851380a397f2bd7f866277c],_c [r41,r1C,r2,r3,rX,rE,r1z,rf,r05,rm,rb,rp,rh,r11,r3N,r5Q,r0q,r4S] [27,wek,wel,wem,wen,weo,wep,weq,wer,wes,wet,weu,wev,wew,wex,wey,wez,-0x1786ad2bf28ab50d6161fae566d7d4ec],_c [r41,r13,r2,r1Q,r3,rm,r1,r05,rb4,r4,r9,r7,r11,r3N,r5Q,rH,r0,r4S] [3,w4S,weA,weB,weC,weD,w7t,w7u,w01,w3r,w3s,weE,w02,wZ,w03,weF,w0N,w2W],_c [r41,rmO,r2,r1Q,r3,rm,r1,r05,r7,r4,r9,r13,r11,r3N,r5Q,rH,r0,r4S] [3,w01,weA,weB,weC,weD,w7t,w7u,weE,w3r,w3s,w4S,w02,wZ,w03,weF,w0N,w2W],_c [r41,r29,r05,rX,rE,r1,r2,rb4,rr,r4,r9,r40,r11,r3N,r5Q,rm,r0,r4S] [9,wjH,wjI,wjJ,wjK,wjL,wjM,w9P,wjN,wjO,wjP,wjQ,w9Q,w9R,w9S,wjR,w9O,wjS],_c [r41,rmO,r05,rX,rE,r1,r2,r40,rr,r4,r9,r29,r11,r3N,r5Q,rm,r0,r4S] [9,w9P,wjI,wjJ,wjK,wjL,wjM,wjQ,wjN,wjO,wjP,wjH,w9Q,w9R,w9S,wjR,w9O,wjS],_c [r41,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,r11,r3N,r5Q,rf,r0,r4S] [1,w0h,w63,w64,w65,w66,w67,w49,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wjT],_c [r41,r0K,r3,r05,r0L,rm,r1z,r2,rE,r4,r9,rh,r11,r3N,r5Q,rf,r0,r4S] [1,w0h,w64,w0A,w49,w65,w67,w63,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wjT],_c [r41,r1C,r2,r3,rX,rf,r1z,rE,r05,rm,rb,rp,rR,r11,rcU,r3o,r0q,r5G] [27,wek,wel,wem,wen,weq,wep,weo,wer,wes,wet,weu,wev,wew,wex,wey,wez,wjU]]
theorem Qh:ucx.ucv 18 C92=true:=by decide +kernel
abbrev C93:List FQ.C:=[_c [r41,r13,rE,re,r1Q,rp,r1,r0V,rj,r4,rg,rR,r11,rcU,r3o,ri6,r0,r5G] [3,w4S,0x30187167c4cd502cf4c41d2775b3500,0x2fe7776d6bf62f7a758f7b7fcc04900,w3p,0x13d2047ca4634ceb20d4534ae3207700,w0M,0x6cc5bcc6872a540440ea6bc8b754d30,0x537a128455a1349947ea9ece06c1a00,w0a,0x340dafde677256d8a25b01b7c45edd00,w01,w02,wZ,w03,0x19832b765b5a72c0d7940daff5768e00,w0N,wah],_c [r41,r13,r1Q,r2,r05,ryJ,r1z,rf,rm,r4,r9,rR,r11,rcU,r3o,rds,r0,r5G] [5,0xf195b15a51fc10ecf932ef53f43d40,0x117d0060ceadebafc0908c7a5f15cac0,0x11f3f4dcd58578cd21f5a1df5c3c6d80,w1w,0x16f10cbd754d59bd8f2bd4ded197a80,0x2d241c5b7282655fbab51d666f4e7dd0,0x260623eb228f2524a2f627af75214000,0x1aecd94e55e1c459024c89d3a6a02f40,wiX,w7k,w1x,w1F,w1y,w1z,0xaf5ea8249cd7f8bd2a684b6a30539c0,w2C,0xa5dedbab0bebc74e3ed28b981cf4014],_c [r41,rm,r3,r2,rds,r1,r05,rf,r5G,r4,r9,rR,r11,rcU,r3o,r1Q,r0,ryK] [1,wjV,web,wec,0x322c49835e17bf9b0b41a470e287c00,0x68a00e704cf7961c64911197ade4f0,0x31335a540337cf1345d04a1f44c74f0,w1R,0x2f9dc2a1e893f586d6a246720dc584,w1p,w1c,wM,wN,wO,wP,wjV,w0i,w0h],_c [r41,r29,r2,r05,r40,rH,r1,rf,rE,r4,r9,rR,r11,rcU,r3o,rm,r0,r5G] [3,w4S,wjW,w7u,wjX,w44,w7t,wjY,wjZ,w3r,w3s,w01,w02,wZ,w03,wk0,w0N,wah],_c [r41,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rR,r11,rcU,r3o,rf,r0,r5G] [1,w0h,w63,w64,w65,w66,w67,w49,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai],_c [r41,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r11,rcU,r3o,rf,r0,r5G] [1,w0h,w63,w0A,w49,w64,w67,w65,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai],_c [r41,r1C,r2,r3,rX,rf,r1z,r05,rm,rE,rb,rp,rR,r11,rdA,r3o,r0q,r8y] [27,wek,wel,wem,wen,weq,wep,wer,wes,weo,wet,weu,wev,wew,wex,wey,wez,wjU],_c [r41,r13,rm,r7,r1Q,r3,r1,r05,r2,rH,r4,r9,rR,r11,rdA,r3o,r0,r8y] [3,w4S,weD,weE,weB,weC,w7t,w7u,weA,weF,w3r,w3s,w01,w02,wZ,w03,w0N,wah],_c [r41,r29,rf,r05,r40,r2,r1,rH,rE,r4,r9,rR,r11,rdA,r3o,rm,r0,r8y] [3,w4S,wjY,w7u,wjX,wjW,w7t,w44,wjZ,w3r,w3s,w01,w02,wZ,w03,wk0,w0N,wah],_c [r41,r0K,rE,r3,rm,r0L,r1z,r2,r05,r4,r9,rR,r11,rdA,r3o,rf,r0,r8y] [1,w0h,w66,w64,w65,w49,w67,w63,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai],_c [r41,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r11,rdA,r3o,rf,r0,r8y] [1,w0h,w63,w0A,w49,w64,w67,w65,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai],_c [r41,r2,rm,r3,r0f,rX,rE,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,r89] [3,weG,weH,weI,-0xa73811b11815d95f244c11aa3ef0da0,weJ,w7s,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,-0xa794585db331e0e24000c2a0436ff10],_c [r41,r2,r1Y,r3,rX,rE,rm,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,rbu] [3,weG,w0A,weI,weJ,w7s,weH,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,-0x6fd6fd22ab2a986d33e7676783ca530],_c [r41,r2,rm,r3,rX,re3,rE,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,re4] [3,weG,weH,weI,weJ,w0M,w7s,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,0x5c46ac9b1c07831bb4b0f6047f170]]
theorem Qy:ucx.ucv 18 C93=true:=by decide +kernel
abbrev C94:List FQ.C:=[_c [r41,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh4,r25,rkM,r2d,r9h,r0,r0V] [5,waj,w7p,w24,w7o,weL,w1w,w24,w7n,w7q,w0V,w7r,w1d,0x18c2b2c69e436998c1e93b74571fd94,w1F,w1y,w1z,w1x,w1d,w62],_c [r41,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rkN,rh5,r0V,r2k,rkO,r0,rb4] [5,waj,w7p,w24,w7o,weL,w1w,w24,w7n,w7q,w0V,w7r,w1d,w1y,0x20754c7f89098f6cf1a6fc260aa8179,w62,w1z,w1F,w1d,w1x],_c [r41,rq,r3,rd,rX,reE,r1,ra,rf,r2,r5,rp,rb,r0V,r10,rkO,r2k,r9h,r0,ra9] [5,waj,w7p,w24,w7o,0x16415dba70a1aeac83176fd61480b0d,w1w,w24,w7n,w7q,w0V,w7r,w1d,w62,weL,w1F,w1z,w1x,w1d,w1y],_c [r41,rt2,rq,rpu,r7,rkL,r1,ra,rdu,r6c,r0d,rb,r05,rf,rb4,r2k,rt3,rd,r0,ra9] [1,w0V,-0x6bd523730814f150280254e75ada190,0x14a7271cca838317cd69482e65023280,0x3020d8a26fa484c804882b4a026d1680,wN,w0P,wk1,0x9cc452a92ba1c8f5dd7d35fd2c6ab80,w0h,w49,wk2,w0P,0x13296b502b1f8f57156ab8a131060880,wM,wP,w0V,wk1,wk3,wO],_c [r41,rb,rq,r3,r6c,rf,reE,r1,rp,r2,r9h,r05,r1I,rkO,r2k,rt0,r0d,r0,ra9] [1,wk2,0x2673e1c558d7cef74a052f1515431f0,0x2366cc0a1fe5aaccb2e1f7bce6e1d00,w0h,0x726b964f667181aec64c5c58fd14000,0x2b2ff8e8a8bcb9b130dc76a52cbd69,0x30d5487f196db5975cf8119dd86dcf0,w0V,0xec34a3850c89c4655a41ac3a80bda00,wM,0x6e812bbee9992ddaf21499ae737cf0,we5,wN,wP,0x6c689ddc7a8e0f597f82090f0034800,w4M,wk3,wO],_c [r41,rq,r3,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r8,r05,r8I,rkO,r9h,r0,ra9] [3,0x244a5df4433c24ca7f3914078236b74,0xb71ef231da3ce8a855b702c9d99ebd4,wk4,0x1b0657959667041721c90974b75fac4,0x79ff57d906c2a34680734c22210bc5,0x909bb4c50f6c3e52d25faee62ffe4f8,wk4,0xf493389139f223a9e5e45e54cb72b2c,0x151e5c342d8351e7b388e50807937a18,w0U,0x1e7fd5f641b0a8d1a01cd3088842f14,w0a,0x500359b7e5b9b955011abc316a38348,0x169c5cec08a99b0c51ec62c40ef28a8,w03,w02,w01,w0a,wZ],_c [r41,r2z,rq,r3,rT,rf,r2,r05,r5,r8,rb,rkz,r1n,rmP,rt4,rcK,r1I,r0,r5O] [1,w0v,wac,w7l,0x73e68a50a8290eaebd02d1ce593819,w1R,0x80b2b88b399d2b20934e77e2e24fe58,w0A,w0h,0x5414bbe2765f4b4c22526f19656c58,w0B,wP,w1c,wN,wO,wM,wZ,w0B,0x38de094953b564ffad2235e8a332c40]]
theorem QO:ucx.ucv 19 C94=true:=by decide +kernel
abbrev C95:List FQ.C:=[_c [r41,rq,r3,rd,rX,r10,r2,ra,rf,r05,r5,rp,rb,rmE,r25,rmQ,rkO,r9h,r6b,r0,r5O] [5,waj,w7p,w24,w7o,0x22ef7a2e2799edf95aaebef574f0d59,w7q,w24,w7n,w1w,w0V,w7r,w1d,w1z,0x148910b0cf2e69d4062229b06f0b24,w1y,0x138c40120aed44efe6fa9033bae763,w1x,w45,w1d,0x1a30e7071496c87ee2205a23049580b0],_c [r41,r05,rq,r3,rT,r2g,r1D,rd,ra,r2,rf,rb,rt5,r5,rmP,reF,rt6,rpv,r0g,r0,r5O] [7,0x1862d7e9d3832fb3354b17e8d3d87520,0x90b10cf47ec93a98e64df7eeff176f0,0x2b671cac2821c53f9502dcc62b98e5c0,0x291221619e5cd3a80c445360de1648,0x6487c1fca9ca83627ea606ceeffaa10,0x302dbe569191441e83a1694f6806884,wk5,wk5,0x18a94e7b092ce9ba90bfe5d5f89cfca0,0x12f8343af57a6c8c6903cc0e4c79a540,wk6,0x356a320a1b3a430917b93ba4a75f,0xa28ba002a1fd220165ebfdd2550000,0x2871e2cb800b24def0fd27adf0202b,0xe48b4ad88916dda3462913cbf03f64,0xfabf4abb14ecfccf491762b176692,0x1075252f26f574a3bffae057fbc6147,0x5c2f375d9c7a8d178fdf9e6eb01f800,wk6,0x24ec93a5b903ad377ca751e9a167d7d0],_c [r41,r05,rq,rT,r0b,r1D,rd,ra,r2,rf,r3,rb,rkz,r5,reF,r8,rmQ,rt6,r0g,r0,r5O] [3,w0M,0x2444a4dc9d94a7b10764402ed524c88,0xe1b44718f1b888c5b6952948ea9c86,0x1ad2d5c0c3839e31eb4d96d6a1be478,0x7a4404f4ca9c80781e6d3a4a3de2f6,wk7,wk7,0x1353152577d994d32357176b87c598c4,0xf4267bcfee83dac60118a53ff31dfa8,0xb78baef325ab318c3a82bbdeb1f3758,w0a,w03,w0U,w01,0x33c15ea57c33ae095a9e6f56f2c0c64,wZ,w02,0x1e91013d32a7201e079b4e928f78bd8,w0a,0xc92b1d192dc74f1d0f01f04c7911098]]
theorem Q0h:ucx.ucv 20 C95=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
open ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.GPrice73
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kGk:JRulesB72 .z .psi 512 ⟨0x3e9accee748561646605de3ef6f7200,0x3e9accee748561646605de3ef6f7200,-0x79ad3fbd3b63aa0ed646e564aa04000,0xbe770a87a24fd61b5a8919c8371610,0x30ef2f36238cd7a5b57ae115d1909f0,-0x3cd69fde9db1d5076b2372b25502000,-0x96d3c0e050f2d770a1b0ae661831f0,0,0x37bd5b3b080748750c195b38bfa59e0,0xcb6758ca4f16d922d4573dbc8c07d00,0x17388492a96d4e003321b68bc30000,-0x12242792945d64f027f2569d3058000,-0x1bdead9d8403a43a860cad9c5fd2cf0,0,0x20a62f43814c68ce2e98276646e47c,0x804435a2b9f22f3fc38f1fa6eca1b,0x7a174dcdf51774a711a763c17e9⟩ 0x259e0bd97d9ec1764918dc36d1c4c1 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.he.1
  have u2:=h.q.hv.2
  have u4:=h.q.hr
  have u7:=h.q.hi
  have u8:=h.limit
  have v1:=h.q.hv.1
  have v4:=hz.hw
  have v7:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t:0<=max (T-2) 0:=le_max_right _ _
  have v2:T-2<=max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d4⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=uo5 (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2,b9⟩|⟨a7,n,b2,b9,d9⟩;obtain j|j:=h.byT74 0;exact p16 QF 0 l erz ezr s u7 v7 j un m c6 d4 b9 t;exact p16 QF 1 l erz ezr s u7 v7 v2 un m c6 d4 b9 j;obtain j|j:=h.byT74 0;exact p16 QF 2 l erz ezr s u7 v7 j un m c6 d4 d9 t;exact p16 QF 3 l erz ezr s u7 v7 v2 un j m c6 d4 d9
  ·have mixZ:=ukU (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩|⟨a7,n,b2⟩
   ·rcases h.ucJ with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩
    ·exact p17 Qf 0 a5 v4 v1 az u4 s erz u2 v2 ezr x y m n h.pay.floor l
    ·exact p17 Qf 1 rb u8 ez ezr u2 s a5 j ut x y m n u7 t l
    ·rcases h.ucM with a0|a0|a0|a0|⟨a0,b3⟩|a0|a0|a0;exact vd1 Qw 0 a0 j;exact vd3 Qr 0 a5 a0;exact p17 Qf 2 b6 ezr u1 erz s v4 b5 j un x y m n a0 t l;exact p17 Qf 3 a0 erz u2 s v4 u4 u1 j ut x y m n u8 t l;exact p17 Qf 4 a0 erz u2 s j u8 b3 ezr un x y m n u1 t l;exact p17 Qf 5 a0 ut v1 ezr b5 s erz u1 j x y m n u2 t l;exact p17 Qf 6 a0 u2 erz un s u1 v1 ezr j x y m n u8 t l;exact p17 Qf 7 a0 u2 u8 erz v1 s u1 un j x y m n ezr t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.zero66 with a8|a8|a8|a8;exact vd1 Qw 0 a8 j;exact vd3 Qr 0 a5 a8;rcases h.ufO j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qf 8 b6 u4 u1 erz s ezr o j v1 x y m n d t l;exact p17 Qf 9 d erz u1 u4 s u8 v1 j ut x y m n u2 t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qf 10 b6 c2 u1 u4 s ezr erz j un x y m n d t l;exact p17 Qf 11 u8 c1 erz s ezr u2 u1 j ut x y m n u4 t l;exact p17 Qf 12 b6 o erz s ezr u4 u1 j un x y m n u2 t l;rcases alignedPay with d|d;exact p17 Qf 13 o u4 u1 erz s ezr b6 j un x y m n d t l;exact p17 Qf 14 d erz u1 u2 s ezr u8 j ut x y m n u4 t l;rcases alignedPay with d|d;exact p17 Qf 15 o u4 b6 u1 s ezr erz j un x y m n d t l;exact p17 Qf 16 d erz u8 u1 s ezr u2 j ut x y m n u4 t l;exact p17 Qf 17 b6 a8 erz re s a0 h.q.he.2 j ut x y m n u7 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      exact p17 Qf 18 b6 vr ez erz s u7 u2 j ut x y m n b3 t l
    ·exact p17 Qf 19 b6 ut ez ezr b5 s erz u1 j x y m n v1 t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 Q06 0 h.so v4 u1 a8 u2 h.b0 az v1 l;exact vd1 Qw 0 a8 j;rcases h.ufO j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qf 20 b6 j u1 ezr s v4 o erz u4 x y m n d t l;exact p17 Qf 21 u8 d u4 v1 s u1 u2 j ut x y m n erz t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qf 22 c2 erz o u1 s u4 ezr j un x y m n d t l;exact p17 Qf 23 c1 erz u4 u1 s u8 ezr j v1 x y m n u2 t l;exact p17 Qf 24 b6 o u1 u2 s erz u4 a0 j ut x y m n t l;rcases alignedPay with d|d;exact p17 Qf 25 o u4 u1 erz s ezr b6 j un x y m n d t l;exact p17 Qf 26 d u2 re u4 s erz u8 a0 j ut x y m n t l;rcases alignedPay with d|d;exact p17 Qf 27 o u4 b6 u1 s ezr erz j un x y m n d t l;exact p17 Qf 28 d u2 u8 u1 s erz u4 a0 j ut x y m n t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd7 Q0n 0 vw vr u2 b5 a0 u1 a8 l;exact vd1 Qw 0 a8 j;rcases h.zero67 with o|o|o|⟨o,c2⟩|o|o|o;exact vd1 Qw 0 o j;exact vd3 Qr 1 o a5;exact p17 Qf 29 b6 u7 a0 ezr s vr o un j x y m n b3 t l;exact p17 Qf 30 b6 c2 u1 ez s vr u7 uv j x y m n b3 t l;exact p17 Qf 31 b6 o ez vr s u7 u2 uv j x y m n b3 t l;exact p17 Qg 0 o vr ez u2 s u7 b6 uv j x y m n b3 t l;exact p17 Qg 1 o b6 ez s u7 u2 b3 uv j x y m n vr t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 Q06 0 h.so v4 u1 a8 u2 h.b0 az v1 l;exact vd1 Qw 0 a8 j;rcases h.ufO j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qg 2 b6 j u1 ezr s o erz u4 v4 x y m n d t l;exact p17 Qg 3 u8 d ez v1 s u1 u4 j ut x y m n erz t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qg 4 b6 c2 u1 u4 s ezr erz j un x y m n d t l;exact p17 Qg 5 c1 u1 u4 u8 s ezr erz j v1 x y m n u2 t l;exact p17 Qg 6 b6 o a0 u2 s erz u4 j ut x y m n u1 t l;rcases alignedPay with d|d;exact p17 Qg 7 o erz u1 u4 s ezr b6 j un x y m n d t l;exact p17 Qg 8 d u4 a0 u2 s erz u8 j ut x y m n re t l;rcases alignedPay with d|d;exact p17 Qg 9 o u1 b6 u4 s ezr erz j un x y m n d t l;exact p17 Qg 10 d a0 u8 u2 s erz u4 j ut x y m n u1 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd7 Q0n 0 vw vr u2 b5 a0 u1 a8 l;exact vd1 Qw 0 a8 j;rcases h.zero67 with o|o|o|⟨o,c2⟩|o|o|o;exact vd1 Qw 0 o j;exact vd3 Qr 1 o a5;exact p17 Qg 11 b6 u7 u1 ezr s j o vr un x y m n b3 t l;exact p17 Qg 12 b6 c2 ez vr s u7 u1 uv j x y m n b3 t l;exact p17 Qg 13 b6 o ez vr s u7 u2 uv j x y m n b3 t l;exact p17 Qg 14 o u2 ez vr s u7 b6 uv j x y m n b3 t l;exact p17 Qg 15 o ez b6 vr s u7 u2 uv j x y m n b3 t l
   ·exact p16 QF 4 v4 ezr s uv u2 erz v2 rb x y m b2 ez t l
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·rcases h.ucJ with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩;exact p17 Qg 16 a5 v4 v1 az u4 s erz u2 v2 ezr x y m n h.pay.floor l;exact p17 Qg 17 rb u8 ez ezr u2 s a5 j ut x y m n u7 t l;exact p17 Qg 18 b6 erz u1 u2 s v4 u4 j ut x y m n u8 t l;exact p17 Qg 19 b6 ezr ez erz s u7 j un u1 x y m n u8 t l;exact p17 Qg 20 b6 ut ez ezr b5 s erz u1 j x y m n v1 t l;exact p17 Qg 21 b6 rb ez ezr j s u8 uv u1 x y m n u7 t l;exact p17 Qg 22 b6 rb ez ezr j s u8 un u1 x y m n u7 t l
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·exact p16 QF 5 rb v4 ezr s uv u2 erz v2 x y m n ez t l
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2⟩|⟨a7,n,b2⟩|⟨a7,n⟩;exact p16 QF 6 uk ez kwz s u7 v7 uv v2 x n m b2 kz t l;exact p16 QF 7 ez kwz s u7 v7 uv v2 uk x y m b2 kz t l;exact p16 QF 8 uk ez kwz s u7 v7 uv v2 x y m n kz t a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hc
  have o:=h.q.hi
  have d:=h.q.he.1
  have u0:=h.q.hX
  have u1:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a9,lf⟩:=h.outside hg hw hf
  have t:0<=max (T-2) 0:=le_max_right _ _
  have x:T-2<=max (T-2) 0:=le_max_left _ _
  simp only[urn,ujE] at jetCost
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c6⟩|⟨m,s,c6⟩|⟨m,s⟩;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with a2|a2;exact p17 Qg 23 a2 ie uk y o d u4 x u1 u0 s l um t hg;exact p18 Qh 0 m a2 ie h.so h.q.ha y h.b0 d o u4 av x u1 u0 s l t hg;exact p17 Qg 24 h.so m d a9 y h.b0 o ie u4 x u1 u0 s n um t cm;exact vd3 Qr 2 m j;exact vd3 Qr 3 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 4 m j;exact p17 Qg 25 h.so m d a9 y h.b0 o ie u4 x u1 u0 s n um t cm;exact vd3 Qr 5 m j;exact vd3 Qr 6 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 7 j m;exact vd3 Qr 8 l m;exact p17 Qg 26 u4 h.so ie a9 y h.b0 d cm o x l u0 c6 n um t ef;exact p18 Qh 1 hw u5 ie a9 y d cm o av x u1 u0 c6 l um t j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 9 j m;exact vd3 Qr 10 l m;exact vd3 Qr 11 j m;exact p18 Qh 2 hw u5 ie d a9 y x cm av o u1 u0 c6 l um t m;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 12 j m;exact vd3 Qr 13 l m;exact vd3 Qr 14 j m;exact p18 Qh 3 hw u5 ie d a9 y av cm o x u1 u0 s l um t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hc
  have d:=h.q.he.1
  have u0:=h.q.hi
  have v1:=h.q.hr
  have v2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=v1;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have l:0<=max (T-2) 0:=le_max_right _ _
  have n:T-2<=max (T-2) 0:=le_max_left _ _
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz:L<0\/(2*512<=L/\L<4*512)\/6*512<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   simp only[ubq,psiSpec,urn,ujE,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨m,a1⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 0 hk d h.so h.q.ha j x h.b0 ie u0 s av n m hX wax1 a1 lmu l hg
    ·rcases uca nuq with o|⟨o,b3⟩
     ·have a8:=j
      exact p18 Qh 4 h.so hk d j x h.b0 u0 ie s n m hX wax1 a1 lmu um l hg
     ·have a8:=j
      exact vd2 Q07 0 b3 m hg
   ·obtain ⟨m,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 1 hk d h.so h.q.ha j x h.b0 ie u0 s av n wax3 m hg b9 xmu l wax1
    ·rcases uca nuq with o|⟨o,b3⟩
     ·have a8:=j
      exact p18 Qh 5 h.so hk d j x h.b0 u0 ie s n wax3 m hg b9 xmu um l wax1
     ·have a8:=j
      exact vd2 Q07 1 b3 m hg
   ·obtain ⟨m,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 2 hk d h.so h.q.ha m x h.b0 ie u0 s av n hg j xmu b9 lmu l wax3
    ·rcases uca nuq with o|⟨o,b3⟩
     ·have a8:=j
      have a6:=j
      obtain a4|a4:=step53 k 85;rcases h.fix with b1|⟨b1,c4,d6⟩;exact p18 Qh 6 hk ie h.so wax2 x h.b0 o a4 s b1 ut cm j wax1 b9 v2 l wax3;rcases h.cash67 with b8|⟨b8,d8⟩;exact vd1 Qw 0 b1 b8;obtain e0|e0:=step53 a 5;obtain e4|e4:=h.byR74 127;exact p18 Qh 7 um hk h.q.hv.2 o wax2 x h.b0 v2 h.so s cm j wax1 b9 n e4 l wax3;exact p17 Qg 27 ie hk a4 wax2 x h.b0 s n e4 cm uv wax1 b9 h.so v2 l wax3;obtain e4|e4:=ubS (ubj a) (by decide) 2;exact vd2 Q07 2 ay e0 e4;obtain g1|g1:=h.byR74 127;exact p18 Qh 8 hk h.q.hv.2 g1 wax2 x h.b0 v2 s o um cm j wax1 b9 h.so n l wax3;exact p19 QO 3 e4 hk a4 v2 wax2 x h.b0 g1 d8 um n cm ie wax1 b9 ya h.so l wax3;rcases h.fix with b1|⟨b1,c4,d6⟩;exact p18 Qh 9 a4 hk d b1 wax0 x u0 ie s ut hg j xmu b9 lmu l wax3;rcases h.cash67 with b8|⟨b8,d8⟩;exact vd1 Qw 0 b1 b8;exact p19 QO 4 n hk d d8 ie wax0 x av u0 lmu cm j xmu b9 a4 um l wax3
     ·have a8:=j
      exact vd2 Q07 3 b3 m hg
   ·obtain ⟨m,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p19 QO 5 hk d h.so uk j x h.b0 ie u0 s av n v1 cm b2 xmu lmu l wax2
    ·have o:=j
     have a8:=j
     rcases jlz with a6|⟨a6,c2⟩|a6;exact vd1 Qw 1 a6 wax0;exact vd1 Qw 2 c2 wax0;obtain a4|a4:=h.byT74 0;exact p17 Qg 28 h.q.hK hk d x u0 ie s v1 a4 wax1 cm b2 a6 ur l wax2;exact p17 Qg 29 h.q.hK hk d a4 ur x u0 ie s n wax1 cm b2 a6 v1 wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,ak,eqn3⟩:=jetCost
   obtain ⟨R,al,ab,ai,nuq2,aj,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=aj (by omega)
   simp only[ubq,psiSpec] at y2
   have y3:=ak (by omega)
   simp only[urn,ujE] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain m|m:=al;rcases nu with j|j;exact p20 Q0h 0 hk d h.so h.q.ha m u0 h.b0 ie cm s av n y2 hX y ai ab j l g0x0;exact p20 Q0h 1 cm hk d j h.q.ha m h.so h.b0 u0 ie n y s xmu ab ai y2 av l g0x0;rcases nu with j|j;exact p20 Q0h 2 cm hk m uk j h.so h.b0 u0 ie d n y2 s lmu v1 y xmu av l g0x0;exact p19 QO 6 h.q.hK hk d m ie u0 cm s v1 n y2 ur ai y ab j l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hL
  have t:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hX
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have u9:=h.q.hv.1
  have v0:=h.q.ha
  have v5:=h.q.hp
  have v7:=high.w2
  have v8:=h.q.hv.2
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x:0<=max (T-2) 0:=le_max_right _ _
  have u7:T-2<=max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz:L<0\/(2*512<=L/\L<4*512)\/6*512<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   have oneAll:=unV (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[urn,ujE,ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q06 1 hw l h.b0 v8 u9 h.so v0 wax0 hg
   ·exact vd8 Q06 2 u9 v0 v8 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    exact p18 Qh 10 hw u9 u7 av ie h.so o h.b0 v0 hg l u6 wax1 d wax2 b2 x wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    obtain j|j:=h.byT74 0;obtain s|s:=ubS v5 (by decide) 230;exact p18 Qh 11 h.so l s ie av o h.b0 u6 hg v0 j u9 m d wax1 a1 x wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;exact p17 Qg 30 ie s t u5 cm o h.b0 wax0 u6 j a8 m d wax1 a1 h.so x;obtain a6|a6:=step53 r 462;exact vd9 Q0o 0 a6 h.so l s c7 u9 h.b0 wax0 hg ie;obtain a4|a4:=ubS v5 (by decide) 231;exact p17 Qg 31 cm uv c0 a6 u6 o h.b0 wax0 h.so t j m d wax1 a1 a4 x;exact p17 QS 0 u5 a4 cm c0 t o h.b0 wax0 uv h.so j m d wax1 a1 u6 x;obtain s|s:=ubS v5 (by decide) 230;exact p18 Qh 12 j l s ie u7 o h.b0 u6 hg v0 u9 h.so m d wax1 a1 av wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;exact p17 QS 1 j s t u5 u7 o h.b0 wax0 u6 a8 ie m d wax1 a1 h.so cm;exact p18 Qh 13 u5 h.so l c7 j o h.b0 wax0 hg a8 uv m d wax1 a1 u7 u6 t
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    exact p18 Qh 14 h.b0 l h.so u5 t o ie u6 hg av u7 un wax1 wax2 wax3 b9 x wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain j|j:=h.byT74 0;obtain s|s:=step53 r 358;exact p18 Qh 15 u9 h.so s v0 l o h.b0 u6 hg ie av j m wax1 wax2 b2 x wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;obtain a6|a6:=ubS v5 (by decide) 179;exact p18 Qh 16 s l v8 a6 av o h.b0 la hg u6 j h.so m wax1 wax2 b2 x wax0;obtain a4|a4:=step53 k 333;exact p17 QS 2 a4 a8 u6 ie o h.b0 a6 h.so cm j m wax1 wax2 b2 u9 x wax0;exact p17 QS 3 ie a6 j u6 u5 o cm t a8 m wax1 wax2 b2 a4 x wax0;obtain a6|a6:=step53 k 333;obtain a4|a4:=step53 e 0;exact vd9 Q0o 1 l a4 u9 a6 h.so h.b0 c7 ie hg wax0;exact p18 Qh 17 l a4 u6 h.b0 uv a6 o h.so c7 um j m wax1 wax2 b2 hg x wax0;rcases h.fix with a4|⟨a4,c1,c8⟩;exact vd1 Qw 0 c0 a4;obtain b1|b1:=step53 r 360;exact vd5 Q0w 0 c7 b1 l a6 hg wax0;obtain b8|b8:=ubS v5 (by decide) 180;exact p18 Qh 18 c8 b1 a6 l t cm o b8 c1 uv wax0 m wax1 wax2 b2 u7 j;exact p18 Qh 19 c8 t l b8 ie o u5 cm uv u7 m wax1 wax2 b2 a6 j wax0;obtain s|s:=step53 r 358;exact p18 Qh 20 u9 h.so u7 v0 l o h.b0 u6 hg j av ie m wax1 wax2 b2 s wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;obtain a6|a6:=ubS v5 (by decide) 179;exact p18 Qh 21 s l v8 u7 av o h.b0 la hg j un u6 m wax1 wax2 b2 a6 wax0;obtain a4|a4:=step53 k 333;exact p17 QS 4 a4 a8 u6 ie o h.b0 a6 h.so j u7 m wax1 wax2 b2 u9 cm wax0;exact p17 QS 5 ie u7 a6 a8 u6 u5 o j t cm m wax1 wax2 b2 a4 wax0;obtain a6|a6:=step53 k 333;exact p18 Qh 22 l ie j h.b0 u9 a6 o h.so c7 um u6 m wax1 wax2 b2 u7 hg wax0;exact p18 Qh 23 j l a6 c7 uv o u6 hg a8 u5 m wax1 wax2 b2 u7 t wax0
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    rcases h.ubv high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qh 24 n t u5 v0 lm g0x0 ie cm l u7 av wax1 d wax2 b2 w0 wax0;rcases jlz with s|⟨s,b3⟩|s;exact vd1 Qw 3 s wax1;exact p18 Qh 25 b6 t n u5 l o cm s j ut u9 d wax2 b2 v7 x wax0;exact p18 Qh 26 s t n u5 l o cm u9 j ut b6 d wax2 b2 v7 x wax0;rcases h.vCases with s|⟨s,b3,b7,b4,c9,e5⟩;rcases jlz with a8|⟨a8,c0⟩|a8;exact vd1 Qw 3 a8 wax1;exact p18 Qh 27 b6 cm v0 lm o t a8 s j ut n d wax2 b2 l x wax0;exact p18 Qh 28 a8 cm v0 lm o t n s j ut b6 d wax2 b2 l x wax0;exact vd6 Q0x 0 t b5 v7 h.q.he.2 s b3;exact p18 Qh 29 b6 t u5 l lm g0x0 n cm j ut wax1 d wax2 b2 ie x wax0;exact p18 Qh 30 b6 u5 cm n l g0x0 t lm j ut wax1 d wax2 b2 ie x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qh 31 n t u5 v0 ie g0x0 lm cm l u7 av m d y7 a1 w0 wax0;obtain s|s:=ubS v5 (by decide) 170;exact p18 Qy 0 b6 lm v8 n av o hg h.q.he.2 j un m d y7 a1 s x wax0;obtain a8|a8:=step53 p 4239;exact p18 Qy 1 b6 n t cm a8 g0x0 ie l j ut m d y7 a1 s x wax0;exact p18 Qy 2 l u5 t s o cm ie wax0 j ut m d y7 a1 n x a8;exact p18 Qy 3 b6 t cm n v7 o ie lm j ut m d y7 a1 l x wax0;exact p18 Qy 4 b6 t u5 l lm g0x0 n cm j ut m d y7 a1 ie x wax0;exact p18 Qy 5 b6 t cm n u5 g0x0 l lm j ut m d y7 a1 ie x wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qy 6 n t u5 v0 ie g0x0 cm l lm u7 av m d wax1 a1 w0 ge8;exact p18 Qy 7 b6 l u9 n u5 o cm t v7 j ut m d wax1 a1 x ge8;exact p18 Qy 8 b6 ie cm n t o v7 lm j ut m d wax1 a1 l x ge8;exact p18 Qy 9 b6 lm u5 l n g0x0 t cm j ut m d wax1 a1 ie x ge8;exact p18 Qy 10 b6 t cm n u5 g0x0 l lm j ut m d wax1 a1 ie x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact p18 Qy 11 t l u5 g0x1 v0 lm h.b0 ie h.so u6 av u7 m d y y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact p18 Qy 12 t g0x1 u5 v0 lm l h.b0 ie h.so u6 av u7 m d y y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact p18 Qy 13 t l u5 v0 g0x1 lm h.b0 ie h.so u6 av u7 m d y y2 x g0x0
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

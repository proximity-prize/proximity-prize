import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNqFlatEven72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRoot72
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0xc13701b808a860e16449d43ec622986006e6f3f6e0afeffc
private def kY:=0xa982a4f0293c28b1da3e04aa2fef2ac5c8192a4812cc425784aee3cbf9b8ffbdd52bf4ef26b621ca1f5
private def iZ:=0x12dc29a78134f0f5828e2b2fe0b945c4f287af720cc652b86707371fd7dd5067a6611a249e07a1de95
private def oJ:=0x1a059a066800600a12e627dca6a087e7636df4b0dc51155dc5e
private def rZ:=0xc1fc0fc7afbf3009e45c5cbaad1b712de0a41a01c80e00a6b71fd7c34f9d1c54f8e43d06a
private def jY:=0x12d3f99abdf05ef15ec9e3970be92f2ebd142a2c2784cc3a138e166dff4bf0a7fd7369af475ef043fb9830b3e16055f
private def oK:=0x4f20d508154200548019008468b97e001423b0e51d6970a21a1408eb61b219371fab1aa8512590cd36c5e
private def tY:=0x13cc2aa18154305481900c68acbf80a116c3cadb19075b5a14632144875b8f219371fe8a54851a7219a36c7e
private def yG:=0x9e42aa102a8400a900320208d2b2fc00288b61c8db128eb56851190a0875b1e430dc7fa2816d8a10a29c8651b63e
private def yH:=0x6341d490352418b60609c5a60ef3790d73bdf3340c511a8942bcd20bcd2dc7f9f4574cdd399bcbde66dbebc
private def qY:=0x2f077c0df013db7f14b5e14e095f87ec16f08a7c4b820677371f99f594fa29c053f9a180b419f78d695
private def zI:=0xdaa7813e3640b1972e6a49a41ac1ab82ae1fc2a40a5b55fe405616657e0e7d35f6e7e390f92a
private def _hc:=0xbc2ef41de11dc947971b243a18ed31d86470de20bc43238ea76abf91812eb6bf06ceac7db77c2ab048c791aa
private def yF:=0x5a50588f8188f8507825f4586ce01a48c3c754cc1be88c7d1cee79c151fc3f446e7efa3d5346faf0ac5346cbf455
private def _he:=0x386fc17e6df853813c4401d0ccb8bbc1263b7151b6ffc7873ed9f0930d01a82a
private def _hf:=0x2c1df037c7a3e0d00340dbb01dc44753579ea78ae019a35ffd9725b83d61cb83eeb7ba5702dc2c
private def _hg:=0x14c34de0a6f140b92e3c12e60a336ca180a1c83eed8e035cf861c4b6ee2a336c7fe95242286a4cb4df6a8794a91654ac
private def _hh:=0x20fc0f8f5e0e81d0e9d04e1489b72dc9d355fd84c33518e6c53c320d86b2a
private def _hi:=0x61be0be7defa604e42faee0ee4a60de2b6d3ff489bcd8c7bc39ed9e54814c94ac
private def _hj:=0x1240d29c14a70ce45c2b86ade3935a04d614d096e3d5540aa89ab027e22a14b59fe0d4955069cbc935cab020d5b6
private def _hk:=0x10e0e0f8307c33717dfc3a7e3f790ef04ee272fd7704e681be01b807346b3ff1725541c4fe7bd2c681ab16a36a
private def _hl:=0xbc2bf817f180028f040280dd8a3e5e34c33a4671126619c0db1aef99e3a64f06829ff1be
private def _hm:=0x19c139b50e80d1b200920a5c9d496d05a599a9fed1d289c7a029bd30cbc
private def _hn:=0x6704e6d43a0341d282422125d5a0b4b3353fda3a5138e1c530cbc
private def _ho:=0x6386cae82e10e187a9c2ae0ae1820b219c0d42c8d57f8d134f5eb1e1cfa
private def _hp:=0x126bcdf21e0a4048225723540f01e0bc1742cb687ff87f2b2d5f532054173f
private def _hq:=0x43782942e04a17093d8059a23c3785a1fc061e8b29fc4830645cf3bc3782b54c3982371f8bcb05808127fc37cb56803c37973055
private def _hr:=0x161b178b535cde43828002e43505543543007858d93ff4db5a42f52018432f00146c281e857935e69f40f844c0812c8d162b50da8a6c596c9ff3ed8fccfd307432f800c16131002ba4cbcdf21e0a401a24b2cc3a58aa14bc1002621a582cecb7fb370f9fa934a97c08053d19199191999b30a389354966d03630dbcdae881982b564ffa72d1043fcdc6ac7371b5e00381840400af40cb6a21ebb0e108d9a42c24159b20cd8162c24b2083fa5816850285365bfc21ef74cfb36868502fc874b3ab428de9dc0ae6bccade1490af907c1a7c2dcfec25316c114f82d7172327ff1f3a69df437f0630a9f05beaec352e6a6a85103e515b2939ce9a646466664fc3950061c46b8f0f9e4867904210007104bc07ca26fe5307f54ac08ecb7fdcaf7ea91cf23d28947ea81413450e206f0a35b2f81a363984f40f0890130873ef3d82442582d326614c64ffa7388ab089e7ae8c60a22a609f1ca6895006030c0a215ca2b6527339642b08e56c5d725a85b9d42be0a15e182208d308c53df42aef55939aac9b43fc50ba469b7bd635191109ef3c542bdea15791a60b14fd64dedb42a60e3e3c6efa065b54cccc26116372042ac5a3af04eac2fcd90f9b02a0a046e416d8338d11ae8c1f91ccb7fa1df6a75725450bfcda18d10e37205b61ab1a235aa9f03748f10b8b0fd0218e2f27c0a6305ec321d86058b4087e82e0e3ff564feacae70996ff5d5ed4b3e48ab17ec342e8dc70fd02e0ed5fab1ae25f81ba4794587263401780e1c1931fe43e09e26e27e7ddcf6305e6e3ff80e88fc7bd8e86c9f01f447a8131a2a14642c1879f213e075c21279e49ec9b154703261dd4cb7f84f276ce9b07e33f3e3e4cda4fc653e69b2a166e3a74ddf1ce8153f413f08050c997cd74cd714771595044c1d1765bfaef7a1efa7f5a66a9ae6defc00a03098aa15d9191387f45c963a81587418705b087dbf813c06fc1700348b2dff079ea59d878ead1df756a53707e04d85ed949ccb5032d86ac5513940cb6a951a162d1c3d790af0316138c0e17f41c0d7078d0b6ada7ff85c5e3039244f06d7ab71f1b13e04c1af0c6605cd070af214b23afd05f843b0c477abcf6882411d302d3db1fe5b0d067afeb23c7a9e046a4e6d5543acbf02f885616391c1cfd4e1289ca6581b4ff91f9655199d2c52fbdaadd25b8c240dbe0206a2c28857955e5f90f04e26da8036e0e87d0b4dabfe22f81a33fc13ff9608b60da2ff421e60854d22ce7b830c02a7174138b85acc1b113ea6a53535269880a4e541833a1bca96a3fd2bd1d4d9be9c5cf584ede232e584cb8e97c0e173c638d9af85788e0bf84603fff27e0da3dc7602a254d69ff8b2d1dfcb73d1eafe53af12d9c1c7c039545c530ae4b
open ProximityPrize.SubmissionBinaryLower.ue5
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(jI 931215 oU)
private abbrev JB:=(jI 931215 (KB oU 0 0x40001))
private abbrev JC:=(nCI kY)
private abbrev JD:=(nCi iZ)
private abbrev JE:=(nCi (MH iZ 181 0x15f 94 0x165))
private abbrev JF:=(WD 30 JD (WD 30 JE (nDH (O5 iZ 38 0 0x28cc5cbe4a04c82b540effcc4fa86d08d17b994027896d81de07a1de95))))
private abbrev JG:=(nFR 0x307f03f6530ccf2d2f1ac0ac1a5c14b8fb0ae1060edc7f9faa5f36614be693dd90f92a)
private abbrev JH:=(nAA 0x141af02bd727148c5d34694091074c0d30ea42aea0b3edc7f8bd58e362854bcd9e6ce81283ca2a)
private abbrev JI:=(nAE 0x141de06f5d38a8c5b8e3940a20d4e0a9c7a42dd41cfb71ffe6aa3cd458b2f353edba0541ea2a)
private abbrev JJ:=(WD 30 (nPG 0x9829f813f33bf5ee82019882ec0a5c1178da8354182371ff9e38c263e97b93386815) (WD 30 (jI 804244 0x83e078cbeb62cb8a02a03f03719034090dc7d519093d19808370c95) (nK6 0x60fc0f8c8e05a97125d6818a14181bc2905a0b4188dc7fe0cbbe6bcb9261a15)))
private abbrev JK:=(jI 804242 0x2e03b8ab98040e81a0b02c1781e371fa6ab1902f5129299)
private abbrev JL:=(nDh 0x40dc0bb9115c6320100a9814c260e80288144dc7d4548e67052f4712499)
private abbrev JM:=(WD 30 (nCi (KB iZ 47 0x180007)) (WD 30 (nCi (MH iZ 181 0x15f 47 0xb2800000180007)) (nDH (O5 iZ 38 0 0x28cc5cbe4a04c82b540effcc4fa86d08d17b99402b896e01de07a1de95))))
private abbrev JN:=(nG 0x894864)
private abbrev JO:=(nOl 0x130b1818c03a59518244ecb8e41a511911408a6670219b3fc5933c157cc4eab5)
private abbrev JP:=(nKq 0xba1b83fc052a553b86f6)
private abbrev JQ:=(jI 791694 0x212e05c25467011f1f437a236201b36becda7848f)
private abbrev JR:=(nIp 0x1e0ff03f8c83c27897c597c880a2219109bf26f0088d87d3f29835d80ffe58f755)
private abbrev JS:=(nIS 0x617c0f9af18b15f25952090030061b0fee77e23e523255)
private abbrev JT:=(WD 79 JQ (WD 80 (WD 81 (nCY 0x109087c66a7148ad5e8a411de83bd6bffa7c1ec0e4057a09c0d2a18a06731b0157a19bf) JR) JS))
private abbrev JU:=(jI 1181069 oJ)
private abbrev JV:=(jI 1181070 (O5 oJ 14 1 0x10024c8c3212e2f))
private abbrev JW:=(WD 30 JU (WD 30 (jI 1074705 0x3c1f2079063096b8aa778d0d2f2f366d85a00d06d3fde1d131924db379bc) JV))
private abbrev JX:=(jI 1750420 0x54c1a4e052704458fa3c012a8ff72834949e0095e0d63215d809d483ad8db7e57f0f5b2d2bf44af58b10cf6d5)
private abbrev JY:=(nBt 0xc1bc0bc09c5dd0afc0bf907425727404c6697c3d859a83576b3fb1cf18bbfca631eff2986a6ea)
private abbrev JZ:=(nAS 0x4e0d3f829fcd70f0e38063e4778bbde4bc1d69034d418be3f88325077a6e3fb5f0d8fa2366d8fc77a0f545deaa)
private abbrev Ja:=(nGr 0xf0ff83fdb4fe09f8a7937cb97d24cb5c5a71e7f0b7ebde0c105d76d3f47ceebdd7f8a71d3f047f961afebf4055f)
private abbrev Jb:=(nGc 0x586be0af9a6309d80ee42397c7285074e0d3865c28602c019c371fcac3774575b778ce030c2ce2a)
private abbrev Jc:=(jI 1344792 0x3c37f05fdb9f427c24f0aac6c3eb4bf5462c9cb62e56f178416eeda7f1e3c57bdfa24e3cf8aabfa961df9724055f)
private abbrev Jd:=(nJS 0x3f0da505a50c082513146b1ef9f0be788e5257f2f7b55272ef91e4d064d1d531f2e371fa416abfa77c8f7cf2d0dfa6f06b9b5c0c055f)
private abbrev Je:=(nGa 0xc1f81f1d7e97165dd7167c0de390280180306cbfd17e8cc347a4815f2c95)
private abbrev Jf:=(nAN 0xe0ff03f8f2fe2e0344e5a5eef62d5105511f70b581acd97ff8598f1ce1c8f2ce3765065f972aa)
private abbrev Jg:=(nBP 0x5c1df81bf1e8fde1a151e2dc7bac62e3682a7c7a70b06060cd97fa81695e3920fae2cd4eb8837365b8aa)
private abbrev Jh:=(nBr rZ)
private abbrev Ji:=(nDh 0x60fc0f8ebe24a37165de502e4001d00920f0d87dbcff52e023d243e15)
private abbrev Jj:=(nA2 0x6e4066abff80715)
private abbrev Jk:=(jI 1312024 0xb8cbf097ef47d76fc2df10ee923d6e3d43e5a8e71ec6a794a72a46184db8febb053f51c26b96df2bdfd1c467bacb0055f)
private abbrev Jl:=(nGb 0x3267433009e3300a4972f29c3b78330fb07236fffe07e0d3d14f6d3e390f92a)
private abbrev Jm:=(nAN 0x211268f53c7ec87609d12cbaac03c49e20d112c0722c18dc18ddb7fe8383a9aaefa68b8fda146fc)
private abbrev Jn:=(jI 1205526 0x2124d3d4f3f687613a4b2eb46d2c078a7886892c0e4586370c6edbfe838637abbf345cfd810fd1b079f)
private abbrev Jo:=(nLw jY)
private abbrev Jp:=(nLw (KB (Qt jY 2 274 0x63) 3 0x32945f67892d1298a60afc793e327081))
private abbrev Jq:=(nIS 0x318a5746044b2cf4202689b13606cdbfd306e0abe48d11935)
private abbrev Jr:=(jI 1328659 0x387b0283c3bb416c3236349fa45b86bdd7d4a0ea56b7fd930c5b8631c330f206ead2bdcd46e163f)
private abbrev Js:=(nAu 0x1fc1be705f3866604043c0f057f873fdb6f01be22ff970ddddf030c4d0d8ba4052cd6ff7beaa930f756efa3861e86ea)
private abbrev Jt:=(WD 47 Js (nHB 0x8786b5e0ad78608e4b178265e19af8e9fe827f844fe101f0ceb65d079210d1ac70a81ed8ff5af5503f14ff141f5d2833ca0ea))
private abbrev Ju:=(nDh 0x60fc0f8c8e0584946e2cbbca060ad80960f8d6fd2c4de7fa985643e15)
private abbrev Jv:=(WD 47 Js (jI 1443096 0x678e0486048c1f25e584ef8d799ddd41dd08cca66faf49bc47b4432c238d80955db63fd20aabba88fdbba2886e9a479a4055f))
private abbrev Jw:=(jI 2155924 0x5598374281742801d080197021588bb2fa5c798bec78826d94474811cf868e78910286f515371f8c64aa39f260dd353d8c761355)
private abbrev Jx:=(nFI 0x69de1ac0acda604e42ea82e962ee0920b20ac188dcff7c59ed9e548d4aa)
private abbrev Jy:=(WD 47 Jx (nBM 0x787445c4cdcc8660990e181fc5e1e13029615862c60d2edcff5b833a9303e68f01f82a))
private abbrev Jz:=(WD 47 Jh (nBK (O5 rZ 14 1 0xc0116fbd2ca835)))
private abbrev J0:=(nG 0x86a866)
private abbrev J1:=(jI 1180947 0x4630d843610c0428b340df796880d0a52845ff803e069ffc0470016eb604097ed128b86d10c1f)
private abbrev J2:=(nG 0x89e83c)
private abbrev J3:=(nIT 0x219e09e698094eaa0145164cb7b649ad4ff6e595f50154510356397c)
private abbrev J4:=(jI 1070605 0x1877933182988530f5e093fba07d9abfec33e6e661d4e173f)
private abbrev J5:=(jI 1885586 oK)
private abbrev J6:=(nEl tY)
private abbrev J7:=(WD 30 J5 (WD 30 J6 (nP2 yG)))
private abbrev J8:=(nOw 0x542af02bccf318da283b02404908dc0040ccc449093cdd7fd6a04a64f4d091279)
private abbrev J9:=(nPG 0x2a0abe057ccf38db2283974380902482dc0080cce2920cf1bafc92849327d343224f9)
private abbrev JAA:=(jI 1205653 0x44147c08f995f1d889ae4aad678a985080482fb83e04fb1be371f4ec355a137aab21f633d5)
private abbrev JAB:=(WD 30 J8 (WD 30 J9 JAA))
private abbrev JAC:=(WD 30 (nBv 0x741f781ef0e0c15528a5269385598b8af1b983750abcc11706520e80e67fc80ae7cd9d3715fc) (nA9 0xe83ef03de1c182aa514a4d270ab31315e57306ea1579822e0ca41d01bbff15e1c80ae7cd9d3715fc))
private abbrev JAD:=(WD 30 (jI 1750546 yH) (WD 30 (nHR (MH yH 203 0x31a0e62020000aff801222123fcd7d58d6fd188d3 84 0x1c1)) (nHR (O5 yH 18 2 0x1c1142379eaac8508d42c7276faf))))
private abbrev JAE:=(nAu 0x9c1a7f053f9ab3c1773f8e018f91de2ef7aa0034ec2b3838be0b1839307060efcdc7f54e1b1fb58fc77a1f3c3df2a)
private abbrev JAF:=(nBA 0x360f7c0ef8d52e6a2f411785161e580a7d2e13c28e1e141b0f170c3c21b2fe020d3c3bbf5c0c8a38745f1c20742e3c22a)
private abbrev JAG:=(WD 30 (nEe qY) (WD 30 (nEe (MH qY 253 0x31 115 0x11)) (nFk (O5 qY 14 0 0x2214d5a1e8a3d3e34198c86c9faadd9695))))
private abbrev JAH:=(nA2 0x8a0669ffd0f215)
private abbrev JAI:=(WD 89 JAH (nA5 0xc1be05f1f78b9c84e09304f044483b12d2f0c22d5a2b61d234ffca42e7a61031859c2fa7521e92a))
private abbrev JAJ:=(WD 79 JQ (WD 85 (jI 1201296 0x1ccb9014f10ece142505388c2dac36b353e858926036a192bf049f) (nFV 0x2c3906426394e04bc8fa4b261289258a4229353e4f88ee0925cc48848f)))
private abbrev JAK:=(jI 1885712 0x50e0ebfc0d7f8149f0a0d217d04293d9e95e0d5b5ef16f1e8a6dadff3e414b7cbe0f7dd2bdb69c1fc)
private abbrev JAL:=(jI 1615377 0x50c1abfc157f8327850d02bd0454f4d2de2af75e5b8f89c1b3f5abfe249db3fd36f8db7cdce0fc)
private abbrev JAM:=(WD 30 (nCi (KB iZ 48 0x2004f98aa9c0c6de5)) (WD 30 (nCi (MH iZ 181 0x15f 48 0x2004f98a1b40c6de5)) (nDH (O5 iZ 38 0 0x28cc5cbe4a04c82b540effcc5fa8dbc616da800027e48881de07a1de95))))
private abbrev JAN:=(jI 1209742 0x8839c0ce013153718e46194f8e1a16b1b0f8327e8963829fb77e)
private abbrev JAO:=(jI 1049999 0x22167033804cb3630e8a1977487ce0d1359b0f81a5f490a0a7fbbe)
private abbrev JAP:=(nOj 0x70df82fcdbe38315fa0fc23e4af2f1c63c32e68f0638660178d7ffde107f7f0b304c1e62a)
private abbrev JAQ:=(nLa 0x11e929197938f025ed7e9c09292446bc9c15e2f1e1e3cd4fa7124d461c15d848f)
private abbrev JAR:=(nBK zI)
private abbrev JAS:=(nBN _hc)
private abbrev JAT:=(nBN (MH _hc 274 0x37 83 0x77))
private abbrev JAU:=(nG 0x8648b0)
private abbrev JAV:=(nDH 0x35f0a01e0403c3160de8ab03c943f2ab8e49330b7500db6193024c4249409148120d0241a6dbf6ebb56ebeab8fe)
private abbrev JAW:=(WD 74 JN (WD 76 (WD 47 (nBK (KB zI 44 0x5941fa13add15528d670cacff180f993d218de27b1)) (WD 60 (nBK 0x3429e8278530e1039172e4841a49a43b582d61dc2940a1b55fe4042551c5f995f653e390f92a) (WD 30 (nOu 0xed862fe87e13e3960f65b1dbfa7f8edf0b7d3f82ef6abf617478efe1fd95fe7f021fe60b07b0055f) (WD 30 JAV (nBO 0xb43dc87704ec3ad03d45a2e49b07949e50ea782a792b40a06d57f445f583bbc1be0eb9547d9ee86b81443d12a))))) (WD 30 (jI 1443468 0xb3101b8215029a0149d4a1bc27d8d5fe1a4a6de136f01d3d3345e) (WD 30 (jI 1746320 0x3851111056f0a447155de02511a91cb989c37d0dbe194c3357f227d4cd38a2f75efaf6627e) (jI 1746321 0x1c2888882b7852238aaef01288d48f6df436f86530cd5fc89f5334e1cc4c117b873134efaf6627e)))))
private abbrev JAX:=(nBK (KB zI 39 0xb283f4275ba2aa51ace1959fe301f073a8ff526c12f))
private abbrev JAY:=(nG 0x8668b0)
private abbrev JAZ:=(jI 919062 0xe14e8270898f041b25cb344a6847960ac1cdb59fc90229b3e0f354baa2c54f1921d28e4aa)
private abbrev JAa:=(nFU (Qt _hc 15 0 0x14782902096c4159bd7622756e37abe90a8d2210804810f8744481da70025))
private abbrev JAb:=(nFU (Qt _hc 15 0 0x1b800014782902096c4159bd7622756e37abe7ea8d2210804810f8744481da70025))
private abbrev JAc:=(jI 1798 0x4023c3feacec4)
private abbrev JAd:=(WD 28 JA (jI 1443219 0x4385078107841b9d4f801dc1e003784456191384ef988b849d1b8fcfb02b353bf03ff11a077e52755))
private abbrev JAe:=(jI 1881491 yF)
private abbrev JAf:=(nOa 0xc3782f04e989848531ce5ee5d9241460fc118236e7fcd5bab397628f6)
private abbrev JAg:=(jI 1312148 0x5e155c0ab8013d9eec44c82202131a2616fd0a7818234bff5e807aa032967371c78b88b328895)
private abbrev JAh:=(nBL 0x634119cc24)
private abbrev JAi:=(nDh 0x60fc0f91b03695d1300decd84a268bf349621ca5f2cd35f1cb8a62995)
private abbrev JAj:=(nEe 0x3f82cde066f0898c75e058f92ffc67808af620d860405e1337f6d208c083f43e536f951810ce3d5f11b796795)
private abbrev JAk:=(nA2 0x7786d3fc601705b)
private abbrev JAl:=(nJQ 0x8833881388107053e874ee865e76b94139405b776a5cfa27da7ff571156f64a15c3968b743e672b4cf6a89ed76)
private abbrev JAm:=(jI 803730 0x8f87b78392008fb018e22dc378843d300ecd8f3029f0b2d380df)
private abbrev JAn:=(jI 803729 0x8f87b2f68023ed65813ea0dc37980d4e02b36fd5823f8b2c0f7)
private abbrev JAo:=(WD 30 JAn (jI 938898 0x31f87d97da4047dd25ea803bac1bc37b30d05c151b9f2e087b965c0f7))
private abbrev JAp:=(jI 800272 0x1175050940b7acb9649f34ffca831c52e4a70d09605b32e173f)
private abbrev JAq:=(jI 534030 0xc861902fcd339a6ff0199e8305ec703934123f)
private abbrev JAr:=(nFT 0x461c7c18f9baf8566059c225825794ba48147358bab04b219d83420a766e7fd9edb382978d546c3aa)
private abbrev JAs:=(nOi _he)
private abbrev JAt:=(WD 30 (nK3 (MH _he 156 0x70dc0400cc167887409bc7e04435 73 0xb)) (nK3 (MH _he 155 0xe1b80801982cf10e81378fc0a86d 60 0x1600b)))
private abbrev JAu:=(WD 30 JAs JAt)
private abbrev JAv:=(jI 665226 0x40175b1eb9a7fe31e02055d92c92e4)
private abbrev JAw:=(jI 1610383 0x10b2b1f163e91ca693af670180feea8de041975c644dff1b3d63e0772eb80fe23607b)
private abbrev JAx:=(nIU 0x8b540a1140b7aec5893734ffe80c716c3d814e19093026cec173f)
private abbrev JAy:=(jI 1074580 0x582bf02fcca70767f61100a84bc72466ae1d3c7781070de35ff7789f63df7e07e15)
private abbrev JAz:=(nLJ 0x18080cb7a062f653a013840b8279adbac8bc586b4ffdf40e1c5a592fa1cd0290674e929d0c5e173f)
private abbrev JA0:=(nDY 0x3cce69bf00b1c1dd989a4)
private abbrev JA1:=(nAs 0x107882a889c62c9476)
private abbrev JA2:=(nFJ 0x219e09e8c20c2d92026416a80c8a08a3b60880be1860a2d6ff5dd4ed4e5978)
private abbrev JA3:=(nFK 0x61be0be894094da604e42ea82c960963ee0920b20941a0d6ffbdd9ed9e548d4aa)
private abbrev JA4:=(nAN 0x2a0d0f050f0c31f79b22c045c841d9d49ea0e90eab831016743d40a7e2b6ed57f6bdb45ef45e188fc)
private abbrev JA5:=(jI 132619 0x5084e4881066a3f872fc617bf)
private abbrev JA6:=(WD 30 (nQa 0xc4c0b09303093000f013d020e457c7f2932656b12621769217614b6390bb02ae135bfacc609b806bf6b13e) (jI 1836434 0x18982c24818490001e009e8201c95f1f9499246b10e42ea485d084b6721740ab81adfd662013718d62028fb589e))
private abbrev JA7:=(nCz 0x49af0e5832db9009c8b2a04dc288350adc1202ec5d373ffc2a7b53cb2f8)
private abbrev JA8:=(jI 1443213 0x6e8c34801e84150ae009f4ca2f9677cd389d7f1b9fbaf0101053f9dfe)
private abbrev JA9:=(WD 30 JA8 (nEc 0x1ae22282bc15ba8ac0e543e4ae32a49d00e2490a4c135909a59a8f9a5ba01c55c609ff5c7e))
private abbrev JBA:=(nFN 0x512024a5024018b8e8a82284444a0f2aa090822229a0b10d8ff21250f3458623c)
private abbrev JBB:=(jI 1611150 0x10b108e0a68275e89c06fba846f6563e62eb819122ff8db7d63fa2ebbe237e)
private abbrev JBC:=(nAg 0x8533051139036)
private abbrev JBD:=(nFJ 0x219e09e7ae0ce0ced92026416a809ee7b6282196d7ff84920344b4ed4e5978)
private abbrev JBE:=(nAA _hf)
private abbrev JBF:=(nLp _hg)
private abbrev JBG:=(WD 30 (nBq _hh) (WD 30 (nEL (MH _hh 131 0x20f8100eafe54000d3cd741d4b20445 54 0x7)) (jI 804374 (O5 _hh 22 1 0x12994fbf1b2ecf52c3595))))
private abbrev JBH:=(nEL 0x41f81f1abc39e0cf6e402722ca813de5b705b8e20ecd7ff91300d45a7b53cb2f8)
private abbrev JBI:=(nAF (KB _hf 80 0xb075010019f3fd7e00035acdcc10c1092b6fe7e0e69581fcb8802e1000009))
private abbrev JBJ:=(nGu 0xa61cde0cde282e3f1e1ae60c66da86050e43eed9c06f3e18e23eee0eee3c66d8ffc14911433ecb9beda1e5548b54ac)
private abbrev JBK:=(WS 14 3 0x18b2908089c)
private abbrev JBL:=(WD 30 (jI 656914 0xce09cd59a941211092972b5a4985a34dfda590d10f4c530cbc) (jI 656915 0x6704e6acd4a0908849796926168d37f69643441c83a072b530cbc))
private abbrev JBM:=(nFJ 0x219e09e7ae0ce0ced92026416a809ee7b6282196d7ff84920f4e74454e5978)
private abbrev JBN:=(nAA (KB _hf 45 0x47c098121c5))
private abbrev JBO:=(nLp (KB _hg 54 0x60fcb07e5))
private abbrev JBP:=(WD 30 (nBq (KB _hh 48 0x61cd45d)) (WD 30 (nEL (O5 _hh 11 1 0x197df1a9be5cedceb5c831c57a562f1c09d95)) (jI 804374 (O5 _hh 22 1 0xc3ee8d4df2e76e75ae41df8e57cb2ecf52c3595))))
private abbrev JBQ:=(WD 30 JAV (jI 1885588 0x35e0c038100e08458217a2d81a543e504998b7401b682126004988924048a0120c04830db7e1cf8eb8c9b7576b8de))
private abbrev JBR:=(WD 35 (nT 0x126b3f4405e4075b) (nKb 0x9c0204cd67f4422f900edb))
private abbrev JBS:=(WD 74 JN (WD 76 (WD 83 (WD 35 (WD 60 (WD 28 (jI 804242 0x1054050407b4ac083ebc0ccd57d292c250541623a2bb61298405fb) (WD 21 (nDh 0x305602c108f74ae041f5502e9aaff84984b0520aa8e4d7763c3000572815) (nDh 0x305602c108f74ae041f4f02b9aafe84784b04e0a58e0d7763230004f2815))) (WD 30 (jI 1443220 0x850b710371081208772bb39323d1fd01fd23fb0649355f7f893fa190c1fee18e4b7f787f84caa27f7b) JBQ)) JBR) (WD 47 (WD 28 JBD (WD 22 JBE (WD 22 (nFK _hi) JBF))) (WD 28 (nAJ _hj) (WD 21 (nAS _hk) JBG)))) (WD 83 (WD 30 (jI 938897 0x18fc3e642415d012f701cf936712a9bcd6767991f9c7829f0699c0df) (WD 30 (jI 1074066 0x62f83e621404e80975d50605bb27982556e359f34645f389829e835980df) (jI 938898 0x11783dae64011eb01cfb3c827a5f359f28c128a599329609fa5ac80df))) (WD 47 (WD 28 JBH (WD 22 JBI (WD 22 (nFI (KB _hi 81 0x30df05c33078c348a44d50260c241bc1347c493bb7ad5)) JBJ))) (WD 89 JBK (WD 30 (nK1 0x1f03c6ae6a682614135cb64e0b4b4dfdb2e0d41cb14e197c) JBL))))))
private abbrev JBT:=(nGZ 0x20bc078f70888adcd879013cd57d7c811182a3d60dcbe44b165b)
private abbrev JBU:=(nFM 0x41780f1ee111158a976d879013cd57d7c811182c9d60dcbe44b165b)
private abbrev JBV:=(WD 47 (WD 28 JBM (WD 22 JBN (WD 22 (nFK (KB _hi 51 0x3060844825)) JBO))) (WD 28 (nAJ (KB _hj 53 0x34000f)) (WD 21 (nAS (KB _hk 64 0x1a000f)) JBP)))
private abbrev JBW:=(jI 525581 0x1e0e631fdc3229508859aefe7a60c7ee170b9f)
private abbrev JBX:=(nAK 0xeea0a0a026aff8ed96e)
private abbrev JBY:=(nOB 0x444046a7fd0418125ff3)
private abbrev JBZ:=(nOB 0xe6b9b7fec00086b20715)
private abbrev JBa:=(nC2 0x2e0b7c0df04e2d3ebf94c97985685b807074f369fcc242935f2cd5d5d)
private abbrev JBb:=(nAK 0x11a021264ffc0d108216e)
private abbrev JBc:=(nBJ 0x60fe07e351c158bf90f829821b468b7707415a054c57b64ffa7841ff8bda1fe0ce865f8)
private abbrev JBd:=(nBr 0x183f81f8d5f0e1c1871fe43e0a6086d0e15615dc1d053814765bfa7841ff8bce1fe0ce7e5fa)
private abbrev JBe:=(nBr 0xc1fc0fc6af9bf21f053043252f0c82ac2bb8270fb32dfd3fb505a2f907f8339f90f92a)
private abbrev JBf:=(jI 800279 0x1837e0bf36f9afd07e12709b4e14b8bbc7e063b2dfe7cacc14a0b2e57f0efc3e8529a96a)
private abbrev JBg:=(WS 14 3 0x1c0c22920b4)
private abbrev JBh:=(jI 1475604 0x3d8c87c487cd1d29bead7e06bd8c97203fe62deb29894b9f7743c26a3f8e18cd3e45e38633421f97385cf)
private abbrev JBi:=(nLJ 0x8e1b0c161862524e20a703e3b339002656bf1269f110682d4ffd206882e220e927441b392672183f)
private abbrev JBj:=(jI 1479700 0x15c617085c6435bbc6cbe067fbe077911c315814fb07d85db1d0954d4ff61cff8dd8706bfdf4f7c71d05cf)
private abbrev JBk:=(nCz 0x83f03e3578e017c87827136bcc4b71cc0a36a7fb106184bfdb8be5e1932fc)
private abbrev JBl:=(jI 804239 0x83e078cbc688d8b2ecdc9a353fc015bd5d7ce56497e)
private abbrev JBm:=(jI 656914 0xce09cd40222d282422125bc64b45313069bfe210e295d44cbc)
private abbrev JBn:=(nCz 0x20fc0f8d460a8b4e8270a44d95006e7db8ea0538b3da6ff5429fe9d77132fc)
private abbrev JBo:=(nOa 0x33827350088b4a09088494b91210c6fb4930b069bfce166295c64cbc)
private abbrev JBp:=(WD 30 JA8 (jI 1443214 0x6e8c34801e84150ae009f4ca2f9277d1389d7f1b9fbaf010104ef051f9dfe))
private abbrev JBq:=(nIV 0x107e07c6af1c02f90f04e26d7983512c433028c586d7ff6e107ff4b2f8)
private abbrev JBr:=(jI 1443216 0x6185e381e3841d932f848581ed805ec64ba842b9e9148584bf9b2fabf4e1b051f30dd)
private abbrev JBs:=(nFJ 0x61be0be6df0a604e42ea82c9219649e09819c298d2ff9d3dd39ed9e548d4aa)
private abbrev JBt:=(nDk 0x419e04f1ab8dcad0cac257436c198f8b1618a358b05a76a3fee2d495f0bc72b0773f2bc)
private abbrev JBu:=(jI 1312146 _hl)
private abbrev JBv:=(WD 30 JBu (jI 1312147 (KB (O5 _hl 15 172 0x8001) 1 0x44bd2878df)))
private abbrev JBw:=(nBq 0x41f81f1abcdf21e0901935206a2588640508b65a5fea2d03b1083ff815432fa)
private abbrev JBx:=(jI 935191 0x1867e13f6af9cc5478238ac35465ea0480761d970192960d2ff69b1841fa386c087e4af29055f)
private abbrev JBy:=(jI 939408 0x60fc0f8c8e0584346e2cbef60a8045357f586de0c7ff0143a95)
private abbrev JBz:=(nGc 0x586be0af9b1e6bba0ee11d928e4f196365911a3a191963219c868a0afb5ffe9d3e3b5de1e3448aa)
private abbrev JB0:=(WD 30 JAP (WD 30 JBy JBz))
private abbrev JB1:=(nFI 0x61be0be6de3822be83e11e4af78e1964962a0294d7ffdc52bb7e548d4aa)
private abbrev JB2:=(nC0 0x56187821e1626bc35706dc04571141db4199160af9b2fc4410fd170f1838dd5)
private abbrev JB3:=(jI 800275 0x419f04f9abc761590608834d403a24c8aa457ad7ff622e76c0d432fa)
private abbrev JB4:=(nBJ 0x183f81f8d470561481664260920c41562e5e350f083c8509affed2107f9812a190f92a)
private abbrev JB5:=(nAr 0xc1fc0fc6af8e40bf21f0490656aa06b128a2a68b02d2ff59363154efe056865fa)
private abbrev JB6:=(nOb _hm)
private abbrev JB7:=(nOa (KB (Qt _hm 11 111 0x71a800a08575b71) 0 0xc0076dd))
private abbrev JB8:=(WD 89 JBK (WD 30 JAw (WD 30 JB7 (jI 787991 0x219e09e6d61d20d23a68261121847ca584fb00b059ad4ff5474d13c7a4196f4c115f97c))))
private abbrev JB9:=(nA2 0x7786d3fc61b565b)
private abbrev JCA:=(WD 30 JAm (WD 30 JAn (nGg 0x1c1fc0fc6840f424cfc8162a8231e11be0482400488501b9fcbc117d0e24b8a5fe)))
private abbrev JCB:=(nAg 0x43c42aa0c8c76)
private abbrev JCC:=(WD 35 (nDS 0x7a800126abfc60143e4075b) (jI 525963 0x1708268020466abfb184150de401cdb))
private abbrev JCD:=(WD 47 (WD 89 JBK (WD 30 (nOa (MH _hm 134 0x67080648e08406a0db486077d 39 0x15)) (WD 30 JB6 (nOb (KB _hm 28 0x116d621402968d65f70459c95440015))))) (WD 89 JBK (WD 30 (jI 656915 _hn) (WD 30 JB7 (nOb (O5 _hn 22 2 0x93cbb00134c32f))))))
private abbrev JCE:=(WD 35 (nDS 0x7a800126abfc605d54e075b) (jI 525707 0x16087e1340208cd57ecc257aab80e7b))
private abbrev JCF:=(jI 669074 0x1e071b010f825497290c82414c1089135df4d4bc13bcbd)
private abbrev JCG:=(WD 53 JCF (jI 669205 0x1f03c6e030ea60c0099152ae590e4190698308a8b5dfd354a14c94e597a))
private abbrev JCH:=(WD 89 (WD 46 JAp JAz) (WD 46 (nFF 0x3cce69bf00b1a001dd989a4) JA0))
private abbrev JCI:=(WD 34 (nGf 0x45b9c3b9941813400228f66e157ed47f5f8b171f2050e1d8196c59a74192836dd6113f) (WD 36 JCH (WD 30 (WD 54 (WD 46 (jI 664977 0x13c079979202dc12e37c168530326bbfb449f2572cbe) (jI 656784 0x2701ccb90401d884b1bc160a40c393f21c695965e)) (nK2 0x413e03e65e306310be684dc6c41342840ecd77fb4d142597e)) (WD 30 JAn (nFM 0x183f03e3400f04946e528c288de2003a05c03c6e3f2e08be8619072fe)))))
private abbrev JCJ:=(WD 30 (WD 46 (nEk 0x8582b1f02c7c247053413af44e037dd42378107cbae06448bfe35df2eb9163fd2ebbe237e) JAw) (WD 30 (jI 1049999 0x4a1ad056843021c2fe17acb8cbbfb5e09a1a8f9a2eb46480a7fbfe) (nK8 0x9435a0ad08604385fc2f5971937f8bc134351f345d68c901be0a3fbfe)))
private abbrev JCK:=(nGg 0x160afc0bf329c1d9fd888f5463f1cd00d781070de351fbc67783b05f63df7e1d)
private abbrev JCL:=(WD 46 (nBM 0xc5bfc3bcca7c09c214b63ecaa65ffd63592fcb0d4a1d7c7540f2cd9d3a7c59c1a7c354173f) JBj)
private abbrev JCM:=(nDY 0x1f644467bf8b0101f1075f2)
private abbrev JCN:=(WD 50 JAU (WD 50 (WD 60 JBi JCB) (WD 101 (WD 108 JCL (WD 21 (WD 46 (jI 800147 0x1c15e05e1625f15f7e23a6bcc5c09ccb7d3ca8868a6c12410fcdc08e55) JBj) JBZ)) JCM)))
private abbrev JCO:=(nFM 0xc1f81f1b604cf98972963cb99433c057353f4f09c54f06da4fbc9d)
private abbrev JCP:=(nK8 0x2429e04f51444ecb7b12d00e8e2c22012d0399adfbb807d6da0a7f7be)
private abbrev JCQ:=(WD 30 JCP (nOl 0xf0b1818c01a9338a1dca88fa118005858c06c6b3f2a0415bb836c127cd87b7e))
private abbrev JCR:=(nK6 0x60fc0f8c8e0580a60536cc12b0804a4b981032df8fd318ba0a5c67027c2436d5)
private abbrev JCS:=(nIX 0xc9a382b17f21f0530430c9f7b45e82b40a98af6d7ff7727837eb4e7e5fa)
private abbrev JCT:=(jI 918928 0x385f81f9af8c9c57e581db8460181affef3a3063053f300186195)
private abbrev JCU:=(WD 30 JBy (nOf 0xc2f81f34602c41c5723e0af6d84a0446afe58f743e0a3ef80a3955))
private abbrev JCV:=(jI 1476113 0xa87570a262ddcd7484e902f4f5ca93650f0a0c86da7fe80a39d8952b0c39bce18e74e173f)
private abbrev JCW:=(nBz 0x13e1c7d06098d27c3fb643db04aa8004c1142143b170478d680bdd81eec18aa0c9f07d59a6fff68d5b5c3eda904c0a8686081f042a)
private abbrev JCX:=(nK4 0xc9af870e0c382814fd03f0a41ab570761c80a586e051db2fec6b9fd768e5f8)
private abbrev JCY:=(nFH 0x34ef1c115f41f08f257bd20cb24b15b693faadeebbe13ff48d4aa)
private abbrev JCZ:=(nIT 0x34ef0d205204115f41f08f257ccb24b148693f9edee2a48be13ff48d4aa)
private abbrev JCa:=(nK5 0x3268e0d817b05ec140a7e81f8520d4fe93d1a4052c5536cbfb1832e1e913faec173f)
private abbrev JCb:=(jI 1197586 0x21dc6b46f68122c2184163eb926928fa66ff9171e8e4a4a3e8efb46c9160986ab1e11bf)
private abbrev JCc:=(nFI _ho)
private abbrev JCd:=(WD 94 (jI 935442 0xcda053f40fc2906ad65c1b0ec609014b0e5c1cf693fefa2bf09fd76865fa) (jI 1205778 0x8870429225f3066b1d1741170ab06c81ffe9782601524539da4fe9fa2b3c28bd79a19afa))
private abbrev JCe:=(jI 1181203 0x9b65c153e827c218861dd4d62be417c868604d219ac17bb5dfd0e7accf4f9eef6c76fdefc)
private abbrev JCf:=(nOs 0x1c68429cc55812853fa07f0a60d6a5c055e2b01bc5d41ac194c161b7ff272cfe7fcddcfc9d1daa)
private abbrev JCg:=(WD 30 (jI 1070360 0x39a114e65582514ff03f8a61ad193ddc0abcac0de5d43586530b0dd7f2729fdff6ee03ff93c76055f) JCf)
private abbrev JCh:=(nBg 0x1e61faccae3d05c7843ff009c17b91c93c67391570e0ae1c3850aee05c8ecdff274715744d467ae3e927023df84c9279926a)
private abbrev JCi:=(nA2 0x39c6c3fc8400e7c)
private abbrev JCj:=(nI0 0x26d958b83e183c4160ccf0a1872e04bf29074c56b0f0512b06dcdb7f804ccf2cf9fdeaccf2c3aad65af1f2a055f)
private abbrev JCk:=(nEp 0x4e458dd020045efb0e813a081384a8400dd04759afa103e0c3ce0024880e0307e840bd5edf7f409cf59cd3b39c51ba05d6a374ef8)
private abbrev JCl:=(nK4 0xc9af8e814fd03f0a41ab57076069c1a70c80c786e051dabfe8729fd768e5f8)
private abbrev JCm:=(jI 1066512 0x43bacd028b08c20e3eb926531f4cdff45b6d1464bde8c54582c3571e11bf)
private abbrev JCn:=(jI 1798 0x40239dfe955e2)
private abbrev JCo:=(nIX 0x64d7c7205f90f824832b9581af06bc3501a71766a3ffc2a59f2eafd5ac173f)
private abbrev JCp:=(WD 87 (WD 79 JCo J4) (jI 1197583 0x10eeb3426811deb9264c8fa6a3fc5e288a3a2e2933d916386ea8ee11bf))
private abbrev JCq:=(nIX 0xcaaf8a90bf21f092e05436ff6102c62ecd47fff4e6d7fa3801971d5df93a)
private abbrev JCr:=(jI 1311763 0x11b806a09cbe6335ba2e043d17215cc33077e978a5e6d739ced47e7f959ee6b73d3517057e3385cf)
private abbrev JCs:=(WD 94 (nGY 0x932f37c878290120895c894b0d40f01e06605c45d349fe1dd4b57d4c8152a9611bf) (nBq _hp))
private abbrev JCt:=(nG 0x83a89e)
private abbrev JCu:=(nAh 0x60b20da413d8341212083a)
private abbrev JCv:=(nG 0x8668c6)
private abbrev JCw:=(nFa 0x1264bf0e51623)
private abbrev JCx:=(WD 77 JCZ (WD 79 JCa (jI 927250 0x3d3bf1f0afe83f847e4afd6072f2d9c3c0868ff9fb7be0b3aafe13ff65359ea)))
private abbrev JCy:=(nIX 0x3268e0ac2902fc87c124195dd7835e1c00d98bb351fdbc54b97ead6865fa)
private abbrev JCz:=(nE9 0x1355ee6534204ef)
private abbrev JC0:=(jI 1070607 0xc3bd66c090c22c8777a664fc07c17666ff90df86ab372430566173f)
private abbrev JC1:=(jI 1074702 0x143aeb29094ad749a81e932dfecf1cfc5386c6439c1baed4e173f)
private abbrev JC2:=(nAs 0x89c82a88964262476)
private abbrev JC3:=(nFa 0x460801a4ffd23)
private abbrev JC4:=(WD 94 JC3 (nBq (Qt _hp 11 3 0x1f31ced66070f)))
private abbrev JC5:=(nFS 0x17341c2bc852c8ebf417e10ec311deaf3da2090474c0b4f6c7f96c3419ebfac8efea7c)
private abbrev JC6:=(nAd 0x100067ff0fc42a23)
private abbrev JC7:=(nBq (Qt _hp 9 0 0x840ac20060010d32d9a80b1c7dea9328c3d8f7))
private abbrev JC8:=(jI 800275 0x49a30685814fa07c6e0d3b78fe10581ce1e02a5abfee4f96a9facfab811bf)
private abbrev JC9:=(jI 1201684 0xca8be5fc87c14c19021baf3e8e090e3f48a9e0b0ed47f381d651d65189c5fab40c144df11fa)
private abbrev JDA:=(WD 28 (nHO 0x38e0a09e0413c24d825986bf38570f92abea43c6ae06f2c74e9c0e4780d2038b1b9fab8e093f7e7954ff02fce5ae15) (jI 2016660 _hq))
private abbrev JDB:=(jI 665357 0x61023e1c0b80e0380e6b7fd72e7ab3c3e2b7c4)
private abbrev JDC:=(nCY 0x1c6881d421ba1ff21f824c196bd70f20345828b15162e415bed67f7cbbfab5d0c6fa)
private abbrev JDD:=(nDF 0x65922996b3f1fde08382e2e862e10f20c463a63d7a99337379d9e9d836f8233029d9b9fe231717025fc46ef2bd26a06c3359a8055f)
private abbrev JDE:=(nOj 0xe68b17d8b1c77e83f043889c1de793bc98eac546d57f7e5eb1739efe3d43cf8421e12a)
private abbrev JDF:=(nAA 0x78d062cb87fe43f827e1588348cb93e5321d8f06603240ec03086affacf0ff03ffc90399c9923e4aa)
private abbrev JDG:=(nBE 0x8f1a6c0b3f114a363a3fd047f851b0723032f1e97fa50b60a16c348873828a50f6abfa3fd15a39e8ffac91efa8ac1978f97aa)
private abbrev JDH:=(WD 30 (nBM 0x809184a741a01a9c1182a0d04184001fc3b2cb46dea0788db7f244fe15072fe764e3a37c) (nAF 0xf1a202a922b502482ff21fc10503cc3df4aa9aa081b506c00b536bfe9838ecbfe979996a0ff878efc))
private abbrev JDI:=(nG 0x864898)
private abbrev JDJ:=(jI 2016659 (MH _hq 298 0x10de0ad648400002db4e04138fbea7 58 0x575c88c0d))
private abbrev JDK:=(WD 28 (jI 1881491 (KB (O5 yF 11 176 0x6d8e81895aadbe5) 0 0x1d07b92363826695c55)) JDJ)
private abbrev JDL:=(jI 935439 0x87759a1356c935d1f4cb7f77a501cf869e2ae8ec6fcfb66e173f)
private abbrev JDM:=(nFI (KB _ho 1 0x1001))
private abbrev JDN:=(nA2 0x66c3fc2054ffc)
private abbrev JDO:=(nFJ 0x70be83e12610634f78e5aa08a18e0c61a4094d7ffec78cf7cfbdd1e148d4aa)
private abbrev JDP:=(WD 80 (jI 931344 0x763515ec13013bae13291f0386a3fa28b164948e9efa2b636173f) JDO)
private abbrev JDQ:=(jI 394765 0x3788843fbb0586018d77fa1b049e7b6173f)
private abbrev JDR:=(nBK 0x343f21f0530230f7172f19c0a38ede0cc2cc0af87203236ffe604617e3d7d518759f90f92a)
private abbrev JDS:=(nAm 0x10e1d890a368ba4c3a56412b0c4a838ecdc7e4e3f1a25011281c7e04b130ede76a7f99fe18ee07ad3e95a1b79c94ac173f)
private abbrev JDT:=(jI 533774 0x30838587fdc5e3cbc6abf7847fdcf82f9c091f)
private abbrev JDU:=(WD 51 JDS (WD 51 JDT (nFU 0x231c76ca9d0538c530dde6d0e134168a0452189436a823d6abfa2837da2893d4f09a0953a68e34a07942a)))
private abbrev JDV:=(nFI 0x309e81e1121023277860a23ba0942d80f41d00c2ddff3cf5dd0d1a0b97c)
private abbrev JDW:=(nCZ 0xe6c90bf90fc1260cb5260163933815c48a0e306981f81c66abfafd59797fab5c9a5cb97a262a)
private abbrev JDX:=(jI 919062 0xe13e81f08982ac03237f94f921c1201b105892e41aa08705cb79fcf9ebd5563b34589a4ba)
private abbrev JDY:=(jI 1443094 0x38d21346165770cf04e104c99a4f55ea333241022552330a7002fe82f702f71b9fc949609befcd7349d2a81ff94f075f)
private abbrev JDZ:=(jI 1070864 0xe30b4907c13e0303564130039814b2d3ffc0c2a40700e5b06e3f3fdc)
private abbrev JDa:=(jI 394762 0xc220f9c375ff1e493bb05e22a)
private abbrev JDb:=(nG7 0xa87570a262ddcd7481590445b6ca93920f0a65bfc8792b26d2e473b12c721873d59028b6173f)
private abbrev JDc:=(nBv 0x361d9468e8b132026073426bad4f26d61f0ccb7fe0e5eb23270f0cd71343ac06543b5f575811bf)
private abbrev JDd:=(nEu 0x4f70e4bc2e3716953e08d30a957e8255f834fc217efea702e58bf78a702e0b89bb2dfe227e74bc9d2afcf4acf4e567c75fbf7e0adc34bc352f2a)
private abbrev JDe:=(jI 1070610 0x8738ddbbcd05d00021d3a4f4cba3b4d47fdb8b307b724ba3bbf5e8709debc)
private abbrev JDf:=(nAF 0xf07fc0ff5f3c04f117d1e2162419b0adf8b4419d03201e536ffc98116557f667839e55571e5f4712a)
private abbrev JDg:=(WD 49 JCn (jI 787991 0xa6902d82ea3de85e08a1520907b32864a81b02c0086d3ff5dbe4fbe5a454570c7a41d7a))
private abbrev JDh:=(jI 1746199 0x339a0b964782288b9fa19f8481864d814fcc0049074e360dfe489a191e1c5e0dd46f7fcfcf24be70b79d374fab2cf0f8980055f)
private abbrev JDi:=(nBf 0x164397019144a08868be3e24862409b024c40b65d28764d980ed06a2fb69fe1b514c717128fdec74c74e644f3801988b382a)
private abbrev JDj:=(jI 656908 0xa02ee59242c05adacfe51d6187780ab548123f)
private abbrev JDk:=(WD 85 (WD 84 JDj (jI 1603089 0x283ab0a245bb344ef109de0cfaeb944d9078414dfad57f3a0480a39a6c3108ef3eb1d3be173f)) (WD 84 JDj (nAS 0x6e2c1c5df01fe0ed7d06be141835357e7c9801ee80d0ab5bfe7f82e61d7386524dafc72e1e9caae81f50febfc)))
private abbrev JDl:=(nGb 0x1935f1c217e43e09e1480f82e5e338f88348529affedebfc0fffc8158b90f92a)
private abbrev JDm:=(nAs 0x240282b18b020e082a)
private abbrev JDn:=(jI 939537 0x1955f14217e43e09e1640d57bf81285d9a8fffe9b78e8e7fc13ff90d92a)
private abbrev JDo:=(nDp 0x3d8e32cb6d6380b1657a12bc101e1267049982dfcf8d7192b04119ad8c7256d47f7210a671523ca99c54ceac8f2c8d1e46aa)
private abbrev JDp:=(nDY 0xa0307266ff8c90e764963)
private abbrev JDq:=(nDp 0x3d8e32cb6d66cdf426f8401c14ce093305bfce02cb26e082335b18e4dda8fee42152e2a47954b860bc14ceac9b348d1a49aa)
private abbrev JDr:=(jI 534154 0x1502a2e53018706a7fc3ec40e15)
private abbrev JDs:=(nFa 0x339fc21a19623)
private abbrev JDt:=(jI 939284 0xd35f3845fa1f09e39c1f972ed3a671565c4349aafe47b7dfe083fc9723e4055f)
private abbrev JDu:=(nJf 0x6dcd0c8294ad2a5d04bb8a6dfe06dfc504c359608df776692cf414b9752ca2c6f05012b7df9b7f792339d1333d9757668297477f77167a055f)
private abbrev JDv:=(jI 1443094 0x1ed604da27c207caede0edc476d2b9f2935227c375da339b0243d64696dbcfddbbebf82ffc7b0a4d0abf4a1a789f055f)
private abbrev JDw:=(jI 787730 0x73bce095f83e23ca90eac8f92da38636a7f263bddf083f1da9352055f)
private abbrev JDx:=(nK9 0xb8e166fd974e85384a64bbb25649003f6ed38214195b59ffddda78dadb2b04acb5f3c82a)
private abbrev JDy:=(jI 1799 0x2011e1ff560ccc4)
private abbrev JDz:=(WD 28 (jI 1049880 0x1234f0a7ed8e0c6231191854c13fca166c11d1b3859d2841880b30de9b8fe8eaef9630a3dced77ad28055f) (jI 795927 0x186fc2ff73e13c49d2bc11fc2d584b8f78779d0d9870c5b6ffe0eadfccfcaf5a56a7055f))
set_option maxRecDepth 19000
private def NT:=XO WD (fun i=>[JA,JB,JC,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JT,JW,JU,JV,JX,JQ,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,JR,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Jt,Ju,Jv,Jw,Jy,Jz,J0,J1,J2,J3,JS,J4,J7,JAB,JAC,JAD,JAE,JAF,JAG,JAA,JAH,JAI,JAJ,JD,JE,J5,J6,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAW,JAX,JAY,JAZ,J8,J9,JAa,JAb,JAc,JAd,JAe,JAf,JAg,JAh,JAi,JAj,JAk,JAl,JAm,JAo,JAp,JAq,JAr,JAu,JAv,JAw,JAx,JAy,JAz,JA0,JA1,JA2,JA3,JA4,JAt,JA5,JA6,JA7,Jx,JAs,JA9,JBA,JBB,JBC,JBD,JBE,JBF,JBG,JBH,JBI,JBJ,JBK,JBL,JBM,JBN,JBO,JBP,JBS,JBT,JBU,JBR,JBV,JBW,JBX,JBY,JBZ,JBa,JBb,JBc,JBd,JBe,JBf,JBg,JBh,JBi,JBj,JBQ,JBk,JBl,JBm,JBn,JBo,JBp,JBq,JBr,JBs,JBt,JBv,JBw,JBx,JB0,JBu,JBz,JB1,JB2,JB3,JB4,JB5,JB6,JB8,JB9,JCA,JCB,JCC,JCD,JCE,JAn,JCG,JCF,JCH,JCI,JCJ,JCK,JCL,JCM,JCN,JCO,JCQ,JCR,JCS,JCT,JCU,JCV,JCW,JCX,JCY,JCZ,JCa,JCb,JCc,JCd,JCe,JCg,JCh,JCi,JCj,JCP,JCf,JCk,JCl,JCm,JCn,JCp,JCq,JCo,JCr,JCs,JCt,JCu,JCv,JCw,JCx,JCy,JCz,JC0,JC1,JC2,JC4,JC5,JC6,JC3,JC7,JC8,JC9,JDA,JDB,JDC,JDD,JDE,JDF,JDG,JDH,JDI,JDK,JDL,JDM,JDN,JDP,JDQ,JDO,JDR,JDU,JDJ,JDV,JDW,JDS,JDT,JDX,JDY,JDZ,JDa,JDb,JDc,JDd,JDe,JDf,JDg,JDh,JDi,JDk,JDl,JDm,JDn,JDo,JDp,JDq,JDr,JDs,JDt,JDu,JDv,JDw,JDx,JDy,JDz].getD i JA) (fun i=>[(nFd),(nAI),(nPT),(nA5),(nBh),(nP0),(nCI),(nGa),(nAN),(nBC),((fun t=>jI (t%268435456) (t>>>28))),(nDp),(nBL),(nEj),(nIv),(nGZ),(nGg),(nCJ),(nAA),(nAF),(nAy),(nBy),(nBz),(nC5),(nBP),(nAJ),(nBv),(nEo),(nNZ),(nCN),(nHI),(nBu),(nIz),(nQn),(nDF),(nHO),(nP1),(nEU),(nPG),(nBJ),(nMQ),(nK5),(nGt),(nFK),(nOg),(nBK),(nDn),(nI8),(nBb),(nIn),(nEl),(nP2),(nHR),(nMD),(nLw),(nGr),(nHA),(nBA),(nIV),(nBq),(nLI),(nGu),(nL9),(nDH),(nCY),(nC2),(nJZ),(nIp),(nJS),(nJC),(nMb),(nAi),(nLm),(nBr),(nBO),(nCi),(nLX),(nAj),(nCL),(nHP),(nEn),(nFM),(nEf),(nBM),(nEe),(nBa),(nFT),(nIs),(nAS),(nBt),(nAE),(nMs),(nDL),(nDK),(nFY),(nJE),(nHG),(nEh),(nDh),(nOj),(nAs),(nPy),(nLy),(nJx),(nAM),(nOA),(nAr),(nFU),(nK3),(nK2),(nOf),(nFN),(nGc),(nP3),(nLF),(nCl),(nPf),(nDz),(nCZ),(nBT),(nFJ),(nFt),(nPw),(nC6),(nJF),(nPA),(WS 14 3),(nCO),(nIS),(nKA),(nCz),(nIT),(nFI),(nGn),(nI1),(nEL),(nGb),(nMk),(nAm),(nIU),(nGj),(nIr),(nBR),(nJK),(nJi),(nJj),(nOO),(nDR),(nAK),(nOl),(nEk),(nLY),(nK1),(nK6),(nHH),(nGf),(nDP),(nAD),(nIB),(nPF),(nJH),(nAx),(nOb),(nDC),(nFS),(nIX),(nGp),(nOa),(nAl),(nI3),(nKa),(nAo),(nOB),(nA9),(nCF),(nIx),(nOi),(nK4),(nBD),(nM7),(nOm),(nGY),(nLE),(nBN),(nAY),(nDJ),(nOq),(nG),(nI),(nBc),(nKC),(nT),(nA7),(nFs),(nAu),(nAO),(nPn),(nDE),(nAk),(WS 14 4),(nD3),(nK),(nIW),(nLW),(nBE),(nQb),(nDk),(WS 15 4),(nK9),(nOR),(nPP),(nIq),(nAg),(nD4),(nKu),(nMP),(nEp),(nOv),(nAW),(nLp),(nOu),(nJo),(nPI),(nE3),(nAR),(nDm),(nHB),(nAd),(nO3),(nLR),(nI0),(nAf),(nLJ),(nCG),(nO8),(nLs),(nEx),(nMi),(nFa)].getD i (nFd)) (nFd) 7 9 8
private theorem K3 (c1 c2 x:ℤ) (h:c1+1=c2):0<=c1 -x \/0<=x -c2:=by omega
set_option maxHeartbeats 140000000 in
private theorem K6 {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz y KI zd P SL TC mc w BqN:ℤ}
 (q0:0<=i)
 (q1:0<=e-i)
 (q2:0<=1-e)
 (q3:0<=a-z)
 (q4:0<=z)
 (q5:0<=1-z)
 (q6:0<=m)
 (q7:0<=2*o+4*g-m)
 (q8:0<=k+2*i-m)
 (q9:0<=k+2*i-2*mc)
 (q10:0<=2*mc-m)
 (q12:0<=o-2*d)
 (q13:0<=1+2*d-o)
 (q14:0<=2*o+1-a+i)
 (q15:0<=2*o+y-a+i)
 (q16:0<=KZ-4*m-4*i+e)
 (q17:0<=g)
 (q18:0<=s)
 (q19:0<=k+3*i+T)
 (q20:0<=1+4*T+KZ)
 (q21:0<=1-e+4*R+KZ)
 (q22:0<=a+3*i+2*m-KZ\/0<=4*i-e+4*m-KZ)
 (q23:0<=a+3*i-KZ\/0<=4*i-e+4*m-KZ\/0<=2*m+2*a+2*i-2*o-y-KZ)
 (q24:0<=y)
 (q25:0<=1-y)
 (q26:0<=a+2*R+i-mc\/0<=a+2*R+i-o-2*g+m)
 (q27:0<=2*a+2*i+4*R+m)
 (q28:0<=o+2*g-m-mc\/0<=o+2*g-m-i-a-2*R)
 (q29:0<= -s\/0<=KZ+1-4*s)
 (q30:0<= -s\/0<=KZ-4*zd-4*s\/0<= -o+2*d-4*T-4*s)
 (q31:0<= -s\/0<= -zd-R-s\/0<= -KI-T-s)
 (q32:0<=zd)
 (q33:0<=KI)
 (q34:0<=d+2*KI-o-g+a+R\/0<=2*d+4*KI-o+a+2*R-mc-e+i+1)
 (q35:0<= -g\/0<=a+2*d+4*KI-m-i+e)
 (q36:0<=1-e+i+o-2*d-1\/0<=a-m\/0<=2*o+y-a-2*m)
 (q37:0<=a+e-i-m\/0<=m-a-e+i-2)
 (q38:0<=H)
 (q39:0<=1-H-i)
 (q40:0<=e-H)
 (q41:2*xr<=k+4*H-2*a-4*R/\k+4*H-2*a-4*R<=2*xr)
 (q42:uu<=o+2*g+T-a-2*R/\o+2*g+T-a-2*R<=uu)
 (q43:2*yr<=o+2*g-l-2*a-4*R/\o+2*g-l-2*a-4*R<=2*yr)
 (q44:zz<=o+g+yy-a-R/\o+g+yy-a-R<=zz)
 (q45:0<= -xr\/0<= -yr)
 (q46:0<=yr-xr\/0<=yr)
 (q47:0<=xr-yr\/0<=xr)
 (q48:Ec3 yr uu zz)
 (q49:Ec3 zz uu yr)
 (q50:Ec3 uu zz yr)
 (q51:0<= -e\/0<=KI-1\/0<= -o+2*d)
 (q52:0<= -e\/0<=g-1\/0<= -y)
 (q53:0<=yy)
 (q54:0<= -g\/0<= -yy)
 (q55:0<=2*i-l\/0<=2*m-o-2*g+2*i-l)
 (q56:ELv m i l)
 (q57:0<=b)
 (q58:0<=i-b)
 (q61:0<=P-d)
 (q62:0<=P+d)
 (q63:0<=P-d-2*g\/0<=P-d-2*KI)
 (q64:0<=P-g+i+R\/0<=2*P-o+a-y+i+2*R-mc+1)
 (q66:0<=6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (q67:0<=12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (q69:0<=34*k-10*l-36*s+12*a+12*d-12*z+115*i-12*b+12*P-9*R+10*w)
 (q70:0<=7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (q71:0<=w+BqN)
 (q73:0<=1-BqN)
 (q74:0<=w+yr+1\/0<=w-zz+yr+1)
 (q78:0<= -1-(14*k-5*l-19*s+7*a+6*d+3*o-7*z+49*i+12*P-8*R+6*H+8*w))
 (K4:0<=(-32)-(R-T)\/0<=(R-T)-(0))
 (K5:0<=(0)-(R-T)\/0<=(R-T)-(32))
 (Gcm:0<= -R-1\/0<=R)
 (DEg:ELj w)
 (DEh:0<=(0)-(KI)\/0<=(KI)-(2))
 (CxY:0<=(0)-(2*o+4*g-3*m)\/0<=(2*o+4*g-3*m)-(1))
 (Cii:0<=(0)-(o-2*d)\/0<=(o-2*d)-(1))
 (Cij:BZM z)
 (Cik:0<=(-1)-(4*g-3*m)\/0<=(4*g-3*m)-(0))
 (CxZ:BZM s)
 (Cxa:0<=(0)-(k+2*i-m)\/0<=(k+2*i-m)-(1))
 (Cxb:BZM yr)
 (Cxc:0<=(0)-(4*g-3*m)\/0<=(4*g-3*m)-(1))
 (DEi:BZM o)
 (Cxd:HpP o l)
 (Cxe:BZM P)
 (Cxf:Gkj m s)
 (Cxg:0<=(-2)-(k)\/0<=(k)-(0))
 (Cxh:BZM e)
 (Cxi:BZM m)
 (DaV:BZM g)
 (DZv:0<=(-22)-(k-2*s)\/0<=(k-2*s)-(-20))
 (DZw:ELj d)
 (DEG:0<=(32)-(R-T)\/0<=(R-T)-(64))
 (DEH:ELj o)
 (DEI:0<=(8)-(KI)\/0<=(KI)-(10))
 (DEJ:0<=(2)-(4*R+m)\/0<=(4*R+m)-(3))
 (DEK:0<=(-10)-(R)\/0<=(R)-(-9))
 (DEL:0<=(9)-(m-s)\/0<=(m-s)-(10))
 (DEM:BZM y)
 (DEN:0<=(20)-(P+d)\/0<=(P+d)-(22))
 (DZy:0<=(0)-(a-z)\/0<=(a-z)-(2))
 (Dz6:0<=(0)-(2*o-a)\/0<=(2*o-a)-(1))
 (Dz7:0<=(-1)-(k+T)\/0<=(k+T)-(0))
 (Dz8:BZM i)
 (DZz:BZM d)
 (Dz9:HpB R m)
 (EWj:BZM R)
 (EWk:BZM H)
 (D0A:0<=(0)-(k)\/0<=(k)-(2)):False:=by
 exact ugQ.WO
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf KZ) (.leaf xr))) (.branch 21 (.branch 20 (.leaf yr) (.leaf uu)) (.branch 22 (.leaf zz) (.leaf y)))) (.branch 27 (.branch 25 (.branch 24 (.leaf KI) (.leaf zd)) (.branch 26 (.leaf P) (.leaf SL))) (.branch 29 (.branch 28 (.leaf TC) (.leaf mc)) (.branch 30 (.leaf w) (.leaf BqN))))))
  jNG
  (WD 72 (WD 71 (WD 70 (WD 28 JA (WD 29 JB (WD 29 (WD 61 (WD 73 (WD 51 (WD 21 JC JF) (WD 51 (NT 0x152136191e1e5f0657025700536d975da50b9802f3052a069f09556069f9b8fc9fc2a4f470631c6134be2a484a4f25f6c8aa0bc1282103ac8c8b078783583d7c0ebeba7f15438b311e3a0c2988e0979e3de61591505d176e3fc5fe1bbe44a1f349371541f04cb164ffaa3b8577c0b103d88543602703205408ac1e1e283bc0deba71518b53c7281441a9c1538f485ba839f6e3ffcc3748a3cd458b2f05d169f6dd02a0f5150a407c0c8150220a5b0c8f0f2e0ca812a00a36cabc2057805e02780d3849cc09ccdc7de18549a3806380a13c6902526487644b02e0941081d583c3cb077c0df5d0054716a7c72c09406a782a78f4c2d5e0e06dc7feac376451f37e0597cd40d53a15d81523d4aa15c0781902a04618283c083c26c753e03a8b2f2a377f307b808c6840c8033482c09b8fe0753bf4bbfac61cbad44c00e2b) (WD 50 (WD 21 (nCI (KB kY 33 0xc0001)) JM) (WD 50 (WD 21 (NT 0x6c94985e5836a98352782a4f0c8b132bf15a3e3c29d08538495897f796b1786141a1b83aec2afe057f369fffb0e877a6140f0a7157eeeac40e8d16b12a1b85b9e1e4c41a51c14a3867d130df1579e3a61d04c3850d12e572cfef0cc03aa4493ac52358246b6d3f9cac380834ab87014b300e98714a9edc040bf81d4c5bf9500c4b0d90215e620d28e0a51c33e8986f8abcf1d30e8261c2868972b969fb86601d52249d6291ac1235b69fce563a55e998074c38a54f6e0205fc0ea62dfca87215e2620d28e0a51c31f44c37c55e78e9874130e121a25cae5ff685300e54899d42c6a0635369ff950eb5ba5300e98716a73680813f81aa62cfe54390a73c3c2107e40f906384b8e2ace3a7209c1130484354f68922e42c40310da7fca0f483fc0f4a5121d385866f4bc15407c20fc81f20c70971c559c74e413822609086a9cbd2844917216201886d3fe50ff94890e9c2c337a5e0a227e107e40f906384b8e2ace3a7209c1130484354f68922e42c40310da7fca1dd1a44874e1619bd2f04e12f5306a4f0549e19162657e2b47db4ac04ae21fde5ac5c9064aa483c95075d858b00a0e6d3fff61fc3072bad95d1ac43e87543188f9aa8707f03f1ae01e52f165ea4434456f81be3dc3446b3f38e7873352203ff947dd510043cf50307e07dcb8b2f7a83205003c81e4d87dbc6b0e7d4be69b121e4a8681fcd97960907ec0863ef0f22d09165267052daa01733e88a96c3f8f91d21824745f828eaccf8f22c59170a45d8510ee4439e04d1e14f1d4c68298c22988429f11c860e56ed2c98aa9b6fe5f5244061d21db565931d4c6294fc2c7e030cc262f0570a2bc64221de05a3c53c7a634298c25312425ed59316a04a7cfe430790dacfebea394f8240618298fb56b263d31cea7e1a9fe402cac2c33057443bc0b478a78f4c6853184a62484bdab262d4094f9fc860f21b59fd7d4729f0480c30531f6ad64c7a63ad4ff201656151842b85109a0c416ca4b523c049985832e1b17c2c5f1a9c9a6495f7faae1531f5b53c10fe3689a3cb2070c81daefe3659f64f897bb68b2c49636695cfba93f52055f1943783d21c307820f086e7a7c01dc72f2c6e41127c501171486090cda7e2703be2d6d7dff88d391b501405931442baf531ef0e61419850c26099b3054fc372b1ddad076b08ed49b9f2fd2e96cd05b3473d20ca41afff1ea78238a7a4a88fb6ed719e91e7a5500c030b8e215d0a645222580a0ce870d6b82b5c30464b1704cb866bdb27e027f21979741c90c4faa705538a680140ed97f196696b1503869fed4ff19413ca0d43205f98363c3c08a86183820e10d93be2a7808e5cb1b7cb458236bf6580a0def1b145aa0202b241f057082b07878114ba06b560ad5864c1349e2b9bb48b151865b0cd24513800a9a20a68b69fd18477d38e604e2e6ed004d00d162cd0a85c09e1041ecd4e039365806bc1fe07f1e5fc5c0689cb4bddec5aa20aa23ee16b0359b2fff0323c731e39c99c6eca0cbf2e55426847c1f81f1d7e97165dd7167c0de390280180306cbfd051c7f466c4815f2c950f01f83105a4d) (NT 0x1b2f2c06594985877c1be6a2edee87709d84e4697d6e3821f9d1dc30b867a62c207d9b4fd08ecfd41a6747ee2f375c0604b70055f1705fbc633e13fb4f04e2262266ceb96087e84f2c32ce146542b8305b4fd18ef8e3dd7c509d3953f493c902af807028c8b215c3082d0babd293064b0d7c15f362cd7741dc23b251cbe384747390e9c553150817b6d3f908f9ea81a63a3bbc6701b986e239c540200c302e857586be0af9b166bba0ee11d928e5f1c23a39c874e2a98a840bdb69fc847cf540d31d1dde3380c043711ce2a01006181742bbc0b0d7c15f6ddd07708ec9472f8e13d1eec1a724f419104f01756d3fa186fe19baa9e09fa27a3bbc67019396715008030c8c215c2c82d0aa17)) (NT 0x2a58365e0ca1757842855365eac24193e093e6ee1cc0b790bc12e0b80d1fda5876241624722daefebdb703abf932c08216f0a71c2fb61447f8810babd589834fc14fcd16358f418f0b189ee56317621ea1062f1ed835e6b3fdeedf5eab8e9b102d42b1f3f16c288971021566a59617338387c0c3e048f26b918a34237e0d6be6a2bdf0949dae142536dfe120b10f572f2abf87dfc1a8ddd4547a76a8591ee67070f8187c091e4d723146846fc1ad7cd457be1293b5c284a6dbfc241621eae5e557f0fbf8366cea2a3d3b542c8f7a4aa9ac1a20e0a20e0a7e04d51ea07bda186c8beb8680fa244dd71633105efb6affbd1ecd9a74fa206df16687bf0d0d21aea18077c7866aff227ac1ef82039cb0b05360ab7e056fc18580318af2b8495f9263e589dce6c99e7a11eb01eb0db2714f435ff72fccef389b27549e53a5f42274c6c9d8661be460e9c0d3813b1ac689f434af2d43d3a207443fd857aa0c776bbf988d570b9bd5972b762fecea80d50582a0c7af869e20a78821a208381717a1aa5bc2fe364d96a9f9a298ae1c0b8735dfd178d45e16d8ab6412cbfdd1533454ec018061418c2bb64e4f5007da20f3c38581041e7669d850badf12f1f418fad7ffed031a058c0f8810307220c240bad8d202f88337e268d709ab06cbc2c35e0af04bb34fc29f08b28b974dd75c7591a66dbf6e5d3563a75815e2d3e5b3fa50368d6500abe024ea2c2b8570ea1c4d97077e06fc791fc5cc1a15cb38f758c5a36828da3d3858303066cbfd40b2578ddc3eb8b39b75c4199796e2a85719eb83bf037e3d1fc4341bec5b8f758c5c6d056a8f4e160c0c19b2ff502d2bc6ee1f5c59a9d7106cbcb71542a0c79c0726cb00d4368690623d))))) (NT 0xa909799998f0f2773892d6d3f6ab9e0ae7115cd2a375d8dc10fc5725065842b8393d844bc78a38d08edbfef270a11c6ae78a5ee62b93ab9f62b92ab9c258d79634157c06814647f0ae2644a9e1e20263965c12bb9e833f3c75d08eb848eb25551eb115926ef0c805f320179d23669775c30ae90cc1bdb7fcfafe198378d237f16e87cdba1e78ebb723715237e10451e08a02af8106a8d12415c4888d01a225799998f0f17a38a65a045aae782b9c55c93e5972cf043f57051385817854f1d4c63964dbfea8f0cb21d728fc49ab83ab9f6ae0b5c832c9f2c8157c6c22e2644a9e1e0b039eb082d7830a25aa5f9fefa1f7c27de4b753e4dbfe66dff548ab0d83086c185b7fd5d2c3591236dff8ca9fcf30fcff7db36ff2b6ff83cf8e443c4888d01a2248621b12384a7c075165e546ef803e50487841813a4119cdbfd0782bba99781ffc61c87d44820e21)) (WD 21 (WD 50 (nHO 0x4460a53604a6c05c805102448aadfc96c72b13ea4d84a08038fc7c7886cd8f2f5371fe865471fab58da62639b375) (WD 50 (NT 0x1933332c490b5a615b353d402a4d979201e58eea0e822142dac0a122f02f35bfe21530500c41c1048a581dd167853d8402be909078305cb80da37017288376d59453391b941b95adff658b5382e606440e068ae54ab28ee50bc24353ec2b1572407d9a414ab53c5203c3ed41b56b7fcf8a4e0908681c40c4d29e6ca13b0cc72100a784d063243961ec50206030242b20e29ae788071aa972df2fa4f9704f971d7db15979059796dffa1460e1bbba01eefca3fe5542e947a614b3d354583f81f8d470567e60821040514b9784a1dcc1732fc6c7fa78e26651a33b20f30f2542213f1420c426bc2c26e037009ea3c15e56b79b85500ae31b12988dcdcff8d6a68ab053d0686aa352a80802ca09415d60b701b804da47c0af9759edc1a80570cd854c26e373f71d74c8a9ea683aa1d2544226e2c59999b162484ed30ad9a9ea0153c3960441fd9ab452eb54d8e3b45584ded06f6b5bfe9b8a46c118e1861c903476953668b794ede42707709a0c6529852c909d9e9aa2780927067f04fe6a3e11f84a191e5cbd5c2eeb24e21e1affe7f1c04d971796e4ece92cf32d40208c28268571420c42682d94ae7f82d570355c21088ecf05fe0b2e92ffcbc6f82fe1b580ab744acf35bf40cbb6071eac25fd5e343d643e35515c17c909d9e5ca278092783fc0fe36f427825c897c8f8d3e088059b10b0718d5fc28a9fd279abd0961910e5aa2292f39a6381625c30af0c3165868c3c20e7a9c15974c8565d31d3ba3c17fc82638824515974b5ffa4b06d6acba718a0f1d78d75c8266894b7deacba70b9f028d5131fc2bf34c702c4b8615e1862cb0d187841cf5382b2e990acba63a774782ff904c71048a2b2e96bff4960dbc5078ebc6bae413344a5bef565d385cf8146a890f015c2682d781960e2e062e08a63fde00b28a63cba99e4d0367819d82c088d1850d503e7cdc7e5ceb59fa6cff43503c0c35bd5168938cb0717031704531fef00594531e5d4cf2681b3c0cec1604468c286a81f3e6e3f2e75acfd167fa9a81e061adea8b449cc2981300a5746044b2cf4202689b1b66e3fbd1ba9234464d40301644380ae53) (WD 51 Jw (NT 0xcd242d580cab9796221dd06e8260d4656f5c1eb10e25c96bff5af0af05738fd1579aafe63b17829fae61444af595afeaf3ef8157c5831eec345c145c118cd68e22e46e1cb86df1e81344705c105c768c51e9aafe96bbffd26882db96b9ba431e80d42b1570eb3d34b944c1f81f1d7df304a44b90e5dc38304195840d2069353f78a9e3a337011c6b4241cc392a01cab2e268571e1cb81123fb9ab6124033cf596f0d697b9e0dcf6a7fac92cb78663c30e1c98182a5689246173f138c38d1062135b16272803ecf2e13b8167bba1c9f782ff5fd41e9b4fb88c857efdc11fadaaf8c9dccfbc2c7807220888615c9dc0b3ddd0e4fbc17fafea0f4da7dc4642bf7ee08fd6d57c64ee66f6163c0391044430ae134d8b837e05f8e8fe91e2b8f7318b1b40a7c74e1418106365fa8152bc5dc3d751c4165e1736371544c02e1c6a307e07c75fa5c5975205686de06f1b41680401a359f9970f46808f490fb543c07f3cbcb0f30261e14e3b01a0c061180843463367da68ebc5c83172d67f38d2447cb68107da4d1c118560314d1c2c7e02cac282f8570ea13659aa8066cf59183b036004653a4c57f7a08281a9814c7b0904d47e5e1b45a150043a3c761a87c0fc6084d218283c083c26c577e153e03a8b2f2a37c3cf046062006e406e4dafcef8923cbbf8913d230f19513803cd2c4e4f500cd2e1e30270f167688dca08fb521d7b3106cc5b0fe6a6092b8290e0960cdac3740c60c62462a439a8de163f154bf84d3606a1a6727a88783fe07f8f2fefcf0564214f066f9697e1be2d3982503ef363fc9f96f0294fa6f8123e59677658f96a8532eee1ec0a0f0eed05b0c8d8d27e916e1af75f5283a95affe2dc318e0ac904c1ac90e40dd5a57b9a8dc2c7e0288c282d05709a6c1b434831172c0d8d478788378178fb9d8b0114a589ab3e0357c3f01807d81d8768581050dbaff56fac83161d983107171d5a3e5401cac322d057106f02f1f73b1602294b16966c08f80c03ec0ec3b42c08286dc7f5f8d6418b0ecc18838b8d2d1f2a00e561815c2ba0de05e3ee762c04529666047c0601f60761da16041436e3fd5c6b20c587660c41c5c6968f950985bc5eb5500cd9eb23c3c192433c13cf5dd8c044a2cb95f4030856c16c734541a8ffec26c6d8318a8871c72a28542216718a304268bd1725f)))) (WD 50 (WD 30 (jI 1885586 (KB oK 18 0x300007)) (WD 30 (nEl (KB tY 19 0x180007)) (nP2 (KB yG 18 0xc0007)))) (WD 50 (NT 0x19998c962c178d8c1be05f1b1812c5ebd0d7849877c0ee2d2eaa02fb17b856cd67fd0ff6a7b0faf16beea40d5e5c6a85003ef05c3bf06fd53b159fc19fa9c38653adc7d408bf70f5c3670d4f969cd67eee03ff9af747f1f7063f959f959ff5c43cf2dd00abe0290a32360575c661e7c1cf9bd33777e1bbe28186df0d23daf6f55617bb1f0e1fdc5b59acfd2840ffdd9ee9b47763eef877e1ce7f5ec1b0faf46055f1a8e3b30f3e0e7cde99bbbf0ddf140c36f8691ed7b7aab0bdd8f870fee2dacd67e94207feecf74da3bb1f77c3bf0d93faf60d87d7a302af8d471c707f81fc6a3c15cfce0216312079172f2462e58b6f83703dcd67f94fa0c385ca587858ba9d947caa85103e78783c6790aa840aa1002a400c808234acbf000a22d872b6c60851190a043ad09d6c790c351fc863fa28a428f9b6243ade45c33e27906a840aa1002a400c8042345cbf000a11d875a144342808eb4175b0d90c9a8fb2197d58d5428bdb6223adb20398b263085736781c2bd3161df06f9a8db7ba1dc2761391a5f5b8e087e74b70cb4c57c0f7369fa11d97b8144e8fdc5e6eb80c096e00abe2c1bf0c24e1cfc19f9b67021fb1c0c782d31a1fd6bdf5292ec0e53386af0ec66e3fe5878f4ceece3c5d3babd0e7e5c400abe2e1b7781c2bd302c3be0df351b6f743b84ec27034aeb71c10fce8e003704b4c57c0f7369fa11d97b8144e8fdc5e2eb80c096e00abe2e0bf0b24e34fc29fb567043f31c0c78433337ebbdea294c9f1cc6519c6578d636e3f72c6c7cc77cb1e519fa5e8d3f5a200abe0280a2e3285736781db38bd303a4786fe0bfb73e84f849e4af9697eaa45c38ef61ef8ade2b730d576cbf5f0e3c7c6f7bf461c79f023fa58fee3cf0157c0521460650ae3957b07f03f1a8e09c5a7a09e14c4dc5cbd3d06de2ec2800ccd97f68b5f5c6653e3903f83771e4a84b2de395e076ce2f4c0e90b239578c1fc0fc6a3827169e827853137172f4f41b78bb0a0033365fda2d7d71994f8e40fe0f61e4a84b2de395e1b160f06ecd83de40ef2045d0208032745a3fda4bc55d6be5f276c8163e82c7d6e3fc2557e3c8cbe05c7e5cbe6d6ffe0ac6bc70990d9309f01fe172cb8970230cb03718f08b04c05f371fdeb5e5263bf42434e325500e05941142bb62c1e0dd4d83de40ef2045d0208032745a3fda4bc55d6be5f276c8163e82c7d6e3fc2557e3c8cbfcd97cdadffc018a6121642b9e1e31a0ea481a920c5b0304e2d30779bc86b9def99a06288d44a15e6905e696e3fc1aa1b7d2699ba333782df45ef336df5e00d5b0a0ce15c6341d490352418b60609c5a60ef3790d73b96df51ccd031446a250af3482f34b71fe0d55d3374666f37799b6faf05c34ec683a9206a48316c0c138b4c1de6f21ae77be66818a235128579a4179a5b8ff3e8ae99ba33379bbccdb7d780356c242f057321b2613e03fc2e59712e04619606e31e1160980be6e3fbd6bca4c57ea4869c64aa01c0b28228571aa51) (NT 0x199996178d87c37382e704166d6cb827c209e23d92a72c85f55d1656f5dac56f8ffb371f96dc14fcade1898b04f2b97fa850ce5eba00157c653ee2159868f828f821f9ad7be218165905b972dc26b968b82a186b58a6c02b7b71fedb0ecb94d7059316cb164374963c96a85e3de6cbc3e460df02f8fbcfa602703186a7969754816b8b5b8ad854282cf6e3fc1c39d2ae0630b38547ba9034c5b6a8543cebc3e707f03f1e5f7e6009e0e433fcb4baa81770e906a3176150a0b3db8ff070c9f2dc091c5278a677640e62f6a804158645d0ae6436581b00eb5591e1e0c920fc0f8d4e099d70062ac5cb9c40b036e2e9abff161d47a05c4ba3964eb20f0efc1f81f1a9c133ae00c559563a215b8ba6affa9873c7a05c4ba397e06c75c7a8bd5e13834fe0a7f356782ee7f1c031f23bc5def540069d85670717c16307260e0c1df9b8fea9c363f5b1f058fc77a1f3c3df2a188e78e51aa21))))) (jI 939408 0x60fc0f8df01e1251b95130e0b826f09c0d8de7f60cb828fc9d)))) (WD 29 JB (WD 29 (WD 84 (WD 73 (NT 0x2b9999ac26a80a978f0f13069f829f9ab382ec5b5e835e16b13dc4a5e0b8e4b32f5c88f07ecd57f701c3878bd14be7ae1daf852f05c0f70a85c4ae9834fc14fcd59c1762daf41af0b589ee2ef725997ae44783f66abfb80e1c3c5fcd70ed7c29782e07b8542a09f24ab183f81f8d470567ee01fc8b8b9784e3660ce0e66abfc838c3b7a2ff39c3bf8af3b21f25423a4f307f03f1a8e0acfec03782508d02f65cbc291ad061079355fe41ce1ded16f9d21dbc559d90f92a00e56181542bec1df037c6fb014c245469c584e40f2920029230c2481aaf968cacce8fe852ac20f9aa88c91d7960aa437a0bd0441b70b8fb847d88974e53e12f35887821f9d98e81221e38a6b3f420cc148bc20fceccf1f6543fea13d08157c059d45c680ae306f817c7de2e9f429f08b7257164bbe00147c38c4ca0db0a01aaffc8523c705ca3e3d3e2a5eea43d3542a23f3907050202406d6cdb7f816830770b58006170c09c2bbd152c4fc3877061dc10c302dfa8ef06e5f42fb96993d22c0bf4d8684219960a8adc717e6b3f4c90708c5420f9dcbf36594e1047dcbe5e3f75324f4c902af8ee8ddf0f9c1e7042c0b7ee1e0e1f092f9ab3d685e9025d19c6ca1ab0a70e3df359fc282a6e5617cf0fceb5330b3f0f952ffb0a7c28157c6945e570ebf06bf1c2f2d1f6d6960b4ba20f2d89e94f95218141e9ce316d20e371486355fa10ca95b38e28da5e6e3a72b0f697047f624f8400abe382272a307f03f5e9e04f8d902c65cbc2906b0eae0fc3a5b55fe40561663522e7d35f4d21e7e390f92a130b7d70ebf06bf1c2f2d1f6d6960b4ba20f2d89e94f952181958ded838dc5218d57e8432a56ce38a36979f1e9cac3da5c11fd893e1002af8d645d08f0f3e0a5e04bc0cc571c6051ae54a3a0809015635ff9202725bf24be093c12fe48527f84343e4848e9e1e08fc14dbc09b7808472ba4f529bd5d8164a857884b9811e0d7fd0f092b19f7f23e1e08f3e64aa28f38a3cff0ae85c9091d7a483c3c410507c083e3118ad700b88e2c493b2b1cbaa86aa0561c9a9060acd47d42decf6093b4d558c78b277e01695941642b904141f020f8c462b5c02e238b164ec8c72eaa1aa8158726a4182b351f50b7b3daaaac63c593bf00b4ac98aa15e83781794723194917182882882a72520a8cd47eb3f0ea8d894571f83741e787829416ae03570075841bc553e02d44505897a51aa218ec120c86d879a8fd4663dde592102f49276496ee779116f4bc0356b2a3205714a0eae06ae01d610de2d3e05a88c16297a702a8c676084198db0f351fa8cc66efad2129d9277738f23297a7e1648fa9416ae03570075841bc553e02d44505ad54431d824190db0f351fa8cc7bbcbe1651d925bb9de445bd2f00d5ac98b615ca88caa60a93c0a4f0a2c768f812a8bfbcab172064a9204b31095e12bb8f2fe6a3fbc97fbdd52bf03ffb10e50fa8ac0ddb160f06e9153c3c607b81dc6fc05445686e1930996a12c717035bfeb0a7176a83098710ac7356edc27c11103e07b81dc6fc05445686e197098ea12c717035bfeb0a7176ac7885639ab76e13e008330908e15c88ac1e1e081a70539aee04851d26f4a9831c5a26b7fc51542f701bd0e61649b25bbde007030908815e069c14e6bb8121474bbd1a60c71689adff14550bdc8f30b24d92ddef00381844400ae454f0f2064e0939a772120d624af4a4c1871644d6ff6a153575c057a1664d25b5ef00401844440ae40c9c12734ee4241ac4b5e8c9830e2c89adfed42a6aeb91b32692daf780200c2020857222f478793c8554205508015200640411a565f8005116c391b6251d6ad0a2321410eb63c861b8ff4500db14a145390ca36c7c2e19f21a424a8f0f12dc29a78134f0f5828e2b2fe0b945c4f2249e00f5ee4198ca570ce0e6e3f1d38124f4c19e99846892781e877a545b3fe414808091fa5d) (NT 0x15c5560f484c8c8bccccc787837043f8be11789174a9ebb3d20d5ddb3dd4185d6c3b55fa1213df6df85ef0aaf353e64584512c5fb154aab84b379660abe0280a30348572b2554c8f0f04b043f5ef05ee22f6938eb0e6d487381650ce16fe13ea7426d67e5a028c7697c39dc34be671e785cebdf652cb4bc2070ec2ce070157c0581464730ae544a694928a5049e93964645e66663c3cad0b7741bb85ba25079731e15de3c8f05c386361d33b55fe600d185012aafc150e0ef9341e9b7814b0adddb6f0bbe06607cc2a199379592aa6478795821fb6f06dc46da5075956d5a673894210bfa15e4e99b59f85413b76af870f0d2f341e7f79db7da965a5c2151d5138540abe32a672a2534a49452824f49ca12f1e1e6e087f17c22f122e953d767a41a1917322c6288e420c2e329cec3b55fa1213df6df85ef0aaf3a7f717ec552aae12cde5982af8ca99c9a93125abc78799821fc0f081c481a5375da6d2066408c591c2c185865e0c011ad2d57e5a04c0db3e160c283ce6fdc0fb20ca8384b479680abe32a6726a4c496bd1e1e25b93ac1471597f05ca2e279124f007af0419c641998a570ce0e6a3f308b934f0474e0493d2833f924f03d0ef4a8b67fc4b7275828e2b2fe0b945c4f2ac4f0419c641998a570ce0e6a3f308b934f0474ea419fc92781e877a54524be25b93ac1471597f05ca2e27943d7820ce320ccc52b86707351f9845c9a7835f7520cfe493c0f43bd2a2925f23232586548c423c2a8a626be921472ee2f26e1049e1089b404f08ae0e244da6abe564c49e4a74ee0e30e0abe6e2cef7e6a0396b263385725247)) (NT 0xa9e960d84943496c292d94001a01da59656e32eb8f7c42454f06dbc36e01c01e10f81a0227ae26b3f442efe7e8c0023b84087f65ddae219d12eb88157c724fe27c1a7fc14ff9a93a047c577e2ef7e7c3e450b06a5838481c5fc10481a2fc7bdcd67f43faffaf572b431f9dbdc19f22ef7543208f3c3c12069782979bd808444ac3486498034f9eb08860e641cd62a123d3359fef17cb41304d9a1ae6cc01a63e9aa15c0789034bc14bcdec04222561a432ed13d6110c1cc839ac54247a66b3fde2f96aacd0d736600d31f4d50a025c481a5e0a5e6f6021112b0d21974f9eb08860e641cd62a123d3359fef17d7d56686b9b300698fa6a85012e7878240a5e04bcc755e225c021772f63521c260021a12184359fbc5c020b84b17eb80421e12a2412f4814bc09798eabc45b45cbd8d4870980086848610d67ef1700a98bf5c0210f0951050fa40a5e04bcc755e22c2ee5ec6a4384c00434243086b3f78baed4c5fae0108784a88287d990539b0273612380180d54b013361213e499b966a725cc74892b1d88f79361f266d70908554051f26a4e4d4d45a4ee11)) (NT 0x543c2fe07f32181ee8bea4208a967062a5421379058d5fd3d7f0092053f4be80802c888615eb9999978bc1dfc0dfc6b2c0dcc5c93a124e1249931f2ba82ea2e5ea02b141a24d5ff7b05ac9971f9d45c79278dc6e85652eb6e0ed43036a18100f4287821f89f06b459bf7a403de9c8874cad91e5f4d9166cd017bd01c88a6b7fd46c1711333bf079f4d90ef7a78d8eb74041cc2a3c8576c7a13829fc09fccddebde532030a4cb8491c0100c5f12183a635df2132f7a4446e909d3d6f5d12523983f03e32bd6e5241692d0b813788a0d46bbe2325d231ac131d64e86ca3cd83be06f8ca7eb4e54982c64b185b0149858635bff30b1cb46e084f054f884740521644470aef420b0519302326037a0068041c8b91d2465d5258bdba1b6e04938492d8e881371fe0940d37a76e93440d5a6ba0356b262f85782c1464c08c981bd0068043914c8f9232ea24b629381b70292d8e881371fe0940d37a5b774d1035d35d14d43c91291fa13)))) (WD 21 (WD 28 JA (jI 1074066 0x163b86e09b29c09f8f8af811f18365f0d20afca75f0dcfe38ab82aed33ec0af)) (WD 49 (NT 0x1d1d223c3658d7c2bfb7783b91dce8f5037b9a5046285332868d1428e30d6e3f07ac7aced2efd4749c03af808028b0a615f0be07f6b82f88a0dc8584629613c089b9fc600d579539ae448e2d4030164c3d0ae2c1ee07702999a7a14f129e2cc051aaa83c613481f03a8254edd7f980a15553ab4f9da742429f2ba88f0d864787938d3b0a765005a079ef785ee4bdce77ad33047f3f42039e172a2a5429b9fd050a93575d65fa6f7eaae76bc2261cbb38980abe32a67ce13ef70d93651852b9241948447694c52b73fa83baad644efa53c928065f00a05171102b99c27dee1b26ca30a6a0ca4223b4a6295b9ffa1dd56b2277d29e494032f805028b08415cf0f0431c3e187f753c2a7254e54cc365af9b047f51c2378c971f6e576ca86373fe1e14deb97ad534d4fd7cceb784e63a5e7398157c664ce3c3fe0ff6d3f827e44fca8385c75cbe08ff5c15e1b30dbf2ef1551b9fde70a7f55fd73c94ffb7c7b60b41f38ed00abe2f8bf1e1ff07fb69fc13f227e541c2e3ada7047fae0af0d986df9778aa8dcff4f853faafeb9e4a7fdbe3db05a0f9c768055f17c5f983f03eddc05f2cbb0622c0586ce2582f008373f4700ca5f2cd3b8921e4a8780fcf0f1dc3ef83df0c5e181cb4df08ac5d1f868f9347cb0605eb6a0166c00ce4f6b03d6050a6ebf8efab47d747fa851d0bc1e7c05a545c670ae4b8d5b855b8c198c1dadeb9fb1c3b193b1957b07432dbfa41264ec04a1a41214c70585377ff63abfbaf6304bf6fe0f3e02c0a2c33857961ab60ab61832183a5bd63ff687f627f62ad00e6179fc094279fc0b78dd7f5d41fed57f55fee56ffc01406141642b95d00a1f) (WD 33 (NT 0x3c1e1e1b362223230e0ff03fae6c16e1ef3220b6f93503346820790a11b8fe7955f968727736203ab8b2f15f7b094b5f83fc0feb9905987bd2b7c9bc19a1c006303c0ddff2caafcb419399b181d5c5978af7d84653f6d60d7e0afc700b29af023d8e8f963e49ed3528a61693fc53bcac64b56927b6e006007262dec59cec27acf9ab0bc320f340e681000a0a2c8cd2982a70f32954db34e0c1cd27f48a286054f6e914bba134e6d3c1c3b15f58abaf616163ae48d27f004df81aafee8ce1ab3055986034f14ed10409048e9be57a64a1b0c458e014745ed2ff03a107f86e5a802504bfc5c5b7e2cfbd80581850610ae460e5c0cb8143596c096d8e9e955992e20d545fd87feed1ffc7069ec5fefbf18b9e12b6dfaae2f1f153dec2b0c7b82e1aac1558209b088122473dcb0934067875a6feef7512581d580969e2512da2414482b317162acf61455b96d2c1df037d74f049f8f1d2a9e6940ed019e06d029e371ff19547cb45c94fdd8fc180c571c57176135579e0ff03fb79006262a806fc97c1362cb05182a86e3edb82d94bf967a9578a5f12ae554a88e4bc5f04dfc06fe09f197d358d03c6c6f00df10a7c18e0fd88a7e3bc1b8fe2381cca47fd3ef89afc47de5bc545554f216e06e01690d04608e5eac6e4520464281521366ebf340dd54f54c5d7c01c0b2621057483b81b805923211808f96e2520462280d20b6375fc3837294fa5389d7e01065921082b9b1e1e1f78e18e186384eb6504cac737a2658932e7473d4984d2a536100f0d70794832a5373f853eb75daa65c0ffdd725eb9973dcb2a502af80d028b0e415cb49652c223) (WD 34 (NT 0x363c3cb260cb93c12e4f06aec283e8742830cbcc091418a990454ce3dffa354f1a677e1a890bc8102cc3e1fba9b9fe3b6aca99dd8507068942a8978a5a9e5aa7aa1f173e19f09f0f357f985c7e5b74f351addec17e100b373fa7057feedf3b72a75a02af8061a8b09015cb140665a704cb4e09abc089c4190c83a37d433689b45e604bcd0e6a3b8e08834893e7a089c16d1b87044373fd33875af34ec6fac74a008a82272e088a87a5be7021941c20e41baef953c03a043c6e3cf015c45c22644c9df08b6459b8fa7844c127efe88c1dfa45815e028072a2c85700209) (WD 60 (NT 0x1b1e1e0b260d72782b93c1abb0a0fa2cbcc091418a9904a99c7bff46a9e359df86a242f2040e61f0fdd4dcff1db2b0a0d554cefd1285a25e2ad4f2d53d50eabbcb49652c207) (WD 30 (nFY 0x8826f80df01e4a88112048648b93e03d05411404d1375fa7c08ba94fcd205213d7e) (WD 30 (jI 1050004 0x885bc0de00f48a41101205f564590f807a11420a05a0dd7d64116aa7c9480a45ebe) (WD 54 (nJE 0x2f828de046f031b45e01a7c6d8050721d803e329f89124dcfd67c12e535396cd35b71cc7a2d95) (NT 0x6c8c8c9e0a7f813ff9df311a228808bf322c02d893d05e205206e7fcb01f653bf971e9234054702dc2bdf163c5512a2c3379f053fe04fff0efec798930022fe3798517011e222fc468d373f2a3834653bfca63f96ec0597823e15efc463f2cc1517997dc4c666765695f5d17984283020c2c3480bb932e2042892337fd58c625d2850b03ebdde5e4f00b091a2e141501045961302b9752e0df817e18208ea049a51e8920098cb964e90cc7e1d8a4c0a2741ca4425634fdc36f62631491501485951542bdf5d179b0a02c1be05f723a2888363531a3fc4e1ae045e3ac3a9e3b67a3e57698301b84e389d8a89511897db107c0f72da00603700ac50e683e9e25f012884b73cbcb2a08b2d80722c907615c919deb3589ca5401f8e055e5303dc0204e30240aea8343c143c306372814ada640b28741e555d99e0cc99cfe546911aabae54fb5e5f81394eaae3c462c56c2a09f2eba17d35745e750781dca9424890b998fb04aa2a84d817ba008f2e58ba5146c030d648370af24380ffef44901be73845818003465fe506a0c3a4585f98bf2ce9ea03a14bc538a4aa020cb2825057c43e0ff81fee5fb4700b7f1218336331f0405ff95cf923c086efd13d7f967d37101c428f0a7db12c0be50e8245c045c0c5b9e88202b0a61c22c834333f200680122965184bbbe82068f45c2436804a89401e80ae0abf815ff883f1d7907a124c0d00663e4e086e02f062b9d41e3419f07e5dba6a9607a85a1e2db8baf5405a56545c0af90617058bf818bf852880194008a2c1579491fd376112c825e4c3bb465be4705ab7666d47069375926a6ed09bb78a49b60396b28330573213cf1dfb431f08c7e2c73c18e7ea048c959afe2691c01372823c70d69f1aa7cd18f8662f559531fba4090bc48c7f201836161902b8b05c45044518996fa117ae0b7ea31a80402c584c15cbc155e055e026d9ef8c40213b9d80c14ccfd13afb9c89c19c41e540729679b8f1e2f11672c4544d00e5d4b8e5674d5f5d5c6ab0aac209059f22091273de41cb731c1c366b4f4cefe2218b1e07083f80ad3c944edc61719f1652c836f809028b0bc15ce8245c045c0c5b9e66810100cc3d0098708b20d0ccfc882914b28c25ddf410347a2e121b40254051d654540ae5d560afc0bf40b402d923e3e053ce83974ce7f8831b912532a3e53bc8b60768242e388ee5f540411658500afa02c15f817fc47c7c0a79d04448972667e89171063796c86547ca779bb412171c4772faa0208b2a268572e221306051194466417009327be9aba1706ab82ab822564404898fed2c2648e1fe81ac03a0d27f0e8721f80cb4f4944dbf405c71f1716cb61444bdb50d782bee0c10d0e1879e56e48d4d4b47fcc8e6ddf248b563969091adef0558ee453bb08cc7ec300b80ee2a484c096345f302a87405e3a290073ec544a844a246c031164c390af25c31b5001c62a029d8ae158d1fce15cf59137b29cbb49e411e3ff16c552a1db17c2180c88363fdc0c3843621500826880742be20a07d03d00c6e773e0a50661a0fb248e809b1aa57077ae4a7a51506a1ba11ed87e21f28de091bc046f051b62af88000347225848e349f30f9637e12cf815de3906cd4e543523c2477890c500545361f4023c147f811ffcd7d1c2c510c15e400a020f01fbc2b64693e3b827d951b79b5fcb67a6c6f00a21653c52a8b85aa2d127c83d20bc1c0f0705bc03e8ebcf896ec16f3d2002150301059ee67bf97f22fec340b2270c10fcaa91efc3010a817e16983990fb3520938bc41e20fff933ffd58360eb82b4373b0cd9076ad3cae265907475cb817882189c67ffc39d010605bfe1854028d62c270af4dd43c98393046208acf41fd2502948e97e0fff291fba687f80b1efc3608ac1e9db9ab901ffae1ad284ca5d948eba60f3e301b7b06dc0b7024d63805c439f4bd449d06645d30f13b47fdb83b2170b26cada62dc09e2778878ffc1344b970d560aac104d8440912296416acb09743ad37f1dba89055e481d580969e2512db8c1718f8b14b3b0a2adcc1f81f72e89806f66c260d17e693c4394be59a5b017c72e298a6543651e5b75e0a85e050bc0d9b66b7c6cc01767226e00e60ba622f3e24c94dcfd79f021e53c8e5d4d3659c029855d78b5316cc5406a9654650ae5f)))))))))) (WD 71 (WD 70 (WD 80 (WD 88 (WD 73 (NT 0xaa5ea8bc3c39a506860a1860278b8e8a82284444a0e2283aa86aa29a0b10d0ff5845ac25fe8b0c4782237f4002345f5058f00204860502b9c9382a3c38a704de9b95c609cb2484478b15c0a200206840382b9b51131b2c053ce08b00402860582b9b1a298382a385702e10c978af796d12a681509a69ff800b3c635fabc4130350d1bb9c2b8170864bc57bcb68952c0984b34ffb0059e31afd5e20981a868ddc705781785897c57de5db15360561a34ffa20a3c71afeaf8f70326ded46b4e8e853f0b50e06a1c20c5911ab0358614a3da563847df6ad4cc1ff486839122f363f563c419a1ec0f844c663efe0581f4070164c640ae546a707e07c6d8133e60948972451631081c0421aefa788209d65f32d090f2543b07f07c0f1b4093e4123611621f05c0562766bbe9c86b2732a12fa0188b241c85734a6c9078624c299d98483c312684ce97d5e382a3c3ce1bf05f9b7e14e04f1100740927497177824c76e2a36dffa30f1d73c19f0930d01a82a1198ff0df82fcdbf0a702788803a05939cb8bbc1263b7151b6ffd1873eb9e0cf8498680d41508cc7dc37e0bf36fc29c09e2200e8665c5de0931db8a8db7fe3c39f5cf067c24c3406a0a8436ce461c7c18f9baf8566059c225825794ba48147358bab04b219d83420a766e7fd9ebb38367052f1aa8d87542ab5fc1fc0fc6af8e132f01f05c036ecf0eac2e809c3ec2cbb4ffede3fabf81f81738e5f81109f9c1519932b83f81f8d5f1c265e03e0b806dd9e1d585d01387d859769ffdbc7f5bf02e71cbf020b579cb2485e735a0c620fdd9a0102a69ffe17924305bc582d30123f00606110cc2be22181571931414d57e5e465ec16fd85cd048f803028785a15d78c8c100be63334dfd4193c0c2e0eb6064c091f846d3cc69b241e18930a6066179c18fc08fc392c5f1c39a7d034f83070855f06a3f984c2fd8584c3cccd3ffa8f8a831280f0d3c0f121cc3f89a7c155fca7dbd86568f39c1b0a6058530600a811c1c093ce2ce96f6ac13024031844c2c831343b24179fd8884a0be1cc69f6a3fdda4e7a68e23ecae2f9295a4031829859ca6c45ec3eb3f2fa5d) (NT 0xbd38b878774f2a41e189184398c28e02ac08b550e91e82478225094902e8f9cd81d046b258366ad57fda13520948fcd23c15274fdc2e3dfc170279b542324244b2c5718e834106092c446835fdcd6785c5d734fffda390478d9a6106558a0c18da68d451bb0a2adce4d42389251265e29c78fd243a409c2888de0f2fefae05f8697856bb69fff2f8e6ba3b538738270d9f4818df97f5b0b233ce49e1dd3c2705478774ec9d53a21b)) (WD 73 (WD 78 (WD 27 (NT 0xc8c94cbcb870548744960d29f0529f0ce7170af8368816d8c726bd026bc29ac1aae150cfaec02768839840d806bbfcc6e107f4e5c526bc1abd1d8034b03a86c75e248694e294e6395c2b8a148cccbcd4043e6a24d0caa5433083eab0fe0d7fe63420fa72acd42ab023f581071e2c3e73a3a5c706dd3c16e9e19db068c43d0f30e37b8230c2a2af411578c455dbd2a7e2a8934ae1ac935fff1258b07c9cd079e5c05455e0a2af849a086455f61d5cf951e1e1e0ff81fe3d7f2d9f419f0a7832e3e18175e9160d8f2778549da7fee84c9eaa4e1c34e8f8acf82bcfc302e819716e950bef7cf07fc0ff1ebf96cfa0cf853c197232fd22c1b1e4ef0a93b4ffdd0993d549eb47c567c15e7e181740cb8b74a85801fe0ff81fe3d7f2d9f419f0a7832e45d7a458363c9de152769ffba1327ab3d5a3e2b3e0af3f0c0ba065c5ba542b80f10f0d25e14978cc65c07c695f3affe0bff159c3cba2c3fa90094b12cb2497e32f82550c97ed67f61f083f4df957fe132f821fe1c3cb964bf055f1d1ebb370d7fe0affc30af8601e1eb841c4e476afa0d5f083b61934fb1349a5e81555ed67fe390a73ded73c2b57c14d3c2b690c9a7b0cce3ce0b0b10cac35f057cf8f045c1176cec077211e9272c4c3a7254daafe704d1aa2e1bbced62bbca700939271609ee1d0aa113d329314cbd947878b182bdf02f7c16d006400a8395588eef257ba9567aac055875719ffaea714f063f638d2827fc7efc283cf6e85d781d78034801e84150ae009f4ca2f96779b9fafec2711901053f9dfe016058e1102bb0db05b0412e10472db41b08d253a7714a16906924a1f466bfcd69beb70ffe07cf1d72c8f1069a14127474b8e0dba782dd3c31db06462168798b1bdc10c30a8abd0455e34559b6953e8aa274ac19649afff1561507c3c7812e683da8abc1455f0cd0038ab6c3aaef2c2c3370dd9e0bb3c308b8608116ff22c0ac77f3a0fe70863e1934d1a619e6c23c322489a496c28a1910d4f2cd7f24fc75793575fcbf9c14d3c25300c9a649b0ac01a061a2142bbc183f81f9b77a0ef0a60c9e1c3cd4bca470e60de276177ed3ff9096ba2bf0d5eb97d977829f8640c9e4c960aae5ec1afc15f9adb366e84dc2ec1a2478f4b20e564a9c5ecd3ffe04a6cd043f65e1333706343c03cc4f0b05203e337835ffe0afff0d5f8307a16b858b139c76afe8357f09db83269e8ada7a66989b680f0e058806b3f9abf14e7b8ea23f96afe0a69f86da03269e4db4583d3bf66e1affc15ff8615f0c03c2d708589c8ed5f41abe1076c3269f626934bd02aabdacfe6af14e7a3a88f96af829a7856d21934f6199c79c16162055835f82bf363e1ae05737d8077908fa671777069e5a9daaffc094c6c61d706efb5df2f006713c2c13ddba013fa7a6997970e0a8fc925834a7c14a7c339c5c2be0da205b631c9af409af0a6b06ab85433ebb009da20e6103601aeff31b9a9cbf24d78357a3b006960750d2ebd240d29c14a70c722e15c14290666479a909a824d032a85433083faac0fe0d7ff98d3539799a8155a3581e05674e7474b8e0dba782dd3c33b60d1887a1e61c6f7046185455e822af188abb7a54fc5512695c35926bffe24b160f879702e683da8abc1455f093410c8abec3ab9f2a78307f03f36ef41de14c193c3879a97a660de276177ed3ff9096b9a470d7e1abd72fb2ef053f0c8193cb92a155cb960d7e0afcf6d9737426e1760d123c7a59072b254e2f669fff026ee6b5c7ecbc2666e0c68780798be150a607c43c1a4bc149786631701f0d2be3affd05ff8567079722c3f5480252c25962497e197c0954192fdacff61f3537fcaffc132fc3870797164bfa87215ecdc35ff82bff0c2be180787ae1071391dabe8357c20ed864d3ec4d2697a05557b59ff8e429cf475cf72d5f0534f0ada43269ec3338f382c2c3eab0d7c15f3e3c117045db3b01dc847a49cb130e9c9536abf9c13466b58e2e1bbdaef29c024e49c5827b873e27b4f482d2725b) (NT 0x213232532314645a7879c1fc0fc72fc49a37b49026f8ccf027e6abee592d108d2c9e14be6e1b97f0ca125e246f6024cb2827057452895109396464a64628c8b4f0f060be03e3de1128aee6e1a340c5355f9892912c177e14bcea6e98865092e26cec4010e8a512a212721b)) (WD 89 (WD 87 (WD 46 (WD 47 (jI 262923 0x143c1df4866bbe03bd682de942e7) JBW) JBX) (WD 75 (NT 0x154bcccccb87054705781784c7bef6093dac9660866a7f9c0206037c95f9626a2230aa0188b261f057385702e10cf7bc612762d2b81f353fb82586f255c2c86c4130350d1bbb85702e10cf7bc612762d2c821353f9c2406f24fc2c86c47e00602c887015c8f9b0f161e625c07ff1f774e043dd3884f4446673c17fa81505ee4455408b416a7f768c2c1e5f9dd80e7d40bba7188e173c05810586a0ae8f4a29c1530df05fbd30272175410d54d50cb1ee1d106d6a7f800a40901de6927cf6cf2a46a5508859cde9b96666d45a3a3a48ab85490460fc0f8cbf09825225e6b098c682079126995fc50476a5c5809ef90f2543b62e5490460fc0f8cbf09825225e6b098c682079126995fc50476a5c580cef90f2543b62eb8307e07c65f84c12b8b098c00099c13e2bf32bf8bca716027be5fa1a87f183f03e32fc26095c584c60004ce09f15f995fc5e538b019df2fd0d43faf6b6c1c152593a3a48a95528a4d5c492dc387b0204c18131659c3dfb217ec0973091c569b70aedc9bb7030eccb7f8b7c1bce8c9d11fca0d1c3576e1efd81471c2e7e323ff20d623508b202dfb9c1560df82fcdbf0a702790bd505e852e2ef0585605fb31fc234a9d1f3e5a1e7ca94d4b50061b0b09615d86f82f9b7c2981390bda90a58bb82b0ed8a3b2bfc1dd215f2679521e7952352a8412be419f04f9abe12602720baa2f0a2c56e0a91cd8b2db1ff0a8c94f2c3a7965f00182c2822857a23a3a48a5490460fc0f8cbf09897165c8b2c412c26f26c6a7f71d3c42098b89590f2543962ec1f81f197e1312e52ce584de0304f015c4ee6bbe9e58016fe5fa01cab201d85731f79a9d923e29fe2ae36f333fde42ca869d8778727c192c345c53bc39d59fe19bf10df7a3d28a43) (NT 0xa4ca5c382ac2b02c2122c0b0dde5795254c4cf7eabc800019aa74e5710181500a05940ec2b8e15c0b84322e05c37bcb79692d3099efd2bb8231aa3a795e20981a80602c987c15c8540a102281436f2792493067bf4b9081a4e99588f00201648320aebc23c6c38587189695fc2d78f8f3ba7074c213911119cfb7566eacdd567bf8d6f128c7649103f0020fdd30c46173e0280a2c3105711e361c2c38c4b4afe16bc7c7e8270ba62444673edd59bab37559efe35b98c31d927e8fc09ba60b7ee986230b9f01405161882bd130353232532e269479b0e2c398977979f1e067c4f009d08854ec20fa222b8b53fd24c887c1cd111d241af89eabf989e68885cf01404151782bae26962463d7d94f0261100d6a61cb58d899efe12ff61a48f307103f669d3a7929e1c4173f115abca3c2e2698f0f0e0e1c3259ee3f927802711102cec0bff8306fe7a95857ada9fe05c74a2e220c0baf2ff6cbed27924f0e220b9f178dba6505a4e4703206a22900b7eebc7054c37c17cdbe14c09c85e10512c5dc30456daafeb324933d73833ca91aa541dc2761be0be6df0a604e42f0828962ee1d60a818c2a8d3ff0592499eb9c19e548d52a104af907e07c6af86402722ca819106a15b874c5d0b2dadfe23484a7ad3829e597c07c77ce0a986f82f9b7c2981390bc20a258bb8608adb55fd6649267b67952354a83883ec37c17cdbe14c09c85e10512c5dc3ac150318551a7fe0b24933db3ca91aa541f3c7107e07c6af86402722ca819106a15b874c5d0b2dadfe23484a7b53cb2f80ee0bae5a2614bb68bd78471b0c2c318953972f1cee983a4213222067306bf6bbc5e539b43fbf4f110e923a4083f748622173e0240a282c057196504d27e808c050f04a07c78d870b0e312d397978fd04e174c48884e7e9fb33f4ad7b4fd0aba139da7fff70f9031f9be44dd305bf74c31185cf80a028b8ca15d2ecc2e1c150e0af02f0b12f8afbf049c107cd8159a9fdb01030d2c6bfa6e2462a8061ac907c15f82bc0bc2c4be2befc127041f2e04e6a7f443469235fd37123154346dee15c0b84325e2bde3093041f340a9a9fc2108d08d7e9b11f818c075e11e6c38b0e625ce5ebc7bba6043dd3109d111339c22f8bea73b4df6bb4743d25daf13f41bfba631185cf014041416c2bc71b0c2c318953972f1f4130ba448819cc22fc5e539b4df89e3a43b5c27e4ba416fdd218885cf80902898a815d70e0a87057817858b7c37df824e083e6c0acd4fed8081845e19635e05fc37123154030d650440afc2b8170865bc37bc6126083e5813353fa0229170c835c0bf0d882606a0180b26200571c2b8170865bc37bc6126083e6815353f84211170c235c0bf0d88fc0ddbbaf08f361c587312ef2f3e3ddd3021ee9884e88899ce117c5f539da6fb5db061e92ebf8d2a0dfdd3188c2e780a020a0b615c473618b0cc4b7973e381af098ba491067308be2f539b4df13eb2cf48ebf1a54ba416fba4622173c0481050560ae49))) (NT 0x8c8cbc787983f81f8d470562d3d04f0a626e265cba0379f6f1720c2154da6ff0b2cbda9ebbc4cbf82313f5029f4e0a986f82f9b1825be981390baa0867bfb8e58338a1b4dfe70524c93e7b675cf352352a8442cf83f81f8d470567e6013c8b9508379f6f14c0e816c69bfcdaa91e9f6a7aef1b21b2542213f20fc0f8d460a9f9009c8b2a00dcfb71d40a7167b4dff9aa83d3da9d771b2f80f8ef9e1e1853026014ae8c089649ee689b22669bf34130ce08bed927f06301d799c139a80445a50484424a5ca3192d14c4c1a6ff88698a575132f0028184c3c0ae20de05e36204a7d20262162d2e3389d856894369bfc0aa416a61cd6ccbd44a5f820b575e4f220de05e36204a7d2026216bce27615a250da6ff02a9058c1cd6ccbd44a5f81ec4764643c3c582de06f04c5a7afc4d72b11d85905ccd4fdc0651d79f4ec89afe0d43fa755e4e307e07c6af1c0cb80f116e5b8261f4d4ff720cb8fd3bf17cbcb265f81b9d794783c4dabc83f03e5402f90f04e26d7f819e1b705b93e05db53fd882adbbedaf67cbab265f820c3f21f83ea832e0791605fff0678db85ba7c176d4ff242ae663df3fa6bf3ebab4cb079f00c451612c2b9e1e0c1f81f2928dca5195011c6de0087b1a9fd2aaa1cb8e5d2bfd97f06a1ff20e7819e1898aee00c23362b8b8be80ba1f986fa023f353f88aa7d17d4bfb75c5f84386ebdc1fe07f0e08b2c3fe43f04f89bd7f80790ec71fc02e5152ad37feaab62359b3fa193f82329f383fc0fe1c11659b7c07e22f5fe01e4398e3f804e5149569bfc6aaf83ff2659b3fa149fc1221782d2722f))) (NT 0x13874749161b4b0081822ac2f3bc5037ca95f52033a1d112030a0382eef9b9fce7e2e59c147f963a0356b1e280575e2c2c66662b120e252b83060d7c3a2f4117851625079711e14425aaf0d1408003d20a006dbfa1fae1c3a2f8e206c42c15863ae541e24213371630f890c41300d723878700b7816182c31c00695157ed5ff60ab0c1b18e206f4380dc160a207cb0e78b5f9bc90e41380c923077c9035015818606d0368b538249adfe815fc0c2c79029a1806d4b04f03e789084cdc58c3c9d093858835c8e1e1c00e00ef02c305865a5c5b8db7f6183729bc3c9c1bd0e0370582901f28b508c8c64d6c108b4f413c2989b8b972420d465215bc73014514669ffc8efd9a7aea1721b2582293f326be6fc87c13c4dc5cbc6506b0ade2b41b4284d3ff907195fb3f9798b90d92c101ab9e2857e68122dc228763bfe83fe11fe4afe5e8718e64e8638e60c52d57f6e0705d57ff37fd739c959c1340d342c158ab9e28524d79b2d09612526c5b78f41a856e3e816ed57f60f057c0abc65c320586b2c0f8efb33313a24360c00161b41ee83aa877e741f9c2fc897672fe3e1f58b9cb0e72c102835f56e7fbd7d7eb0efcf1fc46fc560b813d735f0fe8811fc4dc26297fe39a640d3043483e041ad636e673434261a059ec6ad6066176e7fb96f99a604e0784b9934b99b0628ae65b87278811d989bab315637c7750f41d43c25dc838c4831dd8d9d5736ecc4eecc178863477605829db9fedb4f5a3138eea1e0a313c33aa1b3aa583b44f28a55935f866013c8b8b9724264a0d615bc1185081e8309a8ff026513f0a9f6a7c721f2542213fc9afc33009e45c5cbaa122b0ade0a40dc0d01982d0d3ff09df854fb53e390fa2a105abaf33335490192d7145e3a2d0458445250768885208aab0d5618881460aee6dbfa1eb110e8b8e23d00903098a015d71539015e10cc8a5a212af82e76f1fdb767397c1b03621e1c1045373f72fe8fef0b41f406156404c0af9b2422c304016ff035a9076fc77f341fcc218f0c9a5f3314ccc455d734cc417a46e7fbb3d69a63bf9829a70d30f40300c283185728a5490192d7145ed9140459083cc822aac11102ce14d22c45b6fe8715176a2e388f40240c222485736b23c50a24f80e12236c086dc6e02b13b34df828c4f02afcb13b60188b1e1a057412bc78a14f09c161634e304b7d3027217a7f0d21cf0f71520c815a6c7faa4be08e1cf6cf2a40be4a5608257d64dae0c67fb00ef211f4ce2ef074f254e2ae69fff04db12bf05706efb5df2f0057e4f0b04853f64f581467dd80ee223a9abcb5e0d4f15c03341681b1ff9c4df025c1f75bdd2b8037c4b85824aaf3a23f))) (WD 28 (WD 47 (nIU 0x107e07c6af1c0cb80f116cd43981722e8596d7ff6e9fadf4b2f8) JBq) (WD 45 (NT 0x5a2e2f544d1d1d28d2a54aaf55c951d1d28d54aad558951e1e2ad5528378178db8dcad0cac26543d8331f162c328d7ec185daefec0aff5e3958237be25f822467c1be05f1b78db7e85bf096f87b8331f6a40d658658d6be0b9705235bfd5bafcff1b7e08df8d21b2aa01466151602b9519932abd507474a34a952aa153a78a654a9519952254bc307f03f1bb03317f21f0530430c9f89c4bc3ec1c80c8d2ff8f4ddc20fff0674321b2542313f61be0be6b60a6fa603e08634f88e49e3b61a40a4d2ff9d3ed37ed7c31e148d4aa104afaf1d1d28d60fe07e351c158bf90f829821864f2e5e358da81303a0531a5fe726ee107ff8339f90f92a125279f03c6a20a17c87050100c9f680c62e0b2b4bfdb4dd083ff064fcbd0051b0987c15d86f82f9b1825be981390bc20b2782e82a06306082b34bfd74f74e7b67952354a8412be37) (NT 0x5568b87474a357aa1529e1e2ad552494ccab55ea83a3a51aa954e9e1e2ad552a54cc9d1d28d3c3c185f03e68c0588361645c8f82bd2e0cc2502234bf5d3b9ef0bf85dcf80a395500c05961182be0fc0f8c8e0584331625c597d5c0670a804534bfb92de75fd5cef80a1d4a8780fd85f03e68c0588361645cb5e97066128111a5fae9dce7e9773e028e5540301650400aec2f81f34602c41b0b22e083eb833094088d2fd74ee73f4bbdf01462aa0180b2620057b45c5e9a3a3a51aaf55cab132abd347474a3550ac1562a44c17e07e68e02e2cc2e45f0c40b6e1808697ebd3bc117d7c12997d403096483d0ae3b)))) (WD 80 (WD 73 (WD 85 (WD 78 (WD 27 (NT 0x646459b2930bcb8b24f0f051306bd5c15eae19b1067a82e73515fd98e861d0430e10c307e74ddc03ef38497030ce31adfe861c9b561df4986fcec57e777a18704f3bbefcec5f3ad87a77e4170692fc1497e18b7831ea0b19f4573063c8f9091f023261188c8ac63a4c446cbe1adff23e264d43b1071ee058c8f81c473eb18c56236c37c8f337077fe06ffc18af8301e0b19143aaf02df4c7d5f21abe0876c1a69bb2691abd06b7feaf8973d0e869f9d5f0334e7eda42a69b61a243ae591e1e690e0706070c1a041c1f3f162b6c8f011f089e6d127c82043a1ce70c9c6dbfa7a1dde2fe57a3e0a7afdde291fb00a030b0c215d629a14127474d7c353782a6f0f4c18485a3186b606a1ee287c2287b6967ca1e4cb8313db65fdd2e3ae14973bdea1f0543f0c50350fec3047f2ad9c1b0ae0b0ae1b0226d8f0cdf032f7b6f9807b6c22e141a6c7a9be48de7cd7924df064dfb65fd2ad1d46f25edbbdedb0570b869b06d79974daa1d23b8830dc705c70c3b275f0c5607266c3b020308c5455b749f2ce324560c746cbfb0a184e1b164c077c060b1708ac1b8e58ad50c71bc4107c6078c18e899ce1d681856d8e804061312fc316803594d6ffc313841d279280ef4060e2a1ad0702d85518e5f416cc2f2e2c9e1a82a3aa0a3103768960da7f7248731d6bb15415947600806110d02bae591e1e10cf04f3570e90696c90130823e52c27dd0582cd6a7fc8c8a3d20f37a608afca293b08859d629a1413c35055c50881bb5cb06d3fb924398ea0ad362a82b28ec0100c221a0572fa2d) (NT 0x42b06464465c27878382fc07e3aee2268af68903bc3ce027e6abee58ad8d18593c097d21f72fe14a125e246f62412f41780f1f6111158a976d879013cd57d7c431982c9d61dcbe44b165b0dd47905e03c7d844456e6c3c809e6abebe218cc151eb0ee5f2258b2d8681fe52616ea32d9785aa406bf4046abe854c034756308eb600c0b161185705a4e520f0f1c27e03f32f8c4dea218150138f410406f20b813c22e6e7f2e08be8622514bf83f95eb94c2ae19d302c8c88cb852168b06bf0009355fcc17acd001dd83327e52616ea32d948785aa720200010d5ff909eae480aca77a800126abfc60183e300075b004068b0802b82d485a32d94c16fd3838cd7c7e60bd4688760cc9f5c40175b1eb9affe02055d58c32c92e400a268a0942bc18f023c3920ec487c4d4109040bee10ff601e019bfed4fb964a5e1a80b158dd63a0e9b8221db09aabc6fb363f0110aeaad542ec1592e39)) (WD 88 (NT 0x511d1d303524307e07c65f1a51bb3e09bc7901ac39015cdbfd5c12e08bf91a4e8072ac807615ec9b082f01e3dcf208b4d0c6b13623425334df4f05464912e08f8111a8d1743962fe071cbd2a684744364c11534df4e0a7b704784468c47a16b6f1a8bb4020c55e6fa6d3ffc057157270d205f0678e89a963a0c263afd6a586be0af9aa609dbb7609d8176423aa647d39a4068882ca188b51fc44d771440df78eec9bb94e3a13dc3afd6062985f2d4bd75e0e4b8192e0c718b4c7c3557da0ee0940f1d43f54552bf82051c30fe09a8fff046a45e0ea7069c01c7f16a07c3ce38ea07862fc687ff30be5a97aebc725c325c638d698f9aabe06bc3b8940f750fc0af8aa02bff821470cfe09a8ffc16a45e3a9c69c071fd6a07821fe71dd40f1503c30780d5a0b0e815ca9a9d86b382b3860592c582598647b3a5825981a590b39761922b46d78e5c82e6865cb51fc0835671478374b8f4b274b94b03cb0a86697e6a5a8ac1a1f050f860e252383160d7cca2f062c022f21079711d945e2b405070e7e1c940fc8325351fe386a2fdd17928be5881fe2a8664de4c2ee077081920c07612f69d91dcbd6c73116186c61e06b0879a8f9e19dd4e7077b9d1d9ea0200b2c2885760985c10b2b1f163e91ca693af670180feea8de041975c644dff1b3d63e0772eb810e236077018928f1302bc2c158f8163e123829a09d7a2701beea11bc083e5d7032245ff1aef975c8b1fe975e111be8932dda921b104f80f9978c18c42f9a1371b104d0a103b35dfed34509a5f4316deb84e0399720803b10963782c14818727e438d2b34ba0140b201805713c079979202dc12e37c168530326bbfb449f25734bd00a25910cc2baf15daba572c92178d0c601f35141435a8ff9b82067b82a6848fc010183c2b0af8401209c4a30181a6bffb04064d77b04a70247e00c0c1e17057362696c92178d0c601f35141435a8ff9a82067b82a6848fc010183c2b0aee100c0d8c8c8321ab5ffe040e35ef7064e4247e00c2c1e170575e3230402f98ccd37f5064f030b81af81930247e11b4f31a43) (WD 89 (WD 87 (WD 46 (WD 47 (jI 262667 0x18007e0ef519aef01dd505faa173) JBW) JBX) (WD 81 (NT 0x96a45eb45c4c28e1e1838619293c9cae3cfd2874822624402e606ff756f2f05ccd3fe88c2d24efdd2d2420ffa41446173e0290a282e0574bad4c0609d2ad47fa1201a22d1b12c0bbc0e4f7c13a55a8ff42403445a3625e0066778e0640d4452016fde6171e8321e090f0d18966e2b5f69884b8b7a99aa06b9a9feedc3ca0f187c60626866019d7ecb985cfc4e30f111e925a793d5c7dfa6021fd3089c9111b9c117cbe5739a6feb8efdf2d266881baba92d3d302bf4470b9e29be71e83620588346259b8ad7da6212e2dea66a81ae6a7fbb70f283c62626866019d73eaab2e6173f134c3b3c9f454012f81939d8a219999688bb83b9a9823dde8f1424ee6abfd9432f865f25ce1842d81cc29ee50833d8f505afc449bfb074743c9c303ec5ff21fc14f0297c029fa5d16ac47ba04cdb2dfeffca43435c5c9f9bfd0dd0697c753efcb74299772a48393470562fe43e0a60864a5e190b7704e1f665bfa7f640ae1bf4321673f21f2542035764d1c158bf90f829821b468b7707415a054c57b64ffa7841ff837e85a2ce7e5fa10623ae317783bcd4e089f04a5a8f8ac93bccbffad2cba197e197e4bca1b216d0738527e564193e2aa0b9f89e11c8bb83b9a98288152d8f16e4ee65ffabcbee1af86be4fe8770b60730b14b70710b505cfc4727e8f4a28870281108bc283cb9aad82441de98b67126abfe09433278662f25ee618082dd4196cc544187894a8830c5f8af35d999b5968e170a860fc0f8c8e059f304ac945631b982ac4d194fc7c5bc12312b9445809f090d2544099e60fc0f8c8e059f304ac20028ac63e80e60402a6653f1e07fe95ca22c04f8486daa214cf2a183f03e3238167cc12b25158c6e60ab134653f1f16f048c4ae5116033c24349510267983f03e3238167cc12b0800a2b18fa0398100a9994fc781ffa57288b019e121b6a88533c60fc0f8c8e059f312eb1456f03025b0498a6cca7d7c0ffecb9454f84bf03b51fb07054bc96586f82f9b182596fa0f849841e8697a0e6834b2dfe795c0520465c1bcd0df0df0c7852352a80301860510ae74749839f033e362c0b18b9f213e098c0cf8063640c05645adb1c6c0d3810632bfe07d21a5d657ac839f0f8e7c9c09b0d3d5430a6f5e4ab83f81f8d470562fe43e0a60864a5e190b7704e1f665bfa7f640ae5f207f07f0673f21f2542496f5e4a383f81f8d470562fe43e0a6086d25cb77074165c1cf65bfa7f6f62dadf2e1fc1fc19cfcbf424a4f5e49ac1fc0fc6a382b17f21f05304368d16ee0e82b40a98af6c9ff4f083ff17b41fc1fc19d0cbf02524f5c49221d1a141a2ca66bae13aeb4d2699f0cd7f86f830b46ae10e900f7625cea19b84c2da9d7c2e7e0312c222985722d706b9a4d923c5fc9ae663ffa8dd21a743bc3ce064a1fe175069abfc19bf01066111142ba3d28a4d) (NT 0x1d1d30357c87bb408960f450ec98e19733b29fbe013f7e4dde6dbff94410d2c74379af265104d40c1a737c69fbe4a7efca2737d00f53090cc15d86b560fe07e376066753c19804f22e5423f9cd50d4705fda9ff3e1c45a78337aa7929f2c9d08c4fd86b03135309d707258192c18e2255503b883557b41d82eb43a87f13a47e6a07c5357fd9a179a814ee86d20feb50ebbc7eb418bf1707bb53091ae0e4b0325831c44aaa077106aaf683b05d68750fe2748fcd40f8a6affb342f35029dd0da41fd6a1d778fd681eb4183f18687952416a8286cee0b3b8605618020adac09a88645acb51826a2035190c465e9bb2d4658159e6aa0c35353fda6c31b92da8f76a325a8e534d3cd36a1ba838ae850b6042d8408210020922402168466ad216910665853b1032d2188154c6a7e8530889ca85b52066085bb90a4e429a80d02ca8d015d81a991932982ec2e269a4143c087849890789df00439339f469a020e65bf7d248cf34041410fe6a135d1027fb01785aa9949caed5d227))) (NT 0x8c8cbc787833827350088b4a09088494991610c6fb4930b069bfce16032bd2b8c99781dd175029f4e8eb83fc0fe36103e9f9c027c8bcad20f23edf16006b0553b4dff9eaa6379f7a7d7c85cae84653e5583f81f8d470567e6013c8b8b972420de7dbc75814f14669bfa78322691a9f7a7aef1721f2542596f307f03f1a8e0acfcc027917172e4841bcfb78a60740b634dfe6d548d4fbd3d778b90f92a12127907e07c6a3054fc804e4595006e7db8ea0538b3da6ffcd541a9ef4ebb8b97d07c77cf0f1b20f81e32302a9624b9388dc5a268d37eca9055609709495925f803116483a0ae213c0799100b42c92c82236234891a6fd905412c09920497c0180b221c0576c83e078c8c0aa58b2e2e2371689a34dfb2a4155c65256497e00c45910dc2b909e03cc8805a165962111b11a448d37ec82b12648125f05d01db1793c883f03e35182a7dc0788b5ee25b8ba25db4dffcaa837d088df2eac997e07505d793c883f03e35182a7dc0788b5ec25b8ba25eb4dffcaa637d088df2ea4997e07505d9190f0f042780f32e31225925ab606ca69a9f98055ea825a1ee5492f80301644380ae9d57938883f03e3578e065c0788b5e615b82dc93028da9ff24186998df52dc5f2f0c997e0830fde16a9b52722b)))) (NT 0x541e1cd5e5c75201c49dc1893b86460011300089622eacfe3d45a42a2d04a8b036c8c2a192d9ff709ffb84dd8920e8525adffaa8b744c05b51681d91cfdc2c7c020e6151f02b8cdf0dbbf82ddfc3097e181832e10b8ef0fd0787e10acf0c9a7be993134c98181c9244d38a993018bd0297326abfdcf3244d3841fde1f829a7df8d2fe00f030b10015ce09b22361e3112097017e11b950081a90800be05335bf46032b73151770251b00e05900e42bd71e3115c40a7027c89089c3400e3c806b357f76176097dc8726fbde00e058f0d82be704f70c41869c58088f80376affb4358331c79f0f3bf2147b005030907215cf188ae23920fc0f95830e11c1a76d49a8350f4c35a1e816ed5ff561af09bff9f962bb60f60bd34271e038f085784010647c185d93e9e0334ea72061635bf51900368d4e4ec66097f4e66539d80c02c88a815d10f188af121a7829ea900a9e827844e49dde9a08e8f16194069a0c9b5bfddc137093fa7c37be088dfce0c423c492c7b8f8fd321d304e912d7f985c08d82e48397c0a238288ed5ff65f06221d1bcd2589e9821ffc9e69b5b0b2a5c47833a04e82963b8fb5d046bfc8b815611985d201498111c088e6afecbe09c0d1bd7d2043f8d33157ec53a3e23)) (NT 0x178f142cb5a2e1e53364845860802dfe0b02a3bf9a0fe610c7864d3a99886bae699882f482ad4b4bfd34e1767cdfcc14d37e987c018061317c2b8a920325ae28bc745a08b088a4a0f3208aab0e2829a4588b4bfd16e888343e68b8623e08d49e92f10bc44b22900a0cf8708b5337643609a266bdfc338153054c3a057f06dda4ffc72d01ed9ed0bff81fc471524064b5c5178e8b41161114941e641155609547348b116b7f888d190687cd170c47c11a93ae1e2853ca78a177e485b860342e070b282d89180f0e114ff2b5639988e7082b43b5ffccc4d6cf0de1ef787054fdf729f006018485a0ae15)) (NT 0x382a965ea83a3a63a78c849290de0bcdb9af41e11c95de20ca68818066062d5ff08fb083fbe3482634d50794fcf14c90cf04f35737343309924bbd40c53540620c66b3f9e3b67c78e709218c68d507cf1d3069f829f9ab382ec287334c029e4772a04c9d22640a961de0310d7ff8bc9521d4fbd4f96f0dbca85012eb47474c76a0f1908c17e07e68e0b3dc45e5afaf02b8680ca6aff61ef21bbe73f050f4a80622c987c15cf14caf057f817f8c6027d229501f4c5f111fb19c9670bcc649e097a6bbf9e1c13217bb7e76bbf09291c705fc0fe68f0178accf117ef642b831c380449affef91dd3f7e38306c54039164c420ae7474c7578f0f160cbf04bf351f34720382ec16e1a4f24af05178c10718d0409561c406035ffdbf25b0e57de38337dd2bc1887c4a85ca6eb065f825f9a8f9a3901c1760b70d2796e3c60838c68204ab0e20301affedf92db71c19bee95e0c43e2542a23f24a7878707f81fc6afe19c0560510cef25303079d70e087dc1c006035ffe068febeb0719d4c0c03e054263b71c1fe07f1abf867015814433bcb97ceb87043ee0e00301afff0346b5f5838cea60601f02a1256b8e0ff03f8d5fc3380fc08e193e5c1e75c3961f707001d0d7ff77a3faffc19e7530300f815092b5e218ce0de05e351c159f9825868fbca2e416a058c56b6bffc393c1af5b73f2fd0774be597a6ad170e8e8e0fe07e34207a126716d3c34e13744a135ff638b6121e097e17425743841eaf55c9d1d383fc0fe36103e8564c1610b6b20d542ae45c8d2ff5c9b1c5904abc197e2ba195d08481d50ac1307f03f1a8e0ac5a7a09e14c4ddec18320680ba34bfdfd36f25e14ec53e590d92a109abab13a3ac33e09f357874c1a6d93013905f33c4d514db65fdb92245a60f3bd3c64ba00e061210c2b983f81f8d5f0f40746e6013c8b8b979d6257c190341b2fede4a429c0a7de9f1c87c9508a4fc8678279ab874834b64809905e629350a6b65fdb244143053bd38e5e83883f10b4783fc0fe36fe1ee07702405fc87e0bd12bfbcf0778f6fb65ff7e49c1770ffaded0a5cd4bd4252d7d69a5e5c62ac37c17cd8c12c1301307cd0cc24c316f6c56538997fe9eb88a3061ef9825c691a954221675c62a60fe07e351c158160161b9806708abe7c5c934565ffcdab18a60630ecf7b382b4721b2542424fc9df0e80d077e83f0938461a7b2e4dc2d8770e85b2ffdc5a07235fdae8529a96a1061fae0eb81ae363f37390ce0bb82861b3fbcc838e1d203ae0e7997ff5dae4e4c61b9d6a1f0f11bc5509c25cf07606c6bf851e04781c618c8bfadc32f9dbe0b8d8ff7e4c048f1b1c13fd2e663d4041564c4a0aebca2441f81f1a8c150a065c0788b5e42cc0b90c80a1162b5ffdba3ebfd2cbe03a82e55))) (WD 47 (WD 21 (WD 46 (WD 68 (WD 28 (nAl 0x19624260dc61d7ce1b23da2d8432786faf96c01e920cbe658b42af3419a6834906e496e3fac1c5597d6c9f8ea2e69556a) (nI3 0x19648130c718f7cc3c8ed05b119387f5e52c03bec0d7c960b451400c6005f606779b8ff60c5b2f5e4f8d511bfc2a)) (WD 35 (WD 50 (NT 0x280e2f26a78e9c704b8a0c57e83f08f92bd93689004da2dc776d87fde0f355fc732b846d3a840b0ece59ab3165b554950e2d71a5fc73c81e04cf82b8238e0ebfac5787103885981df35dfc9786354364eb9e8f6a8ab8171eaae6e2542bd7f170f2c99478a9c8270c4c0d75e92219a083b468a78f53ed5ff76057dc3120c6bd74e8ff8474ec5246a14abb9d1d3f0e6e4c242b1f418f85060d0d5edf17a81f50b300edfdadff2bc50e06ddd763f1f5078743b63fa950a35bee194c01c40d57fe48f8e0a82559e97962838207f9771f8efb7a0fb7840e7802838483583147de47f0647f1690e0ef23b5bfe71f148a40ca2b5df6f8eb8e14507060d786e3f3c8fea8070185c7c0af396420805dd0b85011b4ff22a19bc8b03625410b4f64b947475c5961cf02f835f8f3909c08e11b03fa7102ee062073975fb37feb53d979d1e147dd08e3e75425bb73d961dc74f609730ddf8ebbd05de108b003b8449c136e7c83756382480344e78191dd2b37fd68841fd77c79f850ee0a4f84901e906a01606181c82b8d1874620c7f87448c110e0fff87d76435d814c2047f82c7e06717b5aff06a903aa469ffa9ef4aa96bebb478de8a3fc0b1ff0fff1f54950dd57e62468bc179e0b1c8110c289e404f02e8847e40bd5edfcc0c724e3933ffe523e88727a70fdd8f13d1cf2c7fcd8c72a85ca1e6c704ffe28904066be1fc9c242c9e92ccb2a115572fa25) (WD 50 (WD 60 (NT 0x4a1d1d4c555439741050477f41fc29835a9601c71520fa2ca14c05f4149acff7e0cc7b47bfd7742967d9509293d68470c7d08f84b3004610fc313ca97076e2a5c359a22706460a5dacffaf447c4d1c58fd22304fe0a8df551f2fa859b7f5cd0be41f049b808b82458d2fc7a87d4195e7a60c703a9aafe7d8778143cf187bea5170d177d21e6bd4288ff3c3c6c2d766d02f90f0ce0d3b724e41a83ae0d70cc0c10e40af6affaf0d7c3eafcfcbf03d3be78d3471a18593875814382085fc87e093065ab4baa287ccd6fffc8ad4ffd5ae7d0e0a4e84340f9d2d5426d8b054fa09f0812020c24383a79cb6381c331a68b66ffa3e377a38c04c86a7e941830f575e5978f31d42ab5f6ab40b4d89063d7875bd05bc2c60d4a948cb5a2d551d276cbfb563ea02783b0e2ade7c7edd3038cfe01e91d42889762d0fc87c14c0ab8190dff19c59c5a08fb365fe8c78014137e3d7d5571d9df90f3aa109abb59aa6b0e833295e8257848f069b02ef5307a2dd81dd859343af3b37fd988dc1c96771d58cf4afae6e55334b9d0fbb2a16c27b3d623c69b50656e2fe43e06609dc12bbc3070c5c317666ffafca9e7a09ff1f72aee2acfbf8227421b57692d66633aaac84e6b16178e9fa09f845381c41de5dcefb0660822586f782f78643a1e0b335ff9b23c771e14fe9e8cb93cc1a8048d8605f0af7970ca4c1885c22f00a0cfa17c83e093013823c1ce34978d6504b128854fc15dd9bff3919ec94c3de85f533817d0a43d254268ff3c69a2996763e5f94efce89f044f159807613ea2abfd26f0831252612933d906572d6fed7f15497a27829f9d83f6a83124ce1ab3ec80abe3522fae3c69ab271f1dc157e82fc2e838a9101ab8b40771680ea706866bfdbdfa1aa473d7f591dfe3a3754255b73c69a64d7c740a7e81f8520d58b8370b5e0d786406dc53705cd57f4b56c79fd767e5d1754225afce96aa6a2d5680cba80a80902fc87c1241948cbc67169a1a81c0d97f631d1c158df8f5f6d68643e4a84427f54d459eb154570b1c34d242d0d04304d0297042918fa51c1471c8c32f66ffcbbf142a31eba7a19e80acb8a2b0919e4750a769dcadf16fc83f035c27707af9a97d362836286ec0d4a0a50644d5ffb545fe3e38f7eaddf8528f4aa84f12e78d35a4a7962437b8fa73e0456b85f1fbd0f1fbc20f3607089f0541b83542e37ea19f5f280fc7e91542e07085815f286d7fde8b13844f8b62bc7a67beae2d1e186f70341bd09f501f3b95511f67e62a9a29f8b1c879e7179e1f16431608ae007209140556b69e2c7804781478170a6b7fadba3811f8b523903152aab169efd0b965f3a58d9b6e0bbe437c0a881830440e0b67e66e3549c33703f666ffc1b58c704a54ddf1e53ecc18140f55b3cb427e85819f4065e1c18706053f40fc2130e9fe4f8d731781476cbfb18e8e09e9a7e7afb62f0cbf401c6c2825057aa682cf6b99b40a7e81f8520d55b792e2cd41b06e051d9bfedefb1aa8e79f9ebedda197e83fb1f9b205f90f824832b5385a7069c3d01bf0ce051dabfe86aa39ff1ebedad0cbf41fc4705a5f) (WD 28 JCk (WD 74 JN (nAF 0x4d0a7e827e16301f412a06cd28c03244a7e0ace3a8a0b40acc0afedc7fefcb4fcf77d9fa06aa3bc375aa)))) (NT 0x38b4b01b0e0e2c9bcdcf219e09cc02b78453e1ca7cb5a1c93433133f0cd57faaf0e2267cf4749e2ab782a7ead6b9af03526ea17ee3b61c1c59379b9e433c1398056f08a7c194f9eb43926866267e19aaff55e1d0acf9e8dfc2ab782a7eae18d781a93750bb71d8a996c39d46aed97f321f30469068f03035b1f0264133d033d0f68071a35ffe3bddf9a385d1e3e56d0360636d0a85809eb44ca9de16cb0a4f9027c094ce146be0a2e0fe75a490abf381239c12485a7ff8579aaebaf1af8a4fa32cc0c6be2c5e051af845e1a4efd436027a03a3a6f26557cbf90f829821864f2e5e390b501411766a3fb3a6eebfd1a39273f21f2541fc472aae0ca0ca39e81e112102327d9c0d829ad47ffd37573e34490df97a0e20fb756e39d40cb6a864c3b0733a3c868f024cc0ed505f980b867be0c838322ed4072c2ecdffdaa8c9d7926ee57d1e8e68d8bb5409f9b5604d9a5e5cd832a86cb9f3965187341a4425da90b5042800a412d01fd5e7a61f68ffb33bfca4dc7baa6e4ed51bf68a5206d4aae79a5b669e9d42d5c76da6d1c13fd28b8121a5fa231c8bc2a32fa41770f62f2a0188b1a1805759b5d935f1e053f40fc2130eab6f1683e0e87414813b66ffb7bec729fd62ead1b2e6d5401c6c2a248576d221))) (WD 35 (NT 0x280e2f1ccb3165b3c71947ae1ef9062787f2ec12c9c39fc3e0ae860ae12426009e0b330a44bd26b78aa828ba0583a058f3f99fff817841ff057a44f02667c6d029ad02d4398279a3a3a6464c6da72ba0cccce44e141be507838f05999ff114a6e5e39c13e25a8020583c2d0af8051a10cc04de771b4d95be5bf41f849c0710be3603bc551e20f01f0150786b3fff75fc684574694fc5420c3fac1633df8c850fc9500206880582bd7355f85a0612139830a8257fc68bc687e43e0a600e1a405563601f89f81803b81b830875d6d7fc88fc7afa77e29d1c87b1508c93e50f1a68c505b830a8d337f6bf2a076a09df7d036221dc0d5815b053a40e812fa219b0f3dcb983a050ce81d037e8540accffeef7ac1459b8a755b3794cd96b4ea162f7d62ae3887c3607054ba8a0931ccde819bc36086761a47ed5768619b1433e4a5445576b33ffc731eaecd72faa66fa58133bca33f2d5db500c1b0c0e415ea991905874ccee4370cd834f9b078e20a68d55b35ff546b81539e091dd1da1f7430036c5c0a84653e787866d417e43e0421220d7e5a814b2660560d02420f26b3fb182bf0fd1fd8e8effd8b1175542424fcda82fc87c0842441af9bf6bd40a593302b068121079359fd8c15f6fec5fab477fec588baaa12cb78c58648d0c02026f3c3b8b4f0684d07dcdceea72c44e030335fe91fb053934c21fede1c0662f1507b05d9e1284199fd0957c41d541594ee24e8e943dd614c42987679ddead0d0ffd4d3eb06f61ff7d53abe92fa052352a80415840410ae8c50941af35fde8d0ff8f4d02fc38fe9755b97c7f540186c1c1905771307113c035dfb470ab549a3cdbc85e09d074017fd3773510e403a42bfc34cd2ffbc9c841719f7716f56a305769c3c237e272d79896e3440aa10dbe0c6c7fc87e093065bb45828b161e2e46a3ffe56362d60551bfab5c173f11903d53811768717129a9f16a6f7e021f7e23b191817fabfbd10e8ae60d6fe1fdb53564e28adbf02bf4705cf01484131582bd31c6881d420b7c18d8ff90fc1260cb768b051618a052e2e46bffb8478d8b20ffd5ae0b9f88e81ebb60555c19419473d03c224207c741743381b053596fe9c7fab28a89e7da185afc3e84e21dd6684d5b24cba3e996fe778e7e2a074f8a5d1e5d8dc2e7e195d76fa51) (WD 80 (WD 29 (NT 0x168ec5687064304866a3c1b8be90e822786b3e616e36d420c4454db4bfcc69b48b8c5eabb8149a66172fe84e59f399d312ce3440aa115d0ff90fc1260cb768b05162c3c5c82b7da5fff9bac0aa37f56ba18df421a07aa8c3830a4c5f70e8bd045e15706cdda5f052f86d74739e2be7697fcff2567a67a4d45f5e74335fa138c3badaed82aae59e81e112103e3a0ba19c0d829a2cac9ff4e3fdb44f3ed0df97a0e20fba974b5ce85cecc5cd070af214b23afd05f843b0c477abcb6882d10c823a605a7b63fcb61a0cf5fd6478753d00903098a015c72abf065e0cbc7fc87e0a7043864fb211b7782ef0f80a101e8da7ff01a3cffd69e4c2172fe84b5ae17) (WD 29 (NT 0x63593333391f1a242c9035c1bb0ffc87f049c197231b9b5c890128b828b9794090066cd37f67e9fe857895e56b8b8c3ebaa1612b9e344859206b83761ff90fe093832e463736591d4251705170c583ca27a9a6ff77d3fd0ea12bcacb17187ac750b295d9999c8de4d1e1e24d79be43c148090443e59ee2ef9aa3d5b53fd88ad15c8fa1f0f2054ab8997e07f0fc49af37c878290120888cb2447cf24c1a8730fa6a7fe11e22ec5f532054fcbf03f87ef0726be1c80c83fc87c14c04c1148cbb331ab03d03d168349ffe24e5e447e87e1e60568643e4a80395860520aeef6aa63e2c440b38b2ff8fb6436c08a3c1110437d058ee7eda33617c61d94197fda7fe5a144d1a38ffcfdb432771c4409bee1361e6ca866c1eb1c9b2dd06e31b0679fadf0e1a22c68f4da9fe5c7a68ad3dbc35c96f09a3d15420587507561448b766ba04e805e9d72809d22c83c206435a7fe8bc73a254af338493a6173f01476111302bd85a64d1c158bf90f82980982291976661e21fa07a24407c140673fd48fd5fd4cc0aca8c5c87c950072b0c0a415d8a716a90e642d46822e2fa48748238039004d41a08d7aecd81b4102b3da8ff30d7511abcc5e94b9015ac0de1f7a1ef4a85bc2f9d312d4db1935f0e40641fe43e0a60864a5e97705dc54f0640d065bfa7c7f36b0251bf5a73f21f25423a4f27b1ba08550262a7171d3dfa09efc126c0e3e08c1ba3457ef050194570ff532dfe187938fa75dc648d810d47b9e9efe9c7c0b06f84a2b9e515ea1d323a14d05a112ce0601d8fea86f160f023717cf0ed7e835f850f000f04a723cff6b67829923ac7b3fff9e44ee262bd10181f70d6bfa41e069e579e2f9e3f9ea867c6eeb6bb632abe5fc87c14c10c94bc320eee0bb86a02822eccb7f4f464459db473feb4e7e43e4a84527eea5d2d73a19e161e50a48bec089122a6413024e7884f1873cb9ab1fc2191024da1fe27dae58f9eb3382278a69ab4f1d513ccb163cf163ea01a66161a82bb7d6464a6a7169625abe192fc74a7a094f0885e02582610a4cf2e5ff6a9ec1a4064bf0c7aed7ff84192c04d29f1a5bc54b03868497e792fea1a317bb994ce98a62c2c14a5ac82302b0a47ce0a26ce8f7823dc42e302c85f08c4dde3dfe9a643241a0b5b1fd876d255bd1ee0a7eb208f8ea6c59135a44d059f1b3139e71a4542a68b042b83d061cf3fa079fc2a5e006b825b64620bda83bc13461cc41b37fc6b877f656431726de79e7fa46b81b6e55fd8b220a6c8602fed50f587e9160a04502b4116b43a87414384ca001411f11adeec6f3d468b5a0d70d7ffe312d80f447a87a4140bea1ad1b5ab05cc2eee6994e2d2c4b57c325f8e94f4129e110bc04b04c21499e5cbfe953d82a7b0e90192fc31ebb5ffe1064b0034b79e94fa52c0e1a125f9e4bfa86dc1eee660f0f17271f8e742afe82fe13b068d4a603418b281af16441c107940ca335fcab58e0f8f2d7fae39fe3d1e2a85313eb938fc73a157f417f09d8346478f5d301a0c5940d78b220e083ca06519afe55ac713c78abfd71cff1e8f1542b80f76a2caa3e2850b7c85f04bc4c716e3b2481cbe7a9e3a603e8cdff241efa9960f58fbe083fdf16e07b8542889705a4e5b8d55661c7a428d28b9e3026d4151cba08e5c15a709d1a06dd39f249df0be1ee8c0c0001a28967ffcf115ba4a2ab7f851cbd6e8dd59e2172483e78d50e8bbe872e14807fc0f29ada1368170f5bf026dc1925cc03b6677fc92b34c52c64a4f087f9b75649b92a84fc0e53) (NT 0x164cccde3448750c3761ff90fe093832ea518145c59814109161f281980da1a6ff3fd3fd0f012bcaf017187f0542a00ff1a243a861bb0ffc87f049c1973ff04a3028b8b6028223940d80700d37fb1e9fe857895e57e0b8c3fe2a15007f8d121d430dd87fe43f824e0cb9fe02518145c59814109161f2856869bfcff4ff43304af2bc05c61fc150a803f3ad2f326be6fc87c14c04c1155df9be1fb349ffe1fe056d15b5fea66056864e83aa5eef569e4b15359547c51c16f90be08e8322aed705974c407a666ffc3373d96bf8b19af7d5a343add08997cc3bd66c13b8015dde5907eccdff4f65fc1bb2fe16efd771c67f0e836caedc6b862bb165424867628011c9f3c87759a1341bbce9eab07d353fe2c341b320b1841fcde197401c8c1c1b85778a17))) (WD 28 JCX (WD 94 JC3 JCx)))))) (WD 28 (nBu 0x60df02f8d8c0967d301382dc1b1f2f21f40628b2428c06203a03865b8febfdf38137e325cd376a) (nBE 0x660f0e070e04162f8e05067dbe037e08a0e1c77e52918e67d0c822cde0ed614cfa1d2ddb8ff10fbf7e0541f1b906b5aea))) (WD 46 (WD 34 (NT 0x110c474753090b482c48618306f0fc1e0ef3c3c5b908b7041a6055f38f88ec4e387f71814e5edd7f460e0dbf858b74aaf9c7ee32b26bc929c740398c2835857654be5fc87c14c09dc0218d3f95e2e00d260a4c94982cb0d26de7ffa53b8e8745261bfc993a12edbb2323ed943c7d23e34885a4c5d6045057fd07fc28207d875fe5a9d5401d9b6dbfc6e7bff2fb3aff8fac0f3742569f05a73468a9411e1d31dfa0fc11e15f1d7ca6dd521d36d3fde3dfc74c1beedf24f7420587a65ac3f1abc5214fa07c1e0a38ac097ee85605fb6dfd493c29f9638ecaff273a00c361410c2b978e6136325aed05d82350a860034649843fe9ed7ff639afc3d772d0c70dab5f24a1d009030889815d69e8d06557c5485f90f849702a1b7fb081631766cbfcd8f01ff4b2e3ababfe4c9d0794beb8c39eb1b05d8005713e99763b66affce1db714bb1c46bd870caede49ce80499840410af3c5875eb2982c60508327fe9931e99affed1c5326093f15135c616197d1e498741fe978745c66ae82e160d7281c41c43c0f22b6d5ff64fcd55ebcbae113f00a26120f42bcc241b3d914c584a275706978794c84a6090b0012820c02a662d2ff2cb60d4060d3c2541e0b96c3637b79fe535212811849a83c39039297834c59697aa1c453b2323ed943c7d354f85f282daa7c33c6cf65fab9384d166affe5be43fc841729540201630250aef76596873a1abb4bf921f208d01a381811f03e99e033c15f08aa0db6feb1414766fcab8f2ff3c9811f02a851adeb5522426020a095cf873d87e7c873e097702cd87fec5b27e9c840e420f2d0a7581ea01b266d3ffa225b00bcfa566c39d657cfe4b263d9354370a79cb0a8ae16563c5af905f043a0c448c976d67a6b21d4cd57f92032a14745d2836b1ebeac8cbfb726487c92a13eb79c37e0dfb976cd7fdd3017c6b039ee173804018585015e7858162d9c6fc88b00ebf10872541ad1eceed2f502f8087f89d2e077e82e6ed77f526ea6e32df043fb7089e01c88201e857a032abe5fc87c14c10c327972f7a48fb07203235ffddc74704c37eb4e57fc990f92a109abd0ebaca425206cf5ba4d40f48374d47fd19efb0e206ebb53af17089f808330787e15e98d9ecad58f2d7d05f08ec20b08e03b02f8e9c306ccb536bffc99ad67afda2eaab927018f96715091a1ce0740441138c2980fcff4cf5569e8d4501344142f90e0a020193ed018c5c1656bffbabf5a4ab64cbd06131ebaa84438214917d8745d045c2ac1b2ed2f052f0cb905e914e715f36abfacf0a2f5e65e7f266be84acefb02688285f21c14041e3a0ba1a0318b82cac9ff4c27ffd692ad932f40146c241e857107385cc81a08d2d4899743b4cb7f9dd4900e606b30a5d87b179fc4010570f0f82bc9a30545f90f0480c9de107086a0768ba6affaf150ffab52e8c997d06e75d3b0e89c28260bf8828e9026742d8f2163c11810651419ff7b3643a1f2d77fb4a7ec7ab5165e1b72546be806ad8485c0ae574d9e69c0cbc8256560be3c1e010d610d8531da0ae62ce374f86c24ba2e0555e0b600d171b9fb3b16e380afcc7af05faa4b81613abb300af80e624b0de15c4f710d182434393161680ed86e0f7352b60a485408d2c3cec5818a0b9b2001a057a1b9fab6712eafa9dcf5cabf2c27701cef2d6c546acde5f) (WD 68 (NT 0x1e0e0f0f3c1af02bd7cf013c45f4788589066c0b7e0b7e3d106740c80794dbff26045859e3d7f6679955c797d1c4a85501f035fc81211232d306b16a0a86c42c4ee1a8281b9b8fd197cf5f990557b1e5c580abe0188a2e2585739a99cf829f91e2ae02e0a7c09f24e02fc0f0377371ffc2fc75fb7f2ef0e4e100641501065951302b9db51804484357825f9e5ae0ae1a6c29b1802ce0afc2f878f6e3ffc5fcf5fed0f7bcb97b4f02af808328b0aa15cd9f89c1979025677078021ac10d8498ed02b9859c674f85612568b82aae02d801a2e6e7eb3b1371cf82f6a63e24970584ca766a80d02ca8d015d978a5060080876b20b45768eb830c60f37a48f82ad6017220afd8ad1241677428f8373f51de251de7dcf350c7c616382fdc547c540731658700ae0d) (WD 60 (WD 49 (WD 28 (nCY 0x50e4998ba11711be09a06767101ac7c405320ce0d2371fdbe2b63e92adf15b47ab8) (jI 787991 0x70de85e12608e1941c4a82c960c61ee0ee1aa28e0c618edcff1c57cfbd53c31e548d4aa)) (WD 28 (NT 0x524c555e0f1a48bec39fe81fe14e0d7768b828b8aaf8a658adfb43fd51454314b1630f3febbd1c6fc0939dc78d245f61cff40ff0a706bb56fc545c145c32c0a5e1b7e0d16d27f975150d11879ff5de8e37e04d85ee3440b5115d0ff90fc1260cb768b05162abc5c82b7daafeaf14516af3ff56ba38df022207aa7f2ff69871a2075086e87fc87e093065af5c3c80d160a2c5458b9056fb59fdf2efead7471be04440eb4880481506a585a1231d02ba0815c112409967830841bc14fcd44c0a22a32417eb2ddff82762a0573d0beaacb3c5210e0a0b38602cf035eaf98aa565a0417263b06eb1d574157086b010420f6b282b286728e8bb5bfdb714c32f1eabd28120e3baf801226151582bc2aa8ec89845301ba9ea9fcd032daed8e13e81f089840fc760bb0df0e6c596c9ff4f8c1054168cf3e7af743c32f800e061210c2bbf56d21b) (WD 29 (NT 0x29262a9a2eb8d160167c9161287d7e435f822e60cf58153ee6de81b7a2e9b1adfed178a6545aa5e7ebf1e4fcdbd7430940a9f1aa7d50c4ffea9a0bfda67aab4880481506a585a1231d02ba0815c112409967830841bc14fcd44c0a22a32417eb2ddff82762a0573d0beaacb3c5210e0a0b37e02cf435eaf98aa565a0417263b06eb1d574157086b010420f6b282b286728e8bb5bfdb714c32f1eabd28120e1bafa01226151582bc2aa8ec89845301ba9ea9a0d85450409aed83c2fd07e127083f9dc1ee1c01dbb2dfe7ce9452628a2e89efcfe6e8f8529a96a102c3bf580af0ef930c2fe43f04f897ddb4476fb5bff303b83785c4cffc7c9fd6ff4020cc20200578021d) (WD 29 (NT 0x262a9216a069e1e1d0fe43f053815781986ff97fa3100e21e8e3b441a086e704a377fff1ebf555e3b3d17986a87578278f3d50ac79d72c1964647db28787907476d317f43f12704b465e908f63a6505b35e0d807e0de355fabf7172fe78eace2ae9fc5cbc1e7c4ddcf2c5e9a23cb6be3def42f7845d4330209933f27c6d249b0219740da483fadadffcdd11ba08c036f7d6c0dfd5209933cc9d4306dfbc1dc4594e8131b1256e60bd518ed94e8365385ca200a74171301bef7aa0120bdd075cc7693fbdefa3162f0b653d253a04e26df7aa30efbc6df7aa1d36bab34172c8f0406155f415f086d0c41d683259504f11683079f693fee68b8e99a06abf5906fe27e00a03098aa15c16d45c21871383098d4f87d390d3824580098228916a7b6ba045a0f8e264e68ffc0f9a99e8d3c7e9d1bc8284c0a8c9f1c6b507b5150c98dcd0be41f03384dc0e3cf4bc77817f92d876c2bbda3ffcf36f03d9f7d1f2476fa778d487a4a84a5afde2c35812ae2d6df1f5390d4e09c4800d622cf8b573e3c002c0d039961e4ef6affd87037a47d6b1fa9d1ea2a286b2aacc9aae47ab9543655f485a81a7878d5252c7d01f084c14b00a46bfc4cc7611d8417d0d85abfe8b08f9e9eaa58ea68ba06243a5f80200c2a290575cb0659191f6ca1e1e24d185a09691d3f04f8950631fb023fc48b0c2c33d21a808c6b3f4fc53e3afad3ef4558d9a4bafc6202af8abb3c4090c4ef169821858284108002fc7ca5c6bca0e89adff051124bf1609f2557f2c6f0446cef9416cf1b4153eae4e13459abff96e4e98a105ca55008058c0942bbddaa483682a2b9c008c0bb45f9d45c14588a8800ba105aec5823f8a229e21ba13c610eb11d216d3f56af516f773902f577cd2c4378ab2c40abe02c0a3037857a83682a8b428bf4117e14c41bf40abc7d31e3f40574482d532cf4e2989daafecaf07123f7e3d17e78dcdfec9fa0694c439a8b298d431e6746462d70f52ccb09e8309e135706aec1c771b63f9aa1ac25742a5ba0f55a1ce3357fe47706818f596cf613ebaee4c558150d4bb1e3ec7aa1af63d72d40d104704197b507b422c1c0d383dc0d04dac8ff6d625b4e3d628b9a6b7f29aca46cbe403ded3ee465a70cee38a3e0ebe5a3e7a3e055f1ab5fc11ae5a81a823820cbda83da1160e069c1ee06826d647fb6b12da71eb145cd35bf94d652365e5a0bded3ee465a70cee3891fe1d7cb47cf47c0abe35ebf822b5036c2a2b9955165be41f044831489876c77a661c76cd57fc00e20e978248f5be7be3d81b65a1c07e0a84a0ef01678fd6be2406357ff9709ef7f81c541bd6e7a39693c60b3942720924473065bb07bf4a69f626b7f68f84aaa92779546af9c9f0cddf34173e0312a222a05780255) (NT 0x14c90b50b614b2326d8e61e31b255fc7be3b97c1cbc376150f9d0bc11fcddbdf0e83c34e6bbf917eb97bd43e71021a1fcef9a60af3702af80b428b0cc15e50f0f2668d168833c3a63a7f04fc4ac18e3f7023f940587cd30d482f8d77e9fc6bf5a7ef46ac7669975fc4a0157c5631f33468b4419e1d31d3f827e2560c71fb975fdca02c3e6986a417c6bbf4fef5f953f7a3563b34cbafe2500abe2b9bf99a1a28703241a98f3e84f84560a38eef2e1bafad7ffe2767cf23551e553050ba105bf82d89eb105c2ef1ce471d7fe7693e0d27864e13dde7677c11fc8cdc6c357fc74e3b5bfb6dfd693de7bbceb710bddf98d9a4a7bc8c055f01a95161c42bd5541e85fe83fc158267837578f2740da374062a2ce5aaff47056efbfcfd95678a5f852fd08b37d6a16a4429ae64647a17f20fe0937806e076c379f8c900e9899326de05b8d57fe70bce7dfc7df93430a6e0db7a326352c7922a15963ca1e1e41d6ba7427e40fc12ff03fc0ef86ebf19701431376051c89b818c355fd0b8aabdf3f1ebe67fc1b7f46ec5cb912e542bac705ae85f907e08ef81bc092f1a8fc6a80db13cc0a11adcd6ff2ae298f7df8fbe4c808bbc1a5f44ab9a947aa542adefbc7c3928503162e04382d990b30cb20e7782c1e55cea9607db349ff686a5f0d01c366aecd0ae3a1306bb333188240debd6340a702703347ff71b47589393a40040b8705c15e12c215a1738c211e10ff0b8383839abfef1af73eabd4f3e0b5f00a250f0cc2bd8545010c99e78f26150fd043f115fc04f0cb5f7ab9157028ced57f920ace04ac3c07ae87e79afaaafe3cf9faf0324364950bb71eb861cf16e5c0d82ec002b89f4cbb1db357fe707c186e08a5dcedbabd870cf9ce83f7df9388df90f81d829704aef0c1c3170c5d9abfebe1840af8282efc7fcacb8ab43274213579e1c32d78db00d1b5087f8c0dc0dcd5ffcc11814878256d56c76df1ba00c06110f82bf9388c7a417f90fe127812eed8f058f0f207de6abf8c0b2b83544aaeaff1ed9ab3c2af424c08c1a3150a427c8e1cb5f00d0a9806c6d73dd6c68775a8ff745ea1bab62ab4c76ef94e80381844400ae37))))) (WD 28 (NT _hr) (WD 30 (NT (MH _hr 247 0x2c362f16993be6bf41f849c035d636c2d71cc0bf15bb27fd7b7e2e90b857f4b40515ea9ca2f60734185d8360e93bd5b3fdf74121bf09ec7ab1561d42dd9b574c27ef8b74abc722ca718c633964ff80f8576777b6a8e5cb5a0122109cda6d99ecbb0cc055e0001b0adc9e79aaebe6d5ba90bef19e94dfbf8327f606836abf73cde390122f6ca2440b8b85d9d3bb76c345a42074153d7a29bb82c88492a3b4861b99751db22e2a08f3df7369d6391158717c10ba29f7a63bf24c4fc5b5ca926445ad3eb67d663213e076b01a0d8d2758e0065ee51d4240f001061c17a00a89a7a8e5952fa8ee087854b93468694cc1cefbfa5819fc39cd67000dd70a3207b18612ab9662dfcd6ccaf7e9bad55597bc093b3832d795348690330f90e6b7f30c0a7273bd17e7339d2772fac91047eee353da67ecfba34671aac60930f05454e0d1498695eb6d4ca57dedf61552643aa1aeffbdff48a994e9a4bf819a2565fe2fa83ae286d3240d5ea60d3972d60f8fd7e319c755cd40afb43b6c5f950e8f3d4115f444337db61c30a4167b2f399b61757a19ae8544ee5a85f7603e2ab5d536255411dec186ab3ee090b62cead5c38a4575ccfafb7ccea7c7f0f5e1dbc7e478e9c2bd2bb92537af1c5a86e9f030be757e2e374d98b0729ec03e3f5094b33b19576b4af2dcbf78dfc7709065820d528594bac39a1ff4d99066f31f44e4ded5533ce9be2939aaddf96ac1efc60fe927514c735d8ff6e4cdd5200c63c654f30d0ef787e38fed88dd901dcdf4ec4b744ffa8a6d7b1dad26d0592375607d7f044cf50cde89911bcefb9c3c8bc72d420641b9daa922305decf71b0f847349cda9ba9ca13e04560635f584efc8bcc34b295bfa170023efee9037a4bd9312aabc5671c0add9ff5cf863c54fd7a3934c4759afc0ebc9c52961eeabfa895184c33f544096d19d03c626e36417494876217a3c3f221e23cabb7b3733b6781b05f7ced7e4e0fce4c8be37d7de50236bc8c5d168793167d010c3cd937cec54383131b7fc89418bdb29bb5121f23168c2c542c3491f2982d31a0a31ed6600a0965eda5cad351dbff23a5608780d00d9d20a2202a4d5250f5558801d89b1f4d056dabb263e03761495c71d1410a961517cc5666b8038c16884d45854b1ef059c74547be0243d8f9e28dc8f2da38ab44b5c99898da4af7653bcc2d2895d6ee1d2a6e57267a6be8f1a35c105740fc48f030140ad13bf0b1d455ef914a26f39af8eca20f294e0f18c65fa7b5a8706536b639bbdd7cb4be949e469afe82784fdd85bfc724b3acb35ad8e73d7a2d90e9a2781517b00eb95b259de1fae4450d654152e2806d389e60f6a60976b59d98d552785de533efd79083d69611042347272167e4b001 20 0x30000200000000403)) (WD 30 (jI 1074457 0xb6ce157f05f89d0d1478e934da8bec18c395865632039c3ac17039cdc7f572afdf1fdc6ba3cfc78d4055f) (WD 35 (WD 36 (WD 29 (NT 0xb4646424d79be43c14804e13814f4a72708e016a2a1a5ff1ebf47a15383e553972fa0f8efc5124d79be43c14804e13814f4a72708e016a2a5697fc7afd1e854e0f955172fa0f8efcc44d6296271c3d3525141414c340c3041b107d0583083fd922a2ed47fc3dbab41408d30eb3ed560cb60fa1377bad449a063354d06ba22b9d6e215) (WD 29 (NT 0x6464cea08bb393550871d66e0541846c41d9f5921ca7a65ad9bfea0e5a43c6d0cbc8253f5dc62a8305b1abb3c237e2670f265605ee312e697fc2588f70cbbb85baae05c11bf00a060d0c02bd9143c86b85a48240e80a6f08bb8378f32d6d2ff4ded97d46248655c10a68a51fe9153782bbd337e0fa308df80a2b0a8ba15db69b0c71b3742e11c319f1fbc1313f6677f3016fce194df8b73d1e74273a6f61616b01796c02af8072a8b8a215e9847592f02e2c34ff7b66f092a38d7febca6ee5de8e6d4fa6542552cca81b7c0309454440ae7a6bac3284701b42da834231292ff1b498b45fdad8a56c766da094b39e7a802818483b0aec997c7085f90f82789b8b4bc671e9367ff96d97a826f97e8eb6da8c1b99721f254214dfe0123398498b003753cf0d129343826178297d02f8c2f0cef8e898b83605e2294dabfe9f3dc6a97eb2fa7a07411bf01046131342bc51a08bb3916660da2ae55415f1697c4eff0697fc7c7e431f812d4621ce307187e61a80a4707ce0499b33ffed1a122c63af635f1fa3ce3a3b9c74cb70312e1d2f8539c7b0e2e7c40773240a116d67f23bee0ad5089d80181830250ae71a7c597f1df907e06b84ee05afd35c7c013ac3d3337fe9a947e1840656cf7e8e6f8e77d3aa0ca87ae1481ec2c707368ab4c3557c3506a3fd0f853013c4f053df2f94f7c49a86535ffbfb51dff023faa953c3f4ea6c83475c80abe01caa322c8573d22d) (NT 0x32325a584b64ef1af907c12601de16e0f1f2e06d50629aafff16791afa3be8aef05be98a077609e1ff0210fc150a007f298a818e09b496da0d846929c6796d961125b39fdba6924235b8d16db34f3cfa83b84f354c3e3f26b46b45e08b84d08a70d2196e107eafb3ffdeca1e98bfa8b823ff72129ca53cd5f0c2eb501acdac0abe024ca2c2f85710e83605a90502809c0983d62c55a339fdbc72c5a0ba4551d0170ae4e868ba0fa1f88783512e90a0602e05836f1a69ffa2cf1ea8b08d47d83c2f26a832965d0051b0a88415c5874c5a9cd77a0ef13f02d834fcad0b747a9dacfe996410ff85dd1c641fc2ee4dc60d1cb687b4a84f76f788cfff0c879c311b014609dffc98be3f42fc87c089e20de1b1f2c85b6a7ecd37fa5476dddd0dfa3624737d371c171c190725d192a14393d6365255b96f41e0cc4d838e0cfeb2f69aafdfc7aa34b3b1b7b7d1e2cedf3750b3846f8072a8988e15f28a1d46b5968e8238560d55a3929a7919ffe9aad874b8d1e39f1ec9a982a25c0101a0a845b5e8cfff158e3f1b014608f1f13502a2dc8381909a071e763d8d57f6e1d50d2c6e6f83b91dba69416611bf0f60bc6162a6c58e4e6180b935a6185f8ee8e83a388e8e3a2fc617e09adb25fe1bddb51fdd1cdad375d1e39e805d1d92ff048fcb36e3c2fea1978bad449a06f2dd5b8c51a0a4ac93460a81a20d11fc8782900622d180b71e40e8d67f9638036ebfa390a6568e82a00c46161202b919355fbc6a702838a8030b4383215e5879a0629483120a382be3bfa0fe11f92bf1a4b6be185b61fd903c72590d7f8c55b5f3524f49a80401854530aec4b51247938607d8bfe43f829e052f8053c6bff7dd16083ef365fd8792514dfe8ee814be3a9f46e8d96e84ec0fe1c78b960618b81d081c23e0547047a9662f10fde2779afff7c4a00ea38b7d1a7a0a8e29f26d29acc7b3542b00f9c8b3306d15728f8b1a1d478bbc39c740e3859c04b04bd5c2325c055427799fff854a531cd49e71e32a22cb037c995137a03aad85ae0e634f165f8ef907c0d613b02d7d358f944ea1e9337fe9528f863832b4f7d1cde39de9ea34a064bec278ff368ab4cb62c7e25a7c3ff8109054bf412fc2528344ab8273c8827fe0c866bffc7f8aa563c987a5fc7ff0f1327ff1b1406896c2f5973d23f))) (WD 74 (jI 931348 0x336429fa07e10f925f1c02dec998641e030daffa72cfcf5fbd2c13705fc797462a) (nAr 0x33610bf21f04f13747217203006de0b78e6074371fe1cbf8f5fc4c0721e5d192a))) (WD 35 (WD 79 (NT 0x5a38598622688570b11de83c1084d0447b6f30210502a9a8fef5622c4f7cad14afb7c0f28bb71629610e266c858230623efb765e68ba174d2ffbeae85f03836c7a36ccfdbc0e60bad449a08cb54e06ba22b7d6e213) (WD 88 (NT 0x65311d1d2e5838eb20d2867e3d7a15e12b931f18f83de4bf1e003df337fe7999e9ebc20fefe5ae9e3f5097a1ea1b98e01b861678e62f8289386b3f8eac7a0ac7827ab84d0f8268782ffb9e39de639d92d11b35fce1f665641d4b37d58f95a1f15a1f5c73b1dcef041ce3c1cea80701864860ae2e2cd87ce063836fc743d043c2a200d8847cb57e3d42c3037a1fbd66ffcd33b28f24fa1f49b2ea896ac7ab542c00f7131c4e8ea6a6189b042c23ff8fb37ff674714ad276f2ce80101830250ae9d8d720e05784dc1d038f312700e8d47ff28c0310323dcdb925b8ade16741e1df8e358c4d92c55b96f41e0cc4d838e0cfef4e42d4d3ff8e34b8901883c35edf4f6faa811be01caa2622857a658e79abf5fe87e0d6141c2481ffed1506344d7feff6f47fedee4c1ca9aa835c0075f010651312c2bd4456316b905c0ade14ce0d2052bcd250f116a1acfe958ec683bc8efa8fb8d5d2cce294eaa9e5933d09e11e368ad8b720e04bc2370740b1e6e4f8190b51fe151806e0447b9b3924dc537859d07e53cdc7134d6d451105bfd0bfc116c276c13b41c0f3668f61c92e1a7ff818729a6d492ed8a91caed8aedab91046fc592af18599bff322307a718185413bff30c4d92c393be35f907e06784de071f3d678c78f6e1d59a8ff8ea26c29703cc6bf37dc7b7eac716b07ac5427097a0e468182aa28a290fcf21cf04e7135b1735f19cc58381e383cd4d87f603052e15923f9e6c3a95014b9a8f9aaa16027a66a20e401b3b3cfa13e0d784e1c23a08bf72677facdfec17337df460e88acfc2c26cf812fdc394ed55621701dc383cf8c1cdc69c60965be83e097e237c3b82c7bdb033fb63c66a3f8063f8ad9efb673a4df29bf76c737c231e30157c53e5f1a589b259cadf16fc83f033c26f038f9ee3c6fc7b70e8bb51ffc5465858e0798d7e6fb8f6fd5ee2dc0f70a84e12f4c38738d8f2d7d05f09e0ce475ed5f0460dbc7d01b1acff7e38c2bf9ebf5bcab797a1fa542393fa88ac62d720b815bc299c1a40a566ccf2a4a7a86b3fa563b1a0ef23bea2b40771aba599c529d553c999fc14c7fc6d3aa2fd7fa1f825fc46fc237c2c7de2dc11fe33f71c8fb51fc81894729e7fed9cf49bf29bfac60ee39bf0ac7ac055f01465181902bc6971237) (NT 0x6554311d1d34d3b5fc1f88c1b054fdf9c2f49c6f46cd7edf3e3f80ffdfbdbd6c5b574bf048df02af806228b89a15d2719afa0f8440d0287c60ff1a1388ac4b2cd7f4d9e1f9f7cfa5685a5709a078fea8028d8604a0aee244e7667072edc36c46213b08ebddc12fd0d3f255567ff35caf1c8727659f79dd4eca775996af3578157c040145c5a0af4969b59abe82f857604cf153872bd68eccc96abe3aa67bf4a79d21dfc3ed6d7cf236667854fd604d3837480abe2c737ac36113892e3821eb6983489740a2845ca024a1280b762beb59f940f8c6799512b4829fa8df9de50b28055f01005171682b9135808e2d3a09c26e04720eb2809224a01c88714512cfff30c910ef0679f4f4c75d51e8cb235007030b8a815d8a834e3b5fc1f89381c85e95efd2449d3443b1f4cdffecb1fbeefdf6cbaecda95aa4157c031145c4b0ae74754cf8e72cc5a11608684a609486b65b47ce8375e2acd0c6f66ff2f76939517f62cfd1554c55356bcbe53f400abe2c737c3bd66c16c0b41bfb7512c1352eb20b9b37ff6771c557162fdd85d95a8b98f62a105ab8817128f38efcecf86cf242f094f1bbfda4b9a4b1a276bef6b3f04c36d670c7585e553ef7df585e553f588613eeb43cd43c0abe02c0a2e340573a3a6464a05a8925938f9abf417e17600b022865fc7d8b3c1ae4bc41c26abfd63eb6bafe92c1964f102787fc0d03fb542881fda72ba15d1e468b8d33680bf21f04106d07f4b217f02471ca60981d4194d57f927f8f2fa7571f654d64a5d192a12567939cea08fb01f36677f06d81e0582bfd920072a0ef3fd0a08fb5d1e63a97171237))) (WD 29 (NT 0x168ec66226e74e5046596254bcbf21e0a4048225724f81ca8ba152da5fefed91824e6fa9902a852fa0f2c7b12e1d1c1888d8f0e16402c0d3822b7455d5d6ad6e54cdff299668bd35990ca1434702a6342d295bcaaebe0a9d3db89b166810f0c0c003243afa0be117928f2caaa6a2a50336d47fc15ca8356265455f09bfee8695b097a1db2c0e4cbc1c183c31d9e833c2358007214fa8d839382961d76da7f6586db3d9f481e3e1866dd84de8f5cb4dac123143855f417c21d0c46baf54c8105154d9bff5ecd38b2b2afd6470f1f420b7f73a13) (WD 29 (NT 0x164c8c8911e39fa6c62bffc1ffc451e3b745e3da74abacfaad8bc00cd097c4ddfeffefbff9ba8e5bf36cf09d2862ccf59e1f13fc40abe3275f6666caaf97f21f053007117172ec9c9af8210ac02a22c8d37f71a7e87e051c5395901f8b90f92a128b7e557cbf90f82980388b8b97350cb3935f1dc0554591a6feeb4fd09c0a38a72b202865c87c950965bccaaf97f21f053007117172e6fc59c9af8210fb0bf34dfe2e9fa16014714e57e07e2e43e4a84a2df205208ce079824b0f843c4874b1d6bb69c57bfebeca7169bf3d829fc3df97990b6c909c433b3efc22e78b8157c04814585c0aec4d92c6043ffa1f049e437871fd9aeb376497da6fd07b39b7e797d6773f24edf9dc198372e46c80abe020aa2c29857b4b8697fce180d00230438fad4491b1a461f8c1eb87df21be040c138f01bc34cf25c7d68fc147e3cf873734dfea782dde9df47ac05c78fbe467c5b8f0c006802a19537cc708663508d07f825161a20625f4bd91014d458b26ecd37ea8c14fe34fd42d479ee185459545d4bc1bb1d4583cf8b9cddb6e8a8fc11f0ce11be1dc163de4bb6f5cb35b249769bf1408fe6f95f3ef4e0109be537e7983782b9291e90157c5aeaf687935fcdfe43f829e03a82540658f97cda42fa8d5e15f07a405856a3fb2e0ca53fd4f50354ad2172c7cb542a80f98aa90e38db8a3065c8b820f62c19f8419f153b86bde8c8bfcc8bfaa3951c8b86a8dda8ffb4b86bc07b2af12f93e0cf82bfdefaf22e3c8bf0c8b9f22e055f1e51b89258b0f89e5b71d10e0886222b07384dc8adfe5444671756d0cc0469269ff4e33b0bc568de8860a7fce0eeaeda39b786dcfb702af8d48bd8a5ad0e74357697f243e411a034703023e07db3c0df08aa0da8fff3db58a0a3b37e55c7a1811f02a84d1aeb51268232d70873ac682e80010e9d4f6da6a7fc68731aba3a409d9f4384ef5e06995e7a3ab7d6e22b) (NT 0x191912242d95348d4c00d4ff177a3037bbd8575a5e34ef35f41f093013085a573de17125b693fbe3be0da0af3bf4a60970a47af507cf1dded04895a792c54d234c39eb1b05d8005713e99763b66a3fede2ce1db714bbec403d870cf9ce80499840410aedc67868bc5a09130eeb34268177ae49b07d07269ffa283167a9f721cdc2e7e01c8c1c1b0579033c9121589b15d8e6be28198e584e31371fc7d0f1f04e7b4510e6126901fff689760ac92ef9fda4d8febfcf5f1f6cfd94ec4ae188732a69a687061ed12c9e7c1d7c77ede2a2ebe8704bc46e11b0b1f7934f67e0cc5b1fd06bdb393cc84dca6f3e0f2c65f40abe01c6a2e260572e00e1c80a0ce0fac3064d9022e60b6f4e85bd388b7a60dbd00ce1fba915a4e44cfcd5cd9fffbe0f90bb166ea8ecb14190bb0f4e6056f4d348ad0522b4b93b0fc89aa217b3d02393d7e3b6058fe847f0a341c881973b1e4e3c2eb87480b1e06878b33dafffaec1bdeac7fad23c72e365d50ac31f30fc1ca10a298b7dc3d6642b3025d048500b4eed429ae79014178a913667fcf6ad88029f156b31f88938268e8535d88044fc62a1e9121672abf0e6e4d2c2b1f418f8d8e060fbbc42f6f922c2d8c3b7f1788d57f95e4c7f5d8fc784c763e9fc81e217b6e85618f644100bba174634dfd5150cde458193010237e1234f64a6d154b8d0e0adc060c0a9f05a98f7e42fc11d83235eafcb4721e8859833dfe616b530562a77ead1d2c73d851ade35))))))))))) (NT 0x88f07878b5125c1fe07f5f3809c0821b74788b1019a15c62d80ca03183b0dc7f1caafd99c0c60672aab1e5e8e2a84f03e309f81fd4b9512e8e682d82c6c65e1b0707c6e3d1e97f6d65e72f1002be01c892a210574853c09ea18714059e42851d00e8d8866607901307c4dc7d4d4eed5159d8ef5029501005941282b9b3f13813fe0acaf81657c23871d52fc07573a7de006f00901247e1197cfc29b3e54fbf0437f86bb8373ffc395367ed4fbf8bedc09b3f2de65501ed5951cc2ba7077c0df008c10b197c0153a8c079f36819138684551e094e05fa6ebed7d4a1daa3e2d3c0a1cad0a80a42ca8b015cd9e69c09ff06caf02caf0438715367e1a97c01d5ce4fbc006f00480921f846be7c19b3c59f7c0437f855dc1b9fbf0ec4fbe5cd9fca7db809b3f2af32a81072cb0f415d9c284c084c0254cc744089c6540440100a4440cc442638acac180c5428dc7e21e195af1d9619818e94885405816545d0ae13))) (NT 0xb854c488f1254e0637c2feef85e24c238ca1c5507258631ee1dc6a9470c631db9fc7adf51c77825fa4d48157c0301460510af7a0ce2609c4c17f03198dcf87a07a140f042c0a8d60be80dd59940c14de9e8ef065d60dd4dd7fa69aaa35568d61d03c1faa3617f034b4792288f1254e0637c2feef85e24c238ca1c5507258631ee1dc6a9470c631db9fc7adf51c73825fa4d48157c0301460510aec7a0ce9bc13a6f05e1c08220117a1be261eb27d0ac9f12b27c17bd03126ccac9c14efb3d287c198150624cdd7faf9555593d5ac9f17ded1b0e7f03aed72ba70c1be05f1b1812c5ce42704983dc0b1f3f21c990cf1ec83040c521b26e3fb9f7ce04df8d21a99d4270ff106f02f1b102517321304907b02c79f81f80ce44a06606021fcdc7f73df3026f8c9669cea1256795311c222c1e1e2ec1c5f0317c08bf17a3c6ee4f43727845ac0b44f06838144df999af0d4b8ba46152a28748cdc7f4a5f5b44f0f72782507c3405e99e30fe3c18781a1e150f787cc0d981660408b9a37d7a1ebc23805ce834c0a533fc233d619016c02a530d81b8fee76b73a1faf04a786935bf0f05be0f067813c6ae37ee87dc2240b9c16c0b1f3f818a34202801638711b8fee7adce1fdc1dc1f66e57826bb73c3c5d838be062f8117e2f478ddc9e86e4f08b581689e0d070289bf3335e1a971748c2a5450e919b8fe94beb689e1ee4f05a278680bd33c61fc7830f0343c2a1ef0f981b302cc08117346faf43d784700b9d069814a67f8467ac3202d8054a61b0371fdced6e743f5e0b9d0d26b7e1e0b7c1c8378178db8dfba1f709205ce0ec0b1f33e8651a203002c70c8adc7f73d6e70fee0b9c33bb64bf04e59f24483f03e34bcdb742dc29028e09182eecc992d0d42c87202420bb868adc7f47ad1c3b7051e34be0039185c540ae7088b07878bb0717c0c5f022fc5e8f1bb93d0dc9e116b02d13c1a0e05137e666bc352e2e91854a8a1d23371fd297d6d13c373fe0941f0d017a678c3f8f061e06878543de1f3036605981022e68df5e87af08e0173a0d30294cff08cf586405b00a94c3606e3fb9dadce87044129e1a4d6fc3c16f83c19e04f1ab8dfba1f708902e705b02c7cfe0628d080a0058e1c46e3fb9eb73870f07707d9b95e09aedcf0f1760e2f818be045f8bd1e37727a1b93c22d605a278341c0a26fcccd786a5c5d230a95143a466e3fa52fada2786e7fc1689e1a02f4cf187f1e0c3c0d0f0a87bc3e606cc0b302045cd1bebd0f5e11c02e741a605299fe119eb0c80b60152986c0dc7f73b5b9d0e0882e74349adf8782df0720de05e36e37ee87dc24817383b02c7ccfa1946880c00b1c322b71fdcf5b9c38782e70ceed92fc1396795d20fc0f8d2f36dd0b70a40a382460bbb3264b4350b21c809082ee1a2b71fd1eb470dbc1478d2f800e46171502b9c2183df81df81178b233826b16caf4195e130c1933c1867cf250f8607cb173307db0b3dd0fb66e3fa4bef6578299f8df434e9f50ccd1e0fc0f8d230545cba12e148337071e7e0ee0cacbd0600f00eb869adc7f77be5c16f8d2cd2da8039185c520ae37))))
  ⟨⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q14,⟨q15,q16⟩⟩,⟨⟨q17,q18⟩,⟨q19,q20⟩⟩⟩,⟨⟨q21,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,⟨q29,q30⟩⟩,⟨⟨q31,q32⟩,⟨q33,q34⟩⟩⟩,⟨⟨q35,⟨q36,q37⟩⟩,⟨⟨q38,q39⟩,⟨q40,q41⟩⟩⟩⟩,⟨⟨⟨q42,⟨q43,q44⟩⟩,⟨⟨q45,q46⟩,⟨q47,q48⟩⟩⟩,⟨⟨q49,⟨q50,q51⟩⟩,⟨⟨q52,q53⟩,⟨q54,q55⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q56,⟨q57,q58⟩⟩,⟨q61,⟨q62,q63⟩⟩⟩,⟨⟨q64,⟨q66,q67⟩⟩,⟨⟨q69,q70⟩,⟨q71,q73⟩⟩⟩⟩,⟨⟨⟨q74,⟨q78,K4⟩⟩,⟨⟨K5,Gcm⟩,⟨DEg,DEh⟩⟩⟩,⟨⟨CxY,⟨Cii,Cij⟩⟩,⟨⟨Cik,CxZ⟩,⟨Cxa,Cxb⟩⟩⟩⟩⟩,⟨⟨⟨⟨Cxc,⟨DEi,Cxd⟩⟩,⟨⟨Cxe,Cxf⟩,⟨Cxg,Cxh⟩⟩⟩,⟨⟨Cxi,⟨DaV,DZv⟩⟩,⟨⟨DZw,DEG⟩,⟨DEH,DEI⟩⟩⟩⟩,⟨⟨⟨DEJ,⟨DEK,DEL⟩⟩,⟨⟨DEM,DEN⟩,⟨DZy,Dz6⟩⟩⟩,⟨⟨Dz7,⟨Dz8,DZz⟩⟩,⟨⟨Dz9,EWj⟩,⟨EWk,D0A⟩⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 26000000 in
theorem Sgx (r:Cell .nq o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .nq k l s a d o i b yy P R H T v)
 (ZJ:ℤ) (AD2:0<=ZJ) (AFG:e=1→i=0->H=0->0<a->1<=ZJ)
 (BJu:(R-T)%16=0) (K2:(R-T)%32=0)
 (CdU:KI=0\/zd=0) (AJw:(KI-zd)%2=0/\ KI%2=0)
 (BhY:e=1→i=0->∀ j:ℤ,o=2*j→m<=a\/2*m<=h)
 (AZS:BnM d g KI P)
 (AfU:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)
 (Bjx:e=1→i=0→a=1->h=0→m<=1):
 0<=14*k-5*l-19*s+7*a+6*d+3*o-7*(a%2)+49*i+12*P-8*R+6*H+8*w:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have yk:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 have CyZ:=fun en iz=>BhY en iz d
 have OD:=CdV r pr
 simp only[ABY] at OD
 have Od:=CqM r pr
 have IiD:=M2v r pr ZJ AD2 AFG CdU AJw BJu AZS AfU Bjx
 by_contra! bd73
 have _m0 : (R+31*T) % 32 = 0 := by clear * - NA My LQ Oe ex eu na BJu K2 AJw; omega
 refine K6 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (SL:=(R-T-(R-T)%32)) (TC:=((R-T)%32)) (mc:=((m+1)/2)) (w:=w) (BqN:=((xr+uu)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r0
 .exact OB r0
 .exact OB r5
 .exact OB r5
 .exact OB r5
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OB NZ
 .clear * - ;omega
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OE r7 r6 OZ
 .exact OE r7 r6 OZ
 .exact OB Oo
 .exact OB UW
 .exact OB TS
 .exact OB Sj
 .exact OB Pr
 .exact OB XZ
 .exact OE Oo r6 r9
 .exact OC Oo r7
 .exact OB OZ
 .exact OB OZ
 .exact OC O6 r8
 .clear * - O6 r8 NG r9;omega
 .exact OC Ot r8
 .clear * - PN Pr Nu OP;omega
 .exact OC PN LQ
 .exact OB PN
 .exact OB OP
 .exact OB Qo
 .exact OE Rk r8 Oc
 .exact OC RC Oc
 .clear * - r0 Nu LQ r7 CyZ;omega
 .clear * - r9 VR r0 r5;omega
 .exact OB Vg
 .exact OB WK
 .exact OB yk
 .exact OB ex
 .exact OB eu
 .exact OB ey
 .exact OB ez
 .exact OE tx ty tz
 .exact OE tx ty tz
 .exact OE tx ty tz
 .exact OE tu tv tw
 .exact OE tu tv tw
 .exact OE tu tv tw
 .clear * - r0 Nu LQ PT Qo;split_ifs at PT <;> omega
 .clear * - r0 OZ PT UW;split_ifs at PT <;> omega
 .exact OB yr0
 .exact OB red
 .exact OC OI r8
 .clear * - NG r8 OI r9;omega
 .exact OB r3
 .exact OB r3
 .exact OB Sl
 .exact OB PZ
 .exact OB AZS
 .exact OE Rb r7 r8
 .exact OB nonzero
 .exact OB Od
 .exact OB IiD
 .exact OB OD
 .exact OB nb
 .exact OB nb
 .exact OB nd
 .exact OB bd73
 .exact OB _m0
 .exact OB _m0
 .clear * -;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB AJw
 .exact K3 _ _ _ rfl
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB NA
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB NA
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB _m0
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB AJw
 .exact K3 _ _ _ rfl
 .exact K3 _ _ _ rfl
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB Oe
 .clear * -;omega
 .exact K3 _ _ _ rfl
 .exact K3 _ _ _ rfl
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .clear * - NA My LQ Oe ex eu na BJu K2 AJw;omega
 .exact OB NA
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60

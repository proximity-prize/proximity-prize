import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Helpers85
import ProximityPrize.SubmissionBinaryLower.ITree74
import ProximityPrize.SubmissionBinaryLower.PriceMix74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkDH:=rows85 42 0x1a38abdfc004499cc7f0016acce01c0041c085380020e042a9c00c52d4c7f0056b40a3380153c4a9ff0079ee6447c016ce77f3f00a5ac875fc02acaf9d7f0089eeb549c039555a17f01303efe0fc0981f7f07f056000723fc00008ef59b000039ae35c0000c170ee000020078400000bcb5370000575089c00017e536d000077865dc000150024f00004e5cabc00018fc4c700006ee2a280001adefb4000072fc12c000123dc3900007326ee40003a4103e0000a172d2c00038bed8d0000acbc1f400026f5c0300008f8e2d40003c405e10000e8c268400036edd2d0000ef8bd1400023647c500008ab407400000b893d00014e0ecbc000565e0fb0001067364c00063f131f0001bb8a8ac00047c1c12000136756640005595f3a00014f789680004deda77000108e98a8000d3c757700025789eb0000ce6fa6200000631e2c000fc4cb74000312b9e7c0009e8327a000278f934800001ec34f0000042141c000e02eefd0003d6a7cb4000a70c5f500027aa366c001811d506000454f9e0800140c005100047375dd400139a675f00053de25ac000020544b00000bc78fc00002e24f7000807cd700003071ad4b000b024ee6c00278f934b000a72fef800020970933000e2f6993c00252992ff001153e782c00503001470011cdd775c00004ff4270000162d53800454f78c400001452a9c00a72fef83003a309a1fc0000d535bf00003b2389c0000c9d46f000037be5c40000e2730f0040fad73dc016233b78f00454f78c4c00019e401b00006d82f10000153bf5700004ff427c000162d53b00007e983d800019c844b00a70c5f5fc0001adfc4b00005af0d8c0001b8828500000667e700003c411190000c087ab000038f917d0000b6e7f9c0003f76bd7000106cd0fc00061170680001630bf3c00074aefe0000149b6da40007a638230001fa60f6c0007b4e8bd0001ef9658c00054657e70001321435c0005ff534900011b23e2c0007a945f10001693927400052987910002ac73b6c000bc5503d000263c10c40008d7ab60000237eab4c000ad55f8700026c1576c000e3e45f700025fb653c000f4ff9a300023647c5c000cc774290002acaf9d4000ad0a78f0002197b5ec000f7c96b50002f990e1c00005eb10c00001c4e61c000050459600040c68bcc00127369c300076113d2c001e0901db000592aa1dc00127b97ab0005595f3ac00185a444d0006735ede40012043a63000686061640000b2c69900003b9100c0000f0d0c400002822cb4003589599600085bff2cc00237687f100093dcbd5c0022d60903000c2d222bc0030332363000a6c462940035ba1abf000ad43b7bc0023b2ca970013cd813c400446b67db00158001c8c00807305a10000bf29b6c00028894c50000cd3c39c000216162c00010d14b4c0005982101000164aa8740005c6a2800001360abb400070f32ad00001893f6c000064ea37000012deebc0008b30d4f0002614ed140008c4dc210002faf07fc0446b67dbf0000397e0940000ce4225000035bf894000094a64b02b000391fc0010cb5d110006169115c00017d783f000003d869c0000084283000096aa694000264286b0000a9d64bc0004bce28c000216ffcb000092a34630003eb6226c000a139e3d00030b488980000333f3900005eb10cc0001a5b925000046aed9400172edb5c0005c7ae8e400006a9adf00001d91c4c00004cded60000c7d8a3800025a6639000039a721000403982d000013bc0274000175632c0002017c6b00010cbdaf700009b055d80002a32bf3000022f63a40006a19f9d00012fdb29c00042c2c59000076c60ac000aa91ea70002c9550ec00084b02bd00029ef12d40002936db40000d6f7da40000a801270006ee58e0400000c63c500006f5a43c00018cbb7f000008f054400002fa733000005c49ec0008dd79480000c505a78000234bca70001427d38c0000d743c30002b50382c000a13e9c700024145c1400034d66280000050bb5c000136b01400017d783fc00044cfe20000120a2e080004427c0d000027fa13c0000b16a9d0000d6fe25c000e2f69930003a723d9c00002dfe6d00000a501b400007a6e7b0000fd307b4000ab511ea000038a0c6c00071f22fb00042dff96400003c8c8700009bdb4e8000003d8690000008428000007bc1490003361357000074e47b00000a80127c000106b2340000227ed24000744406400005bd2dcc002688e81600011f1c5ac0002a78953000006a9adc00001d91c400002a32bf00001ef9658000127b97a800012fdb290001c7d96740002c9550e
private def bkDI:=rows85 39 0x664725f6009b90de84011a7e769802670b08f006c1bc6de0099d97844031c1be550742936fff7870475fff2d17ff3ffc0002c11018000e1c2590001e6815e00035a1fac000dccd2480014ed38600026c2f2e000640e3fc000dc550980016a8d710003c411180005d2b5140013d8b9900021dcc290004523f10000ef2a2f8001f8a8200002bcd9320005ae006c000ba56a2c0021dcdc08007b0267d000a3176240010ee54940021fd42a8004db1169000a875e2e001c16db240043bf11b800015a75c001146f68200255d421000692b10d800011bb73000039161e00006008ac00473dfab000011e0a800002fa73200507b7a84009c2a2768012d2e313002ee1466000468cbc1c0096a7be18012d4b82b0029e833b6006d700e4c00bef4de3801662430d00268e53be0049841a6c0001608808025a2ffe7007c9ce45e00b34438bc010b3f0bf806e9218bd00ed4f713601277051fc00035d0f0806b49d1ff01277051fe0003a2acd4000780adb8000ef0cbb0001658d320003b9100c0006f5a438001c4364300023add3e00042cfc2c001802129800258557f0004ec98460009c3e9340017acf558002fca6db0004b55246000b546b8c0014e0ecb8002cc1080000a051ed2001462f9000023a851500041a9a22000edb774200190de8ec0020d9a1f8006117068000868a5a6877e237ffc0050cdfe68008bb24e10011e1a2fe0023818b9c005d6d8d800087f50ab001ccbb51a002b271f8c0045986a7800ab1cedb00131e0862002f1540f40003302f40017107d03003efc3a7c004706e01c00a04f01b8011e7c88f00206345e60049cda70c0004f1dbe8021159bd700479bd35600d6256658000c0a057800167e52700dfd69e8a01818f457c000be2c5c80017e536d000055a12e0000900d0400011e0a880002fa7330007461810000ad40e08001e2088c814e0ecbff00009e3b7c0017d92b74000210cc100069e3abb00106a688a002b0145ac006a8ffd78000d743c30028c5f2060067a0f5bc00bebc1ff800001c5f100006b43f400049dc144000deb487802398b76100049dc14600011deb340000154750005f5e42d000e1ff9e200026c2f2c0006c44d08000cc0bd10011a32f06002da6fb5c004852150000ab511ea00130a768a00050b969400968bff9801b06f1b70025a9c95e000fb1ea5000228ded0000480a00b0019ed7a6a0025a97054000dd25ec800f8c0baa003e302eaa000e99634401ba4862f00074eb5bd00096a7be001dcd64ffc0005e3335001ceabecf002b271f8e001e660bb40009b580a000008ddb900053b4e1a00050298f0000af19b000000e4587000018022a0000038be0000e2fb630007d8f529000cdf1394001412b68c002f7649d00056a07050000f015b6003d815a14005028f698000160880003b9ac9fe00032071fc0005f162e00008eb74f0001b8aa120028c5f20400502780d800475834600076dbba000007c096c0002ad09780074618110003bc32ee0001201a0c0047583468008f3e4470014f419da002fb9e8a40069e3abb80043b98530000569d72000bebc1fc00a56961480008433050017de9bc600dfd69e880186ce7af803031e8af28256d1ffe001148fc44001202802800ad40e0b0000ba0e260001ad0fd4000477acd8001c384b30012d4f7c2000207b0b400142e5a580000551d5000748207c000e2fb6340100f9ae000054a8e1b00052ee38c0014e0ecbc010c9b24a000b0e9c120004750a2c0047868bfc01095ea1c0000dd25ec00773593fe002faf07fc011e1a2ff8005f5e0ff
namespace C1092

def g : Lean.RArray Formula := (efE (l (y (b 10 (b 5 (b 2 jWme (b 3 jWAG (b 4 jWj jWEw))) (b 7 (b 6 jWAO jWAL) (b 8 jWDn jWAkv))) (b 15 (b 12 (b 11 jWAq jWNf) (b 13 jWCH (b 14 jWD0 (l jWxt)))) (b 18 jWAcZ (b 19 jWHP (b 20 jWRY (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAqS) jWAt) jWAqT) (m 22133232 jWA)) (m (-40856891) jWC)) (m 40856892 (v 7))) (m (-9455873) jWE)) jWAqU) jWAqV) jWAqW) jWAKq) (m 4011838 jWF)) jWAKr) (m 1507127 jWB)) (m 661356 jWG)))))))))) jWI0 (l (j (y (l jWo8)) (j jWMq (y (l jWAjt))))) jWAP)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (vVg 0xa8dcf7c2bc0000001c50631d6fe250dca3322e77bd846aed900a176b29bdb4ee1aee1899ba7f9521e9b9e89049000643d4166b7f12a688cd1f05bfcd80a501b0) (d 2 (bkDH 0x21403f5a15f20874c5ac120745991ca465843e3b57e09903047a8514143381991b1c21606b81aa0f9d212) (d 2 (d 3 (vF 0x850411405403) (vNy 0xd6fe25f01f14a036c03f9868c902bc000003071418d9cc34648937b69d6850bb5e216162c09bdb4ef947ace68cd84d5cc3d373dc6b7bed20a523163a86802a125881ff82dfe6d9)) (bkDH 0xed01f49a0af100057f5fe0332166f1555569440e1029451c5910c8824ebd266c4966adb1e4750e9d212))))
  h (by decide +kernel)
end C1092
namespace C1094
def p0:=vBf 0x1c35e20a4c0b23558dc
def p1:=vF 0x88041c40a404
def g : Lean.RArray Formula := (efR (l (y (b 15 (b 7 (b 3 jWBRM jWAjJ) (b 11 (b 9 jWoI jWcG) jWBNa)) (b 23 (b 19 (b 17 (b 16 jWIp jWIQ) (b 18 jWY jWi)) jWBRN) (b 27 jWBRO (b 29 (b 28 jWCD jWCi) (b 30 jWHP (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAqS) jWAf) jWAqT) (m 22133232 jWC)) (m (-40856891) jWE)) (m 40856892 (v 7))) (m (-9455873) jWG)) jWAqU) jWAqV) jWAqW) jWAKq) (m 4011838 jWJ)) jWAKr) (m 1507127 jWF)) (m 661356 jWH)))))))))) (l (j jWOR (j jWJk (y jWKO)))) (l jWAH8) (l (j (j jWKF (j (y (b 2 jWOF (b 3 jWEU jWD2))) jWBRP)) (j (j (y (b 1 jWh9 jWv)) (y (efE jWSt jWI jWEU jWPY))) (j (y jWBRQ) jWAlX)))) jW9 jWAN jWTV jWhq jWu jWAP jWeU jW0 (l jW9I) jWf0 jWLV jWAZ (l jWo9))
private def bKG:=tree85 d (fun i=>[p0,p1].getD i p0) (fun i=>[(vc),(bkDH),(vF),(vSr),(vLZ),(vD),(vUR),((fun t=>jD (t%268435456) (t >>> 28))),(vXA)].getD i (vc)) vA 5 1 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKG 0xc30c3112ea0e501aa221418f90167116675a8659099028e23043d41451286716b0481c9aba34bf042c46b8a23a6262b0f4a00827ad403f9fabe9af0bfd884fcd9a2c8490438e7045d404250522501ce4fa8a4a2302d3a59374af86169f0fd9a94078c4c5e1e82d439495f623e964dd2bbe6cc22c809280e744a00420a08489400e704fa1148288c0169030b4f87e19a8280f3098b63dc12203f3b609fc284fcc9a528751da0872508788194aac2527ac9149e9071bead1086d1984b72f2511d3141547c77c6d1380301d168898102b1de16a01f87516d6f0bfb109f3660135912411c5b44f33c21d40841ce10644a073a7d8a54460b5ba6f3e1702b35501e21317c7a14905ff62f3f20858e0ffa5f22c82480b5065ea0108a0882f98f8d80c0adac19a32c3deb914894b590eb816c8bd11cf391a8a23c824350f70a698d945cb6e1ff8d747c37fe0e501aa033408701da39b67c21f202ce22cc400b39d47f450c4077dcba5f4264408d747c370304405531b117250d80d8f50ac7235c52243132187a47cfc7ffff011098a420081304036fc5ff5349ee4a1ffc2bddf8c77fd2941d43b410f021b287b843e20328aab0ade2dc1c91440bbf18ee0e232265a484a1dcecf17913e7d04c6d1e76c23f2ce751fe03f32694a1d476865c40ca5561293d648a4f483899124a7d5a210b81f28fe5e4a23a6282a8f5941cfc1f0ffffe02587610820103608075f8814feaf0a167d283a876821ebd8dd6b843e2032816902a99691d4361bae28a4e232305942f2270e2090a63c5dd6e0b7f06001cb51490156e22040580604af285ffffb506fe000648d2c01340693d48816213e9a4036b2196a04221f0830f5087d3ec520c52d4c74b4284e78f61ef6942b01f58b86eee65bab34b4d449101d213184796213f4becb205a831ea02128242f98f8d8302b6b06e32c3deba292a5ac875c16929201f97a239e71b1c9c87c9a849088e9890ca3ea48244e42c1278e500d70885063f2016705680b31d690cb0147089910c107a81453fd9d21ae635407ce2090a63ce30824413f4ba839406b8885063e4059c2b40b33ad432c84c814711821ea0a2807ff67486b82164354111c3131547954739cf72643e2c81a880ba4f6f863ea0108a098467a959927ebdd4591491680a70c5f580f1e225d90467a959820918a28691d84101f50592481e3c8263c8f3b601f9673a8ff01f9934a50f23b432e20652ab0949eb24527a41c4c89253ead1085c0f947f4ea111d314154788503fa0d066d780feca94443c14f4a1e49a18a803863c40ca06d82ab1b66b2fd070e515389918b2a5110ecb2822eb8f53975078f1898d83ec07f20f7036e21c1646df0163f10083582481406171b2751bc00e5f8258019c844b03d418f4021d222d6090352a8c2d222bc209037cd926f1319a93de81321435c207015a14f1f22197b5ef43574697c29b118a5b3c78c48841f93a8de0f5063a021d445ac12074ac6169115e20906f9b24de4c66a4f7c0990a1ae20702b429e3e8865ed7b80b86ae8d2f8a6c4629680e5f8258033908961e3c424410f18619644917819ab1c31d40863ece57b38aa9a108d6903806b1f443ae62df207e3264cb75cbf1f8b4432a71df4403284dcbd017b80eed1f8d53c78848741e48c4089a407eb214ea04311904853a3d421f4fa9777ba3796eb97e3e06296a63a5a0a139e3d83ded2856de80b8eb1bd2f8cb7566969a892203c426380f40160089004100343a00b00450020781a1e28413647)
  h (by decide +kernel)
end C1094
namespace C1096
def p0:=vF 0x870418404401
def g : Lean.RArray Formula := (b 4 (efE (l (y (b 15 (b 7 (b 3 (efD jWAE jWg jWCe) (b 5 (b 4 jWgv jWCn) jWARH)) (b 11 (b 9 (b 8 jWt jWGP) (b 10 jWF0 jWN4)) (b 13 (b 12 jWT2 jWh) (b 14 (l jWAHZ) jWAq)))) (b 22 (b 18 (b 16 jWDv (b 17 jWU8 jWTM)) (b 20 (b 19 jWI jWGI) (b 21 jWF1 (l jW8p)))) (b 26 (b 24 (b 23 jWgw jWC9) (b 25 jWEm jWJX)) (b 28 (b 27 jWj jWFL) (b 29 jWRw (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-35732999) (v 6))) jWAv) (m 28176309 jWA)) (m 22133232 jWE)) (m (-40856891) jWB)) (m 40856892 (v 8))) (m (-9455873) jWF)) (m 28179532 (v 5))) (m 128179532 (v 3))) (m 7422350 (v 7))) jWAKq) (m 4011838 jWP)) jWAKr) (m 1507127 jWH)) (m 661356 jWJ)))))))))) jWNz jWAqX jWAWC) (b 6 (b 5 (l (j (j jWB1 jWAWD) (j (y jW8q) (j (y (efD jWHU jWA4 (l (a (k 448) jWR)))) (y (b 1 jWPY (l jWl1))))))) jWAR) jWRr))
private def bKH:=tree85 d (fun _=>p0) (fun i=>[(bkDH),(vc),(vB),(vBt),(vCF),(vJU)].getD i (bkDH)) vA 3 1 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKH 0x1444726532d599c03c0ff8c45b97fc0fc883c31c03e8b3973201f91bb729045800001a99b2bd0d20ecb18dde841c08538a9b3ab320139f09695020e042a9f15ad028ce9c622dca78c45b94e74d38980419803ef0291b89c0d3c9fd69439f4021b6173789bc07fdf8f4fcffec00441e18fc00d5d21a6ee008b39733ba0b045e00000006b98215efa3be29b4282c8013e12d2b826b1267000bf1e9f9e202fc7a7e7880674d389e003dcf3b6f802a0dbbe0e2009785f13907737b3a6e091220a16e3a34430205012bd8bcf14863ffcb206a07fa4855ea00ab01088f7080bf10c9600ba04c3bb3e9162c871a6604f14863816801b0db02e012cb7c47a0ada4e70e08102090ee3b3aa07f7c0b7864eb4d200a16e10fb4509627120a2e0b845e000002e1a9e254f1669e1cf8074e47b0e244fda4e01ef05271a3576cb80e9c8f67e5344740b745bd2dcf008f8e2d7c084b02bde19a7873e34e699d7f81533f540fef82deb30285b84efbe67776f2a117a824243dc08226a09262ac0fa45285a04a1f203dc6774078d2098ae3916537cceeec17e5422d49329bd1053512403c5587d2bebed774a4214852d094f92f61d503fbc3ba109c2151587164490fe240e305f9508b524ca6f4414d404c5587d2bebed774a4214852d094f92f61d503fbc3ba109c215158788142ed784fd3fa005f5b5395808b000000603728cc9e2831bffad6fe25c4deda75216ff36d05280db4137b69df35ad31f919b09ab9871418dc9c5063723d373dc2412403190f505c35bf89723aa07f48651a452c29df6eca424407f5065acffc0fc72807c6a807c035f992b845c88072f10c7414cb1c1fa2cc8d7007818daf79701a02bf4f832d099002a0cb59d015065ace8c12154c6c45e01e4feb4e8936b472710a121426473aa07f7c0ff275a6bff03f5901f0303b5dec07e5422d44044f707787b8414d44989416a1f6290064eb4d74064eb4d74b529207b803c3c77d7cf10202151e8746886040a0257401a008b00408034f31622838b1039c440a506382b9f6de11710b29076dab2c1857bdde154bc875881405084f07019f3b798458e211c814a462c60c8919654dd621728d0b070e1898de39ad31a16eac17e5422c000027a52d11104a4a370655085243c12b23f40265ac0cd049c0914434103080c9098ae38d681950ada6cdb05fca845c000013c94b222204a451b9885121e04ac47ea16b019a049c048910d0206080d1898b43c41ad11a16eac17e5422c000027a52d11104a4a370655085243c12b23f40265ac0cd049c0914434103080c9098ae3b25601f35a03f9508b000009e94b44441293525e56c32a0f323e9a21490f43f40265ac0cd049c0914434103080c9098ba3c588a0e2c40e62f)
  h (by decide +kernel)
end C1096
namespace C1098
def p0:=vF 0x850415408405
def p1:=bkDH 0x58c5906a1240ab601c56ddc48a4781e137504746013f1058e912905a0947cd3da6420f1c311
def p2:=bkDH 0x58b5905a0d4248156c038adbb89148f03c26ea08e8c027e20b1d22524947cd3da6420f1c311
def p3:=bkDH 0xa51db4940e053fce13f1021f55a7e4701bc4f064455589d1450e26449913969b505cbc8750ca0e1c312
def g : Lean.RArray Formula := (b 4 (efE (l (y (b 13 (b 6 (b 3 (b 1 jWq jWAkz) jWoN) (b 9 jWAqY (b 11 jWRq (b 12 jWCB jWv)))) (b 19 (b 16 (b 14 jWY (b 15 jWj jW5)) (b 17 jWRv (b 18 jWKH jWDz))) (b 22 jWgW (b 24 jWAki (b 25 jWMw (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAqS) jWAr) jWAqT) (m 22133232 jWA)) (m (-40856891) jWD)) (m (-50302258) (v 7))) (m (-9455873) jWB)) jWAqU) jWAqV) jWAqW) jWAKq) (m 4011838 jWH)) jWAKr) (m 1507127 jWG)) (m 661356 jWF)))))))))) jWWI jWBRS jWAP) (b 6 jWAhN (b 7 (l jWAmT) (b 8 jW8 (l jWAHU)))))
private def bKI:=tree85 d (fun i=>[p1,p0,p2,p3].getD i p1) (fun i=>[(vF),(vJ),(bkDH),(vJc),(vGX)].getD i (vF)) (vF) 4 2 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKI 0x42105907ea5b9fc2ed491fd4f2bcbd505ad4749290b4253e5bd8535c3bfc8000f8a74d4490843c788484f5c590b51fa96e7f0bb5247f53caf2f5416b51d24a5253e5bd8535c3bfc8000f8a74d4490843c788484f5c868084e615a0e601e4643c0227ed26023576cb0bf2241a0509f4e381e7a9a2c159a783601e3879956da1c246e602de96e71138212c0af68a13e9c72565bec9c8f00f7829302a78953874e909920b8f7c22c1e042018f9b607fc2ca50f2551b9eff0b48129bfe34c784dc4aaac4e8a28713234b293a865070d988890bcb924f09fc2ca50f254d00caf23a3009eafad40ce13712aab13a28a1c42faf07fc1478b8dd0097249d1b364f1d3a865070d9890ccb894860b877783fe4af0a94a0f22482480771b609bc4555313a1450711912305c3bb9165047c3885c5d41940e1b41216579771d4e325280404074505274828b82f05fa3e0e09703fd8c5906a055808f1d1804fc26ea54163a44a4168251f2ab51ed2490420f1d31215975447010f1bd8841400004035f5142ed788e417600934a3e1c42c1a60aef25c6088c440e44e096998e6f1b190ac07a6e7ba884f81b469803dea4342e816ff36c029406d81c506370d9b2121ed721050bb5e03d373dc4720bb0049a51f0e2160d3057792e30446220722704b4cc7378d8c8572213e06d1a600f7a90d0ba05bfcdb00a501b6071418dc366c8487b5c42dd11842ea51da03f8e5fe43c26e20182e1ddc23e1c42ed550001c72e04e8a28713234cb352172f21d43283870c44575d5511c043c8610a6448574a1c43c87506b74d0780fe3954e4709b88060bf9430834d5589d145200038e584425f9ae996787c6d941c386222eaea88e021ea61084448594a1e43a835ba683c07f1caa72384dc40305fca1841a6aac4e8a2871000038e584425f9ae996787c6d941c386222eaea88e021f0a082581c810060e39)
  h (by decide +kernel)
end C1098
namespace C443

def g : Lean.RArray Formula := (efD (l (y (b 10 (b 5 jWA46 (b 7 jWys (b 8 jWBG (b 9 jWAO jWAL)))) (b 15 (b 12 (b 11 jWCB jWl) (b 13 jWEj (b 14 jWY jWj))) (b 17 (b 16 jWCx jWBd) (b 18 jWB6 (b 19 jWBM (l jWBRb)))))))) jWKE (l (j (j (y (b 1 jWIH (l (a (a (a jWAXo jWCh) jWCs) jWT)))) (y (b 1 jWdI (l jWz3)))) (j (y (b 1 jWAic (l (a (a jWwo jWnD) jWT)))) (j (y (l (a jWTB jWT))) (y (b 1 jWdJ (l jWz3))))))))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (d 2 (d 2 (bkDI 0x2240467dc16600214223f646e2cb93d397de9bc708f326fe0080db69132dbf77ae085066f04db0b1a9a394ef9c208717467fbf0d9b212) (bkDI 0x20e095807f042cc806981d00f23cde9ab81a4ac4370646505481a644706e01e023da71dd1ceabecf83cc10510d53bc2f0f9f212)) (d 2 (bkDI 0x41c019bc136c07f042cc806981d00f23cde9ab81a4ac4370646505481a644706e01e023da71dd1ceabecf83cc1051270fcf9f0f9f212) (d 2 (bkDI 0x36e01f3ae0b3101c208592565f410771db70241160a7f5f14c1c24585376ec0241867b49a394efc3260da8dfe28aff0f1e212) (bkDI 0x36e0233ae0b3101c208592565f410771db70241160a7f5f14c1c24585376ec0241867b49a394efc3260da8a6cc6aff0f1e212)))) (d 2 (d 2 (bkDI 0xd100958051c07e942ce4285bd9e4c50349d1d4122614995c4cd3b49e00d47f0f1e212) (bkDI 0x344b101fa50b390a16f6793140d2747504898526571334ed299f535f0f1c212)) (d 2 (bkDI 0x1c8b0fe0463824296c2ccc070b9cf5a42c012b00a34cc81f20996e0e30412eb81c9d41cb4e000e2f8f5012efdf84037072d32e0fd8018022be0ce9527f0e9d212) (d 2 (bkDI 0x39161fc07ceb82ccc05b5183584aeee6cd1fe036c79f1866c0a3639b7071815e3360e53faf8a7000717c7a55c6e6fe32e0fd8018022be5444fa7f0e9d212) (bkDI 0x224051b1cdb01f032071fe16600064f138cd54502780da5f7a6f1d0100176c2985e31325c10a4947d62ba49396b0c268e53be70821c5ea46fcf0e9d212)))))
  h (by decide +kernel)
end C443
namespace C448

def g : Lean.RArray Formula := (efF (l (y (b 10 (b 5 jWApz (b 7 (b 6 jWK5 jWCn) (b 8 jWAW (b 9 jWDC jWv)))) (b 15 (b 12 (b 11 jWIu jWh) (b 13 jWHT jWAeT)) (b 18 (b 16 jWI (b 17 (l jWyf) jWCU)) (b 19 jWCP (b 20 jWCV (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-99535163) (v 6))) jWAf) (m 22950753 jWA)) (m 27165456 jWD)) (m (-12463197) jWE)) (m (-80857720) (v 8))) (m (-14818469) jWG)) (m 116210 (v 5))) (m 100116210 (v 3))) (m 786710 (v 7))) jWAqf) jWiK) jWAqg) (m 935304 jWF)))))))))) (l (j (y jWBRW) jWYT)) (l (j jWhG (y (l (a (a jWTa jWKK) jWN))))) (l (j (j jWnF (j jWnG (y (b 1 jWyh (l (a (m (-80) jWC) jWN)))))) (j (y (b 1 jWyi (l (a jWO7 jWN)))) (j (y (b 1 jWyj (l (a jWAG5 jWN)))) (y (b 1 jWyk (l (a jWAG5 jWN)))))))) jWGN)
private def bKP:=tree85 d (fun _=>(bkDI 0)) (fun _=>(bkDI)) vA 3 1 1
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKP 0x86664258557f80f8163af5701fb50cf501a31b3fe2083a00ad1cbf00f19209505058814e1041a63d46e2cbc1be7733c88839520de125ff0f1d2131c1ed48101f258557fe19ea0472613fc4107404c6482541416205384108f14a9b88d6b179dc390cc0e54862cbc7fc3c7484860760eb5076c1df50a081d102c64812837600a05880a704124940006440dc0990a91e7f4817e0f1e313141c60eb5076c1df50a081d102c64812837600a05880a7041249400032206e04c8548ad3a1e7f83e7cc4c51766183ad41db077d428207440b19204a0dd8028162029c1049250000c881b8132152381dc727e0f9f313145e2840a6488071c7ee163af57ded5e042bf5006e2fb5f82080ea0c901288280b100a702080ddf06f7056c3c4ce3972fd11c2a40c5978ff81e3a826363c50890d0c17058ebd5f7b570bc1b2c30afd414101d08131920251050162014e041124a00019103701320a90b3c15cbf03c7904c5f78a1121b332258557fc027d588e0470017d8770cfa800ede0ffc04bb4eab81d102c25c44d1c1290502a45e45e1e4ffad5c20810525c370533753ce58d627c1c5488dbb907f078f18990ce81d6a0470478967e19f500564bc6f02161dedc0e881622c93e1c129050530e413c799f4d3708208410693851b9cc4e7194770b8a91ef64d9fc1e3a6263cb9820365bc1d907780000004f490829e0f5933e0ce921e091813a4c383724c7831a08682f628471c55f88509098b2f820365bc1d907780000009e921053c1eb267c19d243c123027498706e498f063410d05ec789307efe20404262c3b36080d96f07641de00000027a48414f07ac99f067490f048c09d261c1b9263c18d043417b140267a1f88101098b0f142053430407c91807cb7833c0000004f490829e00474dd9b0026dcab32c621e44e80dae01c9c68f9b6d1c3724c281c19707c8c319708682f63e5173c3f10202131ede28448623)
  h (by decide +kernel)
end C448
namespace C458
def p0:=bkDI 0x2c407f4405fb4c50af90a16f6a59e50d274754488852647133584f1335f0f1e212
def p1:=bkDI 0x19a5880fe880bf698a15f2142ded4b3ca1a4e8ea89110a4c8e347a4f4bf0f1d212
def p2:=bkDI 0x3bc03f6a02f528ed055a90e844c0f528292a0a8d92820eb04440e5102f28d69f0f19212
def p3:=bkDI 0x16207fa202fda62857c850b7b52cf28693a3aa244429323899acbe4339f0f1d212
def p4:=bkDI 0x1fb0018a4cdc0fc0722c3f80b80c0115f0b3300c9e271e90b22813c06c3da8cc91c6056028b5950b1090d001c5f1e1f1416a30c8d1029865d05d661ff0e9d212
def p5:=bkDI 0x3bc07f6a02f528ed055a90e844c0f528292a0a8d92820eb04440e5102eb0815df0f1d212
def p6:=bkDI 0xb501ba901e5407f0ab502ce4751fe0b2a254142a209394109d837a04c881765e827f0f1c212
def p7:=bkDI 0xb501ba901e5407f0ab502ce4751fe0b2a254142a209394109d837a04c881645ce17f0f1c212
def g : Lean.RArray Formula := (ebH (y (b 11 (b 5 (b 2 jWXj (b 3 jWcI (b 4 jWBP jWi))) (b 8 (b 6 jWDT (b 7 jWAO jW4)) (b 9 jWAL (b 10 jWCB jWl)))) (b 16 (b 13 jWAnd jWBRc) (b 19 jWBRd (b 20 jWB6 (b 21 jWBM (l jWBRb))))))) (j (j jWQI (j (y jWHf) (y (efD jWGd jWGe jWADn)))) (j (j (y (efD (l (a (v 0) jWbG)) (l (a jWZ jWOb)) jWADn)) jWBCY) jWBCZ)) (j jWo0 (y (l (a jWbG jWT)))) (j (j (y (l (a jWUC jWVD))) jWo0) (j (y (l (a jWSn (m (-36) jWA)))) (j (y (b 1 (l (a jWSn (m (-40) jWA))) jWI)) (y (l (a (a (a (m 44 jWA) jWW) jWC) jWL)))))) (j (j (y (l (a jWUC jWOb))) (y (l (a jWiv jWbG)))) (j (y (l (a jWSn (m (-60) jWA)))) (j (y (b 1 (l (a jWVB jWbH)) jWI)) (y (l (a (a (a (m 68 jWA) jWW) jWC) jWL)))))) (j (j jWo1 (j (y (efD jWIH jWI (l jWz3))) (j (y (b 1 jWdI (l jWz3))) (y (efD jWyl jWI (l (a (m (-144) jWA) jWT))))))) (j (j (y (b 1 jWym (l (a jWvq jWT)))) (y (efD jWAHA jWI (l (a jWbG jWT))))) (j (y (b 1 jWyn jWg)) (j (y (b 1 jWdJ (l jWz3))) (y (b 2 jWyo (b 3 jWI (l (a jWTB jWT))))))))) (j jWo1 (j (y (l (a (a (a (a (k 1) (m (-28) jWA)) (v 9)) jWS) jWB))) (j (y (b 1 jWdJ (l (a jWkA jWT)))) (y (l (a jWVB jWVD)))))))
private def bKQ:=tree85 d (fun i=>[p0,p1,p2,p3,p4,p5,p6,p7].getD i p0) (fun i=>[(vC),(vK),(bkDI),(vHS),(vBf)].getD i (vC)) vA 3 3 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (bKQ 0x2aa86899a58895c850b7b52cf26281a4e8ea89110a4c8e2f695d7242fc3c748483d5c712f9029318c563afe0139c712f902498c625875fe0147ea3040b64449d4480440c00002cf4ca24022060000167925a80dd480629337855a816708ea145bc3fc165445c82854412728213b1b98b565826440ac053d3f878e1090acba24022040000167c44254448088300000b1d2222404418000058e8d1120220c00002c788b1105c58880c899991312220b42c48882d0312220b68a1105c50880e30440623004408000058e37) (bKQ 0x5551116899ad883df68053e7d7be1572142ded4b3ca1a4e8ea89110a4c8e34da9b541f889110908ebe899ad883df68053e7d7be1572142ded4b3ca1a4e8ea89110a4c8e34e99caf9f889110908eb9344cd6c41efb4c50ab90a16f6a59e50d2747544888526471b99fd509f8850909080bb44cd6c41dfb4c50af90a16f6a59e50d2747544888526471a3b5c961f8850909080b910d1335b1077ed3142be4285bda96794349d1d5122214991c6fabe929f87cf909080bda9020ef0418ed055a90e844c0f528292a0a8d92820eb04440e535271f079f878d10908ab8880102e0000163911275120110300000b3d3289008818000059e485a80dd480c5266f0ab502ce4751fe0b2a254142a209394109d837a04c8817014f4fe1e3642425ae89008810000059f110951120220c00002c748889011060000163a34448088300000b1e22c44171622032266644c48882d0b12220b40c48882da284417142203ccc3bc0376a1063b4156a43a11303d4a0a4a82a364a083ac1110394409524895767f0f1d212121716a0ef04f8ed055a90e844c0f528292a0a8d92820eb04440e5102549ae3621f0f1b21211978d1181e468816e344406220040b8000058e344b112b90a16f6a59e4c50349d1d5122214991c4cd3b487e7dbe1e324241e2f4344cd2c44ae4285bda96793140d27475448885264717b489590cfe1e3a4241eaed12c44ae4285bda96793140d2747544888526471334ed2dde923e1e364241e2e4b))
  h (by decide +kernel)
end C458
namespace C463

def g : Lean.RArray Formula := (efL (l (y (b 9 (b 4 jWARO (b 6 (b 5 jWz jWi) (b 7 jWLT (b 8 (l (a jWAD jW2)) jWY)))) (b 14 (b 11 (b 10 jWCO jWBf) (b 12 jWAH (b 13 jWAs jWHH))) (b 16 (b 15 jWl jW5) (b 17 (l (a jW3 jWV)) (b 18 (l (a (a (a jWAD jW2) jWc) jWB)) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAV (m (-99535163) (v 4))) jWAr) (m 22950753 (v 8))) (m 54330912 jWC)) (m (-22834544) (v 6))) (m 187769223 jWD)) (m (-14818469) jWB)) (m 116210 (v 3))) (m 400464840 jWA)) (m 786710 (v 5))) jWAqf) jWSq) jWAqg) (m 935304 jWG)))))))))) (l (j (y (b 1 jWKN jWKN)) (y (efH jWIF jWdg jWa2 (l jWsR) (l (a jWAqh jWc)) jWIF jWdg)))) (l (j jWbI (j jWT9 (y (l (a (a jWe0 jWAD) jW2)))))) (l (j (y jWm) (y (l jWj1)))) (l (j (j jWI8 jWId) (j (y (efD jWT8 (l jWAqh) jWm)) (y (b 1 jWT8 (l jWAqh)))))) (l (j (j (y (b 2 (b 1 (l jWBRe) (l jWAKs)) jWfj)) (y (b 1 (l (a jWAKs jWDS)) (l (a jWfA jWT))))) (j (y (b 1 (l (a jWAKs jWGF)) (l (a jWPH jWT)))) (j (y (b 1 (l (a jWAKs jWDO)) (l (a jW5S jWT)))) (y (b 1 (l (a jWBRe jWDS)) (l (a (a (a (a jWEB jWAAM) (m (-12) (v 6))) jWCs) jWT)))))))) (l (j (y (l (a jWW9 jW2))) (y (l (a jWC (v 6)))))) jWAe jWJy (l jW5B) (l (j (y jWAC) jW1J)))
private def bKR:=tree85 d (fun _=>(bkDI 0)) (fun i=>[(bkDI),(vCj),(vB)].getD i (bkDI)) vA 4 1 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKR 0x52942341c2d9c20fc0ff040ac761a60bf2122e0b4819194152469803c9e92a609f81e60828e8ae01f878d9090a472241f701f97c76ffc0af552f92a8d821417e02fa6c8020c01094ca5d714ba21401e58d449c208709b1eabf0e1b212174e620e16ce107e07f820763a1764245c1690323282a48d3234c93d254c13f03cc1051d15c03f0f1b212140f120fb80fcbe3b7fe077aa17602fa6c8020c01094ca5d714ba21417c9546c10a4b1a8938410e1363d57e1c364242d1c444811606bd504d831c01947d364017d510a4429014b588938410e22add3de1c36424221c89022c0f7aa17600ca3e9b200bea885221409b0029dd11270821c455ba7bc386c848443891204581af5413644282fc01947d364017d510a00f014b588938410e26e4ef7c3868848463889022c0f7aa17600ca3e9b200bea885221409b0029dd11270821c4dc9def870d10908875091204581af541360c700651f4d9005f5442910a4052d6224e1043886e373c3860848433a2408b03dea85d80328fa6c802faa214885026c00a774449c208710dc6e7870c109086712114888445410026e8f37a6af849c8380f31256c0001e46f04fc08f25254c46982fe422d20321940a911a664f508289f3e6222a1e911088a82004dc5f7a6f1f849cdb81931050651afa0be2c5c601fb71b3c00823ccc98e105fc447b402403fdfb2d8277a537b2384c3efcba3e1b513c78c446e3a084a444222a080137cd824c448e1045808d502496703f656cc4861b44d910a0bf02d9005f5442803c2d53a97a2510e4e9c211150f121c2788729301f96b01fe256a81360ca04282fe017d1b2004fa910a658d04389c30622239e24403746401be510081481004de0840820e720e03cc495b60827e05b8e85dc8245c0b480c86502a549e8953220a2781188088738be3c1ce6dc0c988a0ca35f45f162e303f6e36780105b90b05dc4266c0f680481fefd96c4ef4a6f74fbf2e8f86d44e9c310190e8211cc470868407026ee15d78ccd5c82240e1008b2005eca6d50bbe005f41b2001080800717c4cfdbab756110e09c34a20279f84f8960890384022c8017b29b542ef8017d06c80043ea41361717c4c421c1384d440443b84765a08903843c439499c05f126d50bbe005f41b20010fa904d840e2f8988438270c288092789100dd19006f70807c54814c448e10a19592b83fea85d80be9b2009ea02e6ab2fa5c5eb3d586766efa7362510e4e9d210154e39)
  h (by decide +kernel)
end C463
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uCtu {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.a.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ k r e w a G c b v i p T u z L xT yT e:=by
 norm_num[ubJ] at lev
 subst H
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/64
 let qT:=T/4
 let mG:=G/64
 let mG2:=mG/2
 exact ubX.IP.C1092.test (tYrP G L T a a2 b c e i k r u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨apH a,hrG h⟩,⟨hrA h,⟨hrO h,hrH h⟩⟩⟩⟩,⟨⟨⟨(show 64+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩,⟨apl r w hw,⟨(show (-384)+(-1)*yT≤0 from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega)),hrW h⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨(show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-64)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-35732999)*b+(-100000000)*v+28176309*k+22133232*r+(-40856891)*u+40856892*e+(-9455873)*w+28179532*a2+128179532*T+7422350*c+(-19739421)*G+4011838*z+1351735*L+1507127*xT+661356*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨(show ((-16)+k+(-1)*r+w≤0∨((-1)*L≤0∨48+(-1)*k+r+(-1)*w≤0)) from (by clear * - bin;omega)),
  apM a⟩⟩

theorem uCtw {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.a.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ k r e w a G c b v i p T u z L xT yT e:=by
 norm_num[ubJ] at lev
 subst H
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/64
 let qT:=T/4
 let mG:=G/64
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C1094.test (tYrA G L T a a2 b c e i k mG r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,hrY h⟩⟩⟩,⟨⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩,⟨api a,
  apH a⟩⟩,⟨⟨hrK h,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨⟨(show G+(-64)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+64*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrH h,hrM h⟩⟩,⟨⟨(show 64+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩,⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩⟩⟩,⟨⟨⟨apW k r e w a _ G b v i hi,
  apX k r e w a _ G b v i hi⟩,⟨apL k r e w a _ G b v i hi,hrN h⟩⟩,⟨⟨hrD h,hrE h⟩,⟨(show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-35732999)*b+(-100000000)*v+28176309*k+22133232*r+(-40856891)*u+40856892*e+(-9455873)*w+28179532*a2+128179532*T+7422350*c+(-19739421)*G+4011838*z+1351735*L+1507127*xT+661356*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,hrj h⟩,⟨(show ((-127)+G≤0∨(-256)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((((-63)+G≤0∨65+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-64)+(-1)*xT≤0∧(-384)+(-1)*yT≤0))∨(((-16)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-384)+(-1)*yT≤0))∨((-32)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-384)+(-1)*yT≤0)))))∨((((-48)+k+(-1)*r+w≤0∧(-1)*yT≤0)∨(((-64)+k+(-1)*r+w≤0∧(-1)*L≤0)∧((-64)+(-1)*xT≤0∧192+(-1)*yT≤0)))∨((((-80)+k+(-1)*r+w≤0∧80+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-128)+(-1)*yT≤0))∨((112+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yT≤0)∨(((-96)+k+(-1)*r+w≤0∧96+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-384)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=64;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩,⟨⟨sep85 mG 1,ubK a2⟩,⟨sep85 r_half 22,sep85 k 41⟩⟩⟩,⟨⟨⟨ubK i,
  apM a⟩,⟨sep85 w 85,ubK e⟩⟩,⟨⟨sep85 r 44,sep85 w 86⟩,⟨sep85 r_half 21,⟨ubK b,sep85 k 52⟩⟩⟩⟩⟩

theorem uCty {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.a.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ k r e w a G c b v i p T u z L xT yT e:=by
 norm_num[ubJ] at lev
 subst H
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/64
 let qT:=T/4
 let mG:=G/64
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 let M_m:=u0
 exact ubX.IP.C1096.test (tYrH G L M_m T a a2 b c e i k mG mG2 r u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrC h,⟨hrF h,hrS h⟩⟩,⟨⟨hra h,
  apH a⟩,⟨hrG h,hrA h⟩⟩⟩,⟨⟨⟨hrO h,
  (show G+(-64)*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*G+64*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨(show (-1)*c+G+(-64)*mG+128*mG2≤0 from (by clear * - hg heq hc;omega)),hrH h⟩,⟨app h eq gap vv,
  (show 64+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩⟩⟩,⟨⟨⟨apY e v i src,⟨apn k r w eq,
  apB h eq gap vv⟩⟩,⟨⟨ap1 L hl,
  (show (-64)+(-1)*xT≤0 from (by clear * - hx;omega))⟩,⟨(show (-64)+M_m+(-1)*L≤0 from (by clear * - ma0;omega)),
  (show (-128)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega))⟩⟩⟩,⟨⟨⟨hrV h,hrD h⟩,⟨hrE h,hrX h⟩⟩,⟨⟨(show (-1)*mG2≤0 from (by clear * - hg hc heq;omega)),
  (show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-35732999)*b+(-100000000)*v+28176309*k+22133232*r+(-40856891)*u+40856892*e+(-9455873)*w+28179532*a2+128179532*T+7422350*c+(-19739421)*G+4011838*z+1351735*L+1507127*xT+661356*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show (64+(-4)*G+M_m≤0∨4*G+(-1)*L≤0) from (by clear * - mc0;omega)),
  (show ((-64)+G≤0∨(-256)+2*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩⟩,⟨⟨(show (((-63)+G≤0∨(65+(-1)*G≤0∨((-64)+M_m≤0∧(-128)+(-1)*yT≤0)))∨(((-128)+M_m≤0∧(128+(-1)*L≤0∧(-1)*yT≤0))∨(((-192)+M_m≤0∧(128+(-1)*L≤0∧448+(-1)*yT≤0))∨(192+(-1)*xT≤0∧960+(-1)*yT≤0)))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=64;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),ubK mG2⟩,⟨sep85 mG 1,
  apM a⟩⟩⟩

theorem uCt0 {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.a.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
 norm_num[ubJ] at lev
 subst H
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have c0:c=0:=by have hc:=h.hc;norm_num at hc;exact hc
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/64
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1098.test (tYrR (0:ℤ) L T a a2 b c e i k r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrQ h⟩⟩,⟨hrI h,⟨hrC h,hrF h⟩⟩⟩,⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),
  apH a⟩⟩,⟨⟨hrK h,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨hrM h,
  apa⟩⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrN h⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-35732999)*b+(-100000000)*v+28176309*k+22133232*r+(-40856891)*u+(-50302258)*e+(-9455873)*w+28179532*a2+128179532*T+7422350*c+(-19739421)*(0:ℤ)+4011838*z+1351735*L+1507127*xT+661356*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show ((((((-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨(((-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(64+(-1)*z≤0∧(-384)+(-1)*yT≤0))))∨((16+(-1)*k+r+(-1)*w≤0∧(-256)+(-1)*yT≤0)∨(16+(-1)*k+r+(-1)*w≤0∧(64+(-1)*z≤0∧(-384)+(-1)*yT≤0))))∨(((32+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yT≤0)∨((16+k+(-1)*r+w≤0∧(-16)+(-1)*k+r+(-1)*w≤0)∧((-64)+(-1)*xT≤0∧(-256)+(-1)*yT≤0)))∨(((16+k+(-1)*r+w≤0∧(-16)+(-1)*k+r+(-1)*w≤0)∧(64+(-1)*z≤0∧(-384)+(-1)*yT≤0))∨(32+k+(-1)*r+w≤0∧(-384)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),
  apM a⟩⟩,⟨⟨ubK k,ubK e⟩,⟨sep85 r_half 8,⟨ubK v,sep85 r_half 7⟩⟩⟩⟩

theorem uBDY : Rules53 .a 64 ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uCt0 h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uCtu h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uCty h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uCtw h lev hb hi cost
theorem uC5z {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:psiSpec.low*H+psiSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
 norm_num[ubJ] at lev
 obtain ⟨lh,rfl⟩:=h.hd
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/2048
 let qT:=T/4
 let mG:=G/2048
 let mG2:=mG/2
 have hbuck:=ulE heq hc hg (by omega)
 exact ubX.IP.C443.test (tYrP G L T a a2 b c e i k lh r u v w yT z)
  ⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),hrU h⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),⟨hrI h,hrC h⟩⟩⟩,⟨⟨hrF h,hrB h⟩,⟨hrS h,⟨apH a,hrG h⟩⟩⟩⟩,⟨⟨⟨hrA h,hrO h⟩,⟨(show (-1)*G+16*lh≤0 from (by clear * - hg;omega)),⟨hrH h,hrM h⟩⟩⟩,⟨⟨apl r w hw,hrD h⟩,⟨hrJ h,⟨hrE h,
  (show 1+100000000*i+(-99535163)*b+(-100000000)*v+22950753*k+27165456*r+(-12463197)*u+(-80857720)*e+(-14818469)*w+116210*a2+100116210*T+786710*c+(-13114496)*G+100000000*z+1443969*L+935304*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨apO r w a G i edge,
  (show (((k+(-1)*r+w≤0∧(-192)*lh+12*k+(-12)*r+12*w+(-1)*yT≤0)∨(k+(-1)*r+w+(-4)*lh≤0∧(-192)*lh+(-1)*yT≤0))∨(((-1)*k+r+(-1)*w+8*lh≤0∧12*k+(-12)*r+12*w+(-240)*lh+(-1)*yT≤0)∨((-64)*lh+(-1)*yT≤0∨((-1)*k+r+(-1)*w+28*lh≤0∧(-192)*lh+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega)))⟩⟩

theorem uC54 {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near psiSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
 norm_num[ubJ] at lev
 obtain ⟨lh,rfl⟩:=h.hd
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/2048
 let qT:=T/4
 let mG:=G/2048
 let mG2:=mG/2
 have hbuck:=ulE heq hc hg (by omega)
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 let M_m:=min u0 u1
 exact ubX.IP.C448.test (tYrR G L M_m T a a2 b c e i k lh r u v w yT z)
  ⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),hrU h⟩,⟨hrI h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrT h,
  apH a⟩,⟨hrG h,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨(show (-1)*G+16*lh≤0 from (by clear * - hg;omega)),hrH h⟩,⟨apo k r w eq,⟨apn k r w eq,
  apB h eq gap vv⟩⟩⟩,⟨⟨ap1 L hl,⟨(show M_m+(-16)*lh+(-1)*L≤0 from (by clear * - ma0 ma1;omega)),hrD h⟩⟩,⟨hrE h,⟨apG h vv,
  (show 1+100000000*i+(-99535163)*b+(-100000000)*v+22950753*k+27165456*r+(-12463197)*u+(-80857720)*e+(-14818469)*w+116210*a2+100116210*T+786710*c+(-13114496)*G+100000000*z+1443969*L+935304*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show ((-4)*G+16*lh+M_m≤0∨4*G+(-1)*L≤0) from (by clear * - mc0 mc1;omega))⟩,⟨(show (G+(-16)*lh≤0∨(-48)*lh+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),⟨(show ((1+(-1)*G+16*lh≤0∨(1+G+(-16)*lh≤0∨(M_m+(-16)*lh≤0∧(-80)*lh+(-1)*yT≤0)))∨((M_m+(-32)*lh≤0∧32*lh+(-1)*yT≤0)∨((M_m+(-48)*lh≤0∧144*lh+(-1)*yT≤0)∨(64*lh+(-1)*L≤0∧144*lh+(-1)*yT≤0)))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=(16*lh);(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega))⟩⟩⟩

theorem uC6F {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→psiSpec.rest*H≤yW) (mainW:G=H → Main psiSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
 norm_num[ubJ] at lev
 obtain ⟨lh,rfl⟩:=h.hd
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have hc:=h.hc
 have heq:=h.hg
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/2048
 let qT:=T/4
 let mG:=G/2048
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 have hbuck:=ulE heq hc hg (by omega)
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C458.test (tYrP G L T a a2 b c e i k lh r u v w yT z)
  ⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),hrU h⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),⟨hrI h,hrF h⟩⟩⟩,⟨⟨hrB h,⟨apH a,hrK h⟩⟩,⟨hrG h,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨(show (-1)*G+16*lh≤0 from (by clear * - hg;omega)),hrH h⟩,⟨aph k r e w a _ G b v i hi,⟨ape k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apX k r e w a _ G b v i hi,⟨apL k r e w a _ G b v i hi,hrD h⟩⟩,⟨hrJ h,⟨hrE h,
  (show 1+100000000*i+(-99535163)*b+(-100000000)*v+22950753*k+27165456*r+(-12463197)*u+(-80857720)*e+(-14818469)*w+116210*a2+100116210*T+786710*c+(-13114496)*G+100000000*z+1443969*L+935304*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show ((G≤0∨(G+(-16)*lh≤0∨(G+(-32)*lh≤0∧((-1)*G+32*lh≤0∧(-1)*c+32*lh≤0))))∨(((G+(-48)*lh≤0∧((-1)*G+48*lh≤0∧(-1)*c+32*lh≤0))∨((-1)*G+64*lh≤0∧(-1)*c+64*lh≤0))∨(((-1)*G+80*lh≤0∧(-1)*c+G≤0)∨((-1)*G+80*lh≤0∧(-1)*c+G+(-16)*lh≤0)))) from (by clear * - hbuck;omega)),
  (show (1+(-32)*lh+G≤0∨(-48)*lh+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩⟩,⟨⟨(show ((1+(-1)*G+32*lh≤0∨1+(-32)*lh+G≤0)∨(k+(-1)*r+w+(-36)*lh≤0∨((k+(-1)*r+w+(-40)*lh≤0∧(-1)*L≤0)∨44*lh+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin2 bin3;omega)),
  (show ((1+(-1)*G+48*lh≤0∨1+G+(-48)*lh≤0)∨(k+(-1)*r+w+(-60)*lh≤0∨(((-1)*k+r+(-1)*w+64*lh≤0∧(-1)*L≤0)∨68*lh+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin2 bin3;omega))⟩,⟨(show (((1+(-1)*G+16*lh≤0∨1+G+(-16)*lh≤0)∨((k+(-1)*r+w≤0∧((-1)*L≤0∧(-192)*lh+(-1)*yT≤0))∨((k+(-1)*r+w+(-4)*lh≤0∧(-192)*lh+(-1)*yT≤0)∨(k+(-1)*r+w+(-8)*lh≤0∧((-1)*L≤0∧(-144)*lh+(-1)*yT≤0)))))∨(((k+(-1)*r+w+(-12)*lh≤0∧(-96)*lh+(-1)*yT≤0)∨(k+(-1)*r+w+(-16)*lh≤0∧((-1)*L≤0∧(-48)*lh+(-1)*yT≤0)))∨((k+(-1)*r+w+(-20)*lh≤0∧(-1)*yT≤0)∨(((-1)*k+r+(-1)*w+28*lh≤0∧(-192)*lh+(-1)*yT≤0)∨((k+(-1)*r+w+(-24)*lh≤0∧(-1)*k+r+(-1)*w+24*lh≤0)∧((-1)*L≤0∧(-64)*lh+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=(16*lh);(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  (show ((1+(-1)*G+16*lh≤0∨1+G+(-16)*lh≤0)∨(1+(-28)*lh+k+(-1)*r+w≤0∨(((-1)*k+r+(-1)*w+28*lh≤0∧(-128)*lh+(-1)*yT≤0)∨(-1)*k+r+(-1)*w+32*lh≤0))) from (by clear * - bin7;simp only at bin7;omega))⟩⟩⟩

theorem uC6L {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero psiSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ k r e w a 0 c b v i p T u z L xT yT 0+(0)*yW:=by
 norm_num[ubJ] at lev
 obtain ⟨lh,rfl⟩:=h.hd
 by_contra! bad
 simp only[Line53.price,Line53.val] at bad
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
 have hp:=h.q.hp
 have ht:=h.pay.pole
 have c0:c=0:=by simpa using h.hc
 let a2:=a/2
 let r_half:=(r-e)/2
 let q_div:=4*(k-r+w)/2048
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C463.test (tYrP (0:ℤ) L a a2 b c e i k lh qT r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),
  (show (-1)*c≤0 from (by clear * - c0;omega))⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,⟨(show (-2)*r_half+(-1)*e≤0 from (by have h_0:=h.q.hr;clear * - h_0 hp ht hb c0;omega)),hrY h⟩⟩⟩⟩,⟨⟨⟨hrS h,
  apH a⟩,⟨hrK h,⟨hrG h,hrA h⟩⟩⟩,⟨⟨hrO h,
  apa⟩,⟨(show (-2)*qT+(-1)*u≤0 from (by clear * - ht hp hb c0;omega)),⟨(show (-2)*r_half+(-1)*e+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2 hp ht hb c0;omega)),
  (show 1+100000000*i+(-99535163)*b+(-100000000)*v+22950753*k+54330912*r_half+(-22834544)*e+187769223*u+(-14818469)*w+116210*a2+400464840*qT+786710*c+(-13114496)*(0:ℤ)+100000000*z+1443969*L+935304*yT≤0 from (by clear * - bad hp ht hb c0;omega))⟩⟩⟩⟩⟩,
  (show ((u≤0∧u≤0)∨(((-1)+u≤0∧(1+(-1)*u≤0∧3+(-1)*a≤0))∧((1+(-1)*k+(-1)*i≤0∧2+(-2)*r_half+(-1)*e+(-1)*i≤0)∧((-1)+u≤0∧1+(-1)*u≤0)))) from (by clear * - ht hp hb c0;omega))⟩,⟨(show (2+(-1)*e≤0∨(e≤0∨1+w+(-2)*r_half+(-1)*e≤0)) from (by have h_0:=hz.gap;clear * - h_0 hp ht hb c0;omega)),⟨apFc k r e w v i hz,
  (show ((2+(-1)*v≤0∨v≤0)∨((e≤0∧(2+(-2)*r_half+(-1)*e≤0∧(-1)*w≤0))∨(e≤0∧2+(-2)*r_half+(-1)*e≤0))) from (by have h_0:=hz.hv;clear * - h_0 hp ht hb c0;omega))⟩⟩⟩,⟨⟨(show ((((k+(-2)*r_half+(-1)*e+w≤0∧(-1)*k+2*r_half+e+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yT≤0))∨((-1)*k+2*r_half+e+(-1)*w+4*lh≤0∧(-64)*lh+(-1)*yT≤0))∨(((-1)*k+2*r_half+e+(-1)*w+8*lh≤0∧(-128)*lh+(-1)*yT≤0)∨(((-1)*k+2*r_half+e+(-1)*w+12*lh≤0∧(-192)*lh+(-1)*yT≤0)∨(k+(-2)*r_half+(-1)*e+w+4*lh≤0∧12*k+(-24)*r_half+(-12)*e+12*w+(-1)*yT≤0)))) from (by clear * - cost hp ht hb c0;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨apJe r e,ubK e⟩⟩,⟨ap3 k,⟨apEp a,
  apJn T⟩⟩⟩⟩

theorem uBDJ : MixRules62 .psi 2048 ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ (0):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uC6L h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uC5z h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uC54 h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uC6F h lev hb hi cost ruleW mainW
end ProximityPrize.SubmissionBinaryLower.ube.ubf

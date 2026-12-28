import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Helpers85
import ProximityPrize.SubmissionBinaryLower.ITree74
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.TreePack85
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkCp:=rows85 39 0x6ede91c200893984b40373b7c7f806fc2510f008e73951e011e1a2ffc02380a27e8081d54db7010642abfe000144048c0003f55d9800065bce30000ab94e20001c315500005a5a648000e31dd300011906c6000223f3a000064c4fc8000ef905700020309b000077381b4000a7bac98001cfd5270003371d6a00049a42600009155570001fe646d000212d4aa000420ac040012ddea5800368e26a0006ce6526000afde68c0019ea3e580029e0c1f0005c1fb46000f538eb400196ce730003d2c7a100045f837e000f2707640018e8e5f8005ae46ea000a557c0e001a6f948c003fcc8db80047a2c51000bebc1fe00184e06bc00287daaa80070c5fed001a6f948e00387272240056b4ef3000018824f001d9e4b40002483295400707897d800e9e26350010db2ac2002c8d37b400402a1ba8008ee200f0014a35c260047f672c00094ce3828012fd5ba1002830bd96005a61c8cc00be2dd018017c99fed00206ed80e004803f39c009523f5080119eefd2002234754e0054947f2401d9a868d8020271d13004a4c188e00b3e664ec01376941c8037a819cd0048be9e620001b9dbe00002cf41d80007981b50085dc6836014dfe8afc0312a4de1804b793c3100000905c602fb2810440007c6f1e80008bf06f000233f70a00044a445400095d9948001505d0900028addda000447e7440008bf06f84177619ff0000327866000f6524480010f0f2e8003c613770005eb11aa000924ed1c0001261bb8006f9b66f000aaa150a001e477ad000383197d8006395c31000ee9fee6001082b01c00012a2f98008a7993f001bddd098003c8ef5a4005ef7b8b80004a731f0023c345fe006a8f84c800ee6b27f801532e401002faf07fe00022b2c7400066805e802aff10ed0003f590a2000665e4bc000d17fdb80018a0e2b0003c9c1d800055ed9ec06b49d1ff80002183ff000467ee1607c94fb7fc00352a76180005c246b0000d468a8003a25bfd00058a06778000c50715002d676456000555af140008f323000018cbaaf000260929800044d77ec01481be7e80022e3f46000719e0be000a927ff403a4bf3050004004351000f5041400002a0ba1000597bf96800b667afd0000082b6e00060e4bc00002a885e0002fcc1cc00467bbf4a00003bf024002aded168001ade2cf001d3dc0f6002386b0e400ac06380801312027d00044cf498000aa2179c0007c94fb00001440480000b4b4c8000558d7a00005749d70000bb24d20022dee97a00019850540111a3aa78000d723020000040f860014c3f13400318810580003f1681000807595e00000905c40011e49aa80005d2ee100006614140002e87f3c0000755f9800028d92f0013803bf600009769340001bf4768006d1c4d5000b03d33a0015a38cf000287a4148006dc79d5000d371ff4000233f70800037d6578000152f5b00002d65cc0038fe01440004aec318000ca82d90001146d420003996c340038ee3548034ff3a0400773593fe000e1e1fc4001fb77fe0000b2d01a006c31c0c20028e165cc005da7fd18023c345ff0000440d62000ff3236c00fe62b01000ccca0620009c08322000226bbf4001278aa080086d705600015442f200072522e40051539a780000c41270001894ab4002955f03c00530fc4d80002cf41d00007981b4000e0c65f4000064f0c8001a6f948000920ca54000ee9fee400009517c800025398f0003c6137600043c3cb800017091a80103aa9b600041776180005493ff8001082b01800bebc1ff001532e4000000440d600014c3f1300015442f3
private def bkCq:=rows85 36 0xf50421700ad1c679009c01dfb00bebc1ff0144964bf4c435667f0008f7a61000ce41a2000e4ae8100004128f0000415b70020c91e70000efc09004128fff0069be52300018702000014404800e69103c05749d77f0005a5a64105dd867f0018392f048c82377f002267a4c0051c2cb9008dcd330000ae2a59000146c97047868bff001e309bb0000c4127005c500bd0004aec3100065416c005e05482386a4b0ff20bbb0cff00b03d33b0002cf41d0003cc0da001c3c3f803618e0610022e3f4600064871a006736ee6005da7fd10010f0f2e003b279ac00317bc4b002ba0b470048ab8d2004e00efd368e26aff02075536d71fc028ff00530fc4d
namespace C294
def p0:=bkCp 0x63818a03fd90b70003b703fcd976417a09c01dfb7a414e457ae924e127bf0a5815200deccbb0e1c211
def g : Lean.RArray Formula := (efE (l (y (b 9 (b 4 (b 2 jWs1 jWLX) (b 6 jWzW (b 7 jWAH (b 8 jWAs jWGw)))) (b 14 (b 11 (b 10 jWg jWY) (b 12 jWAl (b 13 jWKB jWGG))) (b 16 (b 15 jWEl jWGa) (b 17 jWI3 (b 18 jWLa (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAV (m (-36076109) (v 4))) jWCu) (m 25400049 (v 8))) (m 24736337 (v 9))) (m (-18480006) jWA)) (m (-19641130) (v 6))) (m (-6256331) jWD)) (m 11441071 (v 5))) jW6) jWAmV) (m 5921381 jWG)) jWAmW) (m 267704 jWE)) (m 982026 jWB)))))))))) jWWN (l jWBKT) (l jWBKY))
private def bKO:=tree85 d (fun _=>p0) (fun _=>(bkCp)) vA 2 1 1
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKO 0x2db13231c0463692f2180fec85b8001db81fe6cbb20bd04e00efdbd20a722bd74927093df852c0a9006f665d870e1088b2e40b6091392826e03f550b7c80e882a89907e43149a302e61523f47969c02f062ce551e3a62225bc50890f2041171fa37043550b7903a2154990fc8c54d182e62a4fd3cb4e017862c01f2a60a78e908892e2041392826e07eaa16f207442a9321f918a9a305cc549fa5e05482e01e62c4a9829e3842224bed882b6fc30725e1c0fc7b82dc405191ee4077e04f09c826baa3ac110f9944cf499e9b7caf3cf22a14dc2576653c0288091d38708406871a11894ab5c0fd542dd407536a4b1933e24427609c833a8cd831209582c24f1921010dcd08abd99d703f550b7501d4da92c64cf89109d82720cea3360c482560b093c68840437c342712956b81faa85ba80ea6d4963267c4884ec139067519b062412b05849e3242021b9056df8219486db0e16e2028c8f7203bf027a64ae5cd8221f300b9c8ab87e02087a55ecceb9088733793d1f8fb84aecca780510123a70e1080e2e17)
  h (by decide +kernel)
end C294
namespace C305
def p0:=jD 1184644 0x1ff7ff855cc6
def p1:=bkCp 0x3146080503f82d1020d3c83f4f88553db0d28e499d952459a4c816212a0f04312
def p2:=bkCp 0x31460821c170810050cbc8bc42a9ed5fa08e96499d952459a4c816212a0f04312
def p3:=bkCp 0x6280503f82d10218219f91788553db08b8fd1b9c933b2a47e85e05482f264734881e712a0f1d312
def p4:=bkCp 0x31410e0b4408608050cbc8bc42a9ed4364f24ceca904b408fa4c822a12a0f04312
def p5:=bkCp 0x3148281fc170810c10cbc83f4f88553db0d28e499d952459a4c816212a0f04312
def p6:=bkCp 0xf53d44e0af6138ee88cbe117c801684a6848204d18e30c8402ac1156094859cdbb9b22c82ba65a9b0248109c513
def p7:=bkCp 0xf501fd4417ec38fd826845c805a0db814d241838cc840ab1156252739b7736c031f22e6e28b7261be6d9be109b313
def p8:=bkCp 0x2884d00a07f05ac21a7210ea416ba9c490c2905a0f62c8810920e82311
def p9:=vs 0x1001e002340040a
def p10:=bkCp 0x2890503f82e6109a197210ea416ba9c490c2905a0f62c8810920e82311
def g : Lean.RArray Formula := (b 7 (efH (l (y (b 15 (b 7 (b 3 jWzP jWBKZ) (b 11 (b 9 jWAhb (b 10 jWt jWHg)) (b 13 (b 12 jWHh jWbU) (b 14 jWVT jWh)))) (b 22 (b 18 (b 16 jWm (b 17 jWAl jWET)) (b 20 (b 19 jWJZ jWRn) (b 21 jWTA jWI))) (b 26 (b 24 (b 23 jWGy jWC9) jWACz) (b 28 (b 27 jWFX jWHk) (b 29 jWVg (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 (m (-36076109) (v 5))) jWAv) (m 25400049 (v 9))) (m 24736337 jWD)) (m (-18480006) jWB)) (m (-19641130) (v 7))) (m (-6256331) jWF)) (m 11441071 (v 6))) jWBw) jWAmV) (m 5921381 jWP)) jWAmW) (m 267704 jWH)) (m 982026 jWJ)))))))))) jWRM jWhT jWAZz jWRW (l jWAFi) (l jWBKb)) (b 11 (b 9 jWZF (b 10 (l jWAFK) (l jWAld))) (b 13 (b 12 jWAS jWu) (b 14 jWAZ jW8))))
private def bKP:=tree85 d (fun i=>[p2,p3,p1,p4,p5,p0,p6,p7,p8,p9,p10].getD i p2) (fun i=>[(bkCp),(vRs),(vs),((fun t=>jD (t%268435456) (t >>> 28))),(vHY),(vDS),(vG)].getD i (bkCp)) vA 4 4 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (bKP 0x318cc63082cf41de043fe9108862e99b82009ab9c0abc00002e077350f8071fc028e020bbb0cf007d221138869be523c3cc0dae781d54db7a043c3cbbc04315106e045ac66374076e3cb381f450b71c070632fbe0501e2f40878a930c74009ab9d855e0001717618267f9bb80a301fd0ec80a93f4a0a70160efdd82ec04bba099af3f853156c3814b01b34824360e8a2c618a0140fe0b840860865e41fa7c42a9ed8694724ceca922cd2640b109507821890823914a67a086e2f4e1f3cc2607f8c7055e0010261f588a301f3cc278ec80a908e63de9af4a0a708af1834fe9b82557657843a641d822267b781b348243a0f1a23038d1121c68820d8c61a492c60aac97c570551021a24a84c32f90bc41547b430446c96752a4096808f926408a82540f1841212078d1181c68820d8c61a628c104382d10220a19791788553da86c9e499d952096811f49904542541e08624210e4b18291592f8ae0ad821e4839db881055f217882a8f690d92cea54812d011f24c811504a81e30824240f1a23038d1121c68820cc66318628c103f82e10200a19791788553dabf411d2c933b2a48b349902c42541e08624208e082c60c51cdfb4cc0fe0b840833f22f10aa7b4609fd0474b24ceca922cd2640b1095078c98908c391464be2b82bcf7de9b881055f217882a8f68608fe811d24ea5488b324c80b104a81e2c824238f1a23038d1121c68820c8a1df813dc7cf309de99e821dc082b6fc2af1095d275dc1f3cc27c07b84288091c4650ceed4450f9806282c961a8cc34fe9bc0217f4bc38a0002c22267b7c0e1a41220878c1141c50890e28410647) (d 3 (bKP 0x18cc630a21340fe0b98402865c843a905aea712430a41683d8b22042483a08c443a1ca208f05cc201432e421d482534aea712430a41683d8b22042483a08c443a1ca213410e0b98402865c843a905aea712430a41683d8b22042483a08c443a1d8c2883a603f82e610cf908752084d4ba9c490c2905a0f62c8810920e823110ec722b8ba8b82bf74465f7610abc821d24104d25d42142902d03d45908104903a65044401e3446071a22438d10419150709d6551001e002280040a03d78c1141c50890e2841061d) (bKP 0xc663182b70907295437e3d407f5105fb0e3f609a1172114d12428ba45c8aacd356e08b80ab11562520b41e912a72ac06e194270c505b1d5437e50594408f3d1902e0bf61c4cc13422e45416ba45c91081d23a4a41683d2254890818d14668c50521d5aa17f41603ba8841d8713304d08b9087520b5d22e488596502905a0f4895224206344f8231312c71543ef5105fd860f39d3422f20874904d7445c88850a40b40f444a889080c684e8241111878a889041b40440003f7241ca26207f8f501fd4417ec38fd826845c80ba05c814d24102390815622ac4a40e3025e692771bda2e509b313154726207fca0994613d1902e0bfb0b133026845e402e80b91a0c1080e88e89480e3012f1a48ee37b45c519b41315c7566205fa0b01dd4420ec3899826845c822e407520b5d842cb281482d07ad248cf13e08c48471e6209bd4417f6183ce74d08bc8117201d24135d42142902d03d349119e13a09040411c8aab4165394c3f137c0ff00c4127fb90dae0adc22f0000002f9105dd867c8d3800f3036be41894ab5f4402410f0f2ef80f184ddfc124194abe94aaf81ff0ccca062f81c18cbefc101f41124c75182ca70503fd85e36f9d3c22f208749041349750850a40b40f51642041240e9a411110751043c159860f39ce9822f208749041349750850a40b40f51642041240e824111007a69630a20140fe0b98426865c843a905aea712430a41683d8b22042483a08c443a1c8a8384eb2acb1a23038d1121c68820d8c61442681fc16b09050cb9087520b5d4e24861482d07b1644084907411888743ea0435ea21340281fc16b0869c843a905aea712430a41688ae82c6f164a483a74c44421f1e80fe2ba0b1b85bd442680503f82d610d39087520b5d4e24861482dab25241d3a622220f6a486347bd380fc78c26ef82bc3bf0270144048c0a6d81601fca6d81650415b7c1a7000000caba4ebb28cfdc2d17ddb2b3568e33cf169699312267a4ce71a3de925f5e0ffe25c76e9d86523af4097be7979d46cf04804014119d1f3c1c8f1505000101a1c157ec84bd442680503f82d610d39087520b5d4e24861482d07b6772452c2483a68c44411e1632883a603f82d610d3901748ea4109b5c490c29038c097a2c8c07fb07c2483a70c44421e0a86d7056ffc17ea203f05ac2400807543f0cb908752084d4bb0853892905a0f62c881092122431213871001e002300040b03d796344106c630a208705ac213402865c843a905aea712430a41683d8b22042483a08c443a1ca213410e0b58482865c843a905aea712430a41683d8b22042483a08c443a1e1632880503f82d6109a19f202e91d4839c490c29038c097a2c8c07fb07c2483a70c44411c8a1c5d45c15934219d272dd842af20874904d750850a40b40f51642041240e9a41110478d1181c68890e34410659)))
  h (by decide +kernel)
end C305
namespace C319
def p0:=bkCp 0x17a2315463807e5a00214c1c2de00bebc1ff7b28728f4814e22bc7cf66b2cb9e7aab8152028c0d9a310
def g : Lean.RArray Formula := (ebE (y (b 10 (b 5 (b 2 jWAIL jWxy) (b 7 (b 6 jWMx jWEk) (b 8 jWL1 (b 9 jWm jWY)))) (b 15 (b 12 (b 11 jWAE jW5) (b 13 jWZT (b 14 jWWR jWTx))) (b 17 (b 16 jWWG jWRz) (b 18 jWOH (b 19 jWOI (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWCw (m (-36076109) (v 3))) jWK3) (m 25400049 (v 7))) (m 24736337 (v 8))) (m (-18480006) (v 9))) (m (-19641130) (v 5))) (m (-6256331) jWC)) (m 11441071 (v 4))) jW6) jWAmV) (m 5921381 jWB)) jWAmW) (m 267704 jWD)) (m 982026 jWE))))))))) (j jW29 (j (y (b 2 jWAEr (b 3 jWQd jWn))) (y (b 2 jWAEr (b 3 jWQd (l (a jWW9 jWc))))))) (j (j (y jWzl) (y (efD jWiR jWpM (l jWAI2)))) (j (y (b 1 (l jWzm) (l jWAI3))) (j (y (b 1 (l jWAmX) (l (a jWDf jWV)))) (y (b 1 jWiS (l (a jWAmY jWV))))))) (j (j (j (y (b 2 jWdU (b 3 jWI jWi))) (y (b 2 jWdU (b 3 jWI (b 4 (l jWXy) jWiO))))) (j (y jWBLc) (y (efE jWiR jWpM (l jWXy) jWiO)))) (j (j (y (b 1 (l jWzm) jWiO)) (y (b 1 jWiS jWWO))) (j (y (efD jWiS (l jWXy) jWiO)) (y (b 1 jWAmZ jWiO))))))
private def bKQ:=tree85 d (fun _=>p0) (fun i=>[(bkCp),(vD)].getD i (bkCp)) vA 2 1 1
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKQ 0x4936c5104f598435e435922544688707897dc11702905a0f48cf04929a0741d366201fb8a21484f4036c21ae44923693148e89523441c237ffe11725a1eb656743dc9a0e874e108090f925104f598689505fc84921b498a4763440e11bfff045c0a41683d3656743da4d03a0e9c310125d7a0a436d87863ad2abe07a2960b381364004298391ca3d205382faf07f82a4083326a3b19685480a303668c405974a209eb30811d642ce4441025446889082905a0f48cf04929a0741d046201db888103e05013f142243da284487142243d1462438a3121eda284487142243d14224317a01f18e062834c00a79046de8f7652d0729e9053915e3b0324fc37285481460d9a21011df68a3121c51890f450890e284487b68a1121c50890f450890c5e818a01b18e0d70029e411b7a3dd94b41ca7a414e4578ec0c93f0dca15205183668840477da28c487146243d1422438a1121cdb450890e284487a28448714224bd85e814e462805c63836c00a782db661ca7a615e3c1e9f3c3725d15217c152051836688404774894bd231402e31c04fe0f4f9e1660053c0236f47db2ba2a42f8394f4829c8af2f62e7b70a9028c1b34420293888103e05013fa284487142243db450892e284497a284497142243da284487142243c510521342f99c53ac21bf201b73410063e45c8d112125a0f48cf1d3d244e4741d326202339442685f338a758437e4036e68200c7c8b91a22420a41683d233c74f491391d074c98808ce5b)
  h (by decide +kernel)
end C319
namespace C322
def p0:=vXH 0xc1cf0907ff210891a00eb
def p1:=vXH 0x7fe07f60e7848610891a00eb
def g : Lean.RArray Formula := (efO (l (y (b 12 (b 6 jWBKd (b 9 jWBKf (b 10 jWg (b 11 (l jWon) (l jWzY))))) (b 18 (b 15 (b 13 jWn (b 14 (l jWoo) (l jWop))) (b 16 jWfd (b 17 (l jWyE) jWAli))) (b 21 (b 19 (l jWAlj) (b 20 (l jWAlk) jWz)) (b 23 (b 22 jWC8 (l jW7L)) (b 24 (l jWAll) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWoq (m (-36076109) (v 2))) jWAt) (m 1625603136 (v 8))) (m 57056429 (v 9))) (m (-21936160256) (v 5))) (m (-31656380) (v 1))) (m 49472674 jWA)) (m 5095207 (v 3))) (m 181519994 jWC)) (m 5857828352 (v 6))) jWAIN) (m 5921381 jWG)) (m 1327177 (v 0))) (m 267704 jWE)) (m 982026 jWB)))))))))) (l (j jWJ0 jWBKg)) (l (j jWU6 (y jWiM))) (l (j jWBKh jWBKi)) (l (j jWU6 (y jWJT))) (l (j jWBKj jWBKk)) jWSf (l jWAIY) (l jWBKl) jWAN jWDG jWRV (l jWBKn) (l jWBKm))
private def bKR:=tree85 d (fun i=>[p0,p1].getD i p0) (fun i=>[(bkCp),(vWq),(vNS),(vSA),(bkCq),(viR),(vD),(vFA),((fun t=>jD (t%268435456) (t >>> 28))),(vFB)].getD i (bkCp)) vA 4 1 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (bKR 0xc63294a54618a0e30450718628354618a0e30c506a528436e2c80b642903006c4f4033024c37707580000041a5dcf1721ad2747ff9470b2e4f6f02b07fda5dcf1700c2bff493588cc49bfe19696c60ad1c67911110c74013ca70f56151298f24931f18228b8c1145aac6081ec931116300fd0f4e25ffc07cd082fd44023e17abe9a72364026011f0bd5f42075536de14104ec0048ab8d2c010b849f5c0118cd8ff407fdf6c2612b058423464223e078b1141c50890e2840f61f) (d 3 (bKR 0x3294a54618a0e30450718628352e8b29a819b8875a080a920260a80a720687a088ab3eb3214a8c19088709e304516a52a30451718228b8c1145a912d6b643ff01f81df813a0082b6f802880918c97a783837e00000062c06bb7c319fb85e5299c7046c06bb7c20568e33cf05749d77ff02d2d3260f3d9aca01f6379a794e1eac295d994e2499f8c1161c6081ed4a52a30c5071822838c3141aa30c506257618922e3f4601b80a364b839c0000010a987e269b03d33b009f1fc028ffaa61f89a41b0c7030c6d1c4d5ff070f0fe0270077e85e054824a38597279a440f02ed3fe88065416c04817529518228b8c1145c608a2d563040f629) (d 3 (bKR 0x5294a8c3141c608a0e84c84baea6a06ee21ce8202a480982a029c81a1e82266cfb148b223064221da792abe683beba26bae21cfa020229280a20227201a07a0226fa4520b208c1a0887c9e021398aaba26bae208780cb79c7851e8089967ed380b03d33bb808f73593ff80681e80882aa1299c70581482c8233c8222da7355e3675c77feb5a113d6a08fb484fe0100241852bd001da2de9e2d220049e26970d1015d275dff8488c0a00783c286c67411a34111a93c8f13a00098dff8242d0080b23038391f8fe014015e0b3d0760077350e03b80c4127811e0406c3dfa13f000000511f488441d37ca476914486d1081d54db7105dd867fe0878797411b3ae3821e7c8f9380a444c1c18cbec01e606d40977e22041581804b721e2e424fd0d7fe02280405830657aa30451718228b529518228b8c1145c608a2d48280fd76b89350dfa0404a4e012720341e8110aa9f4cc8290b211833110e53c608b0e3040f623) (bKR 0x3208c281fd76ac93501fb885fd06938049c80d07a0442a9010a4d2907cce68322b052519d31111d38a207f45a8205408eca17f21d28310438242682525a874bc81928811880749d163284102a047510bf90e9418821c121341292d43a5e40c94408c40374ea529421504b6c8b501270436e2c802d90a401b4054f0023ed2c3533fe00930ddc0970c5ef12827e0000008031198937fa9e9d7b58019e98f41ad2747e618bde2520615ffa49919696c608131ab7c4ea6e7fff449e9f22d7dd073d141040562151943af20234a940c408582449507486451824100ed3e9aa1e7ad13a22408f932d412ed213f004a94830a57c768b7a7969249e26971a2644c0cf07850da466cc44544f1bf1f45a01dff8305e0202c6c0e0dc7a2e28b7261274508205408f0b19412e3a13f2046a6d06208684a2538710b97d1928ce18808e9e45afba0e7a282080ac42a32875e4046936818810a84912a0e90c8a3048201da7d5ea5c47879eb44e889023d01203cffcb504b809cb8bff84fc012a817d783ffc000c13717a004406bff7b2a44c0c00bf1dfdb48911880d69f1646f87c0d9f01dff86178101635070723c5da42cfad09d0898c94b504befaf07fe13f8012a48cfdc2f65fa0a838ec8c88c0a3cf66b2c095d994e28cda088b49c9701a7e03017fe02540c048d41c1b8e22041581804b78c1141c608a2d518228b8c1145a94a8c1145c608a2e304516a8c1161c6081ec883bf027807d43d389403e0415b7e0bf00000072536c0b645f5e0fffd71fc02800994db02d80ad1c679f6ba4ebbffc2d2d327070d496036b4b6d913d0a1d90259080912576653c05101238250ba94a54608a0c4502a03f5103fb285fc86da0c410d0929a09496a1d2f20642084408c403a4f18228354608a0e304506a52a3045071822838c1141aa30458718207b5294a8c114188a02bccb0a217f906da062042a1229a04a25a43a2f203208208812080729e304506a8c1141c608a0d4a54608a0e3045071822835460890e3040f657))))
  h (by decide +kernel)
end C322
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uC3u {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:auxSpec.low*H+auxSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩ k r e w a G c b v i p T u z L xT yT e+(982026)*yW:=by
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
 let q_div:=4*(k-r+w)/256
 let qT:=T/4
 let mG:=G/256
 let mG2:=mG/2
 exact ubX.IP.C294.test (tYrL G L T a b c e i k r u v w yT yW z)
  ⟨⟨⟨⟨⟨⟨hrU h,hrL h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrB h,hrS h⟩,⟨hrK h,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨hrO h,hrH h⟩,⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),⟨apl r w hw,
  (show (-1536)+(-1)*yW≤0 from (by clear * - mix;simp only[auxSpec] at mix;omega))⟩⟩⟩,⟨⟨hrD h,hrJ h⟩,⟨hrE h,⟨(show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-36076109)*b+(-100000000)*v+25400049*k+24736337*r+(-18480006)*u+(-19641130)*e+(-6256331)*w+11441071*c+100000000*T+(-22375366)*G+5921381*z+1327177*L+267704*yT+982026*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨(show ((-64)+k+(-1)*r+w≤0∨(((-128)+k+(-1)*r+w≤0∧(128+(-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∨192+(-1)*k+r+(-1)*w≤0)) from (by clear * - bin;omega)),
  (show (((k+(-1)*r+w≤0∧(-3072)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨(64+(-1)*k+r+(-1)*w≤0∧((-64)+k+(-1)*r+w≤0∧(-3072)+(-1)*yT≤0)))∨((128+(-1)*k+r+(-1)*w≤0∧(-3840)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((320+(-1)*k+r+(-1)*w≤0∧(-1024)+(-1)*yT≤0)∨(448+(-1)*k+r+(-1)*w≤0∧(-3072)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega)))⟩⟩

theorem uC37 {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near auxSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩ k r e w a G c b v i p T u z L xT yT e+(982026)*yW:=by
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
 let q_div:=4*(k-r+w)/256
 let qT:=T/4
 let mG:=G/256
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 let M_m:=min u0 u1
 exact ubX.IP.C305.test (tYrH G L M_m T a b c e i k mG mG2 r r_half u v w yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrC h,hrB h⟩⟩,⟨⟨hrT h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩,⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩⟩⟩,⟨⟨⟨hrG h,hrA h⟩,⟨hrO h,
  (show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨(show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega)),
  (show c+(-1)*G+256*mG+(-512)*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*c+G+(-256)*mG+512*mG2≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩⟩,⟨⟨apo k r w eq,
  apn k r w eq⟩,⟨apB h eq gap vv,
  ap1 L hl⟩⟩⟩,⟨⟨⟨(show (-256)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1;omega)),hrD h⟩,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-36076109)*b+(-100000000)*v+25400049*k+24736337*r+(-18480006)*u+(-19641130)*e+(-6256331)*w+11441071*c+100000000*T+(-22375366)*G+5921381*z+1327177*L+267704*yT+982026*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show (256+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0 mc1;omega)),
  (show ((-256)+G≤0∨(-768)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩⟩,⟨⟨(show (((-255)+G≤0∨(257+(-1)*G≤0∨((-256)+M_m≤0∧(-1280)+(-1)*yT≤0)))∨(((-512)+M_m≤0∧(512+(-1)*L≤0∧512+(-1)*yT≤0))∨(((-768)+M_m≤0∧(512+(-1)*L≤0∧2304+(-1)*yT≤0))∨(1024+(-1)*L≤0∧2304+(-1)*yT≤0)))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=256;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega))⟩,⟨(show ((-256)+G≤0∨(-1024)+2*M_m+(-1)*yW≤0) from (by clear * - mv1;simp only[auxSpec] at mv1;omega)),
  (show (((-255)+G≤0∨(257+(-1)*G≤0∨((-256)+M_m≤0∧(-512)+(-1)*yW≤0)))∨(((-512)+M_m≤0∧(512+(-1)*L≤0∧(-1)*yW≤0))∨(((-768)+M_m≤0∧(512+(-1)*L≤0∧768+(-1)*yW≤0))∨(1024+(-1)*L≤0∧3840+(-1)*yW≤0)))) from (by clear * - mx1;simp only[auxSpec] at mx1;by_cases hx0:G=256;(specialize mx1 hx0;rcases mx1 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩⟩⟩,⟨⟨⟨ubK mG2,sep85 mG 1⟩,⟨sep85 k 44,sep85 r_half 63⟩⟩,⟨⟨ubK v,ubK i⟩,⟨ubK b,ubK r_half⟩⟩⟩⟩

theorem uC4L {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero auxSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩ k r e w a 0 c b v i p T u z L xT yT 0+(982026)*yW:=by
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
 let q_div:=4*(k-r+w)/256
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C319.test (tYrN (0:ℤ) L T b c e i k r u v w yT yW z)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrR h,⟨hrI h,hrC h⟩⟩⟩,⟨⟨hrB h,hrG h⟩,⟨hrA h,⟨hrO h,hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,
  apa⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrD h⟩⟩⟩,⟨⟨hrJ h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-36076109)*b+(-100000000)*v+25400049*k+24736337*r+(-18480006)*u+(-19641130)*e+(-6256331)*w+11441071*c+100000000*T+(-22375366)*(0:ℤ)+5921381*z+1327177*L+267704*yT+982026*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show ((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yT≤0))∨(64+(-1)*k+r+(-1)*w≤0∧((-64)+k+(-1)*r+w≤0∧(-1024)+(-1)*yT≤0)))∨((128+(-1)*k+r+(-1)*w≤0∧(-2048)+(-1)*yT≤0)∨((192+(-1)*k+r+(-1)*w≤0∧(-3072)+(-1)*yT≤0)∨(64+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),
  (show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yW≤0))∨((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(256+(-1)*z≤0∧(-1536)+(-1)*yW≤0))))∨((64+(-1)*k+r+(-1)*w≤0∧((-64)+k+(-1)*r+w≤0∧(-1024)+(-1)*yW≤0))∨((64+(-1)*k+r+(-1)*w≤0∧(-64)+k+(-1)*r+w≤0)∧(256+(-1)*z≤0∧(-1536)+(-1)*yW≤0))))∨(((128+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yW≤0)∨(64+k+(-1)*r+w≤0∧(-1024)+(-1)*yW≤0))∨((64+k+(-1)*r+w≤0∧(256+(-1)*z≤0∧(-1536)+(-1)*yW≤0))∨(128+k+(-1)*r+w≤0∧(-1536)+(-1)*yW≤0)))) from (by clear * - mix;simp only[Zero,auxSpec] at mix;rcases mix with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega)))⟩⟩

theorem uC4P {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→auxSpec.rest*H≤yW) (mainW:G=H → Main auxSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩ k r e w a G c b v i p T u z L xT yT e+(982026)*yW:=by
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
 let q_div:=4*(k-r+w)/256
 let qT:=T/4
 let mG:=G/256
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C322.test (tYrL L a b e i mG mG2 qT q_div r r_half u v yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrI h,hrC h⟩⟩,⟨hrF h,⟨hrB h,hrY h⟩⟩⟩,⟨⟨hrK h,⟨hrG h,
  (show 4*v+(-3)*i+b+(-128)*q_div+(-5)*r+1536*mG+3*a≤0 from (by have h_0:=h.so;clear * - h_0 hc heq hg hb hw1;omega))⟩⟩,⟨hrO h,⟨(show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hc heq;omega)),
  (show (-2)*qT+(-1)*u≤0 from (by clear * - ht;omega))⟩⟩⟩⟩,⟨⟨⟨hrM h,⟨(show r+(-2)*r_half+(-1)*e≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),
  (show (-1)*r+2*r_half+e≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega))⟩⟩,⟨(show 1+(-1)*mG≤0 from (by clear * - hg hc heq hw1;omega)),⟨aps k r e w a _ G b v i hi,
  (show 1+2*r_half+e+(-512)*mG+(-1)*a+r≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega))⟩⟩⟩,⟨⟨(show 512*mG+a+(-1)*r+(-4)*r_half+(-2)*e+(-1)*i+4*v≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),⟨(show (-2)+1536*mG+5*a+(-5)*r+(-8)*r_half+(-2)*e+(-5)*i≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),
  (show (-1)*qT≤0 from (by clear * - ht;omega))⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-1)+(-4)*mG2+mG≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hc heq;omega)),
  (show 1+100000000*i+(-36076109)*b+(-100000000)*v+1625603136*q_div+57056429*r+(-21936160256)*mG+(-31656380)*a+49472674*r_half+5095207*e+181519994*u+5857828352*mG2+400000000*qT+5921381*z+1327177*L+267704*yT+982026*yW≤0 from (by clear * - bad hp ht hc heq hg hb hw1;omega))⟩⟩⟩⟩⟩,⟨(show (2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(1+(-1)*a≤0∧4+1536*mG+3*a+(-5)*r+(-128)*q_div≤0)))) from (by have h_0:=h.q.hv1;clear * - h_0 hp hc heq hg hb hw1;omega)),
  (show ((-1)+mG≤0∨(-768)+(-1)*yT≤0) from (by clear * - ruleT hc heq hg hw1;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩⟩,⟨⟨(show (((mG≤0∨2+(-1)*mG≤0)∨((64*q_div+r+(-2)*r_half+(-1)*e≤0∧((-1)*L≤0∧(-3072)+(-1)*yT≤0))∨(((-64)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(-3072)+(-1)*yT≤0)∨(((-128)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧128+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-2304)+(-1)*yT≤0)))))∨((((-192)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(192+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-1536)+(-1)*yT≤0))∨(((-256)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧256+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-768)+(-1)*yT≤0)))∨(((-320)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(320+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-1)*yT≤0))∨((448+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-3072)+(-1)*yT≤0)∨(((-384)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧384+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-1024)+(-1)*yT≤0)))))) from (by clear * - mainT hp hc heq hg hb hw1;by_cases hx0:G=256;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  (show ((-1)+mG≤0∨(-1024)+(-1)*yW≤0) from (by clear * - ruleW hc heq hg hw1;simp only[auxSpec] at ruleW;omega))⟩,⟨(show (((mG≤0∨2+(-1)*mG≤0)∨((64*q_div+r+(-2)*r_half+(-1)*e≤0∧((-1)*L≤0∧(-1536)+(-1)*yW≤0))∨(((-64)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(-1536)+(-1)*yW≤0)∨(((-128)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧128+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-1536)+(-1)*yW≤0)))))∨((((-192)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(192+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-1)*yW≤0))∨(((-256)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧256+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧768+(-1)*yW≤0)))∨(((-320)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧(320+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-512)+(-1)*yW≤0))∨((448+(-64)*q_div+(-1)*r+2*r_half+e≤0∧(-1536)+(-1)*yW≤0)∨(((-384)+64*q_div+r+(-2)*r_half+(-1)*e≤0∧384+(-64)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-1536)+(-1)*yW≤0)))))) from (by clear * - mainW hp hc heq hg hb hw1;by_cases hx0:G=256;(specialize mainW hx0;simp only[Main,auxSpec] at mainW;rcases mainW with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),sep85 mG 1⟩⟩⟩,⟨⟨sep85 r_half 89,⟨sep85 r 179,ubK i⟩⟩,⟨⟨ubK b,ubK a⟩,⟨sep85 r 170,sep85 r_half 85⟩⟩⟩⟩

theorem uDDm : MixRules62 .aux 256 ⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩ (982026):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uC4L h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uC3u h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uC37 h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uC4P h lev hb hi cost ruleW mainW
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkC7:=rows85 38 0x4d9df60401d0697df00525d2590011fc828500472582a00154eadb1006df0eae4011f42345006127741c01bac4deb00762b3e4001393da9f004e31ebcc013ba3a27005c2ca7840368bb9010084356eb402751fed900ac4925b80364b526d008f0d17fc0366fe7f900a114255c02abfcfbb00aff052900332dc8cb00947576840277bd10300f2e2a24c059682eff01b8cd07fc07924db5b012cf362fc07ff275fd022c73a83c08218cf6a02338848fc09679b17f023812a6f413a8ff6cf04b21e84fc2ea5959ff2279b46ffc00064ab7d000108898c000408c3b0001569dcc0004f3bcf0002c9ba64000d5f3330002a8e8c4000fc25a00004367acc001f0b5790004080bcc00142bd2b000791abbc0014052cf0006d1c63400308b46b000d9d41a4002faf07f000027ae380000d3a1300174ed80c005d4b2b30017b4a408007a4fdad001ea349d40042dc003001a10a3ec004b3cd8b0019597e5c0062cf89c00107db5d400db05fc70025b5c0f400a477cab00247ec7ec008d714e7002218df1400b9e48ff0021568dbc00016c8830046553ff401b81626b00591ba3ec0164574f3007511df2c01623127100792e3d4401b0dc9390000f8094c00030692c0000c031ac00032775300008627bc023243b7f009d13e1dc0333606770089e6d1bc02a9d5b6300881ec06c03096cc21000122a68c06eaf5c39000100423c00060e22f0000123ee4067b23c780371053ffc000a076660003488aa4000e2ab890003588a84000c61587000642d358001c49dc70004a9c750001ea9c13000ac8eac8003c5a75d001f0129fc006e0589a00118f7b1000446f5a9001646e8f80069a98da001fa96944006a645f3003a315e6400966da38003dd3f63c009a305e1000002aedc008cef718003af22edc01bbdddfd00797151240206ed3f90084d1f1c002471960b00006ebf740001bc96f01367d91440013b33fe00076cf8500003f1528032f5474fc00228f3090008082a6c00240e4ed000d0851f40041e41e00019abd57c0007e2a5100000112bc0059882d7002275078800816b018002f61613400927ccd3003093ba0c00086cf59000371053c019dc61cf005bfaff6c0160552890048b557f4011d8bfef004907a9e4018258c91005ec2c26c0003b85590007c49454022c73a83009969af6402288120000d86e49cc0033b8c39000f0b19a400259e6c5000bca095c0001f012900004313dc005ce1e5f00108204f4007f8097f00197aa3a400654fdaf0010e2a47c11d77986400231ef62400b8594f00032a7ed7c00122770d0004812a1c001b3f9d7006088f4600006b115000018c2b0c03ff93afe008a42fb480313873b600033f070c007f4c603001eaffbf80078dfc7b00008444c4004b21e84001db34c7c0070919df00001ad4bc0bfebb0fc002f69481400b22ba79003a88ef9400c9292f10070b2dc740113cda37007b12250c0123765c500085b80040035322f90002857a54000a029670003c8d5dc0000067070011d83d0c004431be2001e2d3aec0075e45db001d5dc7ec0639dd3000005b3f234001a10a3e0033233a7400bebc1ff45f8606ffc0002ad3b900009e779c00000ce0f0047868bfc014acd7d500546d367c018365ca8001d18af300046b8a7300148f43bc000691154008bf0c0dc03757ae1c00deb031c80200420030000080c9c5d4b2b3ff002590f42405ae2adf5016c53f3740032169ad000862d4ec09d5af22900451925ec01238cb0500009765f80010c5a9d000551d18c008a324bd002ea5959c00dc0b135002e0ac2a8009c63d79000bb4fcb4004e4f6a700927ccd3c0008101790000283f1c000193ba90000c93b9c00228d72200f81a1e040304b19230027e5a3b400825333a0000507e3c00c386ee2002f8a8a2c0003b6cdb0011af0e0c0014133f20004a4812c000bd3f7a000100f65800076d9b7002c8dd1f4009c9ed4f00004f5c740028eaa540061e3451c0178d5ebd000503b334001feae950036eeccf4036aa611100920f53cc00442ef89000a9bb2ac000807b2d00586b464c00060d259000180635c003fd5d2b0061be66c00009153470003893b8c021349baa00001a74240124f99a700235e1c1c000da38c6004008400400b118938000080211c00030711700138c7af00006af99900008118740004bb2fd
private def bkC8:=rows85 38 0x1262b964004d08c304019ad96570062f2253c018ac142b004c128188012b6332b0072fe844001f5409ce00401f0d800125ac2cd0041aea81401022f78f006060347c0126cb4f30049661dfc0131945a50056634dfc01bbcce8500421ab75801a964339004548f40801740df7f006771873c013a8ff6c0060e43dfc02a2cefd80081ec6b0402b4ece5700849d7dfc033b8c39f00813b7634023243b7f012642c8fc0521d93e3010af4f54c04d95256f0404c87a9c179ec9dbf06163435fc2e4ea793f0cb9ecadfc24801ce5f157b03bffc6c96a4dbf736f879ffc0005ada510001f043fc00055ec0e00010d9eb0000837a0d0003068144000fdc56d00026f45480010722830007abcce4001a4159e0006d864680020d368f000820d04c00253075a000836dee4003471d910009e3ce740024ed4d1000cf428880022d37cf000dc3448400210409e0000311c6c005a6590100189670ac0041b6f73001180e69c0056d8aa90013ba2c3c005274fa900137f3cb8004573d61001977773c0065dc1e1001365495800b5aeb58003b89de0000e629379002d2e5cf000a9608fd00312ce15c00c6ec3cf0020914a24008a3bd37003ae90d5000eace30500210409ec00a288dff002e70f2fc0083c83c1002b700a4c0186dbdc30063761e7c0103d8d60004ee8b0fc0149d3ea700000cc8f401e4779230000cfc1c0000375fbb009321647c03ae90d530089d8e18c032e91cfd00d693a3fc0005d9e440102d763a400090d6a60002af6074000a3bf7000002170f0001286e0b0007e8856c0017ca71900076b43c4001609f8000051f08880019ea39d00067e0e1c0010d9eb300047b2fe4000147683000c2a57340024c85910008ebea98002faf07f000eed31c4004a051440011d7d534007cb40c10000de4b7f91d1e27ff002b2c817000c36dee1002d3b9e4400f0f083300201c506400ba06fbf0031860ee4009b2a4ad002f3d93b40004bb5ee00019d8dfc000579e9e004a359bec011d7d53700441cd868017a42bfa0002f94e300009878e2008ef29554021e6160b00a53d45fc023c345ff015c332c7c04aca02bf0004de8a940015de6000000a3b41c002c11b83000af090200021d444d000a0aec800020764690016b448200071b57c70000163de4008bcdb540026fe797400e474789002774587c00a4e9f530032ee0f0c000976bdd00033b1bfc0009b05d1000229bd540008aef2f00621642fc01179b6a9004ed3a12c01e1e1067006c4503d8014b89baf004d82e8fc011e1a2ff0004990b200010ea22600ec09447002751fed900d92d49b4003179129000f1710ac003a59812000a883304003e0253f01107361ac0006216420165a0bbfc0001d58290017d318e0006d8646b001ad3419c007c04a7f0002c11b800000f809400310b217c008ebea9b0000eb092800bebc1ff0024d969e4001d7a611000677187000002c7bc006ef777f401d0697df00525d25900033b8c3900a5c4dd7c0228cf33800ac4925b80008472530002c11b74005cc07e600107907800011e22bb00003ab0500116a5b1f00675f16a00206ed3f90013b871d00089d41e200316b1688002779b9d000df4aa680113a83c5000108e4a400058236e001169be7c0018a6e29000003b4f80030301a30008f115dc0026f454b0005591ad8001477ee10004dccac00220e6c3500299b4c84008aa3119000832258c002c13f010001740df4000082f670005823704005a773c800108204f400075849500014c3e64000535c4f000079231400b8451120006fd7c40001eb3e52001738797c00085de8f000147683c000295aff000be538cc00004e406003da1368c0015e7a7b000651b834005a124790017d783fc00067e0e10063bc750c0012ed7bb00067637fc036972eb70002bcf4f4000cfc1c3001b3719dc0000417b30000584c340001d6124002d689044002045ef100003c91880008c07340036c3235c00af09023002b4ece540060603470015a76728014cda64300723a3c4c0137f3cbb0021275f7c00451de9b00f0f0833c00014ad7f00007c04a40001bafdd01b1140f6c052e26ebf00006f25bc00086cf59001093afbc001bbcdda00046039a4005336990
private def bkC9:=rows85 36 0x86b2fd700d21e74b00e0ae3e700cb1aa2f00a60b96c00acab07900c05150100a6ff883011e5561b0106c33d001129e65f01eeddabd021c85ee80301badff03c1644770233f63fe028e4083d023caac37023c25c530605165df0673131ff0f1e5d81f0ad13a6ff0e106bfff120a613ff190fb3fff00028cbfa00040a68d0006fe7970004203190004ee70500068cd3b0006946df0007acbc70008d21c6000a41171000ee32c90009dce0b000d19a77000dfbdac00131eca0000062a83001072a47001bf7b590012c46f300006a64f00265258600291046d002466e6b0021ebf0d003d06a2b003ddb1b70035649e80024d62d5002b109a0002c2d5c100338087f0000b0a14004907fe4005197f5f0048cdcd700548434500784532f005521b05004d1a585004c29fd1005facfd3004edd497005b3dde5005f5ba0d004d433b100627a3af0001d98df00cc50da700cbc132d00c16fb8f00a3dbabf009d73f7300ed1b6f500013122b0152fd98701de52da101a660c3c00002776701c73e4820233d8a70036550401047bfa0b7051461dff00065f98a06ac93d1f000423c7d000726d0708265a337000c87d9f001983a7c20ac82fff3583eefff001a47fb7001ac1f77001b5c8ef001b283f4003d986a40023bad17003c2299700268d2c2003583eef0026a19d80022032f900731818f0068896b4006725b640051edd5f0002fa3c1005f71cb300521641000565583c00947441f00f71be7f0005208b80007719640113eab7d0146f20770120a613f0169d4b3f017d783ff000c5f05702ce6c2990209968cd02210c20a073efe007043d7e1bf00180dd6f000076637001e83515001eed8db00121ad4d0015a274d002a90d82002bdd87f007c1c34e00768db7a00716a4a1269303fff00f05911d008f7f41600addcd9900f1e5d8100ef296d000bec0fe301b2a82000016732a3003dc2bf80026700700033143690078f2ec00bcd01fff000e106bf00a37903b00a28c3bf0002f34070013f6ecf01673614c0007a63f00005a752c002fd67e900020d049001cc606300a7652d0001106bcd011efe82d0028de40e0008407c7004eb9fb9004d481950007c7a6400058028900070835f00bebc1ff001ee21420010f5f86002fd515c0019c2b31000e6303100a4f48e9003dc6f9f000013bb301cfbf80100196354500450c57f002ac45c7009c2ea69000009dd90008eeb4500251d10700beb741b0010f30190019cc4c700031386e0006270dd002414c2700269303f00148823600198a1b40004775a200482984f00003b31b002b44e9b0022889b100128e88300e7dfc000104cb4660051bc81d00579669a000004cbb00010682400017d1e00008835e6005f5e0ff001ee37cf000c06eb7001a51b7f00062f82b0056ee6cc0020d368f00002376f0001614290005e680f00026245700090d6a600b5aeb58
namespace C260

def g : Lean.RArray Formula := (ebD (y (b 8 (b 4 (b 2 jWwq jWG4) jWBOD) (b 12 (b 10 jWAnP (b 11 jWCH (l (a (a jWCE (v 3)) jWT)))) (b 14 jWAIb (b 15 jWLn (b 16 jWDo (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOQ jWAt) (m 26260695 (v 9))) (m 23741686 jWA)) (m (-6885717) jWC)) (m (-24551319) (v 7))) (m (-16855969) jWE)) (m 3505357 (v 6))) jW6) jWAJz) (m 1049636 jWF)) jWAJ0) (m 1587340 jWB)) (m 1057551 jWG)) (m 7415666 (v 4)))))))))) jWAlq jWoV)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 1 (bkC7 0x69403d1a82f981a2933260900686c46a0aa00a77106d351f1dd0dd82242b23ab2e9322a33eddb9d9162ed3f2de3722110e9d112) (bkC7 0x3501b0501864c470bf102d600d5f3334840549fbf1a3064150b182c20758afaf010cdd0442d0e1c212)) (vOV 0x41c70ca14588b))
  h (by decide +kernel)
end C260
namespace C261
def p0:=vd6 0x9c7c7ea5d0210804b85f9581
def p1:=vRX 0x4393cd4850172600c1
def p2:=vPz 0x7facf05
def g : Lean.RArray Formula := (b 4 (efE (l (y (b 13 (b 6 jWAi7 (b 9 (b 7 jWAW (b 8 jWEq jWt)) (b 11 (b 10 jWD6 jWF6) jWAa9))) (b 20 (b 16 (b 14 jWDv (b 15 jWY4 jWY5)) (b 18 (b 17 jWDl jWbu) (b 19 jWFr (l jWyx)))) (b 23 jWwZ (b 25 (b 24 jWCo jWHk) (b 26 jWY6 (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-35747781) (v 6))) jWAv) (m 26260695 jWA)) (m 23741686 jWD)) (m (-6885717) jWB)) (m (-24551319) (v 8))) (m (-16855969) jWF)) (m 3505357 (v 7))) jWBw) jWAJz) (m 1049636 jWP)) jWAJ0) (m 1587340 jWH)) (m 1057551 jWJ)) (m 7415666 (v 5))))))))))) jWY7 (l (j jWEa jWAWB)) (l (j (j jWCa jWANs) (j (y (b 2 jWWx (b 3 jWv jWJq))) (j (y (b 2 jWQV (b 3 jWSX jWc9))) (y (efD jWCA jWbv jWc9))))))) (b 6 (b 5 (l (j (y jWAgY) (y (b 1 jWyD jW4)))) jWAJ) jWAjB))
private def bKD:=tree85 d (fun i=>[p0,p2,p1].getD i p0) (fun i=>[(bkC7),(vN),(vG),(vAp)].getD i (bkC7)) vA 4 2 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKD 0x46319182c6830c0a9826807c8020afe0e62882c7476de03e94c03e6a07e0a03e0ef34bb84b8904c430885a038aae2601e3206e3341e8a869c19f058e8edbc3ac5bad1d26012fbdfe1f38428391d5db3e14f7810179ffdcd54140440b435f10824885001c55713100c93cfbc46451180540d380cf800ed9f0a7206a39623c0319361831408104c713c3843420c20220001f72483b81efdb34c7f82fe694a00016fd81b902113820405e6fa212f9848b4486ca38aae2791dd11bb02020a9be090393b7915b0ce8598be274e2090e87c93cfbdc75817f3550501102d74460b7c4209221535a21921502c602c2276cf8538d695b05c4e1b411148e47de39dbc1ff34a50000b7ec0dc81089c10202f37d1097cc02164673c0ad8116890d907b73b0f1203bb7fc4ee88dd862177c4f47d0595fc4e9c4121d4e2ed2c93c1fe6b4140882d01fa2305bc4085919ce3b6698fc04a2187b73b0ec650a959400094ce50b89c346222c1d12d6028113d4a10ac0fe5ac12f1104a2165a4d6895b01942a0b1816131d607cc3741c32624241d13ac050220b416b01fcb5825e22094434d6895b01942a0b1816131d607cc3741c02624221cc644b5c0a3485fe581fcb5825e220944284416935a256c0650a82c60584c7581f30dd070c98909075110a54ce2fff95410e9203f00b3678ce12f5136a2da4721f4001c6c9ab64b40052a671794503b40a89013326ae700f34023fc0629e1c8b003fb22cfc21426263e1c4a601f3503f0501f0779a5dc25c4042c8ce7426218442d03db9d8700f1903719a0f455598b1d1db707589e4eecdc025f7bfc3e7084c6b3a90030008a0020481cf8a103198c641a80d828238370e21c25c48241b8710fa2750885a06f4e50e16cdc379cb0a869c19f4466d307187be6be648faacc3a714d7870d9098d4755017490470529532e12ea4da0a52a65f5e6391f41181ceb7088d294f0c64507682a28dacb3ab9040eda7ce4a29e9607c58ecf0f1d2131b4e81f8a221043e08dc0c980fe64c12f9e0f28a0503c627bd4e489c7037a48744e299e10386077c0f85313144e811f1444228dc3ad4f4ec0fe64c12f000004f079450281e313de487c8e489c7037a48744e299e10386077c0f9a31316ce632047c591086d659d581fcc9825e000009e0f28a0503c627bc90f82371392271c0de921d138a67840e181df03e68c4c5b3911a50150b27e772bacffbee8d4e0ef34bbc25f30042c8ce78a2d00ef34bbf11b9c3d3646e408440456ce79ce8c7f8b191bb0a2177c4f22ed3f2de0f71853fc2c02feab89d3a826461c5578306ff3dd25c59b3c67097d4011216d059b3c67c5e48e41f4130c7e77331245116e21cb6525c24c65c5f0dcc4bedc1bf1618f03c7104c703c50890e2840c63f)
  h (by decide +kernel)
end C261
namespace C262
def p0:=bkC7 0xa044a89f0000253384fc417d783ff6274c5d8f28152b35038b08a1d1c0882d0120e1b310
def g : Lean.RArray Formula := (efK (l (y (b 13 (b 6 (b 3 (efD jWAH jWA3 jWN8) jWBOF) (b 9 (b 7 jWj (b 8 jWiA (l jWyy))) (b 11 (b 10 (l jWyz) jWh) (b 12 jWEk jWiB)))) (b 19 (b 16 (b 14 jWl jWAgR) (b 17 jW5 (b 18 jWAnQ (l jWAnR)))) (b 22 (b 20 (l jWXZ) jWxH) (b 24 (b 23 (l jWy1) (l jWy2)) (b 25 (l jWy3) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWCw (m (-35747781) (v 3))) jWAt) (m 26260695 (v 7))) (m 23741686 (v 9))) (m (-6885717) jWC)) (m (-24551319) (v 5))) (m (-16855969) jWE)) (m 3505357 (v 4))) jW6) jWAJz) (m 1049636 jWF)) jWAJ0) (m 1587340 jWB)) (m 1057551 jWG)))))))))) (l jWAHP) (l (j (j (j (y jWBOG) (y (b 3 jWBOH (b 4 jWm (b 5 jWcY jWg))))) (j (y (b 1 (l jWAnS) jWD0)) (y (b 1 (l jWAnS) jWAJ1)))) (j (j (y (b 1 (l jWBMc) jWXg)) (y (efD (l jWAnT) jWMo jWIk))) (j (y (b 1 (l jWAnT) jWAJ1)) (y (b 1 (l (a (a (a jWCI (v 7)) jWW) jWE)) (l (a (a (a (a jWCE jWYp) jWEi) jWBt) jWT)))))))) jW0 (l jWBOI) jWAZ (l (j (y (l jWTz)) (y (l (a (k 33) jWM))))) jWJ1 jWAR (l jWBKp))
private def bKE:=tree85 d (fun _=>p0) (fun i=>[(vD),(bkC7),(vG),(vHm),(vx),(vMW)].getD i (vD)) (vD) 4 1 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKE 0x842484283984ff24800fa53717383d90230e05f8000005339b706911540098b67e46b7d783fe10042303029d92160d05fa4a6e2e6a3d4b39b375321f18388b00d3a10357ccc040df0d089088688081007ae71e18e0443206102980e0a4eb505dc142537173e5f5f399c09f1dd09b8904e98bb1e502a566a0721105a0241c36620231e94cf0db82894d7b679e68047eaed2c93c26e2413a62ec7940a842a0a3ff84e4001299db65e2eba1105a0241c346222e9e2520da44553c2fe27d8143029d9380fc5a826e2413a62ec7940a95926bcd038436390791105a0241c34622289e81ffcffbc0e7e185020011ac0c3fbe9516ff81da48118336225ae136a443c96d00f3471dba0df4a8b7865492d08a09f082402e2af52617c723e8da2040422309edf4a8b7c1fe39ad25b82dd2408fe68047f84dd485b4027f92474654496822813e08245be9516f7965ab03a390fa1b41e38622329e22040780a048f10089082681080807ae7541d3087d9dc385d91197066c44b5a79a38edc446f5a983f5dcb782ac948f43be1e93f6b602f57a930bc6fc21306c41d38420331e4ea81bf043ecee1c2ee4232e066c44b593cd1c76d111bd6a607ebb96f02ac0e98148f43be0f49fb5bb57a930bb42606c40e9c31019cf50224177101af013e4274c5d8f28152b2cfa8e663f18e50c80882d0120e1c310100f21140a81120bb880d7809f213a62ec7952cb3ea3998fc6394320220b40483870c40403c42244a044807e7d4137101af013e4274c5d8f28152b36850185ca1901105a0241c34620211e22040780a048e4248450721f4838cfe870bba80f344ca780001be6e8b69995125a2523be55c515f4cbf0cb2c2e7e84b57d9f6da0f1d310180f109241c87d21c6c9abe00037cdc096de34e137503cd008fecb69995125a08a04f82095cb2d581e3683c70c40553e81105a03f0e364d58031b4eb84fc40aeebdd720c63edf2274c5d8f2815069c0cfacb8f87fe048386cc40543c450220b4018b541c08e4b57d9f09b8812b3e6fe04b6126e84e98bb1e502a0c22d1ae15f4aa9f604adddf0241c366202e9e22040780a048e2f)
  h (by decide +kernel)
end C262
namespace C263
def p0:=vN 0x200d801120040d
def p1:=bkC7 0x36601b550634909f50472099979905826601f310a3928e5141da0a8803d129ee7a026c21e0e47d101c214
def p2:=vB7 0x401b100340020f8040e
def p3:=bkC7 0xf25fa35ff80fd0b7000ffe03f2f694817f8cdc50818e33c13f90c2918a70b471889901a6236446687481e2638446b80df019603bc11a3315
def p4:=bkC7 0x281d99bff80fd1f807f9d4a46bff17baa831d2427ea379382051a88f2310dabb422916e620c54180c70390fa11a3314
def p5:=vXD 0x7fd73010010c
def p6:=vN 0x200c001140040d
def p7:=bkC7 0x11d85ef142043c719c67827f9006982144628e15c4c886c846683a40788c70846b806f8065807781204413
def p8:=vPK 0x1ff09fc1e871f04000a26418142
def p9:=bkC7 0xb7de6cf85de6ba2205a24e2b2177057c7f9f5b83fe20048688909e8b8ca0a822d0b19c10af237e2b7de6cf3a26b413800dc579c8e1b413
def p10:=bkC7 0x16fbcd9f730e09bcd74440b449c5642ee0aa8b42c670d1083c40092213d171941515915bef36799f7000dc579c8e1b413
def p11:=bkC7 0x166e16e6fea86aff0dbcd74440b401b8829f00a13f880121a2242489e6d1b0d171941502ea5959a080dc45cb748e1b412
def p12:=bkC7 0x26e2bf161f79ae8881680371053e01427f10024344484913cda361a2e3282a05d4b2b30f54357f9880dc45cb748e1b412
def p13:=bkC7 0x3a4efb07c56f14200d5c063703fcfa71065dc67827f9006980dad9083c42979b1bc45944490c0c8fd744c0dad9083df9032ee3d066854289d277d83ce0a13047c065807780f1e413
def p14:=bkC7 0xade2c5fe23fba96567fff2a821c47807e9213f5000675291ae9e4e08146620d0c4f69ed08a45baa831390fa1224313
def p15:=bkC7 0x87847cd9806d5418d2427d411c82665e6416099807cc428e4a394507682a200f44a7b9e809b4e47d101c214
def p16:=bkC7 0xd9806d5418d2407d1281fd411c82665e6416099807cc428e4a394507682a2017cf6eaacc21e0e47d101c214
def p17:=bkC7 0x22fc3037fff0f5021c6d807e42403ff107f80000000238009afbda8743cc4b281311f1c2f444d889b020e24bd4e58141020a04d41326314
def g : Lean.RArray Formula := (efY (l (y (b 16 (b 8 (b 4 jWAiP jWwf) (b 12 (b 10 jWfr (b 11 jWG1 jWAI)) (b 14 jWAUi jWAUj))) (b 24 (b 20 jWBM9 jWBNA) (b 28 jWxv (b 30 jWxw (b 31 jWDJ (b 32 jWDU (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOQ jWBK) (m 26260695 (v 9))) (m 23741686 jWE)) (m (-6885717) jWG)) (m (-24551319) (v 7))) (m (-16855969) jWH)) (m 3505357 (v 6))) jW6) jWAJz) (m 1049636 jWQ)) jWAJ0) (m 1587340 jWJ)) (m 1057551 jWP)) (m 7415666 (v 4)))))))))))) jWPh (l (j jWCp (y jWGp))) (l jWAiT) (l jWBOR) (l (j (y (b 1 jWBEO jWAeq)) jWAes)) jWAJ (l jWAI7) (l jWACj) (l jWAnU) jWAX (l jWAHr) jWu jWAZ (l jWAZw) jW0 (l (j (y (l (a (k (-133)) jWB))) (y (l (a (k 134) jWL))))) jWDg jWEC jWAa jW9 jWX0 (l (j (y (l (a (k (-138)) (v 9)))) (y (l (a (k 139) jWW))))) jWcr)
private def bKF:=tree85 d (fun i=>[p2,p0,p3,p4,p5,p1,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17].getD i p2) (fun i=>[(vN),(vD),(bkC7),(vLG),(vFW),(vTk),(vJF),(vBV),((fun t=>jD (t%268435456) (t >>> 28))),(vTZ)].getD i (vN)) vA 5 5 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (d 4 (bKF 0x8208142c33c471837f201a610a4629c2b1b2626506687481e2638446b80df019603bc0f04312120b8ab9241c85120dfa81b41891796624765f968b3f8f572bb3188a0fc8873c894ed43890f17d078e1890a25c55a92944837ea06d06245e59891d97e5a2cfe3d5caecc62283f221cf2253b50e243c0e43e83c70c48512e45134824430c340f04118562b86411de2be3dc00527ba87dc011049211c3ffaaff3eefff6142043c00fa71065dc679c04d48f3cfc1ff90002cd6afbdc86284fba44c853085308066854284000ef15f1d465807781326414248bf398fe7ee898a173bb4390a6e2379a821e224e0afde7f82b83fe20048688909e8b8ca0a8ac8b9cc7f3e67dc22205a070e2098c85c44080b00c091e63d72d5a62c2d582094490388bce665c6ba2205a23beeeecdc1427f10024084484c85c65054564dd3589918e020d41b0dd23a75048522e7c3cbc1d460a30072791de78d01a897034fb9cc7f3ffe1fff483de6ba2205a022500ac01eea4587083c4009221300f7522c3b8c900e731fcfc454564cc3840c7136e6e1ba48d1a098da5d4a5110202c030247a13a31930a911a144121409006c008b0020601c1e2c414641) (d 4 (d 4 (bkC7 0x50807e33c071837f201a610a4629c2b1b2626506687481e2638446b80df019603bc0f04312) (bkC7 0x142a33c06588e306fe4034c2148c53856364c4ca0cd0e903c4c7088d701be23bc0f04312)) (d 4 (bkC7 0x142c33c06580e306fe4034c2148c53856364c4ca0cd0e903c4c7088d701be23bc0f04312) (bKF 0x11411d876e28546780ef11c60dfc8069842918a70a03f132436446687481e2638446b80df019629021898a25c209a59837e72c1f71eaa42409a80db031fc41ff1c12721e625940988f8e17a626c083896f628204145285313150bbca23d09fe28f309e1372a6ecab8332875410980ed031f041fe4036201fe0d8a35c8b815668340e98e64674ee8637726c197037e288d9898d85d669e54539b9e4bcba4b4c3d42909004d400db2e62d000000470093821e607a413161c5e831360083874ca0482814a6584c622f669ca08f25ef87a85212009a801b663c5f8e0127043cc0965004c40f88c2f4189b0041c396f024140a50ac262c1769220dfd1af89ee1f755a921f408f031c4181fea06d4f27040a3011cc5f6845250d86381c94670c484f2ec2441bf8b73a6306deaaa920fa023c1c7a80da4f2382028d0627da08aa20c431c07228c1a090945debae8de51c17f74ed80ffe3b735a0a0b4089031cc381fe2009442401346cc3c09e32d0780a959a85c0008465a5c0894488c48622f0f8969e20200202a3a040100d100dc71229c638f16ef95454901f4011e60419f5006d09e41c1005188310fb40451ca1813905183612130b8881016018123e89a41221861a078208c2b14c83746f28f7004c8f15788ff74ed80fff635043c449c15cc381ff100031f57cee4422004d1b30f919141e141e0151591005d1bca39a17088816823468283c17110202c03024798f5cb5698b0b5608250eb217fa0d71ae8881688acd241770509fc40090d1121245e0d1719415561520d6e392832dbc3748e9d412150ba167c4f874bc640a1b03100a3f23fcf8757950268117049ba94a220405806048f42746326152234288242810826859837e72c1f71ea01f90901b605ff883fe3824e43cc4b281311f1c2f4c4d810712dec504082813504a14c4c572ef288f427f8a3cc2784dca9bb2ae0ccb1d501da05fe083fc806c403fc1b146b91702acd0681d31cc8ce9dd0c6ee4d832e06fc10982236626361759a79514e6e792f2e92d30f50e42400db2c62d000000470093821e607a413161c5e831360083874ca04828026a01299613188bd9a72823c97be1ea1c84801b65fc5f8e0127043cc0965004c40f88c2f4189b0041c396f02414013500942b098b05da48b7a35f13dfe551d24011e5c419f5006d09e41c1005188310fb404504a18618e00e407d0119c612140bb09106fe2dce98c1b7aaba4808f06fea03693c8e080a34189f6822a88310c701c83e8230682425177aca847e1c48b716ef95474960419f5006d09e41c100518511e08c43ed011472860063803901f40460d84c512e3327efbbbb3f87feb21f79ab82831e3a6b132307fc4009021121321345e1077dddd988ca0ab9f906e80881681f3e8262f97143fff4e45e9fd3d00003183b0406d78914e31c78b77caa3a48023cb8833ea00da13c838200a310621f6808a3943027203e808c1b090985c44080b00c091e5f)))) (vTZ 0xf885e6600c89408ffb))
  h (by decide +kernel)
end C263
namespace C1076

def g : Lean.RArray Formula := (b 1 (l (y (b 8 (b 4 (b 2 jW78 jWOv) (b 6 (b 5 jWPn jWAO) (b 7 jWAW jWLz))) (b 12 (b 10 jWAkv (b 11 jWAQ jWCx)) (b 14 (b 13 jWDz jWB6) (b 15 jWIE (b 16 jWK7 (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOS jWAr) (m 27117085 jWA)) (m 22987650 jWC)) (m (-20394673) jWD)) jWok) (m (-9400755) jWB)) jWAol) jWAom) (m 1015957 (v 7))) jWAJ2) (m 907247 jWF)) jWAJ3) (m 910520 jWG)) (m 48697136 (v 5))))))))))) (l jWAGK))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (bkC7 0xb9c3cbfc2f98121510358908382708df0f7054f3ba8e1b770cdf8cbb83c3e006ebf7789481415d9070f715a841efe853bbca9933800de4b7f2270f9f112) (vOV 0x41870c615588b))
  h (by decide +kernel)
end C1076
namespace C1077
def p0:=vF 0x93842340a404
def p1:=bkC7 0x2076469efad8264dff704d82e8ffba4119bea3416fc805e42a2c65e4a9b429ac00026c174734d2100114deab817d08071b57c7d410276ec6e210af4f54f04aa000115de5f8002a20cc1c11a3415
def p2:=bkC7 0x1ee7820ccc5ff7336728a7079e26a1f317c8e82df100093eef81c4ae894780093eef81d09488a980908c10609ab5c4b9848d9c33b8aa09c45580b880a481122415
def p3:=vRd 0x33f070e03f3e0253fe03f8390f780fe5f2c27f97b9738797f0b7000000c4788aee483c83c1c6b6099348f115dd45ef8fe460e43d489d41e2c0f8094c01e1f012990dd7eec61634340535e860811aaf8604d43792df086cf598
def p4:=jD 804618 0x201dcfd57f877847b9f400301419903
def p5:=vAK 0x26f454a03fcba06fbfbcd95256f13fc61634358bfe6ef777f5ebbcc0005bc529c16e859e0000023d779800626ca92b470852b604c65169602e81be18ba06f822987cc08c6183b970b158aee15d5e44035a4e8ff014d71381946e0c0
def p6:=bkC7 0x7b9e6d7840ffb99b394515fe474e05f9133ddc14a705bb83fe2d40df884013732b0cc0bf2267ba129102e11444b0242304ea7116e25cc246d007cb40c1c05580b880a4810a1415
def p7:=vTh 0x5f3c8fcbd85ffc17a183101a8104584
def p8:=bkC7 0x3e0253ff15f986039df17fbb06929703f86dd8b7701f99dc61cfc32567e5c10eb41e467c1be6206dd8b7707bb626d5863075cceb880dd7eef2841027bc8f764a5d8dbe133800de4b7f089c0f1d314
def p9:=bkC7 0x41dcb507fdccd9ca289ff39a07fcbeb48e810f023fa61bf839e2115d19e72129115301211a6f0973091b080067e0e1d947805580b880a4811a3415
def p10:=jD 796171 0x1fef43ffe2471738b00a0602a220902
def p11:=bkC7 0x33601f28a13f5a3585df15fddeeefef09723a0472702b47706f122ba01328a237ff49dc3afdd2528a9824200f2424b992364067e0e1d2fa99480081d4e24b882920f1e216
def p12:=vBz 0x91054030d09181040107d01c
def p13:=vKA 0x6fffdc5939e1000c510848c2
def p14:=jD 792324 0x7ffd0060f
def p15:=vBx 0x26f454b15fc7b2fe7f86b916a5b1f823f503dfa06f000001477698e2462d62d162751fed93bb4c7100f99d7c5a882e81bea30721eff11ecbf922987cc809b2a4ad03c418b1408ce6d6a3546b49d1ff0535c4f0ca37068
def p16:=bkC7 0x7b877e23d97f387fce682de47407f19dc61cc2a69b0360e71115d121f49efcaa69b03603f2a604844f8094ff65cc48d9847b2fe7232c2f471a27524582e205240f1c314
def p17:=bkC7 0x103b234f1bfd92d49b7f81fa410cba8d01f8071b57c7c2f20739251600f2f20174da5358001360ba3a04d82e8ff534900114deab80528a18d701f0ba56214fa253addf1712a800115de5f800a88330711a3215
def p18:=bkC7 0x3dc37f84356eb7f81fca2807e5f42ef23a0439e7039c44574cf3a12922a60484401f0129fe53789731236c73453880ab02e2052411a3315
def p19:=jD 927369 0x4f03c9e7d200041e03fc9
def p20:=vEt 0x254402200826040f
def p21:=bkC8 0x448afe3d97f3fe1ae2a416ea05cc89f493417300f8a71db24b05fcea876c07883162c06c1d40f7eea082f368c33e3449d0f9f214
def p22:=bkC8 0x7903fc6c9d27817fdd7832132f6e30b1a1aca5fbd0b7c4015a115e241dcb50602b482f4428404a64a2430117be3fc87e80540440e9d415
def p23:=bkC8 0x6c9d27817fdd790bef49f732ef3fe775424e06f277ef42df108578447f4c37ca44c5e88508094c94484e4511e888e30a8fc0540440f1e415
def p24:=vZ6 0x43bfb15390002bd482caa
def p25:=bkC8 0x1e40fe36403f94c03eff0dfb59985638dfc9e825f7a16f100ad115e62b504a601f7d0a102564a48419624cf39224294ef43f48e8b74adc3e93eba3a150220f1e316
def p26:=bkC8 0x186039dcf1d27cfa87a20b50e3ae390269031c5087ca2d423f8bff966b004be5c9b4008ee83011e22bb840912ba97086516a11e10d5063540800dd7eec4011e22bb802cd60097098e13b52e1800de4b7c043600f9f616
def p27:=bkC8 0x448f4a27cad87cbe9534f9d1a8f45e1d7f152b54084f8126a00a4852b2085380ed10ab80d520dd82342034409d0109e614
def p28:=bkC8 0x4480fd2881fc7883162c07e80b24cbc37d25875c5482dd40b9913e92682e601f14e3b403cbf9d50ed807c3a81efde33e3449d0f1e214
def p29:=bkC8 0x7903fc6c81ff159969fee7dde879c17f030721eee69dd083c8ef067d911e1678802b420cf599ecc56883b30d77a2fb0a89302532512100b6a9fef53bb29bbc0540440e9d414
def p30:=bkC8 0x1360ba3fe03f1029bd21f80fc19779ff3e07f1bfee76e787ff63ed8a3fe3af1820b7c885f8809c0ad1dd1293020537a43a16e044501ad1e968e08788f499c1a9c929415f6a52ffa08bcda987821a03ac11a3315
def p31:=vKA 0xfee2c9cf0800628820058c2
def p32:=bkC8 0x1e42fefd4747311f2fe1b7bd0b7101f2457a3be07c807c50825474803c8418e39df60f700f08f65fce22709a4e4a6054110e9c214
def p33:=bkC8 0x3040471d603d411f901a3117e6294c7998b7022223fcc8780c3124a04a50d6899b01c604344f84313
def g : Lean.RArray Formula := (efl (l (y (b 18 (b 9 (b 4 (b 2 (b 1 jWAm jWID) jWOv) (b 6 jWad (b 7 jWah jWAQQ))) (b 13 (b 11 jWcG jW4O) (b 15 (b 14 jWGs jWAI) (b 16 jWEf (b 17 jWEO (l jWtv)))))) (b 27 (b 22 (b 20 (b 19 jWN4 jWPP) (b 21 jWKp jWY)) (b 24 (b 23 jWl (l (a jWet jWQ0))) (b 25 (l (a jWXN jWPA)) (b 26 jWAQ jWGB)))) (b 32 (b 29 (b 28 jWRI jWRJ) (b 30 jWPM (b 31 jWRK jWRL))) (b 34 (b 33 jWLQ jWMR) (b 35 jWEr (b 36 jWGW (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOS jWEu) (m 27117085 jWA)) (m 22987650 jWB)) (m (-20394673) jWF)) jWok) (m (-9400755) jWJ)) jWAol) jWAom) (m 1015957 (v 7))) jWAJ2) (m 907247 jWQ)) jWAJ3) (m 910520 jWP)) (m 48697136 (v 5)))))))))))) (l jWBFD) (l (j (j jWCb (j (y jWKx) (j (y (b 1 jWas jWt)) (y (b 1 jWat jWI))))) (j (j (y (l jWAT9)) (y (b 1 jWSV jWI))) (j (y (efD (l jWAUA) (l jW4Q) jWt)) (j (y (l jW4R)) (y (efD (l jWr5) (l jWAUB) jWI))))))) (l (j (y jWBGw) jWAfs)) (l jWBOT) (l jWj6) jWA0 jWAZ (l jWmg) jWBZ jWDd (l (j (y (l (a jWXp (v 7)))) (y (l (a (k 69) jWc))))) (l jWAFT) (l jWst) (l (j (y (l (a jWBT (v 7)))) (y (l (a (k 65) jWc))))) (l jWAO8) (l jWpG) (l jW0V) jWFU (l jWoW) (l jWvl) jWSf (l jWBDw) (l (j (y (l (a jWaq (v 0)))) (y (l (a (k 66) jWZ))))) (l jWA3c) jWAB jWAe jWu jWg3 jWWB jWAR jWAJ jWAP jWYO (l jWx5) jWTD (l (j (y (l (a (k (-133)) jWJ))) (y (l (a (k 134) jWR))))))
private def bKG:=tree85 d (fun i=>[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33].getD i p0) (fun i=>[(vK),(vB),(vD),(bkC8),(vEU),(vDO),(vx),(vF2),(vEY),(vTZ)].getD i (vK)) vA 6 6 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (d 2 (bKG 0x810242952027bf55504b847d40b590c6be44f9aaf4ec639285f4c2f324e8fbcec5387692ba7aa14aea669c909a455f826ec4460480e0cf86889d078f1898ea7c9408068fc09f3d9972f8c23e00000650634e41ebe4d2071fd2b5e21ceaa65317c3b959a14e76726db754203883169dae898b4ed77f658409390572fed2ce48a45f5598a58e6829e6906c14f8ff378ff82c490a786b6d3bb40b14e1203e78e9c366891140bebcb260b882c54eaa1238b6b4b2b0aeaca648881022480f1c28aaa29a928a8268c16287a731227fe8d472ae0f7e2a51376da8213e093500a48a564214e01858d0d7851787aa1a07948ff025920d081a209d0213ca26309fc1837e050818098bfc6c96a4db01fea590ce7e22f37e04781083daae0df3012d137a64b552a88990003e0253c8d93352095c42116ad6b02393d02d606041020314208fbc8efd2a81fe77c26fbd047ee7a039306f8807c88af31f201f8a102523a4c840c702566d4b219ce40afc51f04968162c0a811074e98a0d87c44080b00c092e6a9a10190081e0587040851892205a524a3860a10423a322a2222040580604970d09055309284120247c098022402078181c0624419659) (d 2 (d 2 (bkC8 0x30404f1ea08fc80d188bf314a63ccc5b811111fe643c0618925025286b44cd80e3021a03ac0f84313) p33) (d 2 (bKG 0x1019103b234f0dfa3715bc60807e43447a823f2014a22fcc5298f3316e044447f990f0186249551f90e311d607cd9898b67e33e103b234f744a377c609c86847a823f90052845f8c529c5b8088847f8479848780618492951f851b807184758119b41417cf82051216ef777f7bbcbd9b98137f9bbf7ae2a02f507040df8842bc8704204ee1d7ee828404a23a440b373026e0423ba630c40ca40040e21b45dc80e422089120a8f47c7cf7fc188c0d451108127e552089284222090750320a37acf9bfdeef278751137f9bbfbd38a841c513e2e74b6d88215e58a1009423a4225a010801b16cffe0017b4e7ba0650e4c0e01fa08880f9f5131c4f8881016018125c5541a00848611b07703240d205f0101e5e0211) (bKG 0x901f2251bb8c100f8eb23d411f2068c8bf0078a500f8b704448ff23cc90f030c92504a40266b499b038c10d28c210a0b47c902045e7b276fe57f0f20285ec2de116a5b1f80fc0328dc1b076c04700c214adc1be4113e61bbdddfd926ac974000ba06fb20ba06fbfa05e7b276c0014c3e66418c30773284d83cf1350f035a4e8ff80029ae27ca040628551f901101f2d8071d1274622bfcdd82df15279d02b2093d4213e126a0292814e0ed12ba22ae0d512b684b203420d11420d04c543e0301f3c74e1b34488a05f5e59305c4162a755091c5b5a59585756532444081124078e1455514d49454154f22bf3be07f97f0ddc23efdbf04391384d260df100f910ef52f8d8f900fef30c32b04a474990818e04acc23d97f386e06b4f84a602a0441d386283a9f3120b143d392927cc1b700a4c99ed8cffa410e09d94a25ff4df9108c90edffb66046f40808caa7fec600cee30e7842640027a32aebc19e8cabaff866a409c312048b7d80700b580302011a361323cf8bcf64ed83f98313fa4108b9bf0238841ed5706f3025a4dea4ae096804ccee30e7c26400f8094f46c803cd49386023b242696613d05ac181078e90a0ee7e2413f1b8d3491617f1e999f5860ff6cbf5222e13fd6224057e22f274ecce8608f6fe1a1dde0df51098ca2d2f0032be674d00caf99d3a35889015d7692ba7aa03f3b34c39099e0b53e8d97ea445c3112d53de7444e84284c54b13e2204058060497354d080c8040f02c3820428c49102d29251c30508211d191511110202c03024b868482a984942090123c4623771520272b208f5213e40c214adc65de7fcf49b806c538ed4aea2ae3552b649b804c38e32afd820a8f6f3420bfa3cd127442788506d3e025f)))) (vTZ 0xf85be6600c8940b7fb))
  h (by decide +kernel)
end C1077
namespace C1078

def g : Lean.RArray Formula := (efL (l (y (b 14 (efO jWHB jWAC jWg jWAgL (l jWgJ) (l (a jWs2 jWAi)) (l (a (a jWV (v 9)) jWA2)) jWCn jWz jWDk (l jWAgM) jWr jWm jWAQ) (b 21 (b 17 (b 15 (l (a (a jWA jWG) jWW)) (b 16 (l (a (a jWC jWV) jWF)) (l (a (a jWS jWD) jWN)))) (b 19 (b 18 (l (a (a (a jWD7 jWAd) jWB2) jWBx)) jWDB) (b 20 jWgi (l (a (a jWAu jWV) jWM))))) (b 24 jWmY (b 26 (b 25 (l jW8X) jWHk) (b 27 (l (a (a (a jWJD jWD) jWB2) jWBx)) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWD8 (m (-34619551) (v 7))) jWAv) (m 27117085 jWC)) (m 22987650 jWD)) (m (-20394673) jWB)) jWAFn) (m (-9400755) jWF)) (m 6807778 (v 5))) (m 106807778 (v 3))) (m 1015957 (v 8))) jWAJ2) (m 907247 jWJ)) jWAJ3) (m 910520 jWH)) (m 48697136 (v 6))))))))))) (l (j jWATW (y (l (a (a jW64 jW3) jWs))))) jWJ8 (l (j (y (b 1 (l (a (a (a (a (a (v 6) jWAd) jWB) jWF) jW3) jWBx)) (l (a (a (a (a (a jW2 jWAw) jWL) jWN) jWAA) jWDF)))) (y (l (a (a jWBF0 jWAA) jWDF))))) jWNx jW8 jWAS jWAa jWAT jWAB jWEM)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (d 1 (bkC8 0x5e821c28a6327093885a4e859703540bc91027245c45408829ddf9ad97400b6604c810818e04ac64590e0ee4e69b9c10303f40e9c313) (d 2 (bkC8 0x17b04c53534dcacf9bfd849e210d5048891708a808807144f8b333a0132021018e02561913a98794ee353e0c3ec07e80e9d413) (d 10 (vF 0x888417407402) (d 9 (bkC8 0x7978ef3860e177deb8a808859e20ab31a6ff01aa222e11510e289f1666740264042031c04ac86bc4adcb59ec4e9d412) (d 8 (d 7 (jD 263048 0x7382fe200419) (d 6 (bkC8 0x79b9c11d1ead7a715008859f104354222e08a8cdda038b84ce802640210ee90ed983fb8a6cefb03814e9c20380f1d512) (d 5 (vG 0x868860419405400) (d 4 (vLE 0x1dd320ebd2026ec80f1) (bkC8 0x30607f003323df03f40dda7f301f126cb4f301b2d60c082ccc09a92599770787d2d6825d6670e02ecf22732ac7188c3524e1807c2467506c27a0f1e212))))) (bkC8 0x1e40ff11d4e80e137bd01f8a8110b38886a911711561c513e2e4ce809902101b16cffe00bda73de159f37fb84b643890380e0f1e312)))))) (jD 524806 0xb0dbc9528c0fe1))
  h (by decide +kernel)
end C1078
namespace C1079
def p0:=vF 0x85041940b406
def p1:=bkC8 0x44ae889d085580265ae71169be7f845d41259877fc1da836c45c86a8126057c03f38a9da0f1c310
def p2:=bkC8 0xbd512600dc8abb06ac117105c1f08ed489106822c724109dd3234b690a81104a0e1b311
def p3:=bkC8 0x10817aa24c01b915760d5822e20b83e11da91220d0458e4add3234b690a81104a0e1b311
def p4:=vG 0x880448416409404
def p5:=vGX 0x9f71d4e2e52c04040f46
def g : Lean.RArray Formula := (efL (l (y (b 15 (b 7 jWBLV (b 11 (b 9 (b 8 jWDV jWky) jWxU) jWAm7)) (b 22 (b 18 (b 16 jWv (b 17 jWY jWi)) (b 20 (b 19 jW5 jWQ6) (b 21 jWZV jWZW))) (b 26 jWBNb (b 28 jWzj (b 29 jWPC (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 (m (-34619551) (v 5))) jWAf) (m 27117085 (v 9))) (m 22987650 jWC)) (m (-20394673) jWE)) jWHr) (m (-9400755) jWG)) jWAol) jWAom) (m 1015957 (v 6))) jWAJ2) (m 907247 jWH)) jWAJ3) (m 910520 jWF)))))))))) jWfe (l (j (j (j (y jWAJ4) (y (b 2 jWAJY (b 3 jWl jWMt)))) (j (y jWh4) (y (b 1 jWh4 jWMt)))) (j (j (y jWo4) (y (efD (l jWzk) jWBOU jWKI))) (j (y (efD (l jWzk) jWBOU jWMt)) (y (l jWAIy)))))) jWAP jWAB jW0 jWBC jWAF (l jWAU3) jWJA (l (j (y (l (a jWB8 jWD))) (y (l (a (k 5) jWV))))))
private def bKH:=tree85 d (fun i=>[p0,p1,p2,p3,p4,p5].getD i p0) (fun i=>[(vD),(bkC8),(vx),(vG)].getD i (vD)) (vD) 4 3 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKH 0x84241c4a85e157514487936704dc47680cb31b622e435409302be24dd7f9d8fbf805fdf12e7444e8ed078e9888acf34842a0cb07bc0a61f3300fdc56d811d156910b08b90d098448793674d69a0cf09d6b4b384ba27e4100e2833284c126cb4f38eace305a029ae27c0651b83600ba06fb074e18910cf88844844344040903fe3323de17f79a4255d2a62f24b30efeaf95760e1171288341163924ba812590bdd1af43aabf83a150220941c366222e3c4a467a8e7784fe24cef2a4228f71b2ee33411788a20c822c3925ba461485b4078422a02204a070d20889efacc207fc55a442e07f112baa10a808e97c117528ed41b622e4449815f21968714b444e8ed078e18889ef11020c411024f1090d210a0e61f902fe4680de4b7c95ec381e0cf51cec25e022ea25d545681c3bdcec1dd001bafdd93ea01fee090e0da1b01aa06cd9880c2f38e0c682219038818c07052e343d3b7ef156550be0ff8892e8800f89467a8cb10777706f845ea1822d37cf88ed1022d37cf88db08b906a895b3ac964cbb9ce87681e3c82438bdb864b3f09f804828b7dd128b2ac65f06594194c22f845d4a3b441259877d0db11721aa08f0d17fc06e164739049661dfa352dbdeee747683c78c487678cc8f785fde68a9574a98bc92cc3bfabe55d83845c4a20d0458e482105d4092c85ee8d7a1d55fc1d88825070d9888b8f12919ea39de13f8933bca8a8a3dc6cbb8cd045e22883208b0e48108ee9185216d01e110881281c3482227beb3081ff156910b81fc44ae8842a023a5f045d4a3b506d88b90d5024c0af90cb438a73a3b41e3862227bc440831044093c438e0ab80067a8e76515cf5860d5808343f202b44ee800dd7eec9f513566301ee3b32920b43403792df086c06a81b36622303c84109ad12102f403f84699e1c22e2030a0784644883335e022c7256e991a7dc85408825070e18888cf11020c411024e2125222f403f84699e1c22e2030a024c6448834116392084ee991a7dc4d780a81104a0e1c311119e220418822049c8420540882523263855c40a9f748704fb0c4f083d0327122441a08b1c92424e60f0c5d1ee7323744a5b7f0941c366222f3cc2114a21e68a8110671fb4380fe2b4cddf08b88067d1d0f08ad3377b106822c724109dd8001474ba3ee84a0e1c310159e22040780a049c247)
  h (by decide +kernel)
end C1079
namespace C1463
def p0:=bkC8 0x6d078825c0041c8a0e8e5033c1471c2840cabae24e84791be067803edd8f5a6d38a839cf51a4a90d9b212
def g : Lean.RArray Formula := (efH (l (y (b 13 (b 6 (b 3 jWA4t (b 4 jWAG jWv6)) (b 9 (b 7 jWBG (b 8 jWIo jWJY)) (b 11 jWnh (b 12 jWCy jWt)))) (b 20 (b 16 (b 14 jWGd (b 15 jWGe jWY)) (b 18 (b 17 (l (a jWYI jWJw)) (l (a jWcN jWQA))) (b 19 jWAQ jWET))) (b 23 (b 21 jWhK (b 22 jWDb jWFF)) (b 25 (b 24 jWE3 jWKD) (b 26 jWTX (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOj jWAv) (m 51876138 (v 9))) (m 60228899 jWD)) (m (-24946458) jWB)) (m (-34376036) (v 7))) (m (-42984095) jWF)) (m 7701654 (v 4))) (m 107701654 (v 2))) (m 6428227 (v 6))) jWAo3) (m 60735 jWP)) (m 320519 (v 1))) (m 1925413 jWH)) (m 1446670 jWJ)))))))))) (l (j (j (y (l (a (a (a jWmD jWEH) jWDw) jWR))) (y (b 1 (l jWnB) jWE2))) (j (y (b 1 jWh5 (l (a (a (a jWmF jWEH) jWDw) jWR)))) (j (y (b 1 jWAXU jWFW)) (y (b 1 (l jW96) jWE2)))))) jW9 (l jWpG) (l jWBOk) jWAP (l (j (y (l (a (k 5) jWC))) (y (l (a jWB8 jWS))))))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (d 1 (d 6 (bkC8 0x61bf7dbf09f016130de12e208440e53b218d401f7f32d186fdf6e32c001da7dd5f4c638e6cc58c314f521f01bb2e3ba41912c7c01d6124e002720370e9d213) (d 5 (vF 0x860416409404) (d 4 (vG 0x858419812405404) (d 3 (vF 0x458850407402) (d 2 (bkC8 0x893cf1fc07f940fc84807e53075afe03e25c12e443ec97720a5cfca340893cf1e94b28140c51c2165248508b45813c4d684a81560f9f214) (bkC8 0x449e78ff726205ff34e9fcffb8b504bea01210979096f180893cf1f110200669d3f9e248c058c06e489b4028cc6216c4e780598070810a1413)))))) (bkC8 0x16a1041a09f097502424bc8e50b7acd3a7f3e10289182c60dc8e500f4da124939e05981c20f1c212)) (d 1 (vLn 0x11ef7b50830d6b0612e00000182f9c224ca7d90b302fbddce13547c50151677ec5dbb9bf252727a9d300606190a71507310bf301c217deee7003d05da6b063545f42705f7bb8001fca2d0) (d 1 p0 p0)))
  h (by decide +kernel)
end C1463
namespace C1467
def p0:=vF 0x8b8418407403
def p1:=bkC8 0xe513fe54d617f84fc4b825e41063b443b0344849b1f2ce031da21d810205ba805fe46280946b37d834ebe3af86ef412ae22859414c1ef012a02ac0f1e312
def p2:=bkC8 0x859f640ff27217fc649db425f007142b5f14194847804e804d905180e883d41a42a40f81412
def p3:=vD7 0x1d61257817ed47321ba2a73ac249c02720370654d6140472c261bc12f000001c82991b63c632be4623667fef2525c3ea75632be4619074f7ee310b217fc80ed3ee02e4ea792120943f16d9c01bd6b
def p4:=jD 4547602 0x314d1c91bc5de28f2f7056b095361e7f584920272034003167662e2c261b04be000008805f29c67b84c030aa9005ad1208e097ff1a45c41da7d002358c002fa1c6aa205a5cb9e4c2565c5ad80397f42212
def p5:=vLv 0x490039cbf03fc1854730ddcdc76260e434fc2a39510103357282f63f7d51247c796097c00001a444ece9861e2064603742a92007397e12cd4bbdce144e9bdefe20c4782a013be91d6d0040f2718b549009be770396035deb2
def p6:=bkC8 0x9d4f17de434fdf65c0002358dbf0859ed215203c50da12f8055ae9cc0ca09831ea07c447865553880ea890a1412
def p7:=bkC8 0x23306fa78a9b2f09312a05590c957bee03e25c12e4434403e9325feac1020d3918a0ad962fb8c71a12cd1aea97172e59889dc6ac3de909d212
def p8:=vGX 0xa751d4799ede140215c3
def p9:=bkC8 0xae19963fc44da4a9464807db425c0ab407f146549c811e04e8136467931e051808d6a9eccf59020212
def p10:=vfr 0x1ce3b0ffc100098
def p11:=bkC8 0x26209fdc9d4f27fc47e53c03f16a097a88a6897102cea39c11589231286850409f817b0166038411a3311
def p12:=vHM 0x1086a51413f97f4123f89fc31aadf412f000000821ac3bfd3949b1f2c5de2b1860662b44a18225f023f900857360dea0d3c027b0eac3bde2b186032d1c55b834d5114f893a962901086a4c002c043e0
def p13:=jD 799497 0x3099e0ff2108920140db
def p14:=jD 799497 0xc07ffe1e786108920140db
def g : Lean.RArray Formula := (efa (l (y (b 13 (b 6 (b 3 (efD jWAVN jWN9 jWSA) jWBF3) (b 9 jWAgh (b 11 (b 10 jWVa (l (a (a (a (a jWw4 jWMZ) jWFO) (m 192 (v 6))) jWLi))) (b 12 jWl (l jWtu))))) (b 20 (b 16 jWBOl (b 18 (b 17 jWck jWR5) (b 19 jWZH (l (a (a (a jWxn (m (-64) (v 6))) jWo) jWA))))) (b 23 (b 21 (l (a (a (a (a (a (a (m 64 (v 6)) (v 1)) jWM) jWBm) jWG8) jWx) jWBt)) (b 22 (l (a (a (a (a (a (a jWAj (m 192 (v 6))) jWOz) jWFO) jWJw) jWG8) jWgE)) (l jWoU))) (b 25 (b 24 jWAG jWcw) (b 26 (l jWAEU) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWRT (m (-99927609) (v 3))) jWAr) (m 415009104 (v 9))) (m 146736371 jWA)) (m (-6692713408) (v 6))) (m (-94860233) (v 1))) (m 120457798 jWC)) (m 25852863 (v 4))) (m 190456850 jWD)) (m 7701654 (v 2))) (m 430806616 (v 8))) (m 411406528 (v 7))) (m 60735 jWF)) (m 320519 (v 0))) (m 1925413 jWB)) (m 1446670 jWG)))))))))) (l (j jWPS (y jWRu))) (l (j jWyK (j (y (l (a (a (a (a jWfF jWGF) jWA) jWAD) jWy))) (j (y (efE (l (a (a (a (a jWBy jWGF) jWA) jWAD) jWy)) (l (a (a (a (a jWCZ jWNd) jWM) jWAc) (v 4))) jWw jWOC)) (y (l (a (a (a (a (k 136) jWNd) jWM) jWAc) (v 4)))))))) (l (j (j jWNw (j (y (efE (l jWBOm) jWw jWOC jWD0)) (j (y (efD (l (a jWBOn jWy)) jWm jWD0)) (y (efE (l (a jWBOo jWy)) (l (a jWBOp (v 4))) jWw (l (a jWMF jWT))))))) (j (j (y (efD (l (a jWBOq jWy)) (l (a jWBOr (v 4))) jWGL)) (y (b 2 jWBOs (b 3 jWw (b 4 jWOC jWRu))))) (j (y (b 2 (b 1 (l (a jWBOt jWy)) (l (a jWBOu (v 4)))) jWcx)) (j (y (b 1 (l jWAo4) jWD0)) (y (efD (l (a (a (a (a jWDM jWGF) jWA) jWAD) jWy)) (l (a (a (a (a jWFz jWNd) jWM) jWAc) (v 4))) jWw))))))) (l (j jWNw (j (y (l (a (a (a (a jWPX jWGF) jWA) jWAD) jWy))) (j (y (b 1 (l jWAo4) jWIk)) (y (l (a (a (a (a jWCI jWNd) jWM) jWAc) (v 4)))))))) (l (j (j jWNw (j (y (efD (l jWBOm) jWw jWOC)) (y (b 1 (l (a jWBOn jWy)) jWm)))) (j (j (y (efD (l (a jWBOo jWy)) (l (a jWBOp (v 4))) jWw)) (y (b 1 (l (a jWBOq jWy)) (l (a jWBOr (v 4)))))) (j (y (b 2 jWBOs (b 3 jWw jWOC))) (j (y (efD (l (a jWBOt jWy)) (l (a jWBOu (v 4))) jWm)) (y (l jWAo4))))))) (l (j jWQ3 jWa6)) (l (j (y (l (a (a (a jWSG jWx) jWM) jWgG))) (y (l (a (a (a jWFz (v 5)) jWA) jWgH))))) (l jWoD) jWA0 jWDG jWJ1 (l (j (y (l (a (a (a jW9C jWC) jWE) jWKs))) (y (l (a (a (a jW9D jWS) jWO) jWLj))))) jWAN jWYH jWTR jWgk jWVd (l (j (y (l (a (a (a jWB8 jWM) jWdB) jWC))) (y (l (a (a (a (k 5) jWA) jWdC) jWS))))) (l (j (y (l (a (a (a (a jWFC jWS) jWy) jWE) jWdB))) (y (l (a (a (a (a (k 6) jWC) (v 4)) jWO) jWdC))))) (l (j (y (l (a (a (a (a jWGv jWE) jWx) jWM) jWgG))) (y (l (a (a (a (a jWEK jWO) (v 5)) jWA) jWgH))))) (l (j (y (l (a (a (a (a jWLh (v 2)) jWx) jWM) jWgG))) (y (l (a (a (a (a (k 15) jWs) (v 5)) jWA) jWgH))))) (l (j (y (l (a (a (a (a jWFl jWM) jWC) jWE) jWdB))) (y (l (a (a (a (a (k 8) jWA) jWS) jWO) jWdC))))) (l (j (y (l (a (a (a (a (a (a jWAn jWGh) jWG8) (m 54 (v 6))) (v 1)) jWM) jWJD))) (y (l (a (a (a (a (a (a (k 2) jWHF) jWim) (m (-54) (v 6))) jWo) jWA) jWKq))))) (l jWAo5) jWNx)
private def bKM:=tree85 d (fun i=>[p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p0].getD i p1) (fun i=>[(bkC8),(vB),(vFy),(vF),(vZ6),(vSr),(vIG),(vYg),(vBz)].getD i (bkC8)) vA 5 4 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (bKM 0x145638941451808c081a048f822e101d014091ef3820822d6d2d312ad0a892073acaa89a48a24a8890cc86844840d0247832642c8ffb9313ca359befee8ac33f8b504bea114d09710167194f08e7112309432141013f017b00b300e1022408242e87859f65faf4c23f13fc9c81ff6d097c01c50ad73970522c194847804e804d905180e883d41a42a40f9c4121543c60880e3041162b) (d 5 (bKM 0x2861861a3045171822838c11458d18228b839928fabbcf03f925cb76865e0dcbe8a3a9ea2420d78000002007a9bd3be3b89de003b7a1c0d731642aef0b35cccc238c2b459a004a23a0e6293790f654ba240e5fd088411d7c05e6424b96e00061d08809e2e42407fe5197897140e0d79004990b23f23457bd0ddab7242404090c50e105950e9826b03ae0254055820406242c871861a30c5071862838c31418dac50822c61861a3045171822838c11458d18228b8c11458c30c6d2a51920d7000c42c85fb5a02f43ad9bbf71465847813a04d919e4c78146046b54f667a8d29f3e42429078c3141c618a0c6d62841162b) (d 5 (bKM 0x30c30d18228b8c1141c608a2c68394a8122bf50bfc1bf5d0a82b30553cc9b11a082481e061f13c54d97c7bc4b812a0559064abdf70d7221a201746606b91020d3918a056cb17dc31c684b346ba2b584a9b226c8336c40210bdf909e2121bc39b21bf1360afb6869152464835e01c515b49d8e2865034c447809d52e1e3b38e31bcc58f547cd9890a01e30c50630c34618a0e30c5071862831821a4a946480fc9d80fdb425c04c78ad01fc51941a6447813a04d919e8518ad0cb48cf58f9c2121303c50880e2841161d) (d 5 (bKM 0xc30c34608a2e304507072d58271e9f3728528080342804100c37494a8915f803f50bfc1f78541254ec195f8ac142b8af98d069b68d20f106d815680ba392d5d2c998ca0d3223c8df3c362a77a7632f872767ab521f384242c8713a85ff5b2c5f780fc0046b1b0b3b686903c41b70156d47229cc1940d3111e32a785a7103aa3520f9c312154388482ffca1bf3a60b3897012a281c1af210d1580d3d19ee4848081034e2314384003ad1e93a1635e2cdc1d7115608509890c41cd905fb7d52ec62676d0d2464835e011407cb2c83f712eec51813b1c519ad965781a6223c04e809b5a17269fd5483e70c48620e34618a0e30c50630c34618a0e30c5071862831821a519203f27603f6d0970131e2b407f1465069911e04e8136467a1462b432d233d5a90f9c2121303c50880e28411621) (bKM 0xa08b84074050247e512804602068123dec1c104116b6969895685449039d65544d2451254448664342242068123c16152b9b0dfc859f65d3b9ea0c069ff19fdb425f00ab44041912c7000881c4ecc0649190b165211e11be43e2001d0e93dc5a42a410204121b839973d95b0dfc859f65d3b86ff6d097c0104a1b82e15a463baacecd1c0a0f58b2908f08df218ea401f0ce3c8a4e1ea0d2152074ea090d41e720ffc859f65faf4c23f1bfdb425f007142b5ce5c148b065211e013a0136414603a20f50690a903e71048550e45a11f9310afca781fe2d412f5114d12e2059d473823b1246250d0a0813f02f602cc070822066222787b8c3c20401055c148049004400c198e41040c30c34588a0e9ec2d408745a097a88a6897102cea39c11d892312863ca794141027e05ec05980e10440cc484b0f1622831a2c45071622831861a2c45071622838b11418d1422038a10458cdbf4ff896c1350ac22b49f04a05fd3d06707e12e000000654d1236b22736349009866d403089eedf8fb055d37a9fa0067cb8214d8b5c750cda806261c9a8000be9f30025933c09c0336a0080088f0c0142fe3045864458880e2c411645)))))
  h (by decide +kernel)
end C1467
namespace C1469
def p0:=bkC8 0x90806c5a81fbcf1330bf512f23942de45981c284106827d79357a77040a2460b18372795a043948f32e9cb2dc39e0f1e213
def p1:=v2 0x37ebe20c584c3709b253002fe0000031c42c8580bd9f7ef3fb897703ac249804e406c03af4c23b2b86658e19ad9657a01da7d80c5e44a708d1fb47cbac24ac5767bdf78b3dbbf3e0832258f8
def p2:=vF 0x860415404401
def p3:=vK 0x80580440040a
def g : Lean.RArray Formula := (b 4 (efE (l (y (b 12 (b 6 (b 3 (b 1 jWBp jWAGe) (b 4 jWK5 (b 5 jWCn jWq))) (b 9 jWBNe (b 10 jWEf (b 11 jWEO jWh)))) (b 18 (b 15 (b 13 jWAQ (b 14 jWJB jWHT)) (b 16 jWME (b 17 jWI1 jWDB))) (b 21 (b 19 jWAnl (b 20 jWDe jWCU)) (b 23 (b 22 jWCP jWCg) (b 24 jWCV (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-99927609) (v 6))) jWAf) (m 51876138 jWA)) (m 60228899 jWD)) (m (-24946458) jWE)) (m (-34376036) (v 8))) (m (-42984095) jWG)) (m 7701654 (v 5))) (m 107701654 (v 3))) (m 6428227 (v 7))) jWAo3) (m 60735 jWJ)) (m 320519 (v 1))) (m 1925413 jWF)) (m 1446670 jWH)))))))))) (l jWAi8) (l (j (j jWBL jWAi9) (j (y (b 1 jWCY jWcl)) (j (y (b 1 jWD9 (l jWAHO))) (y jWBNE))))) jWGN) (b 6 jWRh (b 7 jWAe jWO5)))
private def bKN:=tree85 d (fun i=>[p1,p2,p3,p0].getD i p1) (fun i=>[(bkC8),(vEN),(vK),(vUQ)].getD i (bkC8)) vA 3 2 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKN 0x19112bb2084fa03f26201f98b92b3fc07c096bd80f03f16a09f512f24b79166070a0a31509ee1020131725674918052dff1ac1e8ea63ae06a2e22ac0f0b4993d05a8562cc408084c863c8e172fb7de36fb2f8caf91ff5b41a42a42ff0047284a39451fc53d9127083195f23011e119a24220951082b36fe074ea090c4723cbd18d779ed39e1771608dc1f03fd02940428cdec01608dbbc003ab053dc0c657c8c27fb000a72bdbc04990b23c46894d309261c8738800b1ef3c118e0d11c0e365613c989670afccf9e412260e4f5553adffeaf356fca0af897009500ab3a0504fe400f022bfc07d84bb95d7a83e6452c431410015d7f0bc139bf91ef19d36822339c518384a10821a40efaeea26d417280fcc5c959fc07c096bd80e07e25c13e423ec97722540ab481c003c4924d2960131725668c51c216541987954306b5220de27d27cf9098de79805804480409032eb1220634443367c1e02e25c18e423ec033b775b4c6812a055a18d2eb9e838dd31313da18a0c6110f18badca31d1ae0c1ee7c98c5dc09cca068eabe0058a11b0e9d2131ece228837ebe2001b2c261b89b253002fc000006710b21605ecfbf7bfb89770758493013901b43af4c23d2b86658e335b2caf80769f609de6e7786fa5535d75849594ee1c74e528f47570832258f84b3c896bd80e03e718d0b4c07c4b827c847d81f4c5e7698d02540ab452c26c3e4f6862839cb69062a93962746b80717e4e639be27b33aba4e7f85429f8ec3a7484c7e3c48880e2440c62b)
  h (by decide +kernel)
end C1469
namespace C1471
def p0:=vF 0x858412408404
def p1:=bkC8 0x1b41e20a301066f063a05316cb067828eab9fdcb6191049c08f237c0cf23c973430f8a692a41ca0d9b212
def g : Lean.RArray Formula := (efF (l (y (b 12 (b 6 (b 3 (b 1 jWq jWADQ) (b 4 jWz jWzy)) (b 9 (b 7 jWAC (b 8 jWDk jWAO)) jWBDZ)) (b 18 (b 15 jWAeX (b 16 jWK6 (b 17 (l jWAFV) jWBN))) (b 21 jWBDb (b 22 jWMu (b 23 jWIW (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOj jWAt) (m 51876138 (v 9))) (m 60228899 jWA)) (m (-24946458) jWC)) (m (-3373106) (v 7))) (m (-42984095) jWE)) (m 7701654 (v 4))) (m 107701654 (v 2))) (m 6428227 (v 6))) jWAo3) (m 60735 jWF)) (m 320519 (v 1))) (m 1925413 jWB)) (m 1446670 jWG)))))))))) (l (j (j (y jWpS) (y (b 1 jWc7 jWHq))) (j (y (b 1 jWcy jWIk)) (j (y (b 1 (l (a (a jWhE jWA) jWO)) jWD0)) (y (b 1 jWhz jWoR)))))) jWEy jWAZ jWAP)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (d 1 (d 4 p0 (d 3 (bkC8 0x6cbc68fda3f1b41a42a429f00d0882d7e21bf9957009cda6d89041a09c0c882fdbf9fe023c062f22532066f063924a4703cc7280d9b411) (d 2 (vRV 0xe838f0811064) (bkC8 0xd973e8b6bedf851b41a42a40a3f8a7b0a3c00422428e3322024e011e19dd7cf7ccf9e6fdf10d3aa51c87280e1c411)))) (d 4 p0 (bkC8 0x36416db41e20a301066f063a13e1ff74a3aae7f72d8644127023c8df42de6a170f8a692a41ca0d9b211))) (d 1 p1 (d 1 p1 (bkC8 0x25c1ea985c30a32204d344ae8d705dc92123794a23c2960628e10b281ae95625d4d90b80a41d12a05581f60e9d212))))
  h (by decide +kernel)
end C1471
namespace C1065

def g : Lean.RArray Formula := (efK (l (y (b 13 (b 6 (b 3 (b 1 jWAm jWVW) jWA42) (b 9 jWzz jWBOw)) (b 19 (b 16 (b 14 jWY (b 15 (l (a jWff jWRS)) (l (a jWsf jWMy)))) (b 17 jWAQ (b 18 jWPI jWIx))) (b 22 jWjp (b 24 (b 23 jWE3 jWKD) (b 25 jWE0 (l jWBOy)))))))) jWVI jWfh (l jW0V) jWDg jWAF jWXi jWu jW9 jWAP)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (bkC9 0x13e09b01180dd6f664f54f579869b38748213641ce666bd384cd2fd40f7eab314390d9a211) (d 9 (vF 0x880415408403) (d 8 (bkC9 0x2f601ff41a8afc37d2426d04784532f52517206f95ae19f4d182050817e3941120171660996f60345281ba0e9c212) (d 7 (d 6 (vF2 0xe72a030049420141) (d 5 (bkC9 0xc3397872cbf72ef13efee29cf098ff06c1ff21e09bd4265021e113207d205e1cb2e23341220464831ec092884b94e282540f1d413) (d 4 (d 3 (bkC9 0x16203e71c13fca07e20c13604520831ea9eb5caf1532a51d2085450173d01a8fa9921eb3314390e1b212) (d 2 (vIk 0x807fe7fbc7c1cfa20209221) (bkC9 0x61807d7872cbf0bf14e01f21e09b5265087866286d3d7d82f0e5974d589111920c7b092a12ea8d9e0cb5161414b0e28950f1c213))) (bkC9 0x93817c438e4d781fe58d517f0fb1004409bf68c55ea08116a8cb1aa2f45481a255e59a6bc10e3935ed158b9469584ec6983c1d60e9d212)))) (bkC9 0xb101f38e01fbd586af85f887980cc26c08a410f3019a6a1e89d73f730438e4d654a3a10a8a02f5b923cbb14390e1b212)))))
  h (by decide +kernel)
end C1065
namespace C1068
def p0:=vF 0x890417407403
def p1:=vCL 0x1c30e30a4d23358eb
def p2:=bkC9 0x6f81ba06082ed007e81da05ca4900f12e050a17e39411271541e16607d914a4e92211
def g : Lean.RArray Formula := (efP (l (y (b 13 (b 6 (b 3 (b 1 jWAm jWVW) jWBOz) (b 9 (b 7 jWII jWzC) (b 11 jWAo8 (b 12 jWv jWGd)))) (b 19 jWBO0 (b 22 jWBO1 (b 24 jWsy (b 25 jWE3 (l jWBOy)))))))) (l (j jWB1 (y jWFv))) (l (j (j jWCb (j (y (b 1 jWHL jWAn1)) (j (y (b 1 jWWK jWIx)) (y (b 1 jWZO jWAn1))))) (j (j (y (b 1 jWyr jWl)) (y (efD jWZP jWI jWci))) (j (y (efD jWBIH (l jWAiq) jWEU)) (j (y (b 1 (l jWyq) jWIx)) (y (b 2 jWAHH jWAIG))))))) jW9 (l jWxA) (l jWA93) (l jWACt) jWAF (l jWACE) jW0 jWEC jWAP (l jWAbi) jWAZ jWA0)
private def bKQ:=tree85 d (fun i=>[p1,p2,p0].getD i p1) (fun i=>[(vK),(bkC9),(vGF),(vZB),(vF)].getD i (vK)) vA 4 2 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKQ 0x42109631a341be037446082ee801fa03b405c924c142025c45f872811238aa0e85980fb114a28091890967f3582b4d42fc07e073fb4fb11ff0ea9edfe1e83915217f0014935002fe05c3532c74838754f6c109105c759599946280bf273d64f9f3121a8f17f02e1e03e3bc03fca2667a1c95217e00529ac20c01f5caf15307621745998c6c54e1b211128f3c496ab13f9194810d20a582fe40792da01ba5c4f073fb4fb9001d98dda692ca0aa7dec38972003b31ba3623907d40d62f764f9c3121acf1be0f6b82fd843fe4652043482960bf901e4b69e5237c1ed769a4b282a93768dd8c22b150c31cb22ac4f9b312164f9b18c21ff34ed0217f203c82c60da47a0d4560b1a268605165d95509853fa30725220a596e1015a69e45583483e6cc485c3f087fc8cb4082960bb901e4b6806f83dac1ce8a14753496505526ed1154e10301cfcbc99818ec60c3483e70c44593e6d4918d1a8df11820bba007e80ed01724930508097117e1ca0448e2a83a16603ec45280dd04048c484b3e0e62a87b5e6c0ff47b757e07f372a7a567d07dc2ee002926ae658e92253ccb04217f02e1c7f4c771999540c5af6b141c83a68c48633d0b4660ff96b9493c409bf7f53d0a90bfc002909903571d104409bf604228a332020c25f54325c4ce37b1589c81d3a8262f9e8d10b080a802064e98e97d610381ac40080e080b3f2738a6b6a6381fe26ce4fcec35e0ffc409bf7fa88108067155d85de200c50fab8a9082204dfb80d106e87c90535b531a06bf904180eb01e3c8243a1fa2749a3b9c64085efcfd33b584fe6e4a7a0a4403d585fe001489a9cc98e8844a799604208a5320d13a4d18fc812911c81d38826339e2c654c03f32dec0403f2717bd0435c49d4a614f28de60bb0000010361f23b8f83869c264f28f2f83869c8c60d8dc855d6b934c39874d337ab98b0430499a4a39020f7265bd8000b8d660e804baf6203e33c1ee7a92b92fdf85d80148a21aca37c84940ec422280988926b4c7ce0af58721e3c424269f2456f81820bb401fa076817292403c4b814285f8e50449c550785981f645281ba0e92211114f2108a224309a701fc084d903c893cf18f1b51e83515858c0269a3028b2ed55130a7f461c920076637a20a596e2048e61d1561a43e6c848633e0140110010340c1e0140112010300c1e2440f637)
  h (by decide +kernel)
end C1068
namespace C1071
def p0:=vEt 0x80482018008380411
def p1:=vF 0x86841b40a403
def p2:=vK 0x80600458040f
def p3:=vK 0x806004500410
def p4:=vG 0x88888041d408401
def g : Lean.RArray Formula := (b 7 (efH (l (y (b 15 (b 7 (b 3 (b 1 jWz jWdY) (b 5 jWAVi (b 6 jWi jWCe))) (b 11 (b 9 (b 8 jWMm jWMJ) (b 10 jWJr jWCn)) (b 13 jW4O (b 14 jWDs jWt)))) (b 23 (b 19 (b 17 (b 16 jWEf jWEO) (b 18 jWPP jWKp)) (b 21 (b 20 jWh jWAQ) (b 22 jWDI jWKY))) (b 27 (b 25 (b 24 jWSL jWDB) (b 26 jWFT jWB9)) (b 29 (b 28 jWGn jWCg) (b 30 jWPU (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-91842203) (v 6))) jWBK) (m 26621254 jWA)) (m 23540388 jWE)) (m (-17853390) jWG)) (m (-50155869) (v 8))) (m (-5767818) jWH)) (m 80820 (v 5))) (m 100080820 (v 3))) (m 12611256 (v 7))) jWAo6) (m 6486060 jWP)) jWAo7) (m 1075237 jWJ)))))))))) jWTd jWJ8 (l (j jWDL (y jWAcr))) (l (j (j jWBL jWAcs) (j (y jWAct) (j (y (b 1 jWD9 jWBB0)) (y (l jWAcu)))))) jWAJ jWEM) (b 11 (b 9 (b 8 jWAe jWO5) (b 10 jWAF jWAX)) (b 13 (b 12 jWAR jWAT) jWAL2)))
private def bKR:=tree85 d (fun i=>[p1,p2,p3,p0,p4].getD i p1) (fun i=>[(bkC9),(vOr),(vKY)].getD i (bkC9)) vA 4 3 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (bKR 0x4211f417e5421d408cccc398ca08fd80cf44c895009e84a7c146e535c19a013910935fd4f9c3d68f9d618430bdedc64b1ef1e7ebc49b69e3a424381d871cfd8a260bfed087c84a88135129e06144b488a70242859c09980cf12f6a4c40a6892b13c64c48503e1c0c287682ffb421f212a204d44a79169114e04850b38133019e25ed498814d125627821890967421870cfd8a260bfed087c84a88135129e06144b488a70242859c09980cf12f6a4c40a6892b13c64c485039bb6f98ac07e040fc2a79a0308721790aa5ce475b469437b849793404d542d0c07bcd9b7354d001d98de0af1cc1e42c11c8c036e44ad848d754d3a70848793c588a0e2c41460d) (bKR 0x1084321c22ac63bd71aab96bec6e7a610201c853f00246c23516c88740214110a090851491223116684e81513130eef5cd9ae5afb179e9fa4eacb39c853f0086a2d910e80a42521210a292244622cd09e30a24249daef5e5a7d88e55c39e9e73480094846a16c843a199900420a28912118859a09b02c22221cc25a0ffc9e80ffc9710e71b671b2087ef88d7113b00ff00f3191320e300e100c9391d111f0a00a822281ca97ecc30ffd840ff81710e72da7ed087c817926d0690bd34d45502d051711e215613a690444a3eb1491156318e03f89102fd8417f039f434853c825f444c95eb37a192724aa82d0a29266f78055c959013a27cd98a0a67674fb4e20adee30cf7d3abbb018e7950a7ea00ac84cc50da78bf466ac0650b2864416a0ad12d3882b644ce00e1c5891afad8509c5131aced122bb09fd31f87f3c0bda429f9017908990af466f4310e02a80b40a2249237bc02ae12b2009d04e9c512150e627a03ff25c439c6d9c6c821f00000017c46b84968008b4838f01fe01e638cfd8ffbd071807080649cd8888f8502041117cf8603fdf5c7a63f0ee554e9210fa82ca352fd9870116907184a87e99af24885a856b8ad17889e36822289e24558d6b8d539883ff620bf9eb08101c853e0091b11a96c90e8085088509089886e9c4ae689d02826259cb5cd99cc41ffb103fcf5fa4eacb7390a7c04352d921d0291291211310dd3895cd13c61048493b6d3cc5fb11cab873d3ce690012908d42d908743332008414512244dd033413605844433986c4f91d3e4f47e48e21c38db0e3650df046b82276007f801e60c89841c6007080192288f814015844513bc164476f88f3ec27c08e21c396d0fdb0900bc84da034817a1a688aa01680a250ab0274db088967271e203c90430f303ee4558c308f590f9f0f5f86ffce30cbbe8f2a3806270ddf0a80037e70c9600131eca0e109903fa0832be22ce08cd005ac096b032205a815a300d8759862a040c263d9ed7bd21f9e67538c31efa395dd80c71e56950016a0c4c81fd0499c01c38233403282ca0c8816a0568c275ccecc54275848613b48f3325cc37fb172ae73d03fce429f004a48d4b640c4474ccc80845154b422492108e53238710444e39a6416fadf0dfc9e80ffc9710e71b671b2087c0000005f11ae227601fe01e6123a122641c601c20192925a240810445c3cc82df5b0dfd840ff81710e72da7ed087c817926d0690bd111e14d45502d0519152fd986474ea0889e71460f0470430a0d3041e11f495502fd2421ea261054c0c484a8fd44e4091a488b515a5868ad2f10ca0f0331210ce3e8950920bf49087a898415303123fa89c812349116a2b4b0d15a5e21941e06624211d081f415502fd2421ea261054c0c484a8fd44e4091a488b515a5868ad2f10ca0f0331210ce4558cca486380fe2440bf6105fc0e7d0d214f2097d26d37ad34649c92aa0b428a49823c45a809d13e08c504d3c60e3547317969f74f6373d308100e429f80123611a8b6443a010a088504842624892e684e8151312ce638e23d71363b0de04cfa0690a7e404be84da1bd1a68324392155016809b8892513a09f04a26261f540bf5103fd882fcf70810390a78048d91a91ce2e2d155f23a042888512108b47896eb0d78c12933a6cc4c563852d2b146c338c701fefaef1fec6f749087d41651a97ecc3808b4838c2543f4cd788b586442d42b5c568bc44f9b412154e92862c414659))
  h (by decide +kernel)
end C1071
namespace C1074
def p0:=vF 0x86041640a405
def p1:=bkC9 0x6104fe041541a42f5df57c3a612f9004c33ea31f8e48db9b691010a6896828bd6023fccde40e9b410
def p2:=bkC9 0x7a2a6968015d883097802f7f1c8c80abf2799926a9c48e82128a666903b3f1a390520d9a311
def g : Lean.RArray Formula := (b 6 (b 3 (efD (l (y (b 14 (b 7 (b 3 jWBE6 (b 5 jWkm jWys)) (b 10 (b 8 jWDk (b 9 jWTr jWTs)) (b 12 jW5F (b 13 jWAL jWCB)))) (b 21 (b 17 (b 15 jWl (b 16 jWY jWj)) (b 19 (b 18 jW5 jWRv) (b 20 jWKH jWBd))) (b 24 jWBIK (b 26 jWAiv (b 27 jWMw (l (a (a (a (a (a (a (a (a (a (a (a (a (a jWBOx jWAr) (m 26621254 (v 9))) (m 23540388 jWA)) (m (-17853390) jWD)) (m (-50155869) (v 7))) (m (-5767818) jWB)) (m 80820 (v 4))) (m 100080820 (v 2))) (m 12611256 (v 6))) jWAo6) (m 6486060 jWF)) jWAo7) (m 1075237 jWG)))))))))) jWWI (l (j (j (j (y jWAkj) (y (b 2 jWya (b 3 jWI (b 4 jWTo jWGL))))) (j (y (b 1 jWTt jWHq)) (y (efD jWTt jWTo jWGL)))) (j (j (y (b 1 jWo5 jWGL)) (y (efD jWdH jWyu jWHq))) (j (y (b 2 jWAiw (b 3 jWTo jWGL))) (y (b 1 jWyv jWGL))))))) jWAyJ) (b 9 (b 7 jW0 (b 8 (l jWpg) jWAF)) (b 11 (b 10 (l jWAmS) jWRj) (b 12 jW8 jWLo))))
private def bKS:=tree85 d (fun i=>[p0,p1,p2].getD i p0) (fun i=>[(bkC9),(vJ),(vG),(vRX)].getD i (bkC9)) (bkC9) 4 2 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKS 0x1084fa1cd059a978ac225dec35c4049a9d8244fb30d49d36a244b52b561017396a54650f1b211124ff4914e682cd4bc56112ef61ae2024d4ec1227d986a4e9b536a56ac202e72d4a8ca1e36422249c8a419680fd9c6f62ba7a44f82ce02c53324d44497123a084df59212e66597bf8e470e41483870c444b3e042b5115f87bdfb437fa03b61353d113e7c5093c04990f537111d202105facfd305e7148319983902903669044543c85a03f2920d79e8a90b7812645f54325db889c9aeaf81d20424c46e899020d8000b4660e4148366cc48523c40224221a2020401f7310bfd882bcf489f410605a71424e06354e24741094501feea390520d813100f8e5881fe7e761ae9e913e9451877eb1424e06350013bb4e5c48e8210bebc1fe17d783fc0ae720a41b346202a1c4c83892f61ac082f502d4127c8109b0db4440414d02a80b40a28d21e74b85a40f203a6d440453a1c8e9f37a280205c2825f524f969f68cc7b154f40a920c640063509c411d0084145084184dd08e402900d8d611114e9105fe274ec207fa8ac085ec08f049e433691010a682a8169a4a13713483c81d04822229dc008047c4c224209a0420181f758ba8e9e889f059e016299a80f10b888e810822b7790173c0948ce40a40e9b410104e3e952166011216d329ace28e842a2b3201feb7178e9712000b4661c8521b34422201c84f4212a42cc0224cda6535400168cc714764566403fd6e2f1d2e28e4290d9a211100e214c89e8a901f971049c01123354c935200168cc3891d042514ccbb8deb570e41483664c44443b801008f2290212a8997d7de3301fd8827cf41083915216f009683166a9c48ea45912a4211ca6ca41b36620221c6bf9041b927389b588100d100eb08338aaede62119ce127880a6b6a635f522de11521dd0f9b18a0386d040563b801008f2c5d46cf40840e407382df0007887e4cd49c4474515e77739a6c8e019828c4a40f1e41011ce2a41ac5cb5d14fecc343d0391d90b3c00891cd33527111d02119cd61cbd47a57e235290387104049388527029c4080eb0466eb83e1360013bb4f03f6da0f0938827e761af7d516f115203443747c817c6281c366202b1cc207f89b24083485eb807663dc1f1c91b6127901451877f56d220214d05502d026eb7903a6d0404e3889380ff2e36448d040807580cb0f5c787ae7a49c24f100879db03013a4f522de115201a20000168cc203d497fb18a03871040643b801008fb101f510333d0e41ce0b702f9078a359c51d0844501f83ba8bc787790173d290f1e210118e247)
  h (by decide +kernel)
end C1074
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uC3T {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.p.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩ k r e w a G c b v i p T u z L xT yT e+(7415666)*sp:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 let aux0:=min 0 (4*(k-r+w))
 let aux1:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C260.test (tYrP G L T aux0 aux1 b c e i k r u v w xT yT z)
  ⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrB h,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩,⟨⟨⟨hrH h,
  (show 128+(-1)*G≤0 from (by clear * - hg;omega))⟩,⟨apl r w hw,
  (show (-768)+aux0+(-1)*yT≤0 from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩,⟨⟨hrD h,hrJ h⟩,⟨(show (-128)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),⟨apC h hw edge,
  (show 1+100000000*i+(-35747781)*b+(-100000000)*v+26260695*k+23741686*r+(-6885717)*u+(-24551319)*e+(-16855969)*w+3505357*c+100000000*T+(-11959879)*G+1049636*z+216709*L+1587340*xT+1057551*yT+7415666*aux1≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩,⟨ap4 k r w,
  apBU r w v i u⟩⟩

theorem uC3U {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.p.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩ k r e w a G c b v i p T u z L xT yT e+(7415666)*sp:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 let M_m:=u0
 let aux0:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C261.test (tYrH G L M_m T a aux0 b c e i k mG r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrC h,hrB h⟩⟩,⟨hrT h,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨hrG h,⟨hrA h,hrO h⟩⟩,⟨⟨(show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrH h,
  (show 128+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩⟩⟩,⟨⟨⟨apY e v i src,⟨apo k r w eq,
  apB h eq gap vv⟩⟩,⟨⟨(show (-128)+M_m+(-1)*L≤0 from (by clear * - ma0;omega)),
  (show (-256)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega))⟩,⟨hrN h,hrV h⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-35747781)*b+(-100000000)*v+26260695*k+23741686*r+(-6885717)*u+(-24551319)*e+(-16855969)*w+3505357*c+100000000*T+(-11959879)*G+1049636*z+216709*L+1587340*xT+1057551*yT+7415666*aux0≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show ((-128)+G≤0∨(-256)+2*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),
  (show (((-127)+G≤0∨(129+(-1)*G≤0∨((-128)+M_m≤0∧(-512)+(-1)*yT≤0)))∨((((-256)+M_m≤0∧256+(-1)*L≤0)∧((-1)*xT≤0∧128+(-1)*yT≤0))∨((((-384)+M_m≤0∧256+(-1)*L≤0)∧(128+(-1)*xT≤0∧768+(-1)*yT≤0))∨(512+(-1)*L≤0∧(384+(-1)*xT≤0∧768+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=128;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩⟩,⟨⟨apGu r w v i u,sep85 mG 1⟩,⟨ubK r_half,⟨ubK v,ubK e⟩⟩⟩⟩

theorem uC3V {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.p.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C262.test (tYrP (0:ℤ) L T b c e i k q_div r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrQ h⟩⟩,⟨hrR h,⟨hrI h,hrC h⟩⟩⟩,⟨⟨hrF h,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨hrO h,⟨hrH h,hrM h⟩⟩,⟨apa,⟨(show k+(-1)*r+w+(-32)*q_div≤0 from (by clear * - hb;omega)),
  apBQ k r w _ hb⟩⟩⟩,⟨⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),⟨hrD h,hrJ h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-35747781)*b+(-100000000)*v+26260695*k+23741686*r+(-6885717)*u+(-24551319)*e+(-16855969)*w+3505357*c+100000000*T+(-11959879)*(0:ℤ)+1049636*z+216709*L+1587340*xT+1057551*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yT≤0)))∨((k+(-1)*r+w≤0∧((-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∧((-1)*xT≤0∧(128+(-1)*z≤0∧(-1)*yT≤0))))∨((32+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yT≤0)∨(32+(-1)*k+r+(-1)*w≤0∧(128+(-1)*z≤0∧(-1)*yT≤0))))∨(((64+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0)∨(32+k+(-1)*r+w≤0∧((-128)+(-1)*xT≤0∧(-256)+(-1)*yT≤0)))∨((32+k+(-1)*r+w≤0∧(128+(-1)*z≤0∧(-1)*yT≤0))∨(64+k+(-1)*r+w≤0∧(-768)+4*k+(-4)*r+4*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),⟨ubK k,
  (show (3+q_div≤0∨(-2)+(-1)*q_div≤0) from (by clear * - ;omega))⟩⟩⟩,⟨⟨ubK e,sep85 r_half 32⟩,⟨sep85 k 1,⟨ubK v,sep85 r_half 31⟩⟩⟩⟩

theorem uC3W {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.p.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩ k r e w a G c b v i p T u z L xT yT e+(7415666)*sp:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 let aux2:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C263.test (tYrE G L T a aux2 b c e i k mG mG2 q_div r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨⟨hrK h,hrG h⟩,⟨hrA h,hrO h⟩⟩,⟨⟨(show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+128*mG+(-256)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-128)*mG+256*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨⟨hrH h,hrM h⟩,⟨(show k+(-1)*r+w+(-32)*q_div≤0 from (by clear * - hb;omega)),
  apBQ k r w _ hb⟩⟩,⟨⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩,⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩⟩⟩,⟨⟨⟨apW k r e w a _ G b v i hi,
  apX k r e w a _ G b v i hi⟩,⟨apL k r e w a _ G b v i hi,hrN h⟩⟩,⟨⟨hrD h,hrJ h⟩,⟨hrE h,⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-35747781)*b+(-100000000)*v+26260695*k+23741686*r+(-6885717)*u+(-24551319)*e+(-16855969)*w+3505357*c+100000000*T+(-11959879)*G+1049636*z+216709*L+1587340*xT+1057551*yT+7415666*aux2≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩⟩,⟨hrd h,
  (show ((-255)+G≤0∨(-256)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩⟩,⟨(show ((385+(-1)*G≤0∨(-383)+G≤0)∨((-480)+k+(-1)*r+w≤0∨((((-512)+k+(-1)*r+w≤0∧512+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-128)+(-1)*xT≤0))∨544+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin2 bin3;omega)),⟨(show ((((-127)+G≤0∨129+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-768)+(-1)*yT≤0))∨(((-32)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-768)+(-1)*yT≤0))∨((-64)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-768)+(-1)*yT≤0)))))∨((((-96)+k+(-1)*r+w≤0∧(-384)+(-1)*yT≤0)∨(((-128)+k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-256)+(-1)*yT≤0)))∨(((-160)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-1)*yT≤0))∨((224+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0)∨(((-192)+k+(-1)*r+w≤0∧192+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=128;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  (show (((-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux2+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0)∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0) from (by clear * - ;omega))⟩⟩⟩,⟨⟨sep85 mG2 1,⟨sep85 k 258,sep85 G 384⟩⟩,⟨sep85 w 511,⟨ubK v,sep85 r_half 127⟩⟩⟩⟩,⟨⟨⟨ubK i,⟨ubK b,sep85 w 537⟩⟩,⟨ubK e,⟨sep85 r_half 133,sep85 mG 2⟩⟩⟩,⟨⟨sep85 q_div 10,⟨ubK mG2,sep85 mG 1⟩⟩,⟨sep85 q_div 7,⟨sep85 k 138,sep85 r 85⟩⟩⟩⟩⟩

theorem uDDJ : RulesSp73 .p 128 ⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩ (7415666):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC3V h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hb hg src hw edge bin cost
  exact uC3T hs spn h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hg src eq gap vv hl hx cost
  exact uC3U hs spn h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hb hi cost
  exact uC3W hs spn h lev hb hi cost
theorem uCtc {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.a.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ k r e w a G c b v i p T u z L xT yT e+(48697136)*sp:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 let aux1:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C1076.test (tYrP G L T a a2 aux1 b c e i k r u v w xT z)
  ⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrB h,
  apH a⟩,⟨hrG h,hrA h⟩⟩⟩,⟨⟨⟨hrO h,hrH h⟩,⟨(show 32+(-1)*G≤0 from (by clear * - hg;omega)),
  apl r w hw⟩⟩,⟨⟨hrN h,hrJ h⟩,⟨(show (-32)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),⟨apC h hw edge,
  (show 1+100000000*i+(-34619551)*b+(-100000000)*v+27117085*k+22987650*r+(-20394673)*u+(-150000000)*e+(-9400755)*w+6807778*a2+106807778*T+1015957*c+(-18752188)*G+907247*z+4417453*L+910520*xT+48697136*aux1≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩,
  apBU r w v i u⟩

theorem uCtd {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.a.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ k r e w a G c b v i p T u z L xT yT e+(48697136)*sp:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 let aux2:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C1077.test (tYrE G L T a a2 aux2 b c e i k mG mG2 q_div r r_half u v w xT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨hra h,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩⟩,⟨⟨⟨api a,
  apH a⟩,⟨hrK h,hrG h⟩⟩,⟨⟨hrA h,hrO h⟩,⟨(show G+(-32)*mG≤0 from (by clear * - hg heq hc;omega)),⟨(show (-1)*G+32*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*mG+2*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show c+(-1)*G+32*mG+(-64)*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*c+G+(-32)*mG+64*mG2≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩,⟨⟨hrM h,
  (show k+(-1)*r+w+(-8)*q_div≤0 from (by clear * - hb;omega))⟩,⟨apBI k r w _ hb,⟨(show 32+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩⟩⟩⟩,⟨⟨⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩,⟨apW k r e w a _ G b v i hi,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩⟩,⟨⟨hrN h,hrD h⟩,⟨hrJ h,⟨hrE h,
  (show 1+100000000*i+(-34619551)*b+(-100000000)*v+27117085*k+22987650*r+(-20394673)*u+(-150000000)*e+(-9400755)*w+6807778*a2+106807778*T+1015957*c+(-18752188)*G+907247*z+4417453*L+910520*xT+48697136*aux2≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩⟩,hrd h⟩,⟨(show ((((-31)+G≤0∨33+(-1)*G≤0)∨((k+(-1)*r+w≤0∧(-1)*L≤0)∨(((-8)+k+(-1)*r+w≤0∧(-1)*xT≤0)∨((-16)+k+(-1)*r+w≤0∧(-1)*L≤0))))∨(((-24)+k+(-1)*r+w≤0∨((-32)+k+(-1)*r+w≤0∧(-1)*L≤0))∨(((-40)+k+(-1)*r+w≤0∧(40+(-1)*k+r+(-1)*w≤0∧(-1)*xT≤0))∨(56+(-1)*k+r+(-1)*w≤0∨((-48)+k+(-1)*r+w≤0∧(48+(-1)*k+r+(-1)*w≤0∧(-1)*L≤0)))))) from (by clear * - mainT;by_cases hx0:G=32;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  apBq r w v i u⟩⟩,⟨⟨sep85 k 45,sep85 w 85⟩,⟨ubK a,⟨ubK aux2,sep85 r_half 21⟩⟩⟩⟩,⟨⟨⟨ubK v,sep85 mG2 1⟩,⟨sep85 c 68,sep85 q_div 16⟩⟩,⟨⟨sep85 w 128,sep85 c 64⟩,⟨sep85 w 127,⟨sep85 q_div 15,sep85 r_half 31⟩⟩⟩⟩⟩,⟨⟨⟨⟨sep85 mG 2,sep85 G 64⟩,⟨sep85 q_div 11,sep85 aux2 1⟩⟩,⟨⟨sep85 k 43,sep85 G 65⟩,⟨sep85 w 87,⟨ubK i,ubK b⟩⟩⟩⟩,⟨⟨⟨ubK e,sep85 r 42⟩,⟨sep85 q_div 10,⟨ubK mG2,sep85 mG 1⟩⟩⟩,⟨⟨apM a,sep85 r_half 11⟩,⟨sep85 k 22,⟨sep85 r 22,sep85 w 133⟩⟩⟩⟩⟩⟩

theorem uCte {k r e w a H G c b v i p T u z L xT yT sp:ℤ}
 (hs:0≤sp) (spn:2*r-w+2*i-4*v-u≤sp) (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.a.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ k r e w a G c b v i p T u z L xT yT e+(48697136)*sp:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 let M_m:=u0
 let aux0:=max (2*r-w+2*i-4*v-u) 0
 exact ubX.IP.C1078.test (tYrA G L M_m T a a2 aux0 b c e i k r r_half u v w xT z)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrC h,hrF h⟩⟩,⟨⟨hrB h,hrT h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨apH a,⟨hrK h,hrG h⟩⟩,⟨⟨hrA h,hrO h⟩,⟨hrM h,
  (show 32+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩⟩⟩,⟨⟨⟨apY e v i src,⟨apo k r w eq,
  apn k r w eq⟩⟩,⟨⟨apB h eq gap vv,
  (show (-32)+M_m+(-1)*L≤0 from (by clear * - ma0;omega))⟩,⟨(show (-64)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega)),hrV h⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-32)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-34619551)*b+(-100000000)*v+27117085*k+22987650*r+(-20394673)*u+(-150000000)*e+(-9400755)*w+6807778*a2+106807778*T+1015957*c+(-18752188)*G+907247*z+4417453*L+910520*xT+48697136*aux0≤0 from (by clear * - bad hp hs spn;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show (32+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0;omega)),⟨(show ((aux0+(-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0)∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0) from (by clear * - ;omega)),sep85 aux0 1⟩⟩⟩,⟨⟨ubK r_half,⟨ubK v,ubK k⟩⟩,⟨ubK i,⟨ubK e,
  apM a⟩⟩⟩⟩

theorem uCtf {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.a.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1079.test (tYrR (0:ℤ) L T a a2 b c e i k q6 r r_half u v w xT z)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrQ h⟩⟩,⟨⟨hrR h,hrI h⟩,⟨hrC h,hrF h⟩⟩⟩,⟨⟨⟨hrB h,hra h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩,⟨⟨apH a,hrK h⟩,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨hrO h,⟨hrH h,hrM h⟩⟩,⟨⟨apa,
  (show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨apj r e w a i,
  apg r e w a i⟩⟩⟩,⟨⟨⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrD h⟩,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-34619551)*b+(-100000000)*v+27117085*k+22987650*r+(-20394673)*u+(-50000000)*e+(-9400755)*w+6807778*a2+106807778*T+1015957*c+(-18752188)*(0:ℤ)+907247*z+4417453*L+910520*xT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show (((((-1)*k+r+(-1)*w≤0∧((-1)*L≤0∧(-1)*xT≤0))∨(((-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧32+(-1)*z≤0)))∨(8+(-1)*k+r+(-1)*w≤0∨(8+(-1)*k+r+(-1)*w≤0∧32+(-1)*z≤0)))∨((16+(-1)*k+r+(-1)*w≤0∨(8+k+(-1)*r+w≤0∧((-8)+(-1)*k+r+(-1)*w≤0∧(-32)+(-1)*xT≤0)))∨((8+k+(-1)*r+w≤0∧((-8)+(-1)*k+r+(-1)*w≤0∧32+(-1)*z≤0))∨16+k+(-1)*r+w≤0))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),⟨apM a,ubK k⟩⟩⟩,⟨⟨ubK e,⟨sep85 k 1,ubK v⟩⟩,⟨sep85 q6 14,⟨sep85 r_half 3,sep85 r_half 4⟩⟩⟩⟩

theorem uDFV : RulesSp73 .a 32 ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uCtf h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hb hg src hw edge bin cost
  exact uCtc hs spn h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hg src eq gap vv hl hx cost
  exact uCte hs spn h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT sp hs spn h lev hb hi cost
  exact uCtd hs spn h lev hb hi cost
theorem uC0K {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:skipSpec.low*H+skipSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 exact ubX.IP.C1463.test (tYrH G L T a a2 b c e i k mG q_div r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrS h,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩,⟨⟨apH a,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨(show G+(-32)*mG≤0 from (by clear * - hg heq hc;omega)),⟨(show (-1)*G+32*mG≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩,⟨⟨(show k+(-1)*r+w+(-8)*q_div≤0 from (by clear * - hb;omega)),
  apBI k r w _ hb⟩,⟨(show 32+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩⟩⟩,⟨⟨apl r w hw,⟨hrD h,hrE h⟩⟩,⟨⟨(show (-32)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show (-32)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-99927609)*b+(-100000000)*v+51876138*k+60228899*r+(-24946458)*u+(-34376036)*e+(-42984095)*w+7701654*a2+107701654*T+6428227*c+(-19426828)*G+60735*z+320519*L+1925413*xT+1446670*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show (((-384)+12*k+(-12)*r+12*w+(-1)*yT≤0∨((-8)+k+(-1)*r+w≤0∧(-384)+(-1)*yT≤0))∨((16+(-1)*k+r+(-1)*w≤0∧(-480)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((40+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0)∨(56+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),sep85 mG 1⟩⟩,⟨⟨sep85 r_half 15,sep85 r 31⟩,⟨apM a,
  (show (5+q_div≤0∨(-4)+(-1)*q_div≤0) from (by clear * - ;omega))⟩⟩⟩

theorem uC0O {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→skipSpec.rest*H≤yW) (mainW:G=H → Main skipSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C1467.test (tYrP L a a2 b e i mG mG2 qT q_div r r_half u v xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨hrF h,⟨hrB h,hrY h⟩⟩⟩,⟨⟨api a,⟨apH a,hrK h⟩⟩,⟨⟨hrG h,
  (show 4*v+(-3)*i+b+(-16)*q_div+(-5)*r+192*mG+3*a≤0 from (by have h_0:=h.so;clear * - h_0 hc heq hg hb hw1;omega))⟩,⟨hrO h,
  (show (-1)*mG+2*mG2≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hc heq;omega))⟩⟩⟩⟩,⟨⟨⟨(show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hc heq;omega)),⟨(show (-2)*qT+(-1)*u≤0 from (by clear * - ht;omega)),
  (show r+(-2)*r_half+(-1)*e≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega))⟩⟩,⟨⟨(show (-1)*r+2*r_half+e≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),
  (show 1+(-1)*mG≤0 from (by clear * - hg hc heq hw1;omega))⟩,⟨aps k r e w a _ G b v i hi,
  (show 1+2*r_half+e+(-64)*mG+(-1)*a+r≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega))⟩⟩⟩,⟨⟨(show 64*mG+a+(-1)*r+(-4)*r_half+(-2)*e+(-1)*i+4*v≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),⟨(show (-2)+192*mG+5*a+(-5)*r+(-8)*r_half+(-2)*e+(-5)*i≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hp hc heq;omega)),hrN h⟩⟩,⟨⟨(show (-1)*qT≤0 from (by clear * - ht;omega)),hrE h⟩,⟨(show (-1)+(-4)*mG2+mG≤0 from (by clear * - hg hw hw1 hw2 hw5 hb src hc heq;omega)),
  (show 1+100000000*i+(-99927609)*b+(-100000000)*v+415009104*q_div+146736371*r+(-6692713408)*mG+(-94860233)*a+120457798*r_half+25852863*e+190456850*u+7701654*a2+430806616*qT+411406528*mG2+60735*z+320519*L+1925413*xT+1446670*yT≤0 from (by clear * - bad hp ht hc heq hg hb hw1;omega))⟩⟩⟩⟩⟩,⟨(show ((-1)+mG≤0∨(-96)+(-1)*yT≤0) from (by clear * - ruleT hc heq hg hw1;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((4+(-1)*mG≤0∨(-2)+mG≤0)∨((-120)+8*q_div+r+(-2)*r_half+(-1)*e≤0∨((((-128)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧128+(-8)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-32)+(-1)*xT≤0))∨136+(-8)*q_div+(-1)*r+2*r_half+e≤0))) from (by clear * - bin2 bin3 hp hc heq hg hb hw1;omega))⟩⟩,⟨(show (((mG≤0∨2+(-1)*mG≤0)∨(((8*q_div+r+(-2)*r_half+(-1)*e≤0∧(-1)*L≤0)∧((-32)+(-1)*xT≤0∧(-384)+(-1)*yT≤0))∨(((-8)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧((-1)*xT≤0∧(-384)+(-1)*yT≤0))∨(((-16)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧16+(-8)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-288)+(-1)*yT≤0)))))∨((((-24)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧(24+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-192)+(-1)*yT≤0))∨(((-32)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧32+(-8)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧((-32)+(-1)*xT≤0∧(-96)+(-1)*yT≤0))))∨((((-40)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧40+(-8)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨((56+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-384)+(-1)*yT≤0)∨((-48)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧(48+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-1)*L≤0)))))) from (by clear * - mainT hp hc heq hg hb hw1;by_cases hx0:G=32;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),⟨(show ((mG≤0∨2+(-1)*mG≤0)∨((-55)+8*q_div+r+(-2)*r_half+(-1)*e≤0∨((56+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-256)+(-1)*yT≤0)∨64+(-8)*q_div+(-1)*r+2*r_half+e≤0))) from (by clear * - bin7 hp hc heq hg hb hw1;simp only at bin7;omega)),
  (show (((mG≤0∨2+(-1)*mG≤0)∨((8*q_div+r+(-2)*r_half+(-1)*e≤0∧((-1)*L≤0∧(-32)+(-1)*xT≤0))∨((-8)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧(-1)*xT≤0)))∨((((-16)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧(16+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-1)*L≤0))∨((-24)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧24+(-8)*q_div+(-1)*r+2*r_half+e≤0))∨((((-32)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧32+(-8)*q_div+(-1)*r+2*r_half+e≤0)∧((-1)*L≤0∧(-32)+(-1)*xT≤0))∨(((-40)+8*q_div+r+(-2)*r_half+(-1)*e≤0∧(40+(-8)*q_div+(-1)*r+2*r_half+e≤0∧(-1)*xT≤0))∨56+(-8)*q_div+(-1)*r+2*r_half+e≤0)))) from (by clear * - mainW hp hc heq hg hb hw1;by_cases hx0:G=32;(specialize mainW hx0;simp only[Main,skipSpec] at mainW;rcases mainW with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;left;omega);(exact Bool.noConfusion et.2.2.2);(right;right;right;right;omega));left;left;omega))⟩⟩⟩,⟨⟨(show (2+(-1)*mG2≤0∨(-1)+mG2≤0) from (by clear * - ;omega)),⟨(show ((-47)+(-1)*i+(-1)*r+38*mG≤0∨48+i+r+(-38)*mG≤0) from (by clear * - ;omega)),sep85 a 2⟩⟩,⟨⟨ubK b,ubK a2⟩,⟨sep85 mG2 1,
  (show (3+(-1)*r+r_half+v+10*mG≤0∨(-2)+r+(-1)*r_half+(-1)*v+(-10)*mG≤0) from (by clear * - ;omega))⟩⟩⟩⟩,⟨⟨⟨ubK e,⟨sep85 mG 2,sep85 q_div 10⟩⟩,⟨apEp a,⟨(show (1+(-1)*mG2≤0∨mG2≤0) from (by clear * - ;omega)),
  (show ((-4)+(-1)*r+19*mG+r_half≤0∨5+r+(-19)*mG+(-1)*r_half≤0) from (by clear * - ;omega))⟩⟩⟩,⟨⟨(show ((-5)+(-1)*r_half+(-1)*e+v+19*mG≤0∨6+r_half+e+(-1)*v+(-19)*mG≤0) from (by clear * - ;omega)),⟨(show ((-11)+v+(-1)*i+(-1)*r+38*mG≤0∨12+(-1)*v+i+r+(-38)*mG≤0) from (by clear * - ;omega)),
  (show ((-14)+a2+(-1)*i+(-1)*r+38*mG≤0∨15+(-1)*a2+i+r+(-38)*mG≤0) from (by clear * - ;omega))⟩⟩,⟨⟨(show ((-7)+(-1)*r+r_half+v+19*mG≤0∨8+r+(-1)*r_half+(-1)*v+(-19)*mG≤0) from (by clear * - ;omega)),
  (show ((-1)+3*v+(-2)*e+54*mG+a+(-1)*r+(-3)*r_half≤0∨2+(-3)*v+2*e+(-54)*mG+(-1)*a+r+3*r_half≤0) from (by clear * - ;omega))⟩,⟨sep85 r 42,sep85 mG 1⟩⟩⟩⟩⟩

theorem uC0Q {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near skipSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 let M_m:=min u0 u1
 exact ubX.IP.C1469.test (tYrA G L M_m T a a2 b c e i k mG r u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrF h,hrB h⟩⟩,⟨hrT h,⟨apH a,hrK h⟩⟩⟩,⟨⟨hrG h,⟨hrA h,hrO h⟩⟩,⟨(show G+(-32)*mG≤0 from (by clear * - hg heq hc;omega)),⟨(show (-1)*G+32*mG≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩⟩⟩,⟨⟨⟨(show 32+(-1)*G≤0 from (by clear * - hg;omega)),⟨apY e v i src,
  apo k r w eq⟩⟩,⟨apn k r w eq,⟨apB h eq gap vv,
  (show (-32)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1;omega))⟩⟩⟩,⟨⟨(show (-64)+M_m+(-1)*xT≤0 from (by clear * - mb0 mb1;omega)),⟨hrN h,hrD h⟩⟩,⟨⟨hrE h,
  (show (-32)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apG h vv,
  (show 1+100000000*i+(-99927609)*b+(-100000000)*v+51876138*k+60228899*r+(-24946458)*u+(-34376036)*e+(-42984095)*w+7701654*a2+107701654*T+6428227*c+(-19426828)*G+60735*z+320519*L+1925413*xT+1446670*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show ((-32)+G≤0∨(-96)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩,⟨(show (((-31)+G≤0∨(33+(-1)*G≤0∨((-32)+M_m≤0∧(-160)+(-1)*yT≤0)))∨(((-64)+M_m≤0∧64+(-1)*yT≤0)∨(((-96)+M_m≤0∧288+(-1)*yT≤0)∨(128+(-1)*L≤0∧(96+(-1)*xT≤0∧288+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=32;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega))⟩⟩,⟨⟨sep85 mG 1,
  apM a⟩,⟨ubK b,
  ap3 k⟩⟩⟩

theorem uC0T {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero skipSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ k r e w a 0 c b v i p T u z L xT yT 0+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1471.test (tYrP (0:ℤ) L T a a2 b c e i k r u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrQ h⟩⟩,⟨hrR h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrc h,⟨hrT h,
  apH a⟩⟩,⟨hrG h,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨apa,
  (show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩⟩,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),⟨hrV h,hrD h⟩⟩⟩,⟨⟨hrE h,⟨hrX h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-99927609)*b+(-100000000)*v+51876138*k+60228899*r+(-24946458)*u+(-3373106)*e+(-42984095)*w+7701654*a2+107701654*T+6428227*c+(-19426828)*(0:ℤ)+60735*z+320519*L+1925413*xT+1446670*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show ((((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨(8+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0))∨((16+(-1)*k+r+(-1)*w≤0∧(-256)+(-1)*yT≤0)∨((24+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yT≤0)∨(8+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega)))⟩,⟨ap3 k,⟨ubK b,
  apM a⟩⟩⟩

theorem uBDI : MixRules62 .skip 32 ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uC0T h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uC0K h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uC0Q h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uC0O h lev hb hi cost ruleW mainW
theorem uCtQ {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.a.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 exact ubX.IP.C1065.test (tYrR G L T a a2 b c e i k q_div r r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrI h,hrC h⟩⟩,⟨hrF h,⟨hrB h,hrS h⟩⟩⟩,⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),
  apH a⟩⟩,⟨⟨hrK h,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨(show k+(-1)*r+w+(-8)*q_div≤0 from (by clear * - hb;omega)),
  apBI k r w _ hb⟩⟩,⟨(show 32+(-1)*G≤0 from (by clear * - hg;omega)),⟨apl r w hw,
  (show (-192)+(-1)*yT≤0 from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-32)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show (-32)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-91842203)*b+(-100000000)*v+26621254*k+23540388*r+(-17853390)*u+(-50155869)*e+(-5767818)*w+80820*a2+100080820*T+12611256*c+(-21529143)*G+6486060*z+1561057*L+1075237*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨sep85 r_half 16,⟨sep85 w 31,sep85 q_div 2⟩⟩⟩,⟨⟨ubK v,sep85 r_half 15⟩,⟨ubK i,⟨sep85 q_div 1,
  apM a⟩⟩⟩⟩

theorem uCtT {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.a.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C1068.test (tYrR G L T a a2 b c e i k mG r r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrI h,hrC h⟩⟩,⟨hrF h,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨apH a,hrK h⟩⟩,⟨⟨hrG h,hrA h⟩,⟨hrO h,
  (show G+(-32)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨(show (-1)*G+32*mG≤0 from (by clear * - hg heq hc;omega)),⟨hrH h,
  (show 32+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨aps k r e w a _ G b v i hi,⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apW k r e w a _ G b v i hi,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩,⟨⟨hrD h,hrE h⟩,⟨(show (-32)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-91842203)*b+(-100000000)*v+26621254*k+23540388*r+(-17853390)*u+(-50155869)*e+(-5767818)*w+80820*a2+100080820*T+12611256*c+(-21529143)*G+6486060*z+1561057*L+1075237*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show ((-63)+G≤0∨(-128)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((((-31)+G≤0∨33+(-1)*G≤0)∨((k+(-1)*r+w≤0∧((-1)*L≤0∧(-192)+(-1)*yT≤0))∨(((-8)+k+(-1)*r+w≤0∧(-192)+(-1)*yT≤0)∨((-16)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-192)+(-1)*yT≤0)))))∨((((-24)+k+(-1)*r+w≤0∧(-1)*yT≤0)∨((-32)+k+(-1)*r+w≤0∧((-1)*L≤0∧96+(-1)*yT≤0)))∨(((-40)+k+(-1)*r+w≤0∧(40+(-1)*k+r+(-1)*w≤0∧(-64)+(-1)*yT≤0))∨((56+(-1)*k+r+(-1)*w≤0∧(-192)+(-1)*yT≤0)∨(((-48)+k+(-1)*r+w≤0∧48+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-192)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=32;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩,⟨⟨sep85 mG 1,sep85 r_half 11⟩,⟨sep85 w 41,sep85 r 23⟩⟩⟩,⟨⟨⟨ubK v,sep85 k 20⟩,⟨ubK e,sep85 r_half 10⟩⟩,⟨⟨apM a,sep85 w 43⟩,⟨ubK b,ubK a⟩⟩⟩⟩

theorem uCtX {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 32 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.a.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let mG:=G/32
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 let M_m:=u0
 exact ubX.IP.C1071.test (tYrH G L M_m T a a2 b c e i k mG mG2 r r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrU h,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨hrc h,hrS h⟩⟩⟩,⟨⟨⟨hrT h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩,⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),
  apH a⟩⟩,⟨⟨hrK h,hrG h⟩,⟨hrA h,hrO h⟩⟩⟩⟩,⟨⟨⟨⟨(show G+(-32)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+32*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+32*mG+(-64)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-32)*mG+64*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨hrH h,
  (show 32+(-1)*G≤0 from (by clear * - hg;omega))⟩,⟨apY e v i src,
  apo k r w eq⟩⟩⟩,⟨⟨⟨apn k r w eq,
  (show (-32)+M_m+(-1)*L≤0 from (by clear * - ma0;omega))⟩,⟨hrD h,hrJ h⟩⟩,⟨⟨hrE h,
  (show (-32)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apG h vv,
  (show 1+100000000*i+(-91842203)*b+(-100000000)*v+26621254*k+23540388*r+(-17853390)*u+(-50155869)*e+(-5767818)*w+80820*a2+100080820*T+12611256*c+(-21529143)*G+6486060*z+1561057*L+1075237*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega)),
  (show (32+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0;omega))⟩⟩,⟨⟨(show ((-32)+G≤0∨(-128)+2*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),
  (show (((-31)+G≤0∨(33+(-1)*G≤0∨((-32)+M_m≤0∧(-64)+(-1)*yT≤0)))∨(((-64)+M_m≤0∧(64+(-1)*L≤0∧(-1)*yT≤0))∨(((-96)+M_m≤0∧(64+(-1)*L≤0∧224+(-1)*yT≤0))∨480+(-1)*yT≤0))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=32;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩,⟨sep85 mG 1,
  apM a⟩⟩⟩,⟨⟨⟨ubK b,
  ap3 k⟩,⟨ubK r_half,ubK v⟩⟩,⟨⟨ubK mG2,ubK k⟩,⟨ubK e,ubK i⟩⟩⟩⟩

theorem uCta {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 32 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.a.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 let q_div:=4*(k-r+w)/32
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1074.test (tYrP (0:ℤ) L T a a2 b c e i k r r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrR h⟩⟩,⟨⟨hrI h,hrC h⟩,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrT h,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩,⟨⟨apH a,hrK h⟩,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨hrO h,⟨hrH h,hrM h⟩⟩,⟨⟨apa,
  (show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrD h⟩⟩⟩,⟨⟨hrJ h,⟨hrE h,hrX h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-91842203)*b+(-100000000)*v+26621254*k+23540388*r+(-17853390)*u+(-50155869)*e+(-5767818)*w+80820*a2+100080820*T+12611256*c+(-21529143)*(0:ℤ)+6486060*z+1561057*L+1075237*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨apS k r e w v i hz,
  (show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yT≤0))∨((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(32+(-1)*z≤0∧(-192)+(-1)*yT≤0))))∨((8+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0)∨(8+(-1)*k+r+(-1)*w≤0∧(32+(-1)*z≤0∧(-192)+(-1)*yT≤0))))∨(((16+(-1)*k+r+(-1)*w≤0∧(-192)+(-1)*yT≤0)∨(8+k+(-1)*r+w≤0∧((-8)+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0)))∨(((8+k+(-1)*r+w≤0∧(-8)+(-1)*k+r+(-1)*w≤0)∧(32+(-1)*z≤0∧(-192)+(-1)*yT≤0))∨(16+k+(-1)*r+w≤0∧(-192)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega)))⟩⟩,⟨ubK b,⟨ap3 k,
  apM a⟩⟩⟩,⟨⟨ubK e,⟨sep85 r 9,ubK w⟩⟩,⟨⟨sep85 r_half 4,
  apFD w⟩,⟨ubK v,sep85 r_half 3⟩⟩⟩⟩

theorem uBDQ : Rules53 .a 32 ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uCta h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uCtQ h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uCtX h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uCtT h lev hb hi cost
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkz:=rows85 39 0x146743a9803668b46f008ee270be0185837b6005fc33fea8260e0abbf0000be35d600072d956c000833b2f80012ce94e0002268964000ae1bdac001ae929b8003bda0130006376a500020a5390c004ae7f7400001fe72a0000a7bbd000010f423c0006586fc81552db07f00023e18ce0007c81870001a0bee00003b49ab200064d1538001b3672f8003c51722801304c49f0030c90052000343b8e4018b66cd3803d92390500f9030e7e00011fbb14000364f9b800bb79d650001cd857600021e68dc000dc9f0f000198813500066c5900000aa96d800015a5c1780031e05650007ad8d6a0002abe754000589eef800023e9640028ce8752004ba61c90001d70b750002dd6232006e66af8800049abe3c007cd7f170003e7df21000cc5006e000292d72c007918d5d8008e3e80000042c890e0017d783fc00285317e80029783f20034f5896200027e6ab4005f41a07800480b31c0002a6c3e6000a9b0f9c0030aca5180003bda520001671df000070ace3c017687d46000167a9dd000ff50c1a0018f02b2c00153018b80126672960001c4020e00581e32280020a539080031effa2000a409fbe000aa35d640288fe825800d8798ef0000efc69200abbfc6b40095a103180015c37b50072ed03ee00120a213c012d973ae80381f2b61001c9ff672003243df24000f5b1ad0004c9e02900cc08a4a201085a968000d854d618012b50e75000fc63436008805c31400993c05380001fb3a300047d9bda00397681f400141b26080013002cd001307055c000133ae4c009447f3980000bf87600027e6ab60000b4cd9c00022d25e800017fa41000110562200039ba03c00198a00d8006cd168d
private def bk0:=rows85 37 0x8a347e7805cd7b3d40206564860132780a700cc267c28075dc08f002a651636010872c53009ff02278061efab2c02b86f6be011e1a2ff009395721804fe03f4c030196dea01d2193530089cafa1804b21a31c02fc8d70a01dc07d7900e1bf53b80670a81b006fd867be03b6df57c0107d372d80987b59e4053724dfe02b56143501e5e7aad808dcf896c05dff50c603ec5c0d901837f31580873c1d840809a4d3204b5ed3db030a8597381353bb11c0a6b2d8de06d2d481f039cf3fb681322f93b00b38cb9d60458316fb021afb7e48143f5ed4c0b2d05dfe07c2a965f0338540d982bc347ee41a99bab340aa5b0b4906ab0fe1b821be2632c163308c8e0971ee8f3041bc65b08696add98c22e56c20a1793fe60d137b1a26f8dfe7c3fdc5dfbe984e0002b41df000164d948001678af8000d7785c00047d2c9000626c638002aae00c001d3f336000d7cc5100047eec580024d95b0003160eac0012c4aeb000b5508a80065b3a9c00343b8e60010f346f00186d6db80083188f4004a7b8a20027c9ab10018ba140800833b2fc007abb85e0032bd0c90015701f3800d589be4004e5955a002b1fba800162ab78800cc409ac00e0b6dd6006c8be7b002e9d033801f655b5c00c7bfe8a00642cd97003b7dc5e8013260e8400abf771200569705f003bda01380121ff30401518bb6c00ce2fa1f004b1f7678029783f2c01d70b7560086b25350040345158023c345fc0103c511e00b38e03b0078d2616803e345ec4017e46b8400bdeda7900488087f80770fa83c0231b1aa2010ee801700f3fed7b804558c80c02ea7471401b72b8dc00d8219568040a15de406e66af8802925e0db017687d4600a05dd12c062d9b34e03d92390501e9ae57e80a219301006df5aaaa03478627d0146743a9819bfbd0080000ce78406b29d48f0358bc463819e937ddc08ee270be06160ded807037f426821e5d6c341292e2d78000a370570005d06688002f860f400155f3aa000ce109f0cdfde80584eb493bcc27075848a0000ce785000f710b1800419d97c00245bbf6001e680ab108bb0e578a021d151c78620ae6a2a3cad3e116df7acf980005010c4b2a43a5b66c3d069b80016c0f10000f8d4acc007fa78fe0023f1cb57cc215bcca94c6acdf80098bbc620047d1e3e00244043f801f1a2f6000933529200776001100257afa580165b673f61e834dc74ba48846fd96174451803282df40014d029fa00e71dcdb0003bc5de80014f2d00000b13dde0164f2a3900c324014804d97fe9c001e4e45a000a7d7cd01a4c9b7080050bdf5000278cfae001e78131000a7a8178000db9d0c007e9e6fa002c1c4830011f0c67800ba644e800720ade8003b92d7d002e02c6c80142edf4c00d5ac5d200422a6c5003282c378022e9d60c001cd857600097ce450005115718002ce3be002086003601304c49f00fc272e5000551a5fc0007ebad200167a9dd000a7db38809fefab6c062e7c628025882114017cdcef0800bac5ab40075c2dd4002faf07f00153018b800b13c2bc00c2b2946007fa860d003d2bbc08015a9c00c01a7ac4b000d8798ef007e3e84380073e644c002952dd6001718ebb00e8e18608079af9ccc0256840c601f892d4c000343b8e000d3c49740668dd73003e0662ac01932c8978000f65f240c1535ab206604525102fe2c1a3810e29fac808bc9640a001f04fbf007918d5d8018a727d0002b86f6a0095cfee8001ad4d27801d785fcc00854f7460048b3fe9011dc4e178007255fbc010184b0e00073615d000e5b2ad8014bc1f9400659aefe0035d2537002bdecd38027029dcc01304c49e008294e4300068771c80005fc3b4034f589620002ff483027b8270a805f41a07c0040e631600023e9640002d3367800292d72c0008fdd8a0008b497b000e6e80f800441588c0010f346e0027e6ab70008f863380066204d40035d2536002b4b82f001ded009803668b46c01202cc7200d821956001856528800859121c028ce875200435929a0033baa9b800c7bfe8800045a4bc0029783f2002faf07f800ae1bdac017d0681e00045a4bd00005fc3b00005fe9040005a66ce000e6e80f0004415888004fcd56c009016638006cd168d
private def bk1:=rows85 37 0x43eb84a803ae16eae010dca93900c4574bb805d4e8e28023433bda0113ae24900c991620805ebe249c03f125a9801009ba4900ccd0f0e8079af9ccc02674998a01ea5a5b300abb167d00457c42dc02a36124e018c85c70008c5dd14804d97fe9c032b9785e03c5deb61010168a8d80a60510ec07a6b95fa028864c0401864802980aa5c41ec053724dfe020a06a59017b676db80fa39e5ec04144c58e02a960fbf01250175f80dfb0cf7c076dbeaf8020fa6e5b01108b34d80c61ec8f80fac0015e049ef62c503594ea47816fd7a5140a19d96e807a23481702f1f0d3d818542cb9c09a9dd88e069465cfb02567fc0c82b547e3cc1263f106e0ba0d0b3f0472b27bb03da795aa411f7f879e0d4cdd59a0452c18518252c8aa943d1f1f2c01a2cb8a470a49cfd938604e7d27034b56ecc61172b61051d8ad9f8c8c555821fc4e0bde1ce271e140be184d27dbf89bd8d137c5dfbe984e5df3fc4bf3f7aa6777a3a39300fc0007cfa0a0003f5d690001e95a680019e29f4000a796800007b2f9300025f3910001fc433c0014455c6000d93dd500053ebe680028261c4001bcdbf6000b3c57d000a4b5cb8004a8b3d80028dc15e0016d56fb0008431d4800427733c00278cfae001e78131000bf4d6f8004796ccc00310d668001105092000805d95800a62ef1c00414a720002e31d7700158fdd400095306340052cbe4a0029768f3001dc96be800b2425fc0040eb86a002c1c4830013199d08008114fc400596d9ce0000fd9d1003fb6740801a9bbc9800d28fbe60053f6f6a002b86f6b8010d1a09400ab80f9e0044fc842002c525938018620b9c0085bd84600650586f002af095c8016807ea4008e562f20076fb8bd0063dff458027ab51f4012c1134000baa23b700455613d802e5764a4012ff294200a176fa700434d8e18022e9d60c019eb277c008454d8b00745a63a8030957d7402925ed160127cb2030084410b1807e139728023c345fe01240bdeb00821800d804999ca5802e6bd9ea01d2ee2cb0001ac41280a552a444044e57d0e02f9b9de101dc48227808702f7ec085dac61600067b1eb000317db10001a1dc7000104ee7e000d4d225000b8c75d800531778c003237fb6001cf99130000fd9d1800dcb48e4005aa84560043346e100738ee6d803ed411a4011395f420080c258700414a721803a03bf5c0283dd2c60121b405d009fc07e9806032dbd400106765e0359a3f2f01f62e06c80c1bf98ac0be8281fe052590227041bc65b0800eb85ba80072d956e0021f39670017d783f800bac5ab4000b13dde006df654100285dbe980244043fc0019c213e000b13ddf00993c053804c13127c030c90052023177453001ad4d27800dc9f0f40064f3a220035d2537001f26b7280111d398c00b80b1b2000e6c2bb0001ded29003282df4003a716af60115632030003bf1a480c1535ab000155f3aa000e201070029783f28010d64a680c1535ab200f231abb00145dcc0800aa35d640011692f600642cd970030aca5180120a213c00c781596007c68bd800be8340f805a0dfe4004ff7d5b60220170c50009357c7800419d97c0002fe1da0002ff483001966bbf8001699b3c00ebc2fe6001cdd01f000882b1180047c319c00854f7460027e6ab7006cd168d80240598e401fba4f1a01d21935300314e4fa00081cc62c00047d2c8011395f43000e4abf7800292d72c001a1dc72023b89c2f00023f76280021e68dc00331026a01a7ac4b10015a5c17800ef6804c01b0432ac00677553700a33a1d4800570ded40061594a20031effa2000d7494d800ae1bdac00045a4bc005f5e0ff0010b2243802fa0d03c0052f07e40000bf87600022d25e80005fe9040005a66ce000e6e80f0004415888004fcd56c00d9a2d1a00480b31c
private def bk2:=rows85 36 0xe68ef0b00ad9e48600ae1bdaf00c46e60500eeedebe00929545100b31e4fb008e5e4f900ded2f7f00f35f399008a3488d009b854bb0081e288f00b38e03b00df14235008896f5f00c9e168100c737a410086ce45400ca0b7d000d8798ef009c0a77300bebc1ff00eb0b3b300e325ad300891b4dd00da0d32100a9ff68200e29c6a000a36af2700e5c8ae501603012b01b345a3701eb6d67b019dd54df0119c00ef0124314a5012b9cfed01483b85d01f1f41e501ed0f1c8018654ba501032b24301753a38a015f64a2101aee7edf01c2b59c701972ea5b010e783b001009ba490199a1e1d019c2a06c0197ed4de0142b47730185a79af03339c4ff0266c156503da1e39103d35cafd028864c0402ed0fa8c02f1f0d3d023c345ff021aaa0b304bdbc3b506b29d48f064f5080305ccbb9bf0660452510721c9bbf05c27883006a88301f07992e40e0be8340ff0903c6abf08521605f09090404b0b7a160f90ff8d92ff19dd54dff53b3734695b602e6150007b9c0f000aaf9d5000b13ddf000e4abf7000b8c75d000e8d657000be183d000c154ca000c42ce2000f15e71001cf99130012356790014699310029768f3002842cb9003339c4f00313631f0027a92e90072c71030077d83db005b668960054ae729004f56a3e005d6324a005d0148300488087f0056ecb3b00499a949006e4f87b005854e7b00a5126ed00b0a44c000ca0fb6d00dc6e3050091010ff012b9fafd0156490ef01b0a9ac301240bdeb01984cf85014d46a330108097e501f892d4c0164f2a39017a94e5301a7ac4b101e6be733015d8fd74014dc937f02817744b0201c83d302bc236cf0004ceb9306c7576cd060a9ad5906665720f000f7e71d001ee21630019eb8c90010076c0002c9097f00285efa9002b4483300298bbc700389db210047152fb0066280370003f5d6900596d9cf0075e17f30042a7ba3007da823400506c9830043346e100660fdf900868d40f00ca43ee10097f88f700d53f8f300a5774b9008819a8100ceeaa6f00c1b8fff008db0e7300047d2c9010be610701365ffa7010fc33f501edb8be50008fdd8b00093656c001f405fb052590227001a1dc730010f346f00126af8f001790a75002c556f100331026b0032cd77f0078a2e45005663b6b0052f07e500569705f0077b40270063dff45005204fdf0063c0acb00bf235c200bdeda790086b25355fd5171ff000e6c2bb019416fa101b0432ad01028577901304c49f016837f90001e64e97001e78131028ce8753002ab6d250033d71930028364c10028bb981003727c3d04771385f06160ded80000673c200073615d007adb59e005b03c4100570ded70061594a30040e631700fa39e5e001298bf9001c957ef001496b9700068771c00053cb40002563ab3003f4f37d002e31d7700396cab7000a7d7cd06775537f006a6ef2600435929a04999ca5b00629c9f400836a8cb00a0ea57b001cb655b00eb85bab0013c67d701f8fa10f011e1a2ff002ae03e7003b92d7d005512b3300650586f00106765f0095cfee8008ba7583002faf07f0195cbc2f01f84e5ca007c68bd802f9b9de102effa8630003d2b4d008f0d17f00fdd278d026648c1a02054aa1700a23f7bb011563203017d0681f023b89c2f002b1fba80035d2537003ae16ea008294e4300f9afe2e2054aa17f0009f9aad00017f0ed0030aca5100e4ffb39000a4b5cb0002ff483012b50e7500c90f7c90005a66cf0011f0c670008b497b00f231abb00207318b01d219353011395f43012667296001ae929b001105623001cdd01f000d0ee39012e9872400023e96400677553700047eec500901663900aa5e457000ae1bda0027e6ab70031effa20aa5e457f000879a37001988135003bda013002b4b82f005f5e0ff00d8219560003bda520031e056500077e3490146743a9000e2010700022d25e007e31a1b00d9a2d1b002b86f6b002a8d7590015c37b500482884f0132780a700be8340f0021644870220170c50029783f20000bf87600017fa4100045a4bd0002d33670013f355b00480b31c000882b11000e6e80f006cd168d
private def bk3:=rows85 37 0x165a91fa0090f14ea80621af36803b9ac9fe0128c64a7009484a0a806972b43802e67abce01953271700e6accef804cbed74c02a89b2d201736e3d500ad93a948055a4525c021ee206e01260ed5900bebc1ff8050a8505c0257bcade0112158b500882218d80459b81b402aff8872019a19b1b00a33a1d480446c68d404bd935a2035094c420177ebcbb80974ef24405f1c2a160314e268c01ae8598900dee730540600c797203f113b8b0142a141780c58f0ee40667389fe077fd62740308a0aed8163c57a8c0eb73e1ce06bea7229022b779c9819dd54dfc1d211f0b60b680181505f2b0d4382c5921bc81f4563fd808f0d17ff05f41a07f870d23188c47ab1bafe45da86dff55ff10e7f8000d8705c00045924f8031e5cff0003cdf9a8002b7d85c001ee9da40010c5a2f000b867a8800667fd9400295e57e0015c37b500109ad49000c421fac005a3060e003c4f3550017d8e11800f3c1148004160a8e00217e2ce00187570180081cc62c008453b4e007bbf1f70030b12b9001c5c13340086fafda0050a8505002268560001b4ab2f800c141be2004c1781b004eecd0e8021c4341c01c45bcac00f32ac050043dc40d802887200c000361c16000116493007a5108d804028875c03b319cb201be8430c008aed6718056b9308c02960a1960144390070084686b7804ad65c48037021b32011912f2e00bcaf69b8000adedc400045a4bc0273dfaf70100a21d780010e8c74000adf61605702622502e856da18181a15ae817bdf4a660008fd4a60006cb9ce80024439840010c5a2e175ab6aff0f097fba780049ba93471704cdfe0014f70bb000d4ef6b8007d1e4100024cd86e2a4fca26d1b97947658007ae281000313631e003cbec060012cbca2800ccf93cc0078ba8d20037344a7001eefc7d8008453b4c0049a5e4200510d5710038df4a48014ad144400cca79360073bbea70078c916e0025b250e401355dcea00a8d5049006cd3522000189386400017f0ec019547409009cf7ebd8002715ef4075b9f0e60310d79b50000bfd208007e1c3980036630b60002d3367001b153f680111667640008b497a00c69ca130052755fb00020b05440013f355a000e6e80f0004415888004cfd6f0002bda7bc000344d53001fabe83000ccc0f7c0084686b60051b8d33003668b468023b14a40000cd4e7c023c345ff0006c11c9015344d8240099fade600651439a040dbc05d8005d6ada801001ed320038b82660020b05478017d783fc00229618e0038df4a4001b57b250010e21a0c0038fe98800182ef5c00020b0540006c11c9438b8266fe10d8b447f00182837c0000689aa400e552d7a00cbbb78a0022ed43680084686b40009ce7fa00654c9c50000d0b6e8075b9f0e4000512a22006e3b5ab000941fe50e552d7bfc0001a16dc004028875000413c488003250e8c45da86dfe000aefe0e0017cb86d0000512a200001b0e0a00008b249002887200800c67d8f400b99eaf2000413c480003250e8800937e14800e3369e80002b7d85000f77e3e800b99eaf0009119c2c00043168b000c67d8f000ca99388004362d10002aafcdd000139cff0004160a8c001266c36001b9a2530008453b4803adcf8700139efd7a0021c43410004403ad00001b0e0800008b24800015bec2000cd4e7d8000862d1400231ed6a0010e21a000273dfaf0002114ed0001eefc7c0000d1354
namespace C175
def p0:=bkz 0x464e111f88997e2102388704bc03d24f432a1126a040a0a8090520a59891901a0e18314
def p1:=bkz 0x11938440b362102388704bc03d24f432a1126a040a0a8090520a59891901a0e01314
def p2:=bkz 0x450e111f88997e2102388704bc03d2755889dd020505404829052b649881901a0e18314
def p3:=bkz 0x11438440b362102388704bc03d2755889dd020505404829052b649881901a0e01314
def p4:=bkz 0x119384407e4233220ff01f88704bc03d24f432a1126a040a0a8090520a59891901a0e18314
def p5:=bkz 0x114384407e4233220ff01f88704bc03d24f588935020444f90a8090520a59891901a0e18314
def p6:=bkz 0x80f8880f908cce713f0b7004ff01ab9d28fd4e27c4475841a2a0890a9ee8f16484bfe11de93cc158c53564e84807a2f8957c03c640d0d9b214
def p7:=bkz 0x114384407e42199ce27e16f0027f80d5c7491fa9c4fa150222153dd1e16484bfe08ef49e60544475841d84b45f12afb1901a0d9b314
def g : Lean.RArray Formula := (efF (l (y (b 13 (b 6 (b 3 (efD jWBD jWFv jWAG) jWaZ) (b 9 (b 7 jWCe (b 8 jWq jWDC)) (b 11 (b 10 jWt jWn) (b 12 jWY jWi)))) (b 20 (b 16 (b 14 jWFh (b 15 jWPt jWAq)) (b 18 (b 17 jWJB jWGO) (b 19 (l jW0A) jWE7))) (b 23 (b 21 jWUR jWAQ8) (b 25 (b 24 jWCi jWMz) (b 26 jWOL (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW7d (m 17200736 jWA)) jWLM) (m (-102077604) jWE)) (m 42165442 (v 8))) (m 2077604 jWG)) (m 20919644 (v 7))) (m 4564158 jWC)) (m 114103950 (v 5))) jWAUU) jW7e) (m 15132688 jWP)) jW7f) (m 2962280 jWF)) (m 784503 jWH)) (m 1571394 jWJ)))))))))) jWR1 (l jW0I) (l jWjF) jWE8)
private def bKA:=tree85 d (fun i=>[p0,p1,p2,p3,p4,p5,p6,p7].getD i p0) (fun _=>(bkz)) vA 3 3 1
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKA 0x4888d1422438ee5a2844871dcb450890e0450e1101f90811db828a7612f00f4808c88abb65419f181107d7a87306a17fc51769b4492364540481a6034cf0c0de9e464068366cc546d71024d84407e420476e0a29d84bc03d2023222aed95067c60441f5ea1cc1a85ff145da6d1248d91501206980d33c3037a791901a0d9b3151b9d1a28448712408b68dda22a97915f023a284bd02285114469690254954c087909a1353685135a2641e3862a26bc9163a37688aa5e457c08e8a12f408a144511a5a40952553021e42684d4da144d6899078e18a898ed092045b468bf03697ed1023a284bd02285114469690254954c087909a1353685135a2641e3662a26b89203f1a0bf0369780de8811a284ba08a1562a291ab482557faeffe3b023c89a26cda28b5a4c878f10a8a6f12411601b8d01fd13ebd439e03e8a12e822840268a46ad20954aac08f22689b368a2d69321e3642a27bc901f8d01fd13ebd439e03e8a12e822840268a46ad20954aa589023c89a26cda28b5a4c878d90a89ced08895a914384407e422b85ba780fc43825e01e927ac449a8102227c85404829052cc48c80d070c98a096e8228708e21027d95f7f7c25e01e9204ccc4b299662ff0364044aa34becc74ad780c0d9067a269fa04b7b258096cfd87ff6320341b3662836ba2870880fc8408ea0ca4c784bc03d2d05225ef03540449639aa8e18ae3163035404d665df4003a85b80971280dfb85655b4fd0c80d070e18a0e2e88918919384407e422b85ba780fc43825e01e927a19508935020505404829052cc48c80d070c98a094e840dcc0e2f08e21027d95f7f7c25e01e9204ccc4b0b45581f2364044aa34becc74ad780c0d9304b7b25809499662ff0cfd87ff6320341b36628393882120ae180d8880f90811a832931e12e03d315288bce8d50229639aa8e315c62c60d5007800ea16e04c82912f791280dfb8acab69fc3206870e10a0eef0888d6a50450e1102cd48409e21c12f00f49d56227740814150120a414ad92620640683804c504474a2214a1411938440b352102788704bc03d24f432a1126a040a0a8090520a59891901a0e01314111c247)
  h (by decide +kernel)
end C175
namespace C180
def p0:=vNg 0x402020078010840409
def p1:=bkz 0xd1612e1614898182fc5a80fe26403f1be06f90026c59a707eb1b1181ced15db8f580e304f5c8ad015263bc461a0bd014a2294451a3e8a1226509c315
def p2:=vc 0x4020008a00407
def p3:=bkz 0x34584b80db02fc5a80fe26403f1be06f900303b24b0753c26d81ced240bdeba15a02a4c7788c3417a029445288a31071827ad3afdfe4e509c315
def p4:=vc 0x4020008d00407
def p5:=bkz 0x490b1d8d0ad099cd126103fd841bf401346e61158941a42a49542051e4db41444f03414
def p6:=bkz 0x5d0c5ec1039ccd0b50bd043ce41bfe02746161f50949d4164a54295244e241c44f84414
def p7:=bkz 0x5d0c5dc10b50bdccd23903fce41bfe02746161f50949d4164a54295244e241c44f84414
def p8:=bkz 0x8325c22005610806401b005d8002908e88f44ca84109a80b462a40921884e01513
def p9:=bkz 0x8325a22019006b08440af05d8002908e88f44ca84109a80b462a40921884e01513
def p10:=bkz 0x8285c22005610806401b005d8002908e88f5682135016844f822a40921884e01513
def p11:=bkz 0x5d023daf6e0823f340b101fce41bfc09d30a0477d16ac953a85952a29648b890e24f84314
def p12:=bkz 0x5d18baf6e0823f341c81fce41bfc09d30a0477d56a4953a85952a29648b890e24f84314
def p13:=bkz 0x8c9c1b44411e420140fe0a0df001491d47a9968ca4126a0b58ac098624e01313
def p14:=bkz 0x8284c1a5118908015e0bb0005211d16aa0644821dd0168c548123d909880e01513
def p15:=bkz 0x8324c1a61100cb48440af05d8002908e88f44ca84109a80b462a40921884e01513
def p16:=bkz 0x5d18baf6e0a162033e6825ce41bfc09d30a0477d16ac953a85952a29648b890e24f84314
def p17:=bkz 0x8c9c1b4456081967819c8412e0a0df001491d47a9958cc4126a0b58ac098624e1a313
def p18:=vL 0x84411c083a80c
def p19:=bkz 0x5d01fdedc147206fcd16a0873906ff0274c2d11e4fb0953a85943cc29648b890e25004314
def p20:=bkz 0x5d18baf6e0a39037e68b50439c837f813a61408efb0953a85952a29648b890e24f84314
def p21:=bkz 0x9c34a22205690806600bb0005211d2893210426a02d128d3263805481223d0edda17784e1a513
def g : Lean.RArray Formula := (efL (l (y (b 18 (b 9 (b 4 (b 2 jWl2 jWAUE) (b 6 (b 5 jWBG jWA1f) (b 7 jWAb (b 8 jWIp jWIQ)))) (b 13 (b 11 (b 10 jWgU jWYQ) (b 12 jWj jWg)) (b 15 (b 14 jWDt (l (a jWj1 jWH))) (b 16 jWAq (b 17 jWFJ (l (a jWgV jWH))))))) (b 27 (b 22 (b 20 (b 19 jWA1g jWA1h) (b 21 jWI jWGf)) (b 24 (b 23 jWF1 jWAUV) (b 25 jWKW (b 26 (l jW7g) jWA1i)))) (b 32 (b 29 (b 28 jWFT jWZ5) (b 30 jWWw (b 31 jWB9 jWGn))) (b 34 (b 33 jWNG jWHP) (b 35 jWNH (b 36 (l jWA1j) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWBK) (m 17200736 (v 9))) jWXb) (m (-102077604) jWG)) (m 42165442 (v 7))) (m 2077604 jWH)) (m 20919644 (v 6))) (m 4564158 jWD)) (m 114103950 (v 5))) (m (-52363171) (v 3))) jW7e) (m 15132688 jWU)) jW7f) (m 2962280 jWJ)) (m 784503 jWP)) (m 1571394 jWQ))))))))))) (l (j jWANE (y jWA1k))) (l jWARf) jWA1l jWARh (l (j jWpe jWA1m)) jWA1n jWKM jWAa jW9 jW8)
private def bKB:=tree85 d (fun i=>[p4,p0,p1,p2,p5,p6,p7,p8,p9,p10,p3,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21].getD i p4) (fun i=>[(bkz),(vL2),(v6),(vAd),(vR)].getD i (bkz)) vA 4 5 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 6 (bKB 0xc6468828c8243a5034584b80db02fc5a80fe26403f1be06f90026c59a707eb1b1181ced15db8f580e304f5c8ad015263bc461a0bd014a2294451a3e8a1226509c3151d070a065012140c688b0d0e17418a7597e0bf34e73be013a1850aa98f35f399e0b500c50474804a2752529244717ea31c703884f9f51415871750b2fc17e69ce77c027430a17d188f0ed4031411d201289d464c8be7b7052924479199ce9703884f9f51415c78d1161c68890e3440f619) (d 6 (vA 0x234c68) (d 6 (d 3 (bKB 0xc61394a54142d1100c8035c42005782ec001484745aab410ee80b462a4091ec84c40700a898843c142c1100c8035e42005782ec001484745aab410ee80b462a4091ec84c40700a898843c142c11086bc8400af05d8002908e8b550322410ee80b462a4091ec84c40700a898843a950509c34c22005710c0176000a423a2d540c89043ba02d18a90247b213101c02a26210e442142e1ae5ae22e244e42e0a0df8005223a5ab0324823ba82a8127b22620700a098823c608b0e30448718207b5295064b44403200d7108015e0bb0005211d11e89950821350168c5481243109c02a26210f064b04403200d7908015e0bb0005211d11e89950821350168c5481243109c02a26210f064b04421af21002bc176000a423a23d13294644821350168c5481243109c02a26210ea5419270d3088015c43005d8002908e88f44ca51912084d405a31520490c42700a898843910864b86b96b88b891390b82837e001488e91e932a8c92089aa0aa04a1889c02826208f1822c38c1121c6081edca529743177042d42f7b340e40ff3906ff809d18587d4252750592950a549138907113e11050471d7418acc105a82f5f9a03979cef804e86150fa42513a816452a0a52488e240e213e11450471d7418acc10debf34072f39df009d0c2a1f456a12513a816452a0a52488e240e213e11450471d4a5d0c57bd6c1039ecd043ce41bfe02746161f4ad44949d4164a54295244e241c44f8441411c72204901167997a978d718e7d176106fd004d1b98452ad32506935508147936d05113c0d050471e3045871822438c103da94a490b1d8d0ad099ed106103fd841bf401346e61158941a42a49542051e4db41444f0341411c749058b23415a0997e88185ec3b4009a1b942298940d20a912a82048f236d02884f0351411c749058b234332fd100893d8768013437284505694940d20a912a82048f236d02884f035141207529242c5e65a34044bb4410f6106fd004d1b98450ad5250690a925508147936d05113c0d050481c881242c5e65ea5e35e448994df45d841bf401346e61142b54941a4d542051e4db41444f1a41412878c1161c60890e3040f6443a421e270083d4d1401dc70117909c176000a423a23d1328c641581765634109a905445a1092188511a5141487842d4b41fee5d0629c749f82fcd39cef804e86150fa0b500c508944ea3950528964322389038852a551515071b210f1380419268a00ee3808bc84e0bb0005211d11e89946320ac0bb2b1a084d482a22d08490c4288d28a0a438b0af40e7ff702567fc0cf800a1ebf063ceb308a823d07c0d5e79075a39c7009ff86f09d8000015c200db74af3f4013ff0de1381f13577e000239e43ac88025eb56a9c384728cf0006e955157c606a19e076e0bf850a78405857a073e1009ebf8aff0727fd9cc302b4d857f709b278d8b1141c50890e2840f651) (d 3 (bKB 0x4e5295050b44403200d6108815e0bb0005211d16aad043ba02d18a90247b213101c02a26210f07ab04403200d6908815e0bb0005211d11e89950821350168c5481243109c02a26210f07ab04403200d002b08640bb0005211d11e89950821350168c5481243109c02a26210ea5252220f57969c44a3200d00911c84e0bb0005211d11e899508213520a90248621380544c431e3045871822438c103da94a43064b04403200d6908815e0bb0005211d11e89950821350168c5481243109c02a26210f064b04403200d002b08640bb0005211d11e89950821350168c5481243109c02a26210ea51d2220c97969c44a3200d00911c84e0bb0005211d11e899508213520a90248621380544c431e3045871822438c103db94a5195d0c5cc11bddcd0b513903fce41bfe02746161f50949d4164a54295244e241c44f8441411c75d0c5cc10b50bd039ccd04bce41bfe02746161f50949d4164a54295244e241c44f8441411c7528a91092022c07fd4bc6ad684c80c73e8bb0837e80268dcc22b128349aa840a3c9b682889e06828248f1822c38c1121c6081ed4a511490b1c8d199dd1211203fd841bf401346e61142b54941a42a49542051e4db41444f034141207490b1c8d1990112cd104bd841bf401346e61142b54941a42a49542051e4db41444f034141207529242c7a34044b34466410f6106fd004d1b98450ad5250690a925508147936d05113c0d050481c88490b103fea5e35a642448994df45d841bf401346e61142b54941a4d542051e4db41444f1a41413078c1161c60890e3040f63f) (bKB 0x34698a0c4e529507ab44403200d6108815e0bb0005211d11e89950821350168c5481243109c02a26210f07ab0440321aa45427610c8176000a423a23d13290346821350168c5481243109c34a26238f07ab04421a005610806620bb0005211d11e89950821350168c5481243109c02a26210ea525441eaf2d388908403219e48217782ec0014847447a2652068d0426a41520490c4270d28988e3c608b0e3040f6a5290c192c1100c86a91509d843205d8002908e88f44ca40d1a084d405a31520490c4270d28988e3c192c110868015842019882ec0014847447a26542084d405a31520490c42700a898843a94751064bcb4e2242100c86792085de0bb0005211d11e899481a34109a905481243109c34a26238f1822c38c103db94a519ba18b98216a398c69bfccd04bce41bfe02746161f46f48949d4164a54295244e241c44f9b41413075d0c5cc11bd039ccd0b5047ce41bfe02746161f50949d4164a54295244e241c44f8441411c7528aa09201167d49e349a20ad0cc508ef7b0ed002686e508a19921281a46aa08123c8db40a213c654504d1e30458718207b529445242c72342b462108cff34412f6106fd004d1b98451994250690a925508147936d05113c690504c1d242c72346641873442b411f6106fd004d1b98456250690a925508147936d05113c0d050471d4a490b1e8d061cd10ad099043d841bf401346e61158941a42a49542051e4db41444f0341411c74124162fa93c6934415a198a11def61da004d0dca1143324250348d541024791b68144278ca8a0983c608b0e3040f639))) (d 3 (bKB 0x3184e52950509834c220197908015e0bb0005211d16aad043ba02d18a90247b213101c02a26210ee5ca950509834e22005710c0176000a423a2d540c89043ba02d18a90247b213101c02a26210e442142c1b05ae22e244e42e0a0df8005223a5ab0324823ba82a8127b22620700a098823c608b0e30448718207b52950649834c220197908015e0bb0005211d11e89950821350168c5481243109c02a26210ed5aa950649834e22005710c0176000a423a23d13294644821350168c5481243109c02a26210e442192c1b05ae22e244e42e0a0df8005223a47a4caa3248226a82a8128622700a098823c608b0e30448718207b7294a5d18baf7608b503fe683903f9c837f813a61408efb0953a85952a29648b890e24f8431411c762c54a5d0c56bd7c1039ecd043ce41bfe02746161f4ad44949d4164a54295244e241c44f8441411c722174315af6165f05e5ce7f5b7cd73906ff809d18587d2b51252753950a549138907113e710504a1e3045871822438c103da94a5d023daf7608b503fe683903f9c837f813a61408efb0953a85952a29648b890e24f8431412075ab54a5d011e6bd7c10162ecd043ce41bfe02746161f42d4c949d4164a54295244e241c44f8441412472205d011e6bd8597c1718a7cd73906ff809d18587d0b53252753950a549138907113e11050471e3045871822438c103d910e14a0a428d10a160d043c45cc70cc6dc85c811150c1bf008744ec64bdd2ae8ffbc0758117e085c064ca185dfc8d4f95a345c0550252dfadc5c4d9a4141bc7940424dbe94feff3e3c0acbff9924162600297ad73846bf44e02442148fb4153a004884291f056800202ebfcc402eb16ade269183a2f0f078204172104fea7f2b0bc8c061c4839c009ddc26ae144894589b1c28d8b1141c50890e2840f655) (d 3 (bKB 0x9ca52a0a13069844032d21102bc176000a423a2d55a0877405a3152048f642620380544c421e0a13069445e42019082bc176000a423a2d55a0877405a3152048f642620380544c421e0a13069444032105610c8176000a423a2d55a0877405a3152048f642620380544c421d4a8284c1a711002b084033105d8002908e8b556821dd0168c548123d909880e0151310872210a160d82d711519112272170506fc002911d2d5b411dd4154093d91310380504c411e3045871822438c103da94a7b0649834a22f2100c8415e0bb0005211d11e89950821350168c5481243109c02a26210f0649834a22019082b08640bb0005211d11e89950821350168c5481243109c02a26210ea5419260d3888015842019882ec0014847447a26542084d405a31520490c42700a898843910864b06c16b88a8c8891390b82837e001488e91e932c2089aa0aa04a1889c02826208f1822c38c1121c6081edca5297462ebdd822d40df9a8e40fe720dfe04e985023bec254ea1654a8a5922e243893e10c50471d7462ebdb8207fcd16a4e40fe720dfe04e985023bec254ea1654a8a5922e243893e10c50471d7462ebdb822d49c819f3412e720dfe04e985023bec254ea1654a8a5922e243893e10c50471d4a5d0c56bd7c1039ccd0b5047ce41bfe02746161f50949d4164a54295244e241c44f8441411c72204901166998a978d5ad118e7d176106fd004d1b984562506935508147936d05113c0d050471e3045871822438c103da94a49163a67468ad037e8a6103fb0837d009a6e408e8b894348a94aa2063cb6d0a24f0331411c749163a66c681ff445696103fb0837d009a6e408e8b894348a94aa2063cb6d0a24f0331411c749163a66c68ad2c2067d104bb0837d009a6e408e8b894348a94aa2063cb6d0a24f0331411c7529242c5a65e377442b45840ff6106fd004d1b98456250690a925508147936d05113c0d050471c881242c5a662a5e356b44639f45d841bf401346e61158941a4d542051e4db41444f0341411878c1161c60890e3040f63f) (d 3 (bKB 0x9ca528d9a2d1b818f7fd166110562398bfd20c05a66cf345fc3b424771cdcbd1dc7373b00000102675c9c127e6ab7891f66f6e33d6c6b59cfd9d1c1506c98382d65dfc638b497b10737407e4260059b849b5e0f53069444032105610c8176000a423a23d132a10426a02d18a90248621380544c421e0a1306944440ac2100cc4176000a423a23d5a084d405a113e08a90248621380544c431d4a8284c1a711002b084033105d8002908e88f5682135016844f822a40921884e0151310c7441ea60d4169c448420190e02972fbc176000a423a23d132a10426a41520490c4270d28988e3c608b0e3040f6a529ec58aa5419260d38883040cb3d843205d8002908e88f44ca31922084d405a31520490c4270d28988e3a20c9306a0b4e2242115a8305fbc176000a423a23d1328c6488213520a90248621386944c471e30458718207b7294a5d18baf76081df350b101fce41bfc09d30a0477d16ac953a85952a29648b890e24f84314120783054a5d0c56bd7c10162ccd04bce41bfe02746161f42d4c949d4164a54295244e241c44f844141207424808b34cc54bc6a6895f0311b81fec20dfa009a37308a15aa4a0d26aa1028f26da0a2278d20a09a3c608b0e3040f6a5292458e99d1a077d1422407f6106fa0134dc811d1456d250d22a52a8818f2db42893c0cc50481d2458e99b1a84480cfa20976106fa0134dc811d1456d250d22a52a8818f2db42893c0cc50481d2458e99b1a07fd1422407f6106fa0134dc811d1456d250d22a52a8818f2db42893c0cc50481d4a490b169978d0112cd104bd841bf401346e61142b54941a42a49542051e4db41444f034141207424858b4cc54bc6a6895f0311b81fec20dfa009a37308a15aa4a0d26aa1028f26da0a2278d20a0983c608b0e3040f637) (bKB 0x5294e209149328290b53a0c1ee2ddc0213a97a0ec1ae3302207f90b8d7037e008ab00ea153a0c188c93a089aa0a98cd00488af10a709f3482a300e8284c1a61100ca158ec166f2138996c008ab0074d0520eeb00af190426a35f46b1b8054812414e09b36a262b0e6cd168df0c7bfe8bf711826cc5fe907819e2fe1db807fa0bee001be00000389b93e1ef04fcd56ff11ad8c3f0419d97fc1a0bee070b4cd9f81712eb0aa0d9307c9810b3c728233f95c45a4bde839ba03fe4d6eb6172554e2142c1ac22033c43232c11f8022ac03ad1715a13015e6411353713b64380aa04a0a709b36824260e41225012145bb8040499835c660440ff2171ae06fc0115601d6192015e64113538e98df7015319a009414e13e69050541c80498c1a61100ca158ec166f2138996c008890eebc03a04c0bccb95856528e716609a9054812004ceb938e1ff2f4e1366d44c651db345a37c3ae16eafce2304d985fe907819e17f0edc03f682fb8006f80000071f673c4204fcd56fc18594b57b33580244d05f70382d3367e02e25d61541b260f9fdd00c648b497bd39ba03f820cecbf3ab0304864a87e024cc1ac22033c43232c11f802104f08701d05e007f3ab0aca51dc5984d50550240133ae4e721ee2cf1366d0485a1c4e83d4c1a511102b484033005d8002908e88f44ca84109a80b462a40921884e015131087aaea3344e8284c1a511102b484033005d8002908e8b556821dd0168c548123d909880e015131087aaea3354a13a0a13069c4400ad2100cc0176000a423a2d55a0877405a3152048f642620380544c421e70d3888015a42019802ec00148474a24c84109a80b44a34c98e01520488f43b7685de1386944c4d1dcba18ad7af82073b9a16a0879c837fc04e8c2c3ea1293a82c94a852a489c483889f08828238ebaf7af82073b9a16a0879c837fc04e8c2a88f13ea1293a82c90f3052a489c48388a008828248e4438549328290b53a0c1ee2ddc0213a97a0ec1a08788b0cc10b8d7037e008ab00ea153a0c188c93a089aa0a98cd00488af10a709f3482a300e2142c1b06386636e2207f90b90222a1837e010e89d8c97ba55d1ff780eb022fc10b80c99430bbf91a9f2b468b80aa04a5bf5b8b89b34828378e294048516ee01012660d043c45866085c6b81bf004558075864805799044d4e3a637dc054c66802505384f9a41415079702c2913036152812a932a6e2d407f8993860ccfcb06fc801d611c264891329e260ccfcbc0568c3c9233f90c31c827f87f017a414630aa55a2e079892f1c4e9d41421078c1161c60890e3040f649)))))))
  h (by decide +kernel)
end C180
namespace C465
def p0:=vL 0x8541280844811
def p1:=vO 0x30a83280899308481d
def p2:=bkz 0x20f138bb3fb4ddaeed4089c841caf17238af8027c986791c260938c1045f803200d00e80f01515
def p3:=vJC 0x7861c277e27fc203
def p4:=bkz 0x20f1389d05bf113908796e2a7f9b001fd3885044d8e20c0e13049c46843200d00e80e01513
def p5:=bkz 0x20f1389d05bf114108396e2a7f9b001fd3885044d8e20c0e13049c46843200d00e80e01513
def p6:=vAb 0x28d40ee287e185404c715
def p7:=jD 398604 0x1f65b0d96d168841f898448045
def p8:=vE6 0x19c2a06cecbe6e77871f6a08d209ffed411a4614faf9a7053cb40009e33eb80ee4b5f423c579c607fcbcc99fbc16f00000060982165b1a19c2a06ce9f84e5ca9477182e8479e04c42ca0b0de0487fcc10243fe6094fff2c1c9174eb060
def p9:=bkz 0x41e21afc450420e5b8a9ea57394f6003fa213a2085044d8e20c0e13049c46843200d00e80e1b513
def p10:=bkz 0x83c435f88a0841caf097ce45ce2be003fa126c209dc0059365380719bbe6fc5f8384c1272fb01e7c43200d00e80e1c513
def p11:=bkz 0x20f1389d05df113908396e2a7f9b001fd3885044d8e20c0e13049c46843200d00e80e01513
def p12:=bkz 0x20f1389d05df11072988702a7f9b001fd3885044d8e20c0e13049c46843200d00e80e01513
def p13:=vO 0x30a83280898308481d
def p14:=bkz 0x12e01b6601a1dc7303c6930b761ba71ba05fc6e802ba8307d85a9c4c81365ffa7dc068771cc2ef20e1cf0761d40be183dc4596d9cfe0d821956d85198fed6461c81e680abc0568054807080f1e417
def p15:=bkz 0x20f138bb3fb4ddaeed3889c843caf17238af8027c986791c260938c1045f803200d00e80f01515
def p16:=bkz 0x20f138bb3fb4ddaeed3088024e421e578b91c57c013e4c33c8e170c1045f803200d00e80f01515
def p17:=bkz 0x410d64a6b38bb3fb4ddaeed4089c841caf17238af8027c986791c260938c1045f803200d00e80f1b515
def p18:=bkz 0x4285811692f6041ffd2f61ca71ca71ca05fc45c8433baa9bee08b497b7332c60784de02857f371d4f4f032ef7752bdf0e16095b3bdb1b9b5a9a4fc0640340740d9b417
def p19:=bkz 0x821ac94d61afc450420e5b8a9ea57394f6003fa213a2085044d8e20c0e13049c46843200d00e80e1b513
def p20:=bkz 0x20f10d7e22821072dc57c007f4221408107e9e6fbb44181c2225f39171849c76843200d00e80e1a513
def p21:=bkz 0x25c01f1a2f630d7e2d4813204771385fbc20a5390ce2f5e20232166cbe11fdb3a07093d5a8fb8c0164d94d34aa5488e03608655b30a31c96089a0c42b4015200e100f1e513
def p22:=jD 939531 0x43150c190590f7094f96606c5e08a1c1f83
def p23:=vDK 0x821e99026ac84bf1a34186
def p24:=vVL 0x1617fa0bfcf107d37c4272204918c4
def p25:=vL 0x8541120844811
def p26:=jD 922892 0x14c2ff93be2d090f620fee4ef620d4bdaae407a5
def p27:=vE3 0x9d0f97e08180006
def p28:=vG 0x498470868850408
def p29:=vE3 0x9d0f8fe48180006
def p30:=vVQ 0xf150027083f255005
def p31:=vQ5 0x81c45105062392199c2230543
def p32:=vMI 0x959ff0330b476c0721a620f81aa27afe2bc0461075a381e5f5613e0be5645a0c07b000000a230491cc76f4907cc6e36422827f7a0c581bcb8b997bc3187b23e8097ce44037a8c5db643e26aee176767146dba5798
def p33:=vQN 0x28e0500a189ca1b58788283
def p34:=vX6 0xfb2d9ed168841f898448045
def p35:=vBV 0xbac55a373eff084100a43
def p36:=bkz 0x829fb7b567810b7e227210f2dc54ff36003fa6213b99f80429220c0e13049c46843200d00e80e1b513
def p37:=bkz 0x829fb7b567810b7e22821072dc54ff36003fa6213b99f80429220c0e13049c46843200d00e80e1b513
def p38:=bkz 0x7d80f8d17b1c35f823f762f3811f4b2708f73c563f7519c343b8e7f9402fc8d70b0024d95b31af7b69e728b155bc738f503608655b98ad2e0bf9e050aef38821e68df8066204d780ef6804f80f9d513
def p39:=bkz 0x7d80f8d17b1c35f823f762f4011f4b2700f73c563f7519c343b8e7f9402fc8d70b0024d95b31af7b69e728b155bc738f503608655b98ad2e0bf9e050aef38821e68df8066204d780ef6804f80f9d513
def p40:=bkz 0x20f1389d05df11072948722a7f9b001fd3885044d8e20c0e13049c46843200d00e80e01513
def p41:=bkz 0x20f1380673c2e177c441ca521c8af800085005c63aef10a7a817e01c66fe3e843e0e13049c76843200d00e80e1c513
def p42:=bkz 0x20f1380673c2e177c44e420e5b8af800085005c63aef10a7a817e01c66fe3e843e0e13049c76843200d00e80e1c513
def p43:=bk0 0x2031395105df190129877043e00112014210f70305a29c0053089f3442a00d00480e01513
def p44:=bk0 0x2041395105df190129477243e00112014210f70305a29c0053089f3442a00d00480e01513
def p45:=bk0 0x2041395105df1938e8096e43e00112014210f70305a29c0053089f3442a00d00480e01513
def p46:=bk0 0x2041395105df190129877043e00112014210f70305a29c0053089f3442a00d00480e01513
def p47:=bk0 0x2031395b05df1938e8095e42c721396d800a49d9524440053089cac842a00d00480e01513
def p48:=bk0 0x2031395b05df190129876042c721396d800a49d9524440053089cac842a00d00480e01513
def p49:=bk0 0x117985fa0fb50469dcde98de817f37a050f404af3202721a01f601d201cb4f27f083e5312a3dc16f605ca96273d132b467888ee305dc47c846f9c3ffcb07d06e80f9e416
def p50:=bk0 0x41c1460eea6b05213f8cb8e81eb9a829f825ea0b780b539eeb720c718f5d19f002b08ab5fd4bdcfb40540340240e1b415
def p51:=bk0 0x5dc034a0dbe7fc02d62a0944ec8e7cde50068c03fa19a114eb8e5a4031e31c11cc6847c403aa01bf00f83513
def p52:=bk0 0x5dc034a0dbe7fc7412016b3cec8e7cde50068c03fa19a114eb8e5a4031e31c11cc6847c403aa01bf00f83513
def p53:=bk0 0x5dc034a0dbe7fc02d6320940ec8e7cde50068c03fa19a114eb8e5a4031e31c11cc6847c403aa01bf00f83513
def p54:=vO 0x30a82260c58308481d
def p55:=bk0 0x5557236312f06bf2f6014720c88046572def495809d8651412724979088b804b401fe094334a0805b402a6013f0128a515
def p56:=bk0 0x4062714639698b6e5a012a28c9c7424b721f0096550298445aa19a8951b8856842a00d00480e1b515
def p57:=bk0 0x450f1612e034e6b17b105fec40aea0c1f585791120a712e0bbc8349a52ba123a8516616fed6461c8a481d41a41740f1c417
def p58:=bk0 0x4062714639698b6e5a012a20c8044e3a125b90f804b2a8153aa19a8951b8856842a00d00480e1b515
def p59:=bk0 0x203178af1857ae2bc06ae3f61cc3271d012dc87c02db500a52be0088a6eef02718d7cb40e02ffc8c9c42a00d00480e1c515
def p60:=bk0 0x204138f05e30e738631c35ce1804458ee39864e3a025b90f800025895d688454d8bd40a2d2d75dfc622272aed56ce2a00d00480e1c515
def p61:=bk0 0x20317da9ad6f6a022630c9c7404ae1c2410f80214b19b500a61111210c8f862a00d00480e01515
def p62:=bk0 0x20417da9ad6f6a022630c9c7404ae1c2410f80214b19b500a61111210c8f862a00d00480e01515
def p63:=bk0 0xbf8064c1b7d008e82c02e27e08ad1dce76de8029b414d60a6915078e8c402fa31ab1d33847d4038a01a900f9b513
def p64:=bk0 0xbf8064c1b7d00805c464168608ad1dce76de8029b414d60a6915078e8c402fa31ab1d33847d4038a01a900f9b513
def p65:=bk0 0x203179698b6e5a012a30c9c7404ae146410f804b2a814c222d509310856842a00d00480e01515
def p66:=bk0 0x8105fc26e1bf080918c3271d012dc87c00750c238e23ee232a4cf16dee00530890ee8a2a00d00480e1b515
def p67:=bk0 0x203139833e94d4aea528c9c7402a00d012c0c08e43e0085a66d4029844e344120e10480f01515
def p68:=bk0 0x10397829c702e07f9c731c771c728cb8e80a806814d021ef52d2d9c26f010b5a56015084445cb449988240e9d415
def p69:=bk0 0x204139833e94d4aea538c9c7424af302390f8021699b500a61138d10483802a00d00480f01515
def p70:=bk0 0x204139833e94d4aea530c8044e3a12579811c87c010b4cda80570d10483802a00d00480f01515
def p71:=vCP 0x1b345a37e0c7bfe8bed00961b00772c255d940bba25dd40bba25dd40bba25c15f5fe907c039ba03fee5fc3b7871aaf513de012c3639576c6e784de000007ad0398c5fdeff23215c240598e7c057f3715df5e0fff9ad6ad24f85a66cfe01105623f027e6ab7f0
def p72:=bk0 0xb20c90dbf427a904cde07c2007e803b422900e30cb99226405533e9c75851a07903880e81513
def p73:=bk0 0xb20c90dbf42099354e207c2007e803b422900e30cb99226405533e9c75851a07903880e81513
def p74:=bk0 0x112030e713e0b7c64805481198c6a805b8058838fe0847a04e80439c4280638c5a8ae42e5441904d80f84414
def p75:=bk0 0x112030e713e0b7c6480549c6a811a836fe0847a04e80439c4280638c5a8ae42e5441885b8058804d80f84414
def p76:=bk0 0xb23241ff3b67409e22da8407f5226417f020f7120c361de62ad1573ee182024c4488468790e20f81315
def p77:=bk0 0x80c4efdd278dc2cf8c804503a04e23a6f3c87c001245b2565502afb128a7f88ca842a00d00480e9d513
def p78:=bk0 0x80c42ff81e95a6e419008a07404b721f001490fa9db4fd51883f8015848c16df6541c42a00d00480e1c513
def p79:=bk0 0x8a024a3a751f64db37d902731a14f220ddbd6f8806aa07294a26612251092784ea06902e80f02515
def p80:=bk0 0x8a022a3a751f64db37d902731a14f220ddbd6f8806aa07294a26612251092784ea06902e80f02515
def p81:=bk0 0x103973e4d6e5c2ef1971d0e97e50bbc00c5271c5721d536814085445560f714f0d040175cc540340240e1c413
def p82:=bk0 0x450f1612e034e6b17b105fec415bb2cef685791020a712e0bbc8349a52ba123a8516616fed6461c8a481d41a41740f1c417
def p83:=vVQ 0x7141541095f702843
def p84:=bk0 0x80c42ff825f391651940e8096e43e0029211886b34c0220a1258305bd1698eb8014c22726333a1c42a00d00480e1c513
def p85:=bk0 0x20413c0eb86b84ff1ecbe4f28ca07404b721f000491ec99b4e34c0053089c78842a00d00480e9a513
def p86:=bk0 0x20313c0eb86b84ff1ecbe4f20c804503a025b90f800248f64cda71a6002b878842a00d00480e9a513
def p87:=bk0 0x1018bc4474e63984474e63811b8c8e4747232372064e3a0c6d2277e7679086fef21f0031e91ce6e56532e5764a71829844e1790a75c275bed6fc02a00d00480f9d518
def p88:=bk0 0x40e417f18a618a718a618a81971d0e97e50bbc040bdf407da551aa7f1e730502151159230e7bc0fac860f237d24f9c0540340240f1c417
def p89:=bk0 0x2031bd29a95d4a18c5dd14f30c9c7404b721f004486d0177336a014c22630957d7700d10483802a00d00480f1e515
def p90:=bk0 0x1039635729729084d359fdac16942fe84d359fc7354f87f61971d03d7350bbc04612001fda56015465804580707c7f2ba7cfefc0540340240e1c418
def p91:=bk0 0x164192f1ce30e7010f8d12724877802de419a734a591552e643e4509ea4133781f084048ebf08c982618c85c70c6aa67d280ce550e630362741cc11a07903881020518
def p92:=bk0 0x2031395b05bf1940e8095e42c721396d800a49d9524440053089cac842a00d00480e01513
def p93:=bk0 0x20181b62bc35f8ca07404af0ae1bdace427d9b00049388ae6e360098c4d4d3fba4f1b8014c22728ed83cc42a00d00480e1c513
def p94:=bk0 0x8a022a3801fb3a384ff1013353f2c2a2441bb7adf10035a40e526ba2832bc0a2661390c025bf84ef80ea06902e80f1e513
def p95:=bk0 0x2031395105bf1940e8096e43e00112014210f70305a29c0053089f3442a00d00480e01513
def p96:=bk0 0x8a024a0d7f0a7910eebc20a5390cf5be20272411fdb3a07093d5a8fb8c0164d94d34aa5488e0513309c96089a0c4ea06902e80f1e513
def p97:=vTl 0x103c8690f2004b185f02cf991489e610e00ee9486
def p98:=bk0 0x10f90bfd6292c9f61971d04ee03ffcfc47cf09bc02c554db05021496f220dc04562ed723f05f2530fcc540340240e9c413
def p99:=bk0 0x43e5c975ce9e1778cb8e87481ffca1378109b60a042944e42e70112c52f1945778196c1bbcc540340240d9b413
def p100:=bk0 0x10390bfd6292c9f61971d04ee7f3f11f3db1427f01459b81408525bc88370115250c07e7b3cc540340240e9c413
def p101:=bk0 0x1039713fc06ac2ef1971d0e97e56c509fc094da0502145249750c0456aa1ce9304b292a4cc540340240e1c413
def p102:=bk0 0x10396357290414a721d80417f010a307fcfd865c740f5cd42ef008dc9f0f7895723cb667c0158455ad0ac0f08456d63cc540340240e1c417
def p103:=bk0 0x81cb1ab94b9482fe520294c32e3a07ae6a1778129b40aa7840228887cfe70bee7b6380015cb1c86b80540340240d9b417
def p104:=bk0 0x80c436f8c9c7404af1b2390f800a4849b08277020f0305bbe6fc5f8014c2272fb01e7c42a00d00480e1c513
def p105:=bk0 0x431128a96c6ae5204ab8d1f626a726a05fc65c740f5cd5c93826f0140778a1e4c0d46bfb05554b469b808acbc0c73cfb40540340240d9b417
def p106:=bk0 0x109dfead1b1ab94b94b94b9481fe32e3a07ae6a177810743d7170273a917b0741291c9cf9913e00aa3a0948f0114446a15781699163d75c0540340240d9b419
def p107:=bk0 0x10f3159330dbc65c743a5f95ac57b8fc27f020ad56a9c25d73a7e81408511f5b55c044b148b50540340240d9a413
def p108:=bk0 0x2031395b05df190129476242c721396d800a49d9524440053089cac842a00d00480e01513
def p109:=bk0 0x105ea6c8acc6a04ed60e198a4e5372900e8d657cc3271d01e9cd4d68a04eb816d8042cb6ce7c032ca05308a46b802a00d00480d9b517
def p110:=bk0 0x82f5364566350276b070cc52729b9480528c3271d01e9cd4d68a04eb816d8042cb6ce7c032ca05308a46b802a00d00480d9b517
def p111:=bk0 0x114015d6a026f3c631e31cf1af0a79103965718fb97201b95c08b81ec5e7adf10139230e52d44cc200e0bc6cf00705e36796096f2cbc4ea06902e80f1e516
def p112:=bk0 0x83e4c6a7290255c68f989a8e4d571938e80f4e6a6a968d3701273eb49491ec0213560a6112c2cd24b8fb402a00d00480d9a517
def p113:=bk0 0x416d9a25b0dbc641419498f61d083ca0d930705bc023727c3dd4a5da3cf11b6116670542111178819a81c8540340240e1c412
def p114:=vO 0x30a82264c50308481d
def p115:=jD 656906 0x1a2b476a2e1e72a4162e68b60983
def p116:=vAY 0x1470a34f140884840
def p117:=bk0 0xc5393e9e17ff1effa2f996504cfb7e2c27f8a2ee6071d09ea411a07901e53c487fcc1c17d783ffd8409b93e1ef29cb315490217d3941b260f23880e9d514
def p118:=bk0 0xbf0048926e930bfe146d5e4f8c808e43401f600e9042a97915fb8f915298017c5bc93dd800a6e49bfea39a40cf186f8f0a42c0bf841902cf1f10dd01020513
def p119:=bk0 0x80c4fea16fc6503a025b90f800a486243544accf6fe801447d017ef1889f3442a00d00480e1b513
def p120:=bk0 0x8a024a0bfe3cc5854488376f5be2006b481370a9770803f67479ebc236cfc0a2661390dfd96384ef80ea06902e80f1e513
def p121:=bk0 0x80c4c39d0bd35e9ef4d7a135e28c9c7424b721f0013f209694cc8c80c30511970c4542a00d00480e81517
def p122:=vDD 0x411ceb58040d1e05
def p123:=bk0 0xb20c90d7f427a90ccde07c2007e803b422900e30cb99226405533e9c75851a07903880e81513
def p124:=bk0 0xb20c90d7f428a904cde07c2007e803b422900e30cb99226405533e9c75851a07903880e81513
def p125:=bk0 0xb203620d7f428a904cbfd4f03e100fed9d03003121cec63cc32c556f1a44c80aa67d3cec8eaac51a07903880e9b513
def p126:=bk0 0x1031632ec975c2ef1981d04e274de6cae5e17e0841ef00cb55968158449250ca88540340240e9c413
def p127:=bk0 0x22809282ff92b1d59e5854488376f5a719eb8c9ec400d6958274a60289984f41d4af784ef80ea06902e80f1c513
def p128:=vRB 0x1b99b8199b599b85df10b983030d84706
def p129:=vh4 0x161ac059e92090c48c210389a05
def p130:=bk0 0x43e436f1971d0e903ff9426f02136c140851f26b72e02258a2975ce9f0cbbd1cf806807e7cc540340240d9b413
def p131:=bk0 0x10396056ab54c2ff1971d0e97e50bbc094da05021438e2b90c044b14a4481f93031c26e4cc540340240e1c413
def p132:=bk0 0x2072a6a1eae5213f8cb8e81eb9a82fe7c559d705bc030a4b5cbaa6c99f002b08ae6a9f0fcfb40540340240e1b415
def p133:=bk0 0x10f9535030c2214dca5ca417f290108850cd865c740f5cd42ef00ec954f0344da196005611652f72c0c86b80540340240e1c417
def p134:=bk0 0x81ca9ac14b9482fe520294c32e3a07ae6a1778129b40aa7840228887cfe70bee7b6380015cb1c86b80540340240d9b417
def p135:=bk0 0x10f953504bc0c73dca5ca5ca417f1971d03d735746859cac26f00e1b3915344da19600561162770354cbb40540340240e1c417
def p136:=bk0 0x20313b2bca78c53c729e314f2064e3a025b90f8008e1f4d0e32d50292d72e2f7575a1c00a2298bbc7c62271790a75c42a00d00480e1c517
def p137:=bk0 0x40e54d40859ca5ca412a9a62c51c7c0529862992aa065c740f5cd42ef02e5506a9fc79cc15845466a9f0fc0074be0fc857c8e49c0540340240f1e41a
def p138:=bk0 0x1039615aad530bfc65c743a5f95b1c26e4c27f0253681408507204abc044b148b50540340240d9a413
def p139:=bk0 0x20390dbe3271d0749f9699696bdf126f3973ec00b1512a80501091be677ee0112ac9097fc82a00d00480d9b513
def p140:=bk0 0x2072a6a06d35a9772909fc65c740f5cd599410fa9cf75b82de05cab99f002b08ab5fd4bdcfb40540340240e1b415
def p141:=bk0 0x8a0f1289722c4f637b1015d4183e6853c880828e25c634e872399fcf6206734de0b94ae82474851330a4a480ea06902e80e9c517
def p142:=bk0 0x45078944b821cd3782cd627b1bd880add96779a14f22020a38971a1cf0761c13cac424ae82474851330a4a480ea06902e80e9d517
def p143:=bk0 0x101c94d4049541c73949ca4e5371938e80f4e6a7332c607bc2bf9b8f60172a7bba95ef8014c225b3bdb1b8fb402a00d00480d9b517
def p144:=bk0 0x80c4c39d0bd35e9ef4d7a135e30c9c7404b721f0013f209694cc8c80c30511970c4542a00d00480e81517
def p145:=bk0 0x40e54d444796ccec52e52e52e530294c32e3a07ae6ad5387577043ee095ebe0b78172a81d04a4730561150696a4f99163d75c0540340240d9b419
def p146:=bk0 0x80e4a6a829394dca4035fd4bd9864e3a03d39ad20a98d031289a9d0760002e4a9538cb0014c22939d1b63c02a00d00480e1c517
def p147:=bk0 0x80c6f7a6bd3de9af426bc61938e8096e4271ceb0013f209694cc8c80c30511970c4542a00d00480e81517
def p148:=bk0 0x103953582972904f664fa74fa64f611627bbfb0cb8e81eb9a85de05caa414a721c91e5b33e00ac22b848007f00383e3f94b6d205c0540340240e9b41a
def g : Lean.RArray Formula := (b 11 (b 5 (b 2 (b 1 (l (y (b 21 (b 10 (b 5 (efE jWj jWBD jWQh jWsD) (b 7 (b 6 jWm jWAk) (b 8 jWfP (b 9 jWAb (l jW4d))))) (b 15 (b 12 (b 11 (l jWkO) jWn) (b 13 jWkP (b 14 jWOT (l jWsE)))) (b 18 (b 16 jWl (b 17 jWY jWAg)) (b 19 jWkQ (b 20 jWkR jW5))))) (b 31 (b 26 (b 23 (b 22 (l jW4f) (l (a (a (a (a jWA5 jWAp) jWdl) jWfQ) jWKa))) (b 24 (l (a (a (a jWdm jWj5) jWM8) jWAo)) (b 25 (l jW4g) (l jW4h)))) (b 28 (b 27 (l jW4i) (l jW4j)) (b 29 jWsG (b 30 jWkS jWsH)))) (b 36 (b 33 (b 32 (l jW4l) jWfR) (b 34 jWsI (b 35 jWsJ jWkT))) (b 39 (b 37 jWfS (b 38 (l jW4m) jWkU)) (b 40 (l jW4n) (b 41 (l jW4o) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWLW jWsi) (m 17200736 jWG)) jWAUW) (m (-102077604) jWa)) (m (-57834558) jWE)) (m 2077604 jW7)) (m 20919644 jWD)) (m 4564158 jWF)) (m 114103950 (v 4))) jWAUU) jW7e) (m 15132688 (v 28))) jW7f) (m 2962280 jWAU)) (m 784503 jWAy)) (m 1571394 jWB3))))))))))) (l jW4p)) jWAxT) (b 8 (b 6 (l (j (j (y (b 2 jWARM jW7h)) (y (efD (l jWAUX) (l jWAUY) jWOp))) (j (y (b 1 jWARN jWOu)) (j (y (b 1 (l (a (a jWuF jWU) jWA6)) jWMK)) (y (b 1 (l jWAUZ) (l jWAyT))))))) (b 7 (l (j (j (j (y (b 2 jWARM jWA1o)) (y (efG (l jW4k) (l jWsF) jWI jWBk jWAUa jWF7))) (j (y (efD (l jWAUX) (l jWAUY) jWAUb)) (y (efE (l jWAUX) (l jWAUY) jWAUa jWF7)))) (j (j (y (b 1 jWARN (l jW4r))) (y (efD (l jWAUZ) jWMh (l jW17)))) (j (y (efD (l jWAUZ) jWAUa jWF7)) (y (b 1 jWAyS (l (a (a (a (a jWCQ jWBx) jWM8) jWkW) jWDr)))))))) (l jW4v))) (b 9 (l jWja) (b 10 (l jW4w) jWML)))) (b 17 (b 14 (b 12 jWsM (b 13 jWJG jWQb)) (b 15 jWBb (b 16 jWAP (l jWATf)))) (b 20 (b 18 jWLD (b 19 (l jWkX) jW8)) (b 21 jWNR (b 22 jWBZ jWA1p)))))
private def bKC:=tree85 d (fun i=>[p54,p24,p0,p25,p55,p26,p13,p56,p27,p57,p58,p28,p29,p59,p60,p61,p62,p63,p64,p14,p65,p66,p30,p67,p68,p31,p15,p69,p3,p32,p33,p16,p70,p71,p72,p73,p2,p17,p18,p74,p75,p6,p76,p7,p77,p78,p79,p80,p81,p82,p34,p83,p84,p85,p35,p86,p87,p88,p89,p90,p91,p8,p4,p5,p9,p36,p37,p19,p92,p93,p10,p94,p95,p20,p38,p39,p96,p21,p97,p40,p11,p12,p98,p99,p41,p42,p43,p44,p45,p46,p100,p101,p102,p103,p104,p105,p106,p107,p108,p47,p48,p109,p110,p111,p112,p113,p1,p114,p22,p115,p116,p117,p49,p118,p119,p120,p23,p121,p122,p123,p124,p125,p126,p127,p128,p129,p130,p131,p132,p50,p133,p134,p135,p136,p137,p51,p52,p53,p138,p139,p140,p141,p142,p143,p144,p145,p146,p147,p148].getD i p54) (fun i=>[(vQ9),(vD),(vKr),(vF0),(vAp),(bk0),(v4),((fun t=>jD (t%268435456) (t >>> 28))),(vCJ),(vXF),(vRB),(vBE),(vG),(vAY),(vDV),(vEW),(vXJ),(vOY),(vO),(vF2),(vDG),(vbE),(vCo),(vKF),(vXI),(vX6),(vW5),(vAz),(bk1),(vCS),(vO0),(vVQ),(vx),(vu),(vB),(vQr),(vL),(vTm),(vbX),(vcT),(vfq),(vIF),(vEm),(vF1),(vS),(vCE),(vbT),(vSK),(vD8),(vf),(bk2),(vBz),(vOW),(vFq),(vJb),(vO5),(vY9),(vMH),(vA7)].getD i (vQ9)) vA 5 8 6
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 12 (d 7 (d 9 (d 10 (d 8 (d 11 (d 18 (d 17 (vQ9 0x17a7923ca852a40ac9c370ef21903) (d 16 (d 15 (d 13 (vD 0x12c250ca0) (vA 0x2584a1)) (d 14 (bKC 0xc30c01405300528a2a3446063f9193cdee26eeca5bb967395701fe4a956ba985de79ce7ec0d34e4c9f86de000000419aef31411e65d4659482a610d33804ddd94b6458c011f478fba99d2b365ec6de7555e1ca381cf019b01890214082c518bc8212b80ff2ce72aee2520452647609fcf39cfd81139c9482ef0000020c11289408cba8cb29287df8e7244602c6633a9432039e033603120427105c7317a38e6f3c16020507a473c7cfca181600da73e1807130685a3f222c410600951a230b8d1181986145151a23038d3181c698c0ca986867fc0ff586a2535bd125f68dc3cf26f6ab200bb9c8cfb89b9e0a094cf7807c36f000001872892fb4688d0dbf08c75b1a9291966bbf884038b54e0751230f10712bb4a057e4e74bc99c57ad4c135f1b3fe892e711c1ba8bfa40206b6b5702fc6f1a230320828a2a3446071a63038d31819495c07f967395771290229323b04de79ce7ec289ce4a41778000010608944a0465d46594943efc7392230163319d4a1901cf019b01890213882e398be34460645c293183460b020bc0100a89c88b10418026145151a63038d1181c688c0ca8d1181eb70986ced171d153c24f9be86fe6e3c75381fe2f236ca2855e3a7200d008cb569bee1d2da2001b8b535c14be8fbd071e00000260130fa6b7ec79b8f1d48978e0fc8e2616e58c9a11e81964068b8e8a12be6d25aa8a9c18f114ff8113c13fe044f292723d246830a1210381ac1f28a2a34c6071a23038d1181951a2303146d6d75770e2b70b8f75e5d98f237ad386bd6703fc100bbd51c2bf532c14e9ca61773009cca50b801d855666c45e383f23c36f000003703920eb2e62b4e1af59339028c1a34d9e48f8801c56e171c8f9e6d4c953c64dcc210c83d3ddf012e3dd1e7012e3dd1e7516a0684634114d045c7038c2e43) (bKC 0x30c3015054c0544680928a2a344607b518070234511a808d1c6404a61dc10f8001eb0cb08081403160d3001447a431138f1085401a00901d02a2c2b8bf6a300e0468a235011a38c9c7404b721f0003d6196101028062c1a600288f4862271e210a803401203a05458571795b518070234511a808d1c6404a51dc90f8001eb0cb08081403160d3001447a431138f1085401a00901d02a2c2b8be3446060698608d01251454688c0c11044a5557236312f06bf2f601471cc88246572def495809d8651412724979088b804b401fe094334a0805b402a6013f0128a5151885eaaae46c625e0d7e5ec028e09190cc8805b402a6c96f7a4ac04ec328a093924bc8445c025a00ff04a19a504227e02514a2a310bc0d11a024a28a8d11818e3b568cf19eb277d7150bdd0686df0efc692403bda5201dc48227ee570ded5e00000080ab9dd1906cb630981d93934c021a3742f5097ce450a623a9f8c05a0dfe426905109e38f7ed7cd8871008380aa35d640c781596015e478a95867eeb03f0c8bcc8fc1b7c032f3cc3a00196ffcd8194d6ea1fdc093fe13bf80000002180216c9af78c312283a3812c802c0fc322d2284289be5159e047a112918870f183d55a43f38b98b74bf100c01a79f00242b70c70283010a15152f45e54f85c8afbdd4e8e2bcc5fc1b7d008e82c12e2b9db7a00130b5af3c63e38cc5f0993241a81ed8e2e682ea1780be844183e07719ab1c7f8296403ea01c500d4807cfa8a90a2f8d118181a63404945151a63038d1181c688c0ca8d11819b36010cf8c81101f8e81501a0364f9be1bf002611957e8bb25e007f3815c15726a125c90a099d7278099d7278222c5cbc43e3493c09070d98a0e62f680928a2a34c6071a23038d1181951a2303be35d783fd17b0bf061c01fb3a3d90100fc8680fb01d20e3b00c482d37d2251991fa4ca63969e4fe800fd9d1f0cf2406db3f723e446f9194e9047c8a2fa97f83740f9e3152245e47))) (vXF 0x14f4d83ff619f22e41c8b9479223fd8600426c0ce5))) (vRB 0x1185ff467c1701c1711e097fc24946619a3)) (d 6 (d 6 (bKC 0x63451454698c0e3446071a230329143c5d986f52ee204c2040bf88104d505bdca141841d41a5e4438f203fc54cff42cd0a295a913c6b67040e336e45d03a6d0546517a2878bb30dea5dc409840817f10209aa0b7b942830bc883a834871e407f8a99fe859a1452b52278d6ce081c66dc8ba074da0a8ca2f28a2a34c6071a23038d1181951a2303101767498a5a7719a619a05fc66823571a1c864045c740540340a6837f00250bbbfea5601508527629fdd34d0dffd0240d9a41519c5ed3804945151a63038d1181c688c0ca8d1181cae7f747b22c1360f707b933313302fe4cc03502a72e70af220ea0d20189b18fe1bf90072a589cede26629c9f4f0a295a2c2c7627df9e04f394ffe8ba078f20b1002f70a28a8d3181c688c0e34460654688c0f66c0208719ac3340bf19a08d5c68763203f1d02a03414d06fc0131b96f7a2ed0708410e047054fa6c65f2424474ec53fbc34d0dffe048386cc5874178322b) (d 6 (d 3 (bKC 0x18608628410623451454688c0c408374222a112429414e799088c3281d012dc87c0004830ccf902e5a85f94b08203701bdc403701bdc501e5447c00a61138abdba6710a803401203a7545c7c17c698c0ca4501153cdc8c6e573723429e443bb7adf10427f546fe6c138080d52f02896254422b81845325c7b7c8dfe033dc4ea06902e80f1d5151ac5f1a230328a2a3446071a63038d3181940ec688c0e28448619) (d 3 (vBE 0xa9f005) (bKC 0x18821a28a2a3446071a63038d31819412c688c0c428a2a3446071a63038d3181944062f2d316dcb4025451938e8495c28c821f0096550298445aa126210ad085401a00901c02a2a268be34460728224349843841a20b0451040de4458820c468a28a8d1181c698c0e34c60651020bcb4c5b72d00951464e3a12570a32087c0259540a61116a8498842b421500680240700a8a89a2f8d1181945151a23038d3181c698c0ca203178af1857ae2bc06ae3f61ca3271d092b8af9043e016da8053088a6eef02718d7cb40e03b9d59bc42a00d00480e1c51518c5f1a23038b11219043451454688c0e34c6071a630328258d11818851454688c0e34c6071a6303281d8d1181ca0890d2611c21a21610200f339116208311a28a2a3446071a63038d3181944082fe1370df84048c51938e8495c696baefa087c010fb88ca983fb22fc00a61111dd1c5401a00901c38a2a2b8be34460651454688c0e34c6071a63032880c5f6a6b5bda80898a3271d092b8709043e00852c66d40298444484323e18a8034012038054544e17c688c0e2c44865f))) (d 3 (bKC 0x6182d8a104188d145151a23038d3181c698c0ca8104e28c72d316dcb402544190089c7424b721f009682dd29d40a29a8951bcdaa40962575c42a00d00480e1c51516c5f1a230328a2a3446071a63038d31819414c688c0e28448619) (d 3 (vA 0x228c04) (bKC 0xc410d145151a23038d3181c698c0ca1b345a37c18f7fd17b20d01c7a850b63a673a605fce9940bfd20f80e6e80ff7017f0ede353bb327dd06998b5bf218026deb7709bcc216f488de14f8f2e3dd0398c5fc480b31cf003166bce08782d3367f01105623e04fcd56fc0e9d4172e85f1a230310a28a8d1181c698c0e34c6065080c5e7bc63deb9ef00b4209a720c8044e3a1a741a6bee43e016da787586c1c00a72be015f0148fc8ff2122ddfbe2150068024070e28b0da2f8d1181ca0890c4e1e7f23c180b439116208311a28a2a34460661c42439301cc28e238869f562b5d28019ee8fcbe82b04eba012683e5fbf7ca7817fbc00000720483f4613fc225213535601090a1ab301946a30cf8ea3176da4d95fd582b8102e83b03405f9fe594289c2f6e003d2b59158047b27c29c05d9fe34c60654082fe1370df84048c4190089c7424b721f001d4308e388fb88ca933c5b7b801567745150068024070da8a8ac2f8d1181945151a23038d3181c698c0ca203179698b6e5a012a20c8044e3a12570a32087c0259540a9d509310856842a00d00480e015151345f1a23038b11219043451454688c0e34c6071a630328d9a2d1bf831effa2fd82b6b29010c31907edb22f9ecfb22f9ec0bfec8be7b2aff483f00e6e80ffdcbf876f85ba5e871ee15b5948177800001f0ae0dbf75e50398c5fee348e3e9f09016639f80403758ceadbc48e2e17d783fff4b4cd9fe01105623f813f355bfc0cf3bc688c0c428a2a3446071a63038d31819414c688c0e504486189116208311a28a2a3446071a63038d318194408272c6a0c5ce7b463dab9ed00bc853af20c8044e3a12570e12087c010fa5fb073369fbb0008f002c45401a00901c38a2a318be34460651454688c0e34c6071a63032880c5f6a6b5bda8089883201138e8495c384821f004296336a0152484323e18a8034012038054544e17c688c0e2c44865f))))) (d 6 (d 6 (d 3 (bKC 0xc305b14208311a28a2a3446061c87254688c2e34460651454688c0c350d4a8d1185c688c0e28448619) (d 3 (vA 0x228c04) (bKC 0x31043451454688c0c4d134a8d1185c688c0c428a2a3446062488a54688c2e3446072822430c488b104188d145151a2303154552a3446171a230328a2a344606288a254688c2e34460716224320868a28a8d118189a26951a230b8d11818851454688c0c49114a8d1185c688c0e504486189116208311a28a2a3446062088254688c2e34460651454688c0c3d0f4a8d1185c688c0e2c44865f))) p30) (d 6 p30 p30)))) (vOY 0x969a6d093f1123406987e005)) (d 6 (d 6 (bKC 0x18d145151a63038d1181c688c0ca8d1181881c865e32022e3a02a01a1c7801b547aa6603f6746933edbee0a2eed3f20a003f674661edbea6c11bb166273954960a93bd1681206cd2098e02f28a2a34c6071a23038d1181951a2303e73cfedb07d1f0b350cbf2f3cc201eaad21f765bff30018034f3c04856e18c38f00000801954fc3fe1570dca2c0899a995c05010c60bd66299e645f276405010c6308efd07340f907e73448cbc0e342a651637029d4e30c33451454698c0e3446071a23032a344606308851454698c0e3446071a23032a3446062eca0890da28a2a34c6071a23038d1181951a2303184428a2a34c6071a23038d1181951a230317650448753e00a0317c61bc18382263cc600c0f4fc50820d669c024c2a08983140c212074124bb851454698c0e3446071a23032a3446076148981ec8a0878813081000f4663db04d505bdf00f4663dac2bc883a834871e4013ba8335a96148981a0a9e71b9c2892782ec598d68b09a07107925feb81b722e81e3c82e450bc193d62501fe98a5e801243002040c06c7e57) (d 6 (d 3 (bKC 0x618218a1041ac23451454688c0e0413c6f4a19c2df8ca07404b721f0008900a10a563ab3e66d38a70014c227cd10a80340120386d44c511797e02851d2e9f126897449c80904340486b8f97980efb94f5e24b631cd1d208033c61be3cfe7729e21f600e9006e807ce28a8c82f28bf01428e974f89344ba24e404721a0a435c7cbcc077dca7af125b18e68e904019e30df1e7f3b94f10fb00748037403e714546417c688c0ca28a8d1181c698c0c40627a27ffcb9c7a8c3d471eab0ca07404b721f0014915bef9bbccda7fd0029844e5765b4f10a80340120386d4545c179420313d13ffe5ce3d461ea38f55864e3a125b90f800a48adf7cdde66d3fe8014c2272bb2da7885401a00901c36a2a2e0be344607142243b3b15824537909bf675bc42430655e1b) (d 3 (vBE 0xa9f005) (d 3 (bKC 0xb1043451454688c0e34c6071a63032840e58d43619effec52007ebad3626e726e05bc65c744f5cd5c93826f00eeb19256f2b00ac228a5ac8274ed01500d0090366d05c6717c688c0c428a2a3446071a63038d31819434c688c0e504486389116208311a28a2a3446071a63038d31819436c688c0ca28a8d1181c698c0e34c60650d31a23038b11218ca31) (bKC 0xb1043451454688c0e34c6071a63032840e58d42bbf27d6c52007ebad3626e726e05bc65c744f5cd58a5ac826049c137807758c92b7958056119ed01500d0090366d05c6717c688c0c428a2a3446071a63038d31819434c688c0e504486389116208311a28a2a3446071a63038d31819436c688c0ca28a8d1181c698c0e34c60650d31a23038b11218ca31)))) (d 3 (bKC 0x1860b6284106d0851454688c0c751d4a10209c6c82cf8c8044e3a125b90f800a486241f405fbc182dfd002bb3442a00d00480e1951312c5e959ff0330168ed80e434f883e06a813d7f15e0bcbeac27c61075a3800f89abb80bb3b38ac95916833c000001408c124731c37a483e606e36422804fef418b6cb8b997bc0630f647d0025f3911b518bb6c26dba5798055ade2844862145151a23038d318190e808b41a7d73a6fef026320b98b34702175f51c6d2ff000001ee142a0a470130808ac5376421b00e5b2adf7a1302bc9ccbf025f01228088e2898ea2f28874045a0d3eb9d37f781318e5cc59a3850bafa8e3697f800000f70a15052380984045629bb210d8072d956fbd09815e4e65f812f809140447144c7517c688c0e5044861b) (d 3 (vBE 0xa9f005) (d 3 (bKC 0x58821a28a2a3446071a63038d31819442c688c0c428a2a3446071a63038d3181943ec688c0e504486389116208311a28a2a3446071a63038d31819440c688c0ca28a8d1181c698c0e34c60650fb1a23038b11218f231) (bKC 0x58821a28a2a3446071a63038d31819442c688c0c428a2a3446071a63038d3181943ec688c0e504486389116208311a28a2a3446071a63038d31819440c688c0ca28a8d1181c698c0e34c60650fb1a23038b11218f231)))))) (d 6 (d 6 (d 3 (bKC 0x186086284106d0851454688c0c810436f8c8094c3b821f001490c483d403ccdfd002886c86227cd10a80340120380544c4717902086df1938e8096e43e0029218907a80799bfa00510d90c44f9a21500680240700a8988e2f28810436f8c8094a3b921f001490c483d403ccdfd002886c86227cd10a80340120380544c4717c688c0e2844862145151a2303234892ac832436fd08264b53981f0801fa00ed08a4038c32e648990154cfa71d614681e40e203a0544c4c17c688c0e5044861b) (d 3 (vBE 0xa9f005) (d 3 (bKC 0x58821a28a2a3446064c93254688c2e3446062145151a2303244912a3446171a23039411218e24458820c468a28a8d118192a4a951a230b8d1181945151a2303244912a3446171a23038b11218f231) (bKC 0x58821a28a2a3446064c93254688c2e3446062145151a2303244912a3446171a23039411218e24458820c468a28a8d118192a4a951a230b8d1181945151a2303244912a3446171a23038b11218ca31)))) (bKC 0xd145148a1e2e4ac16fc283abc8828b06de4152bba5ce47de46aba92b02893a8a568b080db00db2a871b482e81d388282c8be3446071a23032a3446071a230b28a28450b0a44c0dc9582df8507579105160dbc82a5774b9c8fbc8d57525605127514ad16101b601b6550e36905d03a710505f17c688c0e34460654688c0e34461613)) (bKC 0x63451450890187389f05de3240924c3541bff0423d0274021ce214031c62d422a4172172a20c42dc02c4026c07c220a0b02f8d1181c688c0ca8d1181c688c2ca28a1120316713e0bbc648124986a837fe0847a04e80439c4280638c5a845482e42e5441885b8058804d80f844141605f1a23038d1181951a23038d1185b451451431a23038d1181951a2303274a28a1120316713e0b7c6480549c6a811a836fe0847a04e80439c4280638c5a8ae42e5441885b8058804d80f844141605f1a23038d1181951a23031120316713e0b7c64805481198c6a805b8058838fe0847a04e80439c4280638c5a8ae42e5441904d80f844141605e27)))) (d 8 (vKF 0x25e9aa2893f0d0d6306) p6)) (d 8 (d 10 (d 11 (vXI 0x1c55c1095ff80843) (d 9 (d 13 (bKC 0x10c30c2b4ad30fb2d86cb68b4425fe11300101867945151a23032a4a92a3446171a230330c28a2a3446071a63038d3181942c86483ff3ab3b222c9420faf523320bfc083de220c330ef18ab22ae8c10093089104683c83881f0282a2a0be34460651454688c0e34c6071a63032ac8c907fced9d02788b5a101fd499905fc083dc4830d87798ab455cfb8608093112211a1e43883e04c545317c688c0cc28a2a34c6071a23038d1181951a23031643241ff496549699c52c14b95083ebd484683c811161dafc18f8107bc4454e3ab15a86ba4a6fd055bc33768aba7a184e2b0540d8a7d8b169171ac9c40f9f4152045ee145151a63038d1181c688c0ca8d1181d2f07e5f659083e756764458e85ea42341e426418f8107bc4417d783ff8e4a27c639e4cc559154bd7b398566fae24c22444e207cfa0b0d82f0665044863b) (bKC 0x618615a569856945151a23032072e29413fa153dd1d865c74199ce27e1b78058a01c812af54da050215114f83d847825704d3d0540340240d9b4131785e208a022a38bd04ff37fdee7e6853c88376f5be20272414f228e527ed3a9278144cc2772af9efe2750348174078ea898ba2f2089cd40784629394dca4029461938e80f4e6aff9f003b845fdfc89ab0530899639fb7f00cb046b802a00d00480e1c5171785eb28411c8457710da83ce510da83cf0a13d4825e5a1b79d9173077bd8a727d3f8411261051306d6edd9720b3190688aa0812be9a8106d558e340f207101d3aa2a400bc88b1041c58890ca8d1185c688c0cc30a28a8d1181c698c0e34c606540e41ff76b3605eaed66c0be61d753bba0c808b8e88cce713f0dbc0444347b4ed2a62791201d01408682b4e63388a42b9a724984144e02a01a012074ea0a8f82f8d11818851454688c0e34c6071a63032ac836207fced9d02788b5a101fd499905fc083dc4830d87798ab455cfb8608093112211a1e43883e04c545417c688c0c820a28a8d1181c698c0e34c60652e6ae52e530a3caa3d052131628e3d465c744f5cd40fff907bc0459cd386e69ac2e117f7d0158458a878c1b80c81d5871783d15de02a01a012074ea0c8f22f8d11818bacab8ddf70cbf2c9400291830d7222c410716224330a28a20721978c80880a806c0e85663b6bc36f00863878be54bb479f41b611667054219bac5ab782ab6d25cc240d9b4121705f1a23038d1181951a230359039607fc849484a5468a841f5ea42341e40f2837f113688a01b640e6317ccedf717b45548181b66606c3e8e797b1bb2555ec9c40e9c4151c05e2145151a63038d1181c688c0ca8d1181d906c40ff9db3a04f11674203fa911a1e44c831e041ee24186c3bcc55a2ae7dc304049889127107c098a8a82f28a2a34c6071a23038d1181951a2303b2107212a42404f51a74203fa911a1e41e5031ce581ee24da22806f207318becedf717b8ab204bee1b66606c7d1cf2f66ec9557b4e20e9c3151c85e59)) (d 6 (d 6 (bKC 0x31a28a2a34c6071a23038d1181942072fa213fe890c80880a806b8e893d06de000b94269103382a10a10f20bd20481b02826240bc40e5f4427fd121901171d01500d027a0dfc0017284d2206705421421e417a4090360504c4817945151a63038d1181c688c0ca101767d109ff44864044054035c7449e836f0005ca1348819c15085087905e90240d814131245e202ecfa213fe890c808b8e80a806813d06fe000b94269103382a10a10f20bd20481b02826248bda10a28a8d3181c688c0e34460654688c0dc025ebcc346fda04e2b227c0b13570a909fc63797b9d99c792e5ce38dc353035ad0b7c0143664abc0a4e13ec7831e22c8d7403de000004b01c4fecbff63d79868de2e91db3a36956352c9ba4a016bc822246725fcb13d723c416c77aaa282f61eba7c0c26f945151a63038d1181c688c0ca8d1181946884ffd118c9c7402a00d013d60e7c0005c909a22063829084222221e20bd102406c0a898942f70a28a8d3181c688c0e34460654688c0cd9980634427fd131971d01500d0e3c005fe35bf2bdb187f2176529a705251a64c712111127cbbb3742d409038690505e1783235) (d 6 (bKC 0x1043451454688c0e34c6071a63032934095cfee8d87e80f1a4c2dd86f9c6f817f1be015bb2cef56d785144a71fa0bbc83873c1d87502f860f71165b673f85565d63fb591872079a02af06906505903c7905c8673c688c0c428a2a3446064acff81980e4155b841ff05f1aeb302f8d75a3920232ca20f81aa8083ad1c0417d1e57c17f2fe142903de0000014020c8557fc09402659d803f674454051a0f703187b23eb4f5fc579c79edef763308451a01f1357702ecece2836dd2bcc05ebbe80942ffa49465042029b8ef8000bd08778a7a91ba0009844e3ac11f200a80340120380544c4a7395404a17fd24a32721094dc77c0005e843bc53d48dd0004c2271d608f9005401a00901c02a262539e34460728224368a28a8d1181c698c0e34c60650a11ae27c16f8cb908dabd285de005eba2d8080ea88a51390b9e04f22403816e7000e62a01a012070e2098aae78d11818851454688c0e34c607404a7950b7e328210489e05e3be0066253d500984445a14461091085401a00901d02a2623b9caa0253ca85bf193908644f02f1df0033129ea804c2222d0a230848842a00d00480e8151311dcf1a23039411219116208311a28a2a3446071a63038d3181948104e74077ebc27fa272be8728c9c7424b721f0032d2b2a814c222490c30032371195085401a00901d3aa262b8be34460651454688c0e34c6071a6303290189d0bf08a784ff44e57d0e51938e8496e43e0065a76d402984449219374f94e21a210a803401203a7544c5717c688c0e2c448643) (bKC 0x410d145151a23038d3181c698c0ca23b4b669608315f0bd60bac5ab009a977e06dd2ee2cb3f4bb8b2c0bff4bb8b2c180e6e1b207de1da412f1094f383ed870829fcaf6ef70bac5ab02ef000000a0393bb9c626b700629a9ff14c5ce97a3ac58282cb6ce7413c02578cc76a6f0e0595c43c8345ec116033def1a230310a28a8d118196a5a95404a17fcd7883201139084a6e3be0025a1493d49faa3107f000b1266a52708b9085401a00901c38a262939e34460728224368a28a8d1181c698c0c504171da0b3c640460842d5e942ef025168040750390255e77a38e1372703141500d0090366d04c4f73942820b8ed059e32022e4236af4a1778128b40203a81c812af3bd1c709b93818a0a80680481b3682627b9e820b899059e320223ed391bcc8405403644c82ef0005fa1168050750ef177b8d974e2f217a4090366504c55738851454688c0cb12c4a50129e542cf8c8044e421913c0bc77c000b44fa53d500afb128a7f8848842a00d00480e9d513131cf1a23039411219116208311a28a2a3446071a63039a012a38d71df4cfb77d00d511b40ba885038ddd7c40070902dca5558cf086684d206502c80f02515145ce54d00951c6b8efa67dbbe806a88da05d3c285c6eebe200384816e52aac67843342690328164078128a8a2e78d1181945151a23038d3181cd0709c6b8efa67dbbe806a88da05d44281c6eebe200384816e52aac67843342690328164078128a8a0e72a68384e35c77d33eddf4035446d02e9e142e3775f1001c240b72955633c219a13481940b203c094545073c688c0e2c448643))) (bKC 0x618649926192410d145151a2303314c52a3446171a230310a28a8d1181d01285ff4930c80a4c4381df00017a10ef14f523740013089c75823e401500680240700a89894e7a0250bfe9261939080a6e3be0002f421de29ea46e800261138eb047c802a00d00480e01513129ce54688c2e34460728224368a28a8d118198260951a230b8d11818851454688c0ca02538531778e177c641bd5356f98850404cd4fbc77c0005f907a9f36f89bc00261138c104392afdf00a80340120387144c63739404a70a62ef1c2ef8c9c841bd5356f9c8099a9f78ef8000bf20f53e6df1378004c227182087255fbe0150068024070e2898c6e72a3446171a23039411219116208311a28a2a3446065e97a54688c2e34460651454688c0cb92e4a8d1185c688c0e2c448649)))) (d 6 (d 6 (bKC 0x18d145151a63038d1181c688c0ca50410cbc64044054035c8472436f0005f80809d164d280050750b090b290240d81412115cea0821978c808b9080a8068056c62b86fe000bf4551e03d818768cbc80a0ea0ef177b800baf719ccc5c49a0481b348242fb9ca28a9d0702a501c32fc10b10b90ad8c50acc76d7c36f109a07f46311fe0506c983c8166234f16714e1bc6a7ceeef79901fe30284e18fa840e1c4131c9cf1a23038d1181951a230334408a832f11e0e9712e01120f903240c9fc37f400728061da32f7f35f399eb651254d2886728f4f0a15a3b9d3940f1c41218dce93451454698c0e3446071a23032a34460650417279241ce07f9133113001cd85776bd4a729ec44ca32e4202a01a1921bf80862d1283f18d0dcc05074445cb2840175ee390481d3a82e3839c428a2a34c6071a23038d1181951a23031404a7accb597bc418c20c01c631e918418a3272100a803405381df004313549113860261139790a75c3b6317ff10480f9b517199cf28224368a28a8d3181c688c0e34460654688c0c504172fe03fca098a0b8a087f18d0de632e4202a01a1921bf80862d1300283a222e622ff4f1ff2090366d05458738851454698c0e3446071a23032a344607404b761330b98422a4319390805401a029c0ef8020d91aa500261131250056822ac20901e02a2a2739e5044863f) (d 6 (bKC 0x1620849a28a2a3446071a63038d3181942820b1ab9cb9c81ff34993ac0f818534bd06277b1ff08b128cb908a8b9a85de05c4a0ca2bb13980b08a8c24003f800383e3f90baa5a7380a80680481e3c8343f39e3446062145151a23038d3181c698c0ca274021cf17230b900638c75c0a59fa01cc754618e3e09f143bb7f5f08448ebf08cc47c319f911487326b1283eceda63362741cc1720ad0508101c5181e1cf1a2303941121b451454688c0e34c6071a63032941058d5ce4007ebad362d81e20c21b391536b450275fa1b391531cf4ecd4d465c84545cd42ef0118c6bb53689801611605b7c89caf1dfa9301500d009038710608173c688c0c428a2a3446071a63038d318195404b761330b98422a451939084a6e3be0083646a94009844c494015a08ab005401a00901e02a2a2739e34460728224349a28a2a3446071a63038d318194a0820bfeab6abeab6ab8cb908dabd285de0596292c9e8d53f8f398080e891cee0be622b2461cf7819696bde46fa49f380a80680481e3882e3839e3446062145151a23038d3181c698c0ca28094e4474e63bc648c324719230c91c64e421913c0bc77c00cc4a7a6db9805bc60261139ce58d3e1ba33bd3c02a00d00480f9c5171a9cf1a23039411219b24458820c468a28a8d11819aa6a954021472d609fe6a451939084a6e3be0005a37d3549c8b80026113969085401a00901d02a262539e34460651454688c0cd1344aa0250bfe69c51939084a6e3be0025a1306018100509a49c0013089cb3842a00d00480e0151312dcf1a23038b112199a5d) (bKC 0x58821268a28a8d1181c698c0e34c60652820b1ab9c80b13369ad4bc049990580c2988298499864045c84545cd42ef02e250a28c073619effe061c450c02a01a012078da0d0d2e78d11818851454688c0e34c6071a6303289d00873c5c8c2e4018e31d702967e80731d518638d820b13e28776febe10891d7e11988f8633f22290e6580fb3b698cd89d07305c82b4142040714607873c688c0e504486d145151a23038d3181c698c0ca5041635739739084d359fdac16942fe84d359fc7354f87f4190117211517350bbc04612001fda260054d89c0707c7f2ba7cfefc0540340240e1c4181ddcf1a230310a28a8d1181c698c0e34c60655012dd84cc2e6108a91064022721094dc77c0106c8d5280169250056822ac01500680240780a8a89ce78d1181ca0890d268a28a8d1181c698c0e34c6065282082ffaadaafaadaac32022e4236af4a17781658a4b27a354fe3ce60203a2473b82fcc91873de065a5af791be927ce02a01a012078e20b8e0e78d11818851454688c0e34c6071a6303285012bcc4c62040e32091d048c81c6190089c843135d153ce54d9d43de3be01628c438c814fe30111866c7f7303cc8b9f08842a4af28a803401203c754607b73c688c0e5044866c9116208311a28a2a3446063a8e5807741a7d73a6fef020520b98b34701bd5f51c6d2ff000001ee13b609ed0101807645a8c5db6ce6ec039200c342bc9ccbf020100f58088e2898eae72872c03ba0d3eb9d37f781028e5cc59a384deafa8e3697f800000f709db04f68080c03b22d462edb6737601c90061a15e4e65f8100807ac0447144c7573c688c0ca28a8d11819ba6e94637769dcb015054843e9c636232bac27fdcde21cc457ab014801a6203d3e72bc4731031a1d8673f7bc77ea4bc0000074008aa1442bc623b6b113e613d84b15f3e23caeeeb810768ee20408454d8b42950fd0e003e3baf398048f1b185c05d9fe3446071622437141541095ff80843045fe5d))) (d 6 (d 6 (bKC 0x58821268a28a8d1181941058d5ce5ce40499bfe249cf80f13105309340cb90828b9a85de04884ee67f179428a30161153ba3defe061c450c02a01a012078ea0d0dce75041635739016266d35a978093320b01853105309340cb90828b9a85de05c4a145180b08aec33dffc0c388a180540340240f1b41a1a5ce54688c2e3446062145151a23033c4f12a3446171a2303941121b451454688c0ced3b4a8d1185c688c0c428a2a344606749d254688c2e34460728224349a28a2a344606729ca54688c2e3446062145151a2303384e12a3446171a23039411219b24458820c468a28a8d1181d00851cb5827f9a91864052621c0ef800168df4d52722e0009844e5a421500680240740a89894e7a010a396b04ff35230c9c8405371df0002d1be9aa4e45c0013089cb4842a00d00480e81513129ce54688c2e34460651454688c0e80942ff9a71864052621c0ef8009684c180604014269270004c2272ce10a80340120380544c4b73d01285ff34e30c9c8405371df0012d098300c080284d24e0009844e59c21500680240700a89896e72a3446171a23038b112199a5d) (bKC 0x68a28a5041769fd41fc27f2153dd1d464055c841dede4f70dbc02bd12da6890b3ebb21dc04075445ccc8c340240e1c41316dcf1a23038d1181951a23038d11858851451404a774077ebc27f8e3146402a72107017586f71df0022d11efce3be661380887d862274561868024074e2898b2e78d1181c688c0ca8d1181c688c2e50448615)) (bKC 0xc68a28a5041769fd41fc27f2153dd1d8641c6e40d76210dfc02bd12da6890b3ebb21dc04075445ccc88540340240e1c41316dcf1a23038d1181951a23038d11858851451404a7c3f20cbc27f8e318641b46040b988703be0045a13df9c77cd520613809844e8ac2150068024074e2898b0e78d1181c688c0ca8d1181c688c2e504486d1451450c688c0e34460654688c0c9d28a293416148981b8aadb4970b7db4175e142065648786de41295dd2e723c51722e82b44833c0556da4b81193aaa3ace6133e1726906505903a7504c7373c688c0e34460654688c0e34461629)))) (vx 0x30f047020d1064810405))) (d 12 (d 6 (d 6 (d 6 (d 1 (vu 0x7231) (d 1 (d 2 (bKC 0x3451454698c0e3446071a23032a34460750e276c8615fc64e42015006832711a7336b000fd0099191560241d0389db218044fa51859640901b34a262b39e5044860b) (d 7 (d 9 (d 10 (bKC 0x207f85137b0842078cc1b0004cc0144818100fd668a28a8d3181c688c0e34460654688c0f441d74ba12df8bdb3b8dc469846a0689468a04690479c4b804483e4083818f4907bd023863e2b3521a3742f623bc2a1f4d96e96422045e4e503c7905c7973945151a63038d1181c688c0ca8d1181e8812b3e644eb61b88d308d40d128d1408d208f3897008907c8107031e920f7a0470c7c56702cd9f03e64778543e9b2dd2c84408bc9ca078f20b8e8e768a28a8d3181c688c0e34460654688c0e88d84a04200262e25442e6c786df4d41512dc131dddc65bab31cc23705fcf794f7b4092dcd43b8092a3b1b004536b73e01a103e71c4593a661f83fe665c5a1fc16f00000018625a60b1cbf47291b9449119a035522177116193587e083c083ca4b1d9a75d07a326d378214282c65b9e6e87ff51541a96a1e97a85061f561ed24d4500a050c0a87ee145151a63038d1181c688c0ca8d11819718ca0f613ff214c674ecd2d5bb31c1795b3c6e0bfc57c42dcb15f10b748f9f76c7e62e74dfd385cc59a005793997041f4dcb425d549d5786de000001e31c85319d302e52d73222e56c20a4278c8d0d8a1bbcc043bf619ef00fa39e5ee03e8e797ba105ce9bbea26a7762381b01f28a2a34c6071a23038d1181951a23037697d27c27ff5ab2bc3cc9a04a62ad93df34b9b0cd2369e140d206508b58c35beeea7236b1073ad595e1844fe7729e05e22bf1780ce90aa65d62c80f9f5161f5ce37) (bKC 0x59a28a2a34c6071a23038d1181951a23033443da1e391ba3938e930e907eb1afc018fefd511e712e01120f9029027efe107a3702de80bac2cecf679af9ccf7b28923d2e6b62387d3940f1d4161ddcf5145151a63038d1181c688c0ca8d1181d0642cd97e7f9f5e60dc36fac35129ae021b1b356de52c6296394b5004ded5673804dcf0560024b9c47c00dd45fd384c102114fb81c4aed2e7494e80dbed82b2c2ca48f00f1b9acae22d29d448c3c660bb9c8cfce47adf5679040d6d6af02040a2c60b9d1a836fd1022a747271d261d20fd66bf0063fbf54479c4b804483e414813f7f083d1b816f407ac2cecf04bf651247a5dad88e1f4e503c710587173945151a63038d1181c688c0ca8d1181ccc05910bbe5446f916177f4404acf35a31ad1cd6a823c712e008903e4041d84939b8b1cc7ec807011bfeee003b57b73a02cd9f03e10200ed819b64dd2ce501f3ea2c41b9fe31d6df7c2f5b7bb85dfd101151cba4919fce4bc625e392f50478e25c011207c8594b9753c1ff87e39affd90122e3cb779d1a845c46d922487a59ca03c794587f73b451454698c0e3446071a23032a34460709049af36bfb91901ffdaddbddaa67ce6ac062c05bc22b64c02e0ffa1302dec0a417a21bb1dfd3bd589933a94bc91d21890949396270297a12d01e3c82a3db9ca28a8d3181c688c0e34460654688c0e6ab68526b85dfd1012b3c5b9d3aee516e74ebb84a38bdaf28e288f1c4b802240f902ab74a37f0927528218bbd900dac56d23d04346e85f4ec9ba4e299ffa7f27280f9f516221cf4119872db814025cc64721005400d06a89599eb8e8e62b004bc810202490023088f9a2048074db0989ee7676edee3dd3b95fbae177f39e7f6dc1f47c2cd6ee5da07df03fc579857b857940cbcf30ee032dff9b00600d3cf8090adc31c55eeb783e1b780000010c14f9917c9d9a049ff09dc47aab487e08c408c48550a973f012c5ffc7a15328b1bc0f9f416309ce39)) (bKC 0xa211788d10346f9840fa402164b0115890122164c1313da28a2a34c6071a23038d1181951a2303f383ffd7579c17e40d88182156db08e70fe206a041f035701f8083ad1cc01f13577c05d9d9c5c03aaa605c20ed926537f05bd0597d498ce05a38b0ff4ed43cbc643ce380cf48c99fd405fc2853913d7f15f819c6dba579e0f9f3172d9ceb145151a63038d1181c688c0ca8d1181a04e2b2260189f65845e7a23481798f446902f02e8342cfe69a1829abc08f98ac2b9b8791ff0732e8342cfe50e3c9728e0e370d4006b5a16e0286cc954051290d03f052b3a19780000024099fe9f36e03f0e3174ce3fe9c327949698552b1956352c9a68919c978c86fff80196f61eba601c51f28a2a34c6071a23038d1181951a2303a9dfa9749f0fbdc7ace729c0f68fff80c0ff3be53be139a63cb8e949703f8074faf67c395e447639a501919fd17700c881c93002f51d0df008e8d16d7154bd3af2f07fe1db03276c16f00000010ba65e979baf304ff1936f114b43a60b34b6bb825b4048e876e710f1baf0bf73063ec5fb414e2bdc4f04489064f273d1124083df60500973191c840150034119d7355eb8e8e62b000968ef2008100924008c223e6881201d3ac262ab9c45b0f3807be99ea04eef0dbfb0819c48383fe215d7737458543069ee6e4a6e426d4c6fce6fcc6d4a0680f146ddc067e698e180310a8615f012779758ee2b6b9de33fc36f00000022b62d4cf9146fec0b9d7deab902066dfcff39c544a96d6812e3df491c47d4323adf81b701b7515a542490f04a95068ed73b5446c2502100131728a2a34c6071a23038d1181951a2303855b109015d8fd74c71ca9c728333e1cd58031600b7810f15e71efde64cfdf59807042cb63a44742189025240121ff3070090ff9838a3ffcb07c425a00f1d614201ceb3851454698c0e3446071a23032a3446067a945151a63038d1181c688c0ca8d11819496847be605019c58c61bd24c9374920c9c8402a00d00ef6074e183f4b6f60043cc4292d08f70f680bc8806bd202611403c178c38c24078f28b0e8e770a28a8d3181c688c0e34460654688c0cf528a2a34c6071a23038d1181951a230319b60c5cf326810be4c1aef33a299d04798a3cc11e6700f12769c8da7850348194213ebbbc7bba9c9411db8f62021ccfd407299b60c5cc2299ffa7f028b38b21d2aa65d62c80f9f518249ce57)) (d 10 (bKC 0x166a88d84a04200262ee01251454698c0e3446071a23032a3446062f2129b70bff0d64a6bcc0a8146394d18a6ae534419390805401a029c0ef800942165cf28853004a1cb655bc022219336fde301150f3e50901d3aa2c3c39ec98a28a8d3181c688c0e34460654688c0ce75c0a0128f0398c5e71760c64721005400d00a581d1cc5600123e1cf4a0118447166102403a6584c5173945151a63038d1181c688c0ca8d1181b8a504ffd70b757b02c198a00de15f8cb9080a80680364f9be107a611957e0b780c315a02428d326388e8198a00de0220099d727802675c9ea3bbbc4fa0481c3882a4139c87ae5a13fe8c1f8abcc0a0332008770bfe1544acce319390805401b91d398d8039460fc5584605bad1c05d955f4e90128f5004581203c794507273a3bf98267b4c0301d2f6a88d84a04200262e51454698c0e3446071a23032a344606ed0dbe0a04139a23d806714a28a55c52827cbbb378c64e42015006832420fcb42e9ef60280241d03952c4e60113ad8406f640901c38a2a3739e828a2a34c6071a23038d1181951a230312b5c819c36f828095e43c521eb90f052463272100a803421230fb1ee3a7315b492f60021e0bc61ce483d4c7c0d0b43c1d20261160480e9d5151cdcee145151a63038d1181c688c0ca8d1181f5c2dd5ec0b053c56cdb9a129a102fe684a32e4202a01a192107b678f6ae0b78025327ccfa0c568090a34c98e23a053c56cd808b938796e6812070e20b0f4e746c42a09404210364e47) (bKC 0xb20407fe9bb3b09bf81984049c00a0d4dd268a28a8d3181c688c0e34460654688c0e742f2129b77bf9d4d9dec9c77436b271dd0c0f998fa9cfa98f98584905cb3c17c50b90ad0dd063fd5c31290bb05bc481427f53a6e0ce65ac5c19e9af34a103e710608473945151a63038d1181c688c0ca8d11818a025388f8633de20c610600e318f48c20c519390805401a029c0e9cc6c02ea4889c3013089cbc853ae1db18bff882407cda8b8cce768a28a8d3181c688c0e34460654688c0c505e42536ce8ccf61330b98422a4319390805401a029c0e9cc6c020f560261138ad0455841203c6d4545373945151a63038d1181c688c0ca8d1181d0129c6c9ec26617308454863272100a803405381d398d805d4a004c22715a08ab08240780a8a89ae7505506fc4804300006090507e2b)))) (vA 0x24c440))) (bKC 0x10526220368a28a1410432f1901101500d821059da4ef83fea0d930705bc0214a62e2013216fc575fb80a0ecdea318dd0240d9b41216dcf1a23038d118194504171fc433e1578c80880a806b908e483fe66c0b7801fa0264e8b40283a03f8867e3899713a0481b328262b39d410432f1901172101500d087658fc20f33605bc00fd0132745234a70141d92ca409036610484b73945151a63038d1181c688c0ca8d1181ce875c2dd5dc19a7ff6157e0858be285c856871e2018c4cfb6fbc145dda7f332058461edbea70046ec5998df3da9d140bc8c6942070da098dee772310121e17)) (d 6 (d 3 (bKC 0xc33451454688c0e34c6071a630329423435f197211b503fe9426f00af40a79116c0407504f804559888b3e17c94c3f31500d0090366d04c5273c688c0ca28a8d1181c698c0e34c6065280c506be32e4236a07fd284de015eb22d0080ea09f008a27f80d5c31deddce03b462a01a01206cda098a6e78d1181c50820c4082931101b451454688c0d0d424a41634460651454688c0d013f4a3e6344606e4620243e2844862f) (d 3 (vBE 0xa9f005) (d 3 (d 4 (bKC 0x1116208308293110188d145151a23034350929058d1181945151a23034454095c4582df19821029e2d017671d73105bc093d923e001611716621500d00903a0504c477394a04ae22c16f8cb90894f1680bb38eb9882de049ec91f000b08b8b310a80680481d0282623b9e34460716224372310121e1b) (d 4 (bKC 0xd145151a23038d3181c698c0ca508d0d7c65c846d5e942ef00af5516c0407504f80450a783311167c06807e7cc540340240d9a41313dcf1a230328a2a3446071a63038d318194280c506be32e4236af4a1778057ac8b40203a827c02289fe03570c77b77380ed18a80680481b3682628b9e34460613) (d 11 (bKC 0x1c81ffbbc2afc1510281f4f4945075adedb44133ca18b06305a8e10526220368a28a8d1181c698c0e34c6065502098d40221f3f998e4054452a2b9510635f430b28c9c842a2735be7f0c57760128aa012da2813ae0114bd5314960150068024070e28b8dce78d11818851454688c0e34c6071a63032a8094e9401ff984ff7918d5dca32721094dc74e6360025a73d50096b5596930089d1aa1f5b10a80340120387144c5b73c688c0e504486e4620243d435f2e7c31ac731899fa63eb545d300a240c08c7e272a66ad723c4cf321cdc1c60c4fc20a4c4406d0851454688c0d0da010a388b05bf1941080a6e3a731b0012d3bc84588e2040013089f3442a00d00480e01513125ce5500851c4582df8c9c8425371d398d800969de422c471020009844f9a21500680240700a89892e78d1181945151a23038d3181c698c0ca15cd5ce420f7951972115173503fe35cd3638af05bc0845aa597c97c00542de07a70115560c23fcc5380540340240e1c41518dcf1a230310a28a8d1181a2a8a9540c0db15e1afc64e42129795c37b59c74efb60005a7457371b013189a9a6540026113d1db079885401a00901c34a262f39e34460728224372310121e45) (d 10 (bKC 0x1cd0851454688c0d1d474a9a012a396104ff1013353f2b69e142e3775f10023c345ff40b726ba2832bc0aa65d390c025bf842ae03e7c0d206502c80f1e51319dcf1a230328a2a3446071a63038d318194539a9ce4e7373900f11464e4215139abe37c00f096d9fc88ab012e57a1938044911a855e0bb1cd7f19a3005401a00901b34a2e3339e3446062145151a23039a0e1383b2638384ff08edd57f2b6a2140e3775f100f121530c25db3ebd379a9985e05532e9c77b66e7c4d206502c80f1e513195ce4d0709e1e963b84ff1ee2b6a2140e3775f100f1215317279a8f9d0b80aa65d392909a40ca05901e32a262a39ca268384f0f4b1dc27f8f715b4f0a171bbaf8807890a98b93cd47ce85c05532e9c9484d206502c80f19513151cf1a2303941121b451454688c0e34c6071a630328508d63502e663905c22fefda1ea7d6f05fe1ea7d6f0c6d3637d465c84545cd42ef009480142f545b016115624fd69c2c45459731500d0090387105c7773c688c0c428a2a3446068c93a010e0d7f828c506ebd24febe100fed9d03003121cec6fd3cdf71962ab78d28ec0993589e76475562b90568284074da898c6e7289d008706bfc13e28775e927f5f0807f6ce81801890e7637e9e6fb8cb155bc6947604c9ac4f3b23aab15c82b414203a6d44c6373c688c0e50448635) (bKC 0x490295a28a2a3446071a63038d3181947142358d40b998e40789a44043fe02bcc8f4e8f4c2bce32e422a2e6a1778108aefca5b6f3016115ea4d733832c23adc9629455e02a01a012074da0d0ece7142358d40b998e410d224a366ecf894c0993c0536951e8a9de547a2a76264f014dc65c84545cd42ef008812ddf7545718da6c6cc058455eca90c307f603d7cc540340240e1c41a239cf1a230310a28a8d1181a4a9095341c270b155bc70b7eda7850b8bc0a7a817ceebe2001f28cd5e00976cfaf193136fff19afc0aa65d38d63008789a40ca05901e3ca2635b9e34460728224368a28a8d1181c698c0e34c6065142358d4070f08cec720bba95ef6b4e29cfbda714e7c16f19721151735791010ff84de0422d80b08ad9ded8dc14b5904e429c02a01a01206cda0b8eae78d11818851454688c0e34c6071a63032a80e4d6e1ef2aa31551caaac32721094bfc8c6aee71df0012d19c178d9c433758bb58094a38022714610a80340120386d4546373c688c0e5044862f))))) (d 4 (bKC 0x222c4106d041498880c428a2a34460686a12520b1a23038b1121b9188090f10a28a8d1181a32969494c688c0e5044861d) (d 4 (bKC 0xd145151a23038d3181c698c0ca50aec08edb906be14c2df197211b57a569d729f584fe015e816d225704d3c0cca8040754468540340240d9b413169cf1a230328a2a3446071a63038d318194a03141af8cb908dabd2b09f04fe0007204ab8de7aa53b22d0080ea88a48cfcff85200e53a0a80680481b348262cb9e34460613) (d 11 (bKC 0x20a4c4406d145151a23038d3181c698c0ca1280428e22c16fc64e4212978bb1c74e6360025a73d48e70004c22716610a80340120380544c4a73ab9ab9c84de32e422a2e6aca968d3707978d7d2fce8b82de0422d7c6a567c00584550b3492e629c02a01a01206cda0a8bee78d11818851454688c0d013f4a3e634460728224372310121e1b) (bKC 0x144904e5a28a2a3446071a63038d3181953a18a727d3b0e805198b16c55ce55ce55c073e644fb0b5760be28e775537ee3ad22eaf3d84fe202b9f3d4efdae3055aff9ccb58a881f955e6937719385c85685081c3883244b9e3446062145151a23034661b0122835f86be628e806bbc2ec07dcf3f26895ce4e5955bfa002430449b2b6712411516490e739e3010c8d03c511f9d1f8432d9d4f813260e87059c701de0407144c8573950d809141afc35f31473835de17613ee79f9344ae7272caadfd001218224d95b389208a8b248739cf180864681e288fce8fc2196cea7c0993074382ce380ef02038a2642b9e34460728224368a28a8d1181c698c0e34c606509a127d5dded87e802b49491b0df018d4f9a7672f4656eee5e8cadc16f6d785144a71fa61f1058760d98197fc26f221240bdebdaab2eaaeb192573507e777e0d20ca0b2074ea0b91ce78d11818851454688c0d354d4a4c6344607282243082931101b47145151a23038d3181c698c0ca1417a9b22b31a813b5838663939cdce403c45193908544e6a6b450275c0c6c020b1806c4a01308a4d1802a00d00480d9b517191cf1a230328a2a3446071a63038d318194505ea6c8acc6a04ed60e198e4e7373900e8d657ca327210a89cd4d68a04eb818d80416300d8940261149a3005401a00901b36a2e3439e3446062145151a23031404a1afc6504202978bb1c74f52b9ca7b0012d108b10f5239c0013089c59842a00d00480e1b51313dce8895404a71160b7e32721094bc5d8e3a731b0012d39ea473800261138b3085401a00901c02a2624b9e34460728224372310121e51))))))) (bKC 0x68a28a8d1181c698c0e34c6065508d71d0b3c64045c84599ce27e1b78108b54a00203b13fc06af2d471b4b80adaca5c8e91515e02a01a01206cda098bae78d11818851454688c0ca0250d3e3201141080a6e3be0025a211623c84588e204001654ae729c39c65ae710a80340120386d44c53739404a735e0b3e3201141080a6e3be000f201ee4d49ff1f421f000b12b1d59f0b3bed61e2150068024070e2898b0e728a02539af059f190089c8425371df0007900f726a4ff8fa10f80058958eacf859df6b0f10a80340120387144c5873c688c0e50448615))) (d 6 (d 6 (d 3 (bKC 0x18639a28a2a344606a6a9a54688c2e3446062145151a2303a0250bfe27461901211886056c71df0012d09894f540252660089c4d842a00d00480e81513129cf404a17fc4e8c3272101213cad8e3be0025a13129ea804a4cc011389b085401a00901d02a262539caa0250bfe27461901211486256c71df0012d09894f540252660089c4d842a00d00480e81513129cf1a2303941121b451454688c0d49524a511a17f29ec3224e55c87d21047bcfc47cf09b80af6a2817c040ec4b79106e046a2ed723f05f2530fd8a80d0120e9d313185cf1a230310a28a8d1181d01286df19048988610271df0002ea20f50cc794025950089c60826cc01500680240740a89894e7a0250dbe32721048be04e3be0005d441ea198f2804b2a01138c104d9802a00d00480e81513129ce5501286df19048948630271df0002ea20f50cc794025950089c60826cc01500680240740a89894e78d1181ca0890e2841062041498880da28a2a344607405647490bbe32029310e074e6360025a631a03ca44080026113e6885401a00901c02a262439e80ac8e92177c64e42029b8e9cc6c004b4c63407948810004c227cd10a80340120380544c487395405647490bbe32029290e474e6360025a631a03ca44080026113e6885401a00901c02a262439e34460651454688c0d45504a4f6344606e4620243e28448647) (d 3 (vBE 0xa9f005) (d 3 (d 4 (bKC 0x4458820c468a28a8d1181acab094aec688c0ca28a8d1181ab2aa94a8c688c0e2c448617) (d 4 (bKC 0x73451454688c0d6d5b4a8d1185c688c0c428a2a344606a04a17f89d30c8123310c137316c0e83de0198a9ed00a935008b89b10a80680481d028262439d40942ff13a6197210246726e62d81d07bc033153da01526a011713621500d00903a0504c487394a04a17f89d30c8123290c937316c0e83de0198a9ed00a935008b89b10a80680481d028262439e34460728224368a28a8d1181ad2b4951a230b8d11818851454688c0e80ca836f8c8244c4288178ef8001688c9823ec23225809654022714610a803401203a0544c4a73d019506df193908244f02f1df0002d1193047d84644b012ca8044e28c21500680240740a89894e72a80ca836f8c8244a4298178ef8001688c9823ec23225809654022714610a803401203a0544c4a73c688c0e5044862b) (d 11 (bKC 0x3451454688c0d4241816f6c6ae7213f8cb90828b9a85de01bc8b4d8e2bc8b2019df42d4002a92022b2f031cf314e01500d0090386d0546073d09aabb89b1ab9c84fe32e420a2e6a177800f28aa3617f236cbc43d0b5000aa4808acbc0c73cdffa80de02a01a012070da0a8c8e72a3446171a230310a28a8d1181ab2aa94a8c688c0e50448615) (bKC 0x14490295a28a2a344606c0b0254688c2e3446062145151a2303234892a3446171a2303941121b451454688c0d7d5f4a8d1185c688c0c428a2a344606bcb668b46f015e9c18f79754476f31754476f39754476fb8bfd20e385fc3b6049a730777abc1c5ed39e1bd70f0000006091dfc63738eed9f555240598e7004b687c21f26e1430737407e0616b0220616b02241699b3e0441588e009f9aadf0179572a3446171a23039411219cd145151a23035d5752a3446171a230310a28a8d1181cd0709c882849709fe3e80bf799b40e2685c3af880f885f28cd5f0931350e80aa65d3ca51e05e2690328164078e2898bce79a0e139105092e13fc7d017ef3369e140e3775f101f10be519abe12626a1d0154cba794a3c0bc4d206502c80f1c513179ce54688c2e34460728224368a28a8d1181ae2b8951a230b8d11818851454688c0c9d008706dfc106e9b15e5e48f5f08032e197700ae8b9cf0b390b0264d62718615c82b414203c4d44c517389d010e0dbf05f143778bca3d41ef100cb8cbb80ae9739e16e42c132d62e30c57215a1420789a0989ee7289d008706dfc106e971605e48f5f08032e197700ae8b9cf0b390b0264d62718615c82b414203c4d44c5173c688c0e50448659)))) (d 4 (bKC 0x88b104188d145151a23034d009506df6d0389a1605ec775f101f1095f049e8764d94d243405532e9c9d84d206502c80f15513141ce9a012a0dbeda785038bcbd8eebe203e212be093d0ec9b29a48680aa65d393b09a40ca05901e2aa262839ca4d009506df6d038961625ec775f101f1095f049e8764d94d243405532e9c9d84d206502c80f15513141cf1a230328a2a344606501286df190149886012f9c8b9c77c004b424d8413b800b26ca700a1377cdf8bf0009844e5f603cf885401a00901c38a263139d7928a0250dbe32029290c425f391738ef80096849b0827700164d94e01426ef9bf17e0013089cbec079f10a80340120387144c6273c688c0e2c448617) (d 4 (bKC 0x82931101b451454688c0d85614a8d1185c688c0c428a2a344606a04a1b78c848b10c40b4ac0eb97d02de001ec1ed00b08b891010108a80680481d028262339d409436f1972109178169581d72fa05bc003d83da016117122020211500d00903a0504c467394a04a1b78c848a90cc0b4ac0eb97d02de001ec1ed00b08b891010108a80680481d028262339e34460728224372310121e19) (d 1 (vu 0x7231) (d 1 (d 11 (bKC 0x3451454688c0ca16b9066f63573909fc65c84145cd58f410fa9cf75b82de0428f41f8c8292d72ee2d4002c22ad7f52f7314e01500d0090386d0546873d08d63500a4b5cbb1c84fe32e420a2e6ac7a087d4e7badc16f0211685a80058455afea5ee629c02a01a012070da0a8bae72a3446171a230310a28a8d1181b22c694c4c688c0e50448615) (bKC 0x144904e5a28a2a3446064fe9c90470486b04feb30130d0cff01705f30af30cb1c658e32c719678119bc8773808ca776304232002bf38130d0cff31e255fb27810a2d9817b0000000bb423bec9437383f80d5ff12c2fe986f034e83894b000d0ae18728a9926bbf2b5663a3e7202131c05f0063ffa13700ea6b2f8f02142a327539e8234c6a03d31c9ce4e7273978c9c840a2735352d6f7fc221f9afec02114e3a0948e2e7cc89f0009844be9f3a7e3458f5d700a8034012036694647473951a230b8d11818851454688c0d45504a4f634460728224368a28a8d1181b42d0951a230b8d11818851454688c0d9d674a8d1185c688c0e50448673451454688c0d99664a8d1185c688c0c428a2a344606a2a8254688c2e34460728224368a28a8d1181b2aca951a230b8d11818851454688c0d91634a8d1185c688c0e50448659)) (vA 0x24c440)))))))) (bKC 0x6820a4c4406514513a1235d9b7b8ff05bf82172f8a1598edaf83fead389cd82de21340fe8c6a5b9db2b8b38a70de353e7777bcc80ff1814270c636375a142070e2098eae78d1181c688c0ca8d1181c688c2dc8c404878810526220328a29210c3e92c092092a33435f9fd85fa4078108c38e3f97f8201caf1badbdca5da3ce39df151be3b00000150242c649c36760e5f6b2e0cf50cc380cec0fa29cebf5dbc50491f0e12d044cab0d4f9e7aec5cc18c2d364cf98069fcb78b80b8afc688c0e34460654688c0e344616e4620243e5044861d)) (bKC 0xc082931101b4514534b1a23038d1181951a23038d11858851451dc142ad303b37bf284e19ea19870bbed1cdc140afdd43ab98d17c2230a5da3cc764ebd349d800001104d763df6b3dd849c71c3423e3eb73cecc3e7b49bb8741411f91ba2f9ff6a89e462c5c0e6e0094ef1bac05748972701616f8d1181c688c0ca8d1181c688c2e504486e4620243da28a286604525185c72d55aba9f6ce20b7d67a9dd00d8798efb9671df00a1faf6a70dbc00000e13265912faada1dacd9dfc58347bc38a7eb2829f6ce23b13c2bc427029dce027029dceb1792c816553018b803fd4306c095a1031c0b1b3c688c0e34460654688c0e34461621451471c074ce88416f81a09c3ab81fb380cffd13985dd04874782fe02d1af06e0f780000011591d139c509c339c1021f30db00db19cf224701f901e5022448283e39e3446071a23032a34460671c074ce88416f81a09c3ab81fb06790255ff980cffd139824701f9033e02d1af06e0f780000011591d139c509c339c1021f30db00db19cf31e5022448283e39e5044862f))) (d 6 (d 6 (d 6 (d 7 (d 11 (d 9 (d 3 (bKC 0x618209b969c024a28a8d3181c688c0e34460654688c0e8cd849941d0262e5687529e17f93f302c4484ff12632e4202a01a20f8666b83fe620b7802294a824305532bc80a0e888b97f20481c388283039dc28a2a34c6071a23038d1181951a23033d5a972310121f14208308251b56c5a70096b5c28a2a34c6071a23038d1181951a23033d5a972310121e35) (bKC 0x6194210b9570d169f497ec0227f81c49c543082eed041362e013466c24ca0e8131728a2a34c6071a23038d1181951a23036f5c8c40487841362e145151a63038d1181c688c0ca8d11819258d3a891c349584ff82ad6238f04f8a0b9056c03c579c70fa3d0ffd840ee4f87bc9d70b7576cc89469931e1f50d8832419253e6ccc79284074da8a8f0e76a5c8c40487b4a145151a63038d1181c688c0ca8d1181941058945fbd3c2492a490a6c870b753954685e07fa6c870b751972101500d1dbac411e1b7815db20283a2220b3334efc166669dfa57e92617231fcff7e412074ea0b90ae7700928a2a34c6071a23038d1181951a230308295cfee8f64d0c3c8358047cdb5e141a419449ac22b7f8a5774b9f865fc2ebc01d7cd5dc17f2148d8495cfee8cc65db2e9e1551d4575c8d91640f1e4141e5ce9f8c0a8027689b9c698a34d71a628c9c8402a00d09ed391bdcbbd043786791c2fec01d0430229f8f02f3af7bc01be1b874009074222c0901c36a2c3b39c4fcc0b00517769c27f028bbb4e632e4202a01a10fcecdcb5705bc002d234cae8c5393e9c5070050744440698069948d85edf888c7b55f20903a750547873b8104a36ad8945151a63038d1181c688c0ca8d11819eae4620243da9a9f005018be51)) (d 10 (d 8 (vSK 0x2b8969bdaf686711fc03fc7d8468) (jD 660493 0x3fc5047bd88840f30701f001076)) (jD 132109 0x22b1285a98a5e801243))) (d 8 (d 3 (d 3 (bKC 0x8211a28a2a34c6071a23038d1181951a23032740ebb811e617fd2c8633471ae00b9005883237202289b017c5bc93dd8018f28fb2adafa0508c2b473fa09902cf1f10a70101d5131ab2e51454698c0e3446071a23032a344606e2c50890d2684a2361281080098b945151a63038d1181c688c0ca8d1181bf60dbe7e4040e31f360888c44483e218028764f5ce0050cd2330004c46bf7c095c040ac001f8a47ffc00000006b0050775d7fde7dc340620055fbb89c289c2a0108cb13a50a808d1a8a929978a1121b851454698c0e3446071a23032a34460675c2dd5fb3668b46fc10fae12a84fe43eb84aa62ff483ce17f0edc05a66cfc1105623c23711a0c0ffafaf07ff82de000001c26e4f87be875c2dd5fa9016639e428d3263e28b497bc3cdd01fc690ff9807a0cbf24827e6ab7e05963da950468a28a8d3181c688c0e34460654688c0e63696a40fe177c848075dc08f33839a5085def267973c94cf8e6ac0316016f029acb637f83123a135980fb24720bd21f655b5f411d18a48e27f3b94f212d00f9f51520dcffa17782820bc4bc4b44bc4829e32e4202a01a192107fdd5ee782de008994c4c00a0e888b97f20481b3482a2b39dc28a2a34c6071a23038d1181951a23033ae16eafecd9a2d1bf8278bbb70bc278af29a13c57940f490a6c6ff39b1c73d2429b145fe907ce17f0ede02d3367f0441588f838f000000f00d900b8640518c9e6e875c2dd5fd480b31cf90a34c98fc51692f7c3cdd01fe0833b2ff0419d97f9487068e5e827e6ab7f034f0ed4c50890da70096b5c28a2a34c6071a23038d1181951a2303705a972310121e5b) (bKC 0xc104dca4a608c808d4c849f808688a302daf68428a2a34c6071a23038d1181951a2303a2361281080098bbf60dbe7e4040e31f360888c44483e2180143b27ae700143348cc000988d7ef812b808158001f8a47ffc00000003581543ef0c2779f70d018800abf771385138d402119627950a8091228a92d9728a2a34c6071a23038d1181951a23039d30b052c6296425f0c74e420150048055b030c76db0013f148ffcdda720497ffc61a4190828a660acf748880e1c51517f2ee145151a63038d1181c688c0ca8d1181b38540d9ec27503ed411a773ba63ba05fcee80853316de6334e35c02e402c410f9a6d4f4dc16f604c896211e88b5a284423b8c1771202115a0072d3c9f803969e4fd41ffe583e829c07cfa0b931976a54203008dba45c18fb891e821430674ed4c31a0c4030f5634d8a021388320ce7ca28a8d3181c688c0e34460654688c0e2b05de521fae974e384c3850524a525038408a46baeca0aa082046c107a5b02de8588f1de75ef7420a43d139c23203c6505c64cbb851454698c0e3446071a23032a344606e0b52e4620243e28410643)) (d 3 (vBE 0xa9f005) (d 3 (bKC 0x1268a28a8d3181c688c0e34460654688c0d0856811fdfa7063d0b990ba234fe4a1cc75c8405402410f0bfc6b7f09fc0014aac5015636d30d41910526d17577791103c7905467cbb851454698c0e3446071a23032a3446078a629083c716f897b0e2df12f833fdc9ae6baeca0aa0821c7a00ee6b27fc0a93ef3fa5c92415edf70236504b9fb0e64145d8c44d5c4f44e5d38cc53fa11901f3a82c4265da951a08228a2a34c6071a23038d1181951a230313a03220bfd2c8c669c6b805c805886478344d231f88e9907bc43fbababc16f600c7a931a050908084569e9b926ffd05380f1e4131a72e51454698c0e3446071a23032a344606410a7c539cd18e68e73541d3908054012015678f500769fbda70af60178a80d20c8414e805d95e41101b34a2a2ce5dc8c404878810451454698c0e3446071a23032a3446064e809124dd27736a31b538da820ed0b0be319a38d7005c802c4138e250dfb901170c90053c0df7c3c2f760048b489de45e30121f70a118568e7f4414e0203ca2a40e5dc28a2a34c6071a23038d1181951a23035d9806164432b6e784c784e784087945dcc0cc75c84054024055820fa69186982de008f5208368691d708c882b900bb2bd0440e1b4161b32ed4b9188090f941121841617218084ed6c7105840f8051a840383f68a28a8d3181c688c0e34460654688c0e907e9d2e8e38461c2414914a49038404521ae9d940aa041011b3d15a096d641623c3bcebdee420a21e84e5846403c6545c62cbb851454698c0e3446071a23032a3446062ec60142878f21ce77c63beb9df01a5de02631d390805401213da7237ba1b549070a636839d8030833434475c1190828c5e75ef681101c36a2c39e5da972310121e5f) (d 1 (vu 0x7231) (d 1 (bKC 0x908d145151a63038d1181c688c0ca8d1181900c71b263bed7784123209234bff60ee31d3908054012031782afddc4d033e000294ad121070c34c0a2bc66564fa44407cfa8a8cf9770a28a8d3181c688c0e34460654688c0fae16eaf992504cfb7e2c27f8f70f84fe20d505880419d97fbc487fcc1c133ac204db8875c2dd5db2a21469931e1cd0d69caf891203a7545070cbb52d145151a63038d1181c688c0ca8d118189d30b052c6296425f0c74e420150048055b030de00029407e291ff9bb4e8125fff186906420a2d3a757ba444070da8a8c197941121a8d511b094084004c5ca28a8d3181c688c0e34460654688c0f260dbca43f5d189cae98ae807b9b5f8031fc3dcabaeca0aa082046c107a2f02de80a65025e41487a272fad88e1f423203c6d05867cbb851454698c0e3446071a23032a344606c5314c231395d315d00f736bf0063f87b9575d9415410408d820f45e05bd014ca4b9d20a22b613d1397d6c470fa11901f3682e3365da969c0268cd849941d0262e51454698c0e3446071a23032a344606deb851454698c0e3446071a23032a344606e0b5253) (bKC 0x3451454698c0e3446071a23032a3446064e8064417fcb9d5261c633471ae00b900588264209a7fd27629fdf0852a10e3d980232f829b84689a463d098c8142210104568f82165b1e414e01e3ca263de5c428a2a34c6071a23038d1181951a230371650448615)))))) (bKC 0xd145151a63038d1181c688c0ca8d1181a4811d3f983e3983fe8657c2fe21aa162257c1b78826dd238c4584058492a99a35a05bc05bc91dd543e121dd296912078d20b0cb9728a2a34c6071a23038d1181951a2303490eb85babbbcc1f1cc1ff432be17f10d50b112be0dbc4136e91c622c202c24954cd1ad02de02de4477550f8243ba52d2240f1b4161ab2e13))) (d 10 (bKC 0x5846a2700928a2a34c6071a23038d1181951a230316011bd8ef1e3af12b98e73cfedb4079d59c2273332b907cc6665720fdccccae41f20cbcf308e196ffcc018034f381215b8620329add43f849ff09d78000004001542ede04c478ebc4a84c84cf14d33aad9f9064c8be4ec9bd55a43c62b0e9c48c1613fbca2054ca2c6e03577e46137a781805fc0422b785e9e600a0eeddc28a2a34c6071a23038d1181951a23035db00821c76b0ed02fc76a0e80fc840a80902ac1bf003e5dd9be883254630cb815c3568cc9fdc8c905c924ee5709b017778220e1b3151b32ed4b451454698c0e3446071a23032a344606301da30ed5c76883a72100a802402ad8e1ac63bf000f97766f38cf63d782a31865d41a4190829a493b95c13602eee41101b34a283465e504486f38d01251454698c0e3446071a23032a3446062ecc021a78eb9080a804871e000a500778bbdd041887c80379b7ee225cfd8770d2d79336788c882b8f720881c368262f65ca28a8d3181c688c0e34460654688c0c5f1effa2fe196b7d7e0ec94ec817f3b21196b7d7cc75c84054024055837f000e326ef36851186a0d4191057212c3fec44f5d7e32110387105872cbb52c250b12c250ca00241e3f) (bKC 0x103f1875210c802130050300a270806c7e93451454698c0e3446071a23032a3446069d032205f985630a00c9ea647dbe74817fc615466807e35c05c80b100e5a793f86fd8048055a8f816d9e6dfa312b73af84a68c03f628508088ad00fcb8f7b77e44a93bb7e85381f3e62e4a65c428a2a34c6071a23038d1181951a23038094f6af30631830044e57d0e6d28cb9f798c18a3a72100a8024063819f0056d5118bba29c61a22e21829c97821b6317ff10880f9f5171b72f28224368a28a8d3181c688c0e34460654688c0ec80a93d35549ef03fccc98ccb8cc84cb8e65e841f41e40e7837f2145a9403f6747c34a548b8b8b50afded5ff27503a7505463cb8851454698c0e3446071a23032a344606404a74ce93317799518ca9c65418c5dd14f18e9c8402a009018e067c015b5c1a22e21829c8382c324014e21101e3ca2a3065e5044862d))) (bKC 0xd1451420b021b3814fb671c2af02cf53bb826b002a60317c03fd4306f002ce3be3046b7410b86dfc13265912fd96d0ed66e4c88ea1e778714fd658014fb671cc1627857e49a409a4a610b5cdf4256840c781f3e8285265e3446071a2303285901520cbe641c41f41e5e844e7836f201e8cb21702e611dc8f9bc42fae95f38c101c9e9a52a659b1640747503a7104860cb8842865e3a00ae4202a012043b2c7e1bf8013defd7e01414c1efdb41a83241fc433e01fc433e0673984e90229f8e82206cd2098cd9728a2a34c6071a23038d1181951a230313a045a700a0218e1578cd00ad38d700b900b1071ec018f446af15ff039fc2bde208dd8b3dc508002808639874df3ff419866ffe8e6159f5d05380f1d4131f32e13)) (d 6 (d 3 (bKC 0x18668a28a8d1181c698c0e34c60652030cc7c9adcb85de3ae42259407f96304de001293f6d8680ca82a51390b9e04f22403816e7000e62a012022070e2098bf978d11818851454688c0e34c606404a612a0bbe3a821060bef4e33e006da5b5506981445a1146108d085401201101d02a262465ca2025309505df1d3908705f7a719f0036d2daa834c0a22d08a30846842a00900880e815131232f1a2303941121c50820c468a28a8d1181900c706bf1d41080c6e33e0025a23d01b90f9539200d11750c14e4c421500480440700a89893979202260d7fc28f1008b5f37c2006d80344210e00c914778e2dc0953569c6785aa0b104480e8151313f2e549011306bfe13f88445af9be10036c01a2108700648a3bc716e04a9ab4e33c2d505882240740a8989f978d1181945151a230372521288094e019cf0b85bf1d39084c6e33e001ca01718ebbc429ea05f80429bf8fa10f8034c0a717a10a80240220387144c5dcbc688c0e2844862d) (d 3 (vBE 0xa9f005) (d 3 (d 8 (d 4 (bKC 0x222c410623451454688c0e018e0d7e3a821018bc25f391738cf80096849b0827700164d94e010a6ef9bf17e00d3029cbec079f10a80240220387144c62cb9fe010d06bf27a414700799e21c726af28022e013b0c8a8a4b471e2010b18908e4242266012b008f807c1a898b19728ff0086835f93d1ca3823ccf10e39357940117009d86454525a38f100858c4847212113300958047c03e0d44c58cbc688c0ca28a8d1181a32969494c688c0e2c448617) (d 4 (bKC 0xe49468a28a8d1181c698c0e34c6065210ae27f80d581fe4fcc4fce4fcc4fce3ae422594e58c177813daca492ea198680ca82ad5439d260965254990fbdfe8602a012022074e20b8e1978d11818851454688c0e34c6071a63032a0253111d398f026e31371c9b8c4dc71d3908704f7af19f0036d2da9b6e6016f1869814e739634f86e8cef4f00a802402203e7145c69cbc688c0e504486b3451454688c0e34c6071a63032842159f26b72e1778eb908965396305de00129476d0680ca82a71c5721c2c1ee29e179ea94f3150090110366d04c5bcbc688c0c428a2a3446071a630359009f196026364e81ba30dd5c6e8d328a1053d20a1bcec065b7af7d4f880080c2587d0142edf4f53499c495b49df3f1306fe62bc4fa07903a80f9f5151eb2e508094c254177c74e421c13debc67c000b443745b550698149d89453fc42342150048044074ea8989d978d1181ca0890e055c9be197d62010c117f8a2aa367dfc0501481825c714079fc8f0602d0e31) (d 11 (bKC 0x1a10a28a8d1181c031c1afc75042031b8cf80096879407a01a66e4803452f9c8b8c14e2f42150048044070c289899979202260d7fc28f1008b5f37c200a17bea605d3227589141ab58ba718ef24cd812a6ad3b9056f4c5aa0b104480e9b51317f2e549011306bfe13f88445af9be10050bdf5302e9913ac48a0d5ac5d38c779266c0953569dc82b7a62d50588224074da898bf978d1181945151a23038d3181c698c0ca59440f5d1426f1d72119d75103fc6181ef000f8ab3ae45af3b074eda35600d60556bfa97b9d4bf0c5c0540240440e1b41518b2f1a230310a28a8d1181a6a9a9498c688c0e5044861f) (d 10 (bKC 0x39a28a2a3446071a63038d31819564054946c81e34985bb881388102fe20406ecb32f42250ce36417790025d078c259d0d2ce298de35e1d15aea45783e83c83a81d3a82e3665e3446062145151a2303735cd28b2013e0bfe34c5993d08444af53e20025c84dc2a5dc203f67479cc480d26713c37f658e116603e81e40ea03c7144c5dcbc688c0e504486d0851454688c0e031c1af8ec10818f115cdc6c00f4ad36e320f78005e55a2e50401ac0aa34c37f6109f21500901103a6d04c56cbac81369e3ec61f6b8fb00ba8b328a100893917133ae8a9f100ea4316ba8428e6240693389f6899f3e27d03c81d4078da8a8c597296409b4f1f630fb5c7d805d45993d084449c8b899d7454f88075218b5d4214731203499c4fb44cf9f13e81e40ea03c6d45462cbc688c0ca28a8d1181c698c0e34c60654ca2030c2214ce8a001faeb4cc5b03c41dcb607883009419e0e51d3908674ea2f186f003b450275c9dab0d302995bb40ab10413e1760150048044070e28b8f9978d11818851454688c0e34c6071a6303288095eda66dbb680dc8a3a721098dc67c0054a96ebe7b5506981455dbdebf0b89b3a1c4b5508af10a80240220386d4545fcbc688c0e50448635) (bKC 0x2473451454688c0e34c6071a63032ac80a928d9084e9e94f61027102041a641e741e641a13765997a1128671b20bbc800730e79f439490d38155cda59c5602ad22f9ce807bd707d07907503e750687fcbc688c0c428a2a3446071a63038d318194eac688c0e504486e8b451454688c0e34c6071a63032844031cf37e31bf1cdfac3a721098bfc8c6aee719f0012d1825cc7bc666eb17750695135cfee005398bf0b3c42a00900880e1b51519f2f65111c3c233b2282eea57bdad38a73ef69c539f05bc75c84675d45cde9c6181ef023b6c358156cef6c6e0a5ac82726b5349f80a80480881b3682e3ae5e3446062145151a2303495c9288094e7a16fc74e42131b8cf80096879422bcdc9006889c860a717a10a80240220380544c48cbc688c0e5044862f))))) p122) (d 4 (bKC 0x4458820da10a28a8d1181bcaf29524044c1aff84fe2111679e9f37c201fdb3a060062439d8c698658aade3499b0254d5a79d91d558b5416208901d36a262fe5e34460716224310a28a8d1181a4af094eec688c0e50448619) (d 4 (bKC 0x1a28a2a3446071a63038d318194421582b55aa61778eb9089653963338e2b90c27f0001c812af1db41a032a0a4bcf54a72b07b8a7a0a80480881b368262fe5e3446062145151a23037a5e92840958cbb25d70bbc75c84705ef5b2b9785f81907bc036d5b5a0d60522d411a21500901103a7104c4fcbc688c0e50448615) (d 1 (vu 0x7231) (d 1 (d 11 (bKC 0xd145151a23038d3181c698c0ca920474a32051997aadc73826fe17f1129a71964de01afea5ee07fc572835f05bc4b1c675b03c41e12ad5b26b5349fc3542c42240e9d4151bb2f1a230310a28a8d1181a027e947cc688c0e50448615) (bKC 0x14490294e68a28a8d1181c698c0e34c6065210aaa2223cb66764574574574583b651d72119d7516a9c3abb821f704af5f05bc0bc540e82523986b02a834b527cc8b1ebae02a01202206cda0c8eb978d11818851454688c0e34c6071a630329d58d1181ca0890dd168a28a8d1181c698c0e34c606549011d14640a332f559c73805a461d238e95b84fe2129a38c9937806acfbac6495ec22c71912a6ad4b5a9a4fe0d50588224070e28b8d5978d11818851454688c0d013f4a3e634460728224339a28a2a3446071a63038d3181956402a451b20f34de0b30811c40ae20403762cc9e84250c71b23233405aac424f18259c869338a7cd015781f40f207501d32a2e3365e3446062145151a23032025389905bf1d41080c6e32715eb0012d0f29f44f9200d3029c5e842a00900880e015131232e7e947cc688c0e504486d145151a23038d3181c698c0ca2c80548a3641734de0b30811c40ae2040aea0c1f2cc9e84250c71b23233405aac424f18259c869338a5e680abc0fa07903a80e9a5171af2f1a230310a28a8d1181a027e947cc688c0e5044865b)) (d 11 (bKC 0xd145151a23038d3181c698c0ca421554611426f1d72119d751737ac4e624e205bc008ae506bd62c06b02b8e90fb1c285c0540240440e1b41515f2f1a230328a2a3446071a63038d31819480832a8c2284de3ae4233aea2e6f589cc49c40b780115ca0d7ac580d60571d21f63850b80a80480881c3682a2c65e34460613) (bKC 0xa2483ea73451454688c0e34c6071a630329085551845745046a646e746e646a13b651d72119d751053d104ba3e0cf80a60d6877530c2703a4b1e44bcc358156394370e75503cbf01500901103a6d0687ccbc688c0c428a2a344606404a1afc75042031b8c98f6e004b43ca115e6e4803444e430538bd085401201101c02a262465e34c60651012dcbe8c5f472fa317d1c74e42131b8c9ad6e00470fa6871b6a81496b9717babad0e00d11710c14e4bc2150048044070e28b8cd978d1181ca0890df168a28a8d1181c698c0e34c60650920474a33039c05a4c3a4e3a40b7f0bf8894d38cb9ab6581cb2f65b0cf7ff82de201c150e344ab56ce45b37561aa162112070e20b8d5978d11818851454688c0d194b4a4a634460728224339a28a2a3446071a63038d318194410a5514229d16e8a03b628e9c8433a751a2750a99812af6000294ac54069814e5a4173a36c7805401201101c36a2e2f65e3446062145151a23037b5ed2ac804f82ff8d51664f421112bd49cbdac4004b94214713603499c4e2fc116603e81e40ea03c0944c4fcbc688c0e504486d145151a23038d3181c698c0ca20852a8a114e8b74501e51474e4219d3a8d13a854cc0957b00014a562a034c0a72d20b9d1b63c02a00900880e1b51717b2f1a230310a28a8d1181a4af094eec688c0e5044865b))))))))) (bKC 0x68a28a8d1181c698c0e34c606510856383199b85be3a00ae4227441b78024a538ae3f6908f00d019a9fe035786a38da5c056d652e62a01202206cda098bf978d11818851454688c0c809434f8e8015042031b8cf8009688f406e43e54e4803445d4b26210a80240220380544c48cbc90123069fe1056a3c4022d7cdf0801b600d108438032451de38b70255c33c2d505882240740a8989f972a48091834ff082b4fe21116be6f8400db00688421c019228ef1c5b812ae19e16a82c411203a0544c4fcbc688c0e50448615))) (d 6 (d 6 (d 3 (bKC 0x30cd145151a23037e5f92a3446171a230310a28a8d11819012984a82ff8e8304c430bd38cf801b696d541a60511684518423421500480440740a89891972025309505ff1d3908305f7a719f0036d2daa834c0a22d08a30846842a00900880e815131232e51012984a82ff8e8304a431bd38cf801b696d541a60511684518423421500480440740a89891978d1181ca0890e28410623451454688c0d65584a57634460651454688c0e48091836ff080458de38cdf0801b600d108438032451de38b70254d5a719e16a82c411203a0544c4fcbc9012306dfe13f88045af9be10036c01a2108700648a3bc716e04a9ab4e33c2d505882240740a8989f972a48091836ff080458be39cdf0801b600d108438032451de38b70254d5a719e16a82c411203a0544c4fcbc688c0e2844862d) (d 3 (vBE 0xa9f005) (d 3 (d 8 (d 4 (bKC 0x4458820c468a28a8d1181acab094aec688c0ca28a8d1181ab2aa94a8c688c0e2c448617) (d 4 (bKC 0x68a28a8d1181bfafe951a230b8d11818851454688c0c8094c25417fc7418262145ebc67c00db4b6aa0d30288b4228c211a10a802402203a0544c48cb9012984a82ff8e9c841827bd78cf801b696d541a60511684518423421500480440740a8989197288094c25417fc741825214debc67c00db4b6aa0d30288b4228c211a10a802402203a0544c48cbc688c0e50448615) (d 11 (bKC 0x413451454688c0e05421554611427f1d72109d75170638c7af121f2aa3222350abc16f01472b6123e02700d60552e2335a9a4fc0540240440e1c41519b2e54688c2e3446062145151a2303b2013e0dbf320112350c06a8f5271a6b10012e50851c4d80d267138bf045980fa07903a80f0251313f2f64027c1b7e64f42011278d51ea4e34d620025ca10a389b01a4ce2717e08b301f40f207501e04a2627e5cab2013e0dbf3201122d0c46a8f5271a6b10012e50851c4d80d267138bf045980fa07903a80f0251313f2f1a2303941121b451454688c0e01804a8d1185c688c0c428a2a344606404a1b7c740626218469c64e70d60025a12f22daa4d6801a605392f085401201101c02a2624e5c809436f8e9c84062f8d38c9ce1ac004b425e45b549ad0034c0a725e10a80240220380544c49cb94404a1b7c740625218c69c64e70d60025a12f22daa4d6801a605392f085401201101c02a2624e5e34460728224372310121e2d) (bKC 0xa2473451454688c0e19864a8d1185c688c0c428a2a3446070ac2a54688c2e344607282243745a28a2a34460708c2254688c2e3446062145151a2303404a71320bbe3a031310e067c004b43ca7d13e48034c0a515e0f1c908fc42a00900880e1b5131332e8094e264177c74e42031b8cf800968794fa27c90069814a2bc1e39211f885401201101c36a262665ca8d1185c688c0e50448673451454688c0e0d834a8d1185c688c0c428a2a3446070f808f417feb1fba8e61af98a381088c1aef0bbc272caadfd0011d889f45db3fc279cff8087464f63a390596f0ace032d9d4f8264c1d0e04f202036a263d65e1f011e82ffd63f751cc35f3147386bbc2ec084574e5955bfa0023b113e8bb67f84f39ff010e8c9ec74720b2de159c065b3a9f04c983a1c09e40406d44c7acb951a230b8d1181ca0890da28a2a34460704c1254688c2e3446062145151a230320257899184cae26471d0189887033e00294dbf5709996303cfa274ee0069814b07d4ab70e650ea5c42a00900880e1b51518b2e404af13230995c4c8e3a721018dc67c00529b7eae1332c6079f44e9dc00d302960fa956e1cca1d4b885401201101c36a2a3165ca8d1185c688c0e50448659)))) p122) (d 4 (bKC 0x222c410623451454688c0cff0086836f93d00798c51d010e39357940117009d86454525a38f100858c4847212113300958047c03e0d44c58cb9fe010d06df27a394700799e21c726af28022e013b0c8a8a4b471e2010b18908e4242266012b008f807c1a898b19728ff0086836f93d00798a51d110e39357940117009d86454525a38f100858c4847212113300958047c03e0d44c58cbc688c0ca28a8d1181c4b10950ec688c0e2c448617) (d 4 (bKC 0x209a28a2a34460716c5a54688c2e3446062145151a230320250dbe3a0c1310a2f5e324316114158000a52b4501a605390704f4802a00900880f0151312b2e404a1b7c74e420c13debc64862c2282b00014a568a034c0a720e09e9005401201101e02a262565ca20250dbe3a0c1290a6f5e324316114158000a52b4501a605390704f4802a00900880f0151312b2f1a2303941121b451454688c0e298a4a8d1185c688c0c428a2a344606404a63de0bfe3a035e310a0f39e3271bab0002d5689cce801a60539d3085401201101d02a2625e5c8094c7bc17fc74e42035e39e73c64e37560005aad1399d0034c0a73a610a802402203a0544c4bcb94404a63de0bfe3a035e290a4f39e3271bab0002d5689cce801a60539d3085401201101d02a2625e5e34460728224372310121e2d) (d 1 (vu 0x7231) (d 1 (d 11 (bKC 0xd145151a23038c6312a3446171a230310a28a8d1181b22c694c4c688c0e50448615) (bKC 0x51240a539a28a2a34460722c8a54688c2e3446062145151a2303906412a3446171a2303941121ba2d145151a23038f63d2a3446171a230310a28a8d1181a8aa0949ec688c0e50448673451454688c0e398e4a8d1185c688c0c428a2a344606a2a8254688c2e34460728224368a28a8d1181c6b1a951a230b8d11818851454688c0c809436f8e80c4c4381939c558009688f689ca13d63e48034c0a726210a80240220380544c49cb901286df1d39080c6e32738ab0012d11ed139427ac7c90069814e4c421500480440700a898939728809436f8e80c4a4391939c558009688f689ca13d63e48034c0a726210a80240220380544c49cbc688c0e5044865b)) (d 11 (bKC 0xd145151a2303816052a3446171a230310a28a8d1181c4b10950ec688c0e50448615) (bKC 0x51241f539a28a2a34460728ca254688c2e3446062145151a23039364d2a3446171a2303941121be2d145151a23036cd168df80c7bfe8be5804b0d882817744b9ca05dd12e72817744bdd7fa41f1cbf876f018d57a89e7804b0d871576c6e7bc3b9612af6000003c15fe4642ba481cc62fe8480b31cf8057f3711439ba03fe55f5e0fff8e353cd9ee0b4cd9fc00882b11f804fcd56fe03439f24047451940e71c738e39d7e13f880a68e3271af5fe06f1514a2af6100083ed2ac0b62a27dd238c895356955c7cf538e5378891835416208901d3aa2e3ce5ca8d1185c688c0c428a2a344606404a1b7c74062621c0c98f6e004b43ca115e6e4803444e430538bd085401201101c02a262465c809436f8e9c8406371931edc0096879422bcdc9006889c860a717a10a80240220380544c48cb94404a1b7c74062521c8c98f6e004b43ca115e6e4803444e430538bd085401201101c02a262465e34460728224339a28a2a34460724c9254688c2e3446062145151a2303b2013e0bfe35469900891a8715272f6b10012e50851c4d80d267138bf045980fa07903a80f0251313f2f64027c17fc6a8d327a100895ea4e5ed620025ca10a389b01a4ce2717e08b301f40f207501e04a2627e5cab2013e0bfe3546990089168735272f6b10012e50851c4d80d267138bf045980fa07903a80f0251313f2f1a2303941121b451454688c0c4acff819c0afdb9bef2810a9ee8d067c733eb99f1c083e06ae701075a3981e1b4ea3e702153dd1d3c01b3a1e23cab91ebda8005c3e103c8bea63457109a1eafad6c61ec8fb01e5144f5fc57e50cbeb7c3900f89abbe00bb3b38b806dba579e03e7d45cc6cbc10a5514229d16e8a03ca30e9c8413a751a58abf6ee232bd0c9ec0000be0e5f21670cb4941a6054868d73de0150048044070e28b8d1972a3446171a230310a28a8d1181c4b10950ec688c0e5044865b))))))))) (bKC 0x413451450b201520d7f3207d3d0811fba43c11c917f0f6204544224e28e48bf8701a9da49521713f0e45ee71bc81d4074ea898bb978d1181c688c0ca8d1181c688c2c428a28409435f1d015721024a05fc65498bc69b809902fe0116c68816b386b02817f017f2c8cd4f3730901103a7505059cbc688c0e34460654688c0e34461728224368a28a40e3835f1d015721024a07fc7c816f0087a94ea848784729c35064415ca78c240440e0141212b2f1a23038d1181951a23038d1185945142020cdba45f7c2ef1d015721024a07fc7c816f0087a9c8783748bef80e5386a0c882b94f18480881c328262b65e3446071a23032a3446071a230b72310121e2b)) (bKC 0x30209a28a28696add98c18303d2f21b7ae74dfd04de1fd0dd8b98b3401ffbac5ab605fc00000f097893d0de4b542958f461fbb5138d2a22535de2e56c20a1758b56c6a631694237ec33df8dc3d3da1af2732e0107d372d81353bb11c0aeebc688c0e34460654688c0e3446162145148250db8e85065263f10831c669d36b72e0f417e022d01f885154373cfc07e1b81417f02febdac5d2ba150120441c3862830e5e3446071a23032a3446071a230b941121b4514534b1a23038d1181951a23038d1185945142c81b130fd05ff321e25ee57b5086fe411511127217300fd01a33b4a548b8b9a113e83c83a81d388262965e3446071a23032a3446071a230b72310121e104d145149173385f0d71d01407c8424a0772c6fd178318112945dd13dce74e190b5807c34190371678afbc2a048221b364262e65e3446071a23032a344606845cce17c35f1d00506d32101500907fcb1bf45e0c78044a445dc44f739d321902d670d019d1678afba0881b368262ee5c428a289d004ca628930d7e334015a38d700972e7fcfb80d322c8e5241ccef3c011012ef3dd8107d0671be21a1858c7cc5963030f9c50800082773fb6028320df10b900588029c0408144c8fcbc688c0e34460654688c0e34461728224368a28a40e3835f1d005721024a07fc7c816f0087a94ea848784729c350664a788540240440e0141212b2f1a23038d1181951a230340e3835f1d00506d321015009087c7c816f0087a94ea848784729c350664a790440e014121272e51452c81b130fd05df320e2f4208fc1b7904544449c85cc03f4068ced295326844fa0f20ea074120989b978d1181c688c0ca8d1181ac81b130fd05df320e202d47420fa0f21c7904544449c85cc03f4068ced295326848ea074120989b9772310121e57)))))
  h (by decide +kernel)
end C465
namespace C467
def p0:=vL 0x83811a083a80e
def p1:=vOX 0x7f0c7803f089310fa12160ed
def p2:=vO 0x307031a0860307081a
def p3:=vO 0x307031a0861307081a
def p4:=bk2 0x18ac520473502bae8650aa6042ee80617734d56c8a53228ad89e83909a135f48dd6821003316
def p5:=bk2 0x2041b288d867bffe4505e6189783a0840cb01d601fa884bc01ebb14a7f120673b816a411bc10cc39150120f9b316
def p6:=bk2 0x2217288d867bffe4505e6189783a0840cb01d601fa884bc01ebb14a7f120673b816a411bc10cc39150120f9b316
def g : Lean.RArray Formula := (efQ (l (y (b 17 (b 8 (b 4 (b 2 (b 1 jWBD jWKL) jW2J) jWAui) (b 12 (b 10 (b 9 jWW0 jWz) (b 11 jWW1 jWAk)) jWAuj)) (b 26 (b 21 (b 19 (b 18 (l (a jWUb jWuG)) (l (a jWqQ (m 16 jWB)))) (b 20 jWAq jWaE)) (b 23 jWANe jWAuk)) (b 30 (b 28 jWANf jWANg) (b 32 (b 31 jWKJ jWW2) (b 33 (l jWpv) (b 34 (l jWATs) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWD8 jWL3) (m 17200736 jWC)) jWac) (m (-102077604) jWH)) (m 42165442 (v 9))) (m 2077604 jWP)) (m 20919644 (v 8))) (m 4564158 jWD)) (m 114103950 (v 6))) jWAUU) jW7e) (m 15132688 jWk)) jW7f) (m 2962280 jWQ)) (m 784503 jWU)) (m 1571394 jWa))))))))))) (l jWAum) (l (j jWDQ jWAur)) (l (j (j (j (y (efG jWA8 jWPz jWA4 jWIj jWW3 jWHa)) (y (efF jWA8 jWDi jWAI jWW3 jWHa))) (j (y (efF jWA8 jW2O jWA4 (l (a jWSE jWb)) jWHa)) (j (y (efE jWA8 jW2P jWLK jWDh)) (y (efG jWA8 jWANi jWA4 jWIj jWMk jWFQ))))) (j (j (y (b 3 (b 1 jWA8 jWANj) (b 4 jWAI jWqS))) (y (efF jWA8 jW2Q jWA4 jWLN jWKw))) (j (y (efE jWA8 (l jWqT) jWKX jWHa)) (j (y (efE jWA8 (l jWeT) jWW3 jWHa)) (y (efD jWAK jWMk jWFQ))))))) (l (j (y (b 1 jWqU jWAus)) (y (b 1 jW2S jWAut)))) jWDH jWWq jW8 jWBZ (l jW1T) jWAB (l jWuH) (l (j (y (l (a jWQS jWP))) (y (l (a (k 84) jWf))))) (l jW7i) (l (j (y (l (a jWXd jWG))) (y (l (a (k 47) jWT))))) jWAT)
private def bKD:=tree85 d (fun i=>[p1,p2,p0,p3,p4,p5,p6].getD i p1) (fun i=>[(bk2),((fun t=>jD (t%268435456) (t >>> 28))),(vPJ),(vB),(vFK),(vCz),(bk3),(vEq)].getD i (bk2)) vA 4 3 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (bKD 0x6319949fa096ba328aa2090217680c203691d1aca0c52b221ea9151c854c153488c21300ba00642a258f4827ae8ca2a8824085da03080da4746b28314ac887aa451729c854c153488c21300ba00642a258ea530523f407f20711d7819d74328810bba018708f2355b2294c8c3d07213426be91ba9542084070c544e1dc3158a408e6a0675d0ca2042ee80617734d56c8a53228ad89e83909a135f48dd4aa104200662c260ed629090c03f35033ae8651021774030d50266ab645299187a0e42684d7d23752a841080198a8923c1a501dca45c829d74328810bba01871aa355b2294c8c3d07213426be91ba954208400cc54481f26e290b9735c5d0650810bbd00619352d90a519143d03904d04d3e90dd2550410400d054481d8e4dda1f519f905808e042b6199c0ce0167a9ddc002ce3be31ff1ad07fc2efc004ad0818f10d8a2121cbb40fbe84b65cebb81c5e4ab7643fe35a0fc020a5390e1358197032e62aeff1adc0e07cad87402a60317c01fea1837085098b16a3b98ac520af5d0ca2042ee80617728d51aad914a6457faeffe393d07213426be91ba9542084078c584e1caca4fd04f5d194412042ed018406cd635b64a564634a4f4391344d00fe93765550032151147a414d7465104810bb406101b358d6d9295918d28b90f4391344d00fe9376555003215114730421f) (d 3 (bKD 0x331155c3f4f04f8e821012112835369bec2de00f5a8e040c30231f05725b40236babe8bb89d111980b210adbee12498a93c6cc50651c829c741080908941a9b4df616f007ad1060231f05725b40236babe8bb89d11192bb035cf40b210adbee12498a93c6cc50611d4a6421e11a106c097dc91109fe6bf8bbd8a60d69741941546042ef401853f50d4b642946450f40e4134134fa4374d04101e4161487745ac843c23420d812fe4dc521fae6b4ba0ca0aa302177a00c326a5b214a32287a07209a09a7d21ba6820801a0a8903ba3edd0ffec2a6b0fe290ff5dffc60975d0ca154c085dd00c30d854d61c9aa355b2294c8c3d07213426be9882101e3161707e6998a00df86dc04051a64c60971d042054364f9bfe4f8461bb0b7803d6f6e50a20d93e6fd1900a0c3818702d6484764938df5033dd8483870c54721d42807caf836c0410604b1d08415364f9bfebe1186ec2dc03d6984655f81786c9f37e2a6c3e7c3202861c18723e550f1e43c03c24386c8546f1ca1e5bc71e0b7fd200a82507604c3080106e1403118342c3d98121bf4077fc60e7a8b001406d0657b0fc63437c26e0221407e2edf447c0ae3a0840a8833b2ffe4b5d3bcd85bc01ebb1590f16d22ad46402a4d699c48e13bbb909074e98a8d43b92f99be4cee78a2e45e0ffcae7f747b2cc036c0507d4c85083e8626c63ff85fe4003bda01388b510a9098a727d3938fe68cb9dab63efd81cf2d4838992710b51bc81e3c82c440eea1b20bf18ac5209f5d0ca154c085dd00c24d4dcd3574a64515b13d07213426ba73420be0c482d57b41080e98b0b03cb3d8f5e03f0fc6343703f8bb60104f8e82102a6eb16adfc2ee00f53da441af6a0bac5ab7011a3e1a642eb16add1d711900b88e0f7add8483c78c54751d603f485bfe1bf10962032b84f740204c30223ca2b) (bKD 0x3199df095cfee8c15e08fdd8b8023e964c2598206616f209ded009f4748aa97915e07493c51722f4dc9f82f21a1dc7382b4b82fc103020667743def29a7410f346f81988135c1d3862847efdf02dc11fbb170047d2c984b3040cc2de413bda013e8e91552f22bc0e9278a2e45e9b93f05e2c29130301a1dc7382b4b82fc103020667743def29a7410f346f81988135c1d3862847eec53818f7fd160a719e036c0e181a9b4df616f000bb62ea017ab575823942cac0e0c666e910efbd72667389f918682e510856df716a8893fb19202dc0f1c3141f775381d70b7560a719e036c0e181a9b4df616f000bb62ea017ab575823942cac0e0c666e910efbd72667389f918682e510856df716a8893fb19202dc0f1c3141f772108ca7018f7fd160a719e036c0d383bbb7afbc30c137000bb62ea0318ee7ec099ec27b00aaf9d5d4693eebf2be8340ff0b95aa6ee95e83e4077f819202dc101d3141ff7a702bc6780db034e0eeedebef0c304dc002ed475c2dd5910aaadc60ae4f5e193122f9dca23cafa0d03f61469931d0b95fb8ea73e83e4077f819202dc101d3141ff74294cb0d44a6b00a24bed1b43895da41e4669cf00fc11aed43de84ded56401373c141503d4f5fe031e91c8977347785c03895da4097800000301035b5aada5d841b099dfb1000236afce486e2f744a0540f53d7e5dce467807e15833848e4497388e06ea2fe90323f14e028d3263a4cc0c4807eae1bdafa33c06d81b50f5b6b3de35fd4bd82660978005dab0aca51c8f3274bc4504c83ee775537f0b95dc5ee899c2dd535919202dc0f9b31621f7629c314e4fa7899807eae1bdafa33c06d81b50f5b6b3d80fc99825e00176ac2b294726850c9b0917e3cb0624a5e0639e73baa9bf85cad259fd3cc67003bc8c9016e07cd98b113becd168d81d70b754c08b497a7570ded72817fa418005fc3b419dd54dff0f5b6b3d3822d25e825f0000001009f9aad88efb07b4659d9a3a04a9ecdc002adf1c0161cf224588dcc0a1ceeaa6f30e6e80f9e33801dc20b4cd9e0110562301737b3355299100b862c7cd7f1728570ded0c1b5465b6cd168d802573f5fb80efc6920077b4a4102a550bfc04cc91835d4a24dda015c37b40978000002018f02b2b511fbdd8094c5fc93963881882ac921df2102a550bf2414427809e1c4020e0551aeb205ecf48b9b1a460b2483528ba1947c8126c6cc23425e8061c23c06f91cb134e22458e409eaa104220662c280eca47ee8d03059241a945d0ca3e4093636611a12f4030e11e037c8e589a71122c7204f5508211033161407a45ce8d03059241a945d0ca3e4093636611a12f4030e11e037c8e589a71122c7204f55082110331614076110b9443f627bcf2282da83a0840cb01d6d146911b0a212f007a938298ac819cee0501f98ee21ac8a80907cd98b0b639020d9443f627bcf2282da83a0840cb01d6d146911b0a212f007a938298ac819cee0501f98ee21ac8a80907cd98b0b83a14a6148b8c4105763408e93574328f9024d94984684bd00c34e4814967f4f0384a826c291113b1c54ec48b1c80fd2a8aa841088e98b0ce3ca602ed73408ea3d42ff483e017f0ede0fa8251651a19a12f3044a392767668ef0cc19adb1b3bbdd324e1b3c7693d9cdd01fe03f49a22d3367f0882b11f084d98b1043b148486d1a292cfe9f926ae8651f2049b29308d097a0186a811709504d852229d8e2a762458e407e954554208446cc585e1e530176d9a03f51ea17fa41f00bf876f07d4128b28d0cd097982251c93b3b34778660cd6d8d9ddee99270d9e3b49ece6e80ff01fa4d11699b3f8441588f8426cc58821d99aa94ca47ed8d230592415945d0ca3e409362ae11a12f4030e11e237c4aa89451122c7204f5508211033161407a45cd8d230592415945d0ca3e409362ae11a12f4030e11e237c4aa89451122c7204f55082110331614076523f7468182c920aca2e8651f2049b15708d097a018708f11be25544a28891639027aa841088198b0a03d22e7468182c920aca2e8651f2049b15708d097a018708f11be25544a28891639027aa841088198b0a03b110b94407e8b47410819603adb5c0604c2884bc01ea4cabd96e62945533db240ce7702c357be3346c50a164540483e68c58621d020d94407e8b47410819603adb5c0604c2884bc01ea4cabd96e62945533db240ce7702c357be3346c50a164540483e68c58631c912206b131031c0a71d042100828b01fc641de00f5da22a4dbecc787d0a991322a244c702d4960a1c8540484068c50541d04a0a71d042100828b01fc641de00f5da22a4dbecc787d0a991322a244c702d4960a1c8540484068c50531e24440643)))
  h (by decide +kernel)
end C467
namespace C1242
def p0:=bk3 0x52082836e001e7f5ed9050024441081e6033749fb00243584b5efe7479cc904c3810c458d8250320d9b312
def g : Lean.RArray Formula := (efG (l (y (b 13 (b 6 (b 3 (efD jWA3 jWIk jWBu) jWjz) (b 9 (b 7 jWCO (b 8 jWAH jWHH)) (b 11 (b 10 jWr (l jW7j)) (b 12 (l jW7k) jWAC)))) (b 19 (b 16 (b 14 jWY (b 15 jWj (l jWA1q))) (b 17 jWAK (b 18 jWCx jWPu))) (b 22 jWgW (b 24 (b 23 jWYS jWMl) (b 25 (l jW7l) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAV (m (-50661113) jWE)) (m 25358173 (v 8))) (m 38378251 jWC)) (m (-35406658) jWD)) (m (-9647644) (v 6))) (m (-2971593) jWB)) (m 16219711 (v 5))) (m 856917 jWA)) jW6) jW7m) (m 8672181 jWJ)) jW7n) (m 284965 jWG)) (m 443267 jWF)) (m 1425091 jWH)))))))))) (l (j (y jWAUc) jW7o)) (l (j (y jWA1r) (j (y (b 1 jWA1s jWI)) (y (l (a (a jWl3 jWC) jWL)))))) (l (j (j (y (b 1 (l jWJx) (l (a (a (a (a jWCT jWEB) jWCh) jWCs) jWN)))) (y (efD (l (a (a jWgX jWC) jWL)) jWA1r jWIq))) (j (y (b 1 jWA1s (l (a (a (a (a jWGm jWEB) jWCh) jWCs) jWN)))) (j (y (b 1 (l (a (a jWuI jWC) jWL)) jWEz)) (y (b 1 (l (a (a jWuJ jWC) jWL)) jWIq)))))) (l (j jWCk (j (y (l (a (a (a jWEW (v 8)) jWS) jWB))) (j (y (l (a (a (a (k 33) jWX) jWC) jWL))) (y jWg))))) jWBC)
private def bKE:=tree85 d (fun _=>p0) (fun i=>[(bk3),(vN)].getD i (bk3)) vA 3 1 1
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKE 0x4ccc4a214811d1e5a146177000f3faf6c828012220840f3019ba4fd80121ac25af7f3a3ce648261c08622c6c1281906cd9890baf5300f91b011b0650026136643dc3065002688504ac0ea91cb63d85926f0d702c50f50750660387506603d132a05199bdd5f38499b0df85449d384263bbc50890da2209405ca4a10431d09b0205075110855583401824150569d14445464360484c3d78b1145c588a0e2bc40dca4a10431d09b02050751108404c34011550905415a74511142506442048504272006001160040a03be2c41064a82ee9f5703f66a73ef84d8882acd4e7df4c47159f576971a9d31e88c7b5af118f6b5f5f2e1b5caabf377842c488c21c36426333b334a860bbd7381f88504d8882c58cb886c11c978a8a8fd5a3a30edb97d783ff9d31e80bbd99dbde10b12230870e1088b8f6106dc07e45c13767a4a4baa48c14f24243aa41c179449c097025c939449417704dc221042625bd847e8094e3c0fc8b826c0000059e9292ea923053c9090ea90705e5127025c09724e512505dc137088f9098aced6126dc07e45c13767a4a4baa48c14f24243aa41c179449c097025c939449417704dc221042625bca821bf0e1cdc26c4415e94c47165aff3f674a6a01e7a020f5f1c041ebe390ddf1b72b607bfeda1e2d7c2188b1b92230870d9098cee21)
  h (by decide +kernel)
end C1242
namespace C1247
def p0:=vN 0x20080011a0040d
def p1:=vN 0x2008001180040e
def p2:=vN 0x2008001140040e
def p3:=vL 0x8481124826c04
def p4:=bk3 0xb903fe081feb40ff8a17f50c2bd142fc306e48d51ca62432865912e045ae0f0822755fff9cd152111e314
def p5:=bk3 0x67c03f1daef41b82fc0c3b4dae07f32e0bf80000011c9e5419532717810e24ed75a4e8ffe0075adfce0f18894de2b9c0df01be8003cae47071401c1f0b0e4027224ce012de575e121f314
def p6:=bk3 0x3c41fe43464d080fca42fe010503a8458ed0d0021548481502b2742884524a5081314
def p7:=vN 0x2008001160040d
def p8:=bk3 0xb903f4103fad03fc50bf518522755fffb461b153f6cc1017c9354e56246519404cf483ceb34a9111c214
def p9:=vCL 0x1c3ae60a4da1358ed
def p10:=vO 0x30b821e0c48306c819
def p11:=vO 0x30b821e4c48306c819
def p12:=bk3 0x14b80407e920046edbf9c44681de5410e0213f10b6b312229618f0abbef9fc6ab741ec1173e1399757ecb88a44983a910c2111b315
def p13:=bk3 0x2e407f820bfad03fe285fd430af450870c1b92354729890ca1966d873d8e0f580f91cd152111c314
def p14:=bk3 0x14b8040cbb90cf92407ee22340ef2a0870109f885b598a55c656fc88b4355ba0f77310294e19d4d7970662e2ff9910c2111c315
def p15:=bk3 0xd097a44671cb6762f6725602aae2a6043fa427f3047b8c4284996ae1b0387c84ac0a87d5f751ae28bb50dbc07a9e07c52f701978bf1c4a8808d8119c415
def p16:=vG 0xc9047844941d804
def p17:=bk3 0x639f72717e38873eb5f8a17fd40c28f447825c906a839431206503290dc0134307a9779262cd0548111c514
def p18:=bk3 0x2e407e2fc03f10e03fd681ff142fea1857a2f050c72c91aa394c48650cb0b2813d2cd1521103314
def p19:=bk3 0xf6837ff5721a71964210190112d2906bc041ff004144b48c6a90b384ab8c4880258bf80be88945081414
def p20:=bk3 0x7bc1bff101f8e82fc868c9a101f9485fc020a446a8ec352021548481502b05982884524a5081315
def p21:=vZJ 0x7fc0fe02fe10784b200c00733
def p22:=bk3 0xf101f8e82fc868c9a101f9485fc020ac458ed0d0021548481502b05982884524a5081314
def p23:=bk3 0x3ac07fa5a0247eb2481f68e21844681be5412e0213f10b6b314474445a1aadd07a03f21e5225101315
def p24:=vZ 0x33408e081720b204b80a803
def p25:=viM 0x889ff7fdf1d858f0147a8c0e3
def p26:=vEC 0x3ffb83c02ff420fb3f1202260000133
def p27:=jD 525959 0x21b41c4b4bc0040549
def p28:=bk3 0x8ebaedae17f808d374bb709fe1b93349ffb7eb8a9291f011100d9692d025ffa13fc8238c63842006f3d789c40051b8d33a8d110086e4cd2701da700c2a697de00020f886bc49a852a5415
def p29:=vG 0xca0470449406c03
def p30:=vSM 0x8d3c278be00601d09442603
def p31:=jD 1053962 0x2c1ff971fff34805af878605244
def p32:=vEC 0x3ffb04402ff420fb3f1202260000133
def p33:=vW 0xca8479470417404803
def p34:=bk3 0xca28735ff01f80567276382fe06be900833e8b301fcc85fc82d30c509b5047868bff09a04c8ae800d2b9087001a57210f0041c7b9cc09304136a5122314
def p35:=vF 0xca0449406c03
def g : Lean.RArray Formula := (b 10 (b 5 (efF (l (y (b 16 (b 8 jWA1t (b 12 (b 10 (b 9 jWKc jWOw) (b 11 jWq jWGs)) (b 14 (b 13 jWAg jWD6) jWAPI))) (b 24 (b 20 (b 18 (b 17 jWY jWl) (b 19 jWAK jWGB)) (b 22 (b 21 jWRI jWRJ) (b 23 jWPM jWRK))) (b 28 (b 26 (b 25 jWRL jWLQ) (b 27 jWMR jWae)) (b 30 (b 29 jWXM jWGW) (b 31 jWCo (b 32 jWJp (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-50661113) jWH)) (m 25358173 jWA)) (m 38378251 jWB)) (m (-35406658) jWF)) (m (-9647644) (v 8))) (m (-2971593) jWJ)) (m 16219711 (v 7))) (m 856917 jWD)) jW6) jW7m) (m 8672181 jWa)) jW7n) (m 284965 jWP)) (m 443267 jWQ)) (m 1425091 jWU))))))))))) (l (j jWBa (y (l (a (a (a (a (a (a jWWY jWOq) jWCF) jWJj) jWLC) jWSR) jWV))))) jWSw (l jWAUd) (l jWA1w)) (b 7 (b 6 (l (j jWCp (y jWKX))) (l (j jWA1x jWA1y))) (b 8 jWgS jWAUg))) (b 15 (b 12 (b 11 (l jW7s) jWu) (b 13 jWbs (b 14 jWAB jWBZ))) (b 18 (b 16 (l jWA1z) (b 17 jW8 jWAX)) (b 19 (l jWAUh) (b 20 jWRc (l jWA10))))))
private def bKF:=tree85 d (fun i=>[p7,p1,p2,p8,p4,p9,p0,p10,p11,p12,p13,p14,p15,p5,p16,p3,p17,p18,p19,p20,p21,p6,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35].getD i p7) (fun i=>[(vBV),(bk3),(vK0),(vLE),(vF),(vFG),(vL),(vIo),(vAp),(vZJ),(vDL)].getD i (vBV)) vA 5 6 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (bKF 0x20820c30c3234c5871a22c38d3161991a62c38d316198618810fa4ec5e7d1819e643ae416906255562d2cb312aab164d56f055947e203c64e426a5d0234046a53b711df2826d49d3a626320f8d1165c688b2cc8f3f40c02922020d607450543c68824c545483922861109050148a18342414062c412629) (d 4 (bKF 0x41861864698b0e3445871a62c33108250326840be521df008281d422c75aa90d0028240a81593a14422b3604c4c3f1f1a22cb30c323445971a22cb8d116598915e20ff216520940c9a10df804140ea1163b434008552120540ac9d0a2115a102628210f05198d10499861864698b0e3445871a62c331091903f949a10df804140ea1163ad54868014120540ac9d0a21149293604c4c3f1e84d081bca439e010503a8458eb5521a0050481502b2742884524a0641b026261f8f30c323445971a22cb8d11659897fc27ec1d70c06292204e80768325c663441262d) (d 4 (bKF 0x1861864698b0e344586820d2884fe3b84204a3438521d78020a62263a6aa21a00241202a02a82cc28a43206c0a0988a3de705982ff1dc210251a1c290ebc010531131d35510d0012090150155510452190360504c451f5f34636fda17f88e108128a76f2d3e14875e00829889889a043fa5886800904b88d02290c81b34824288f48fb4e0e2900e0d00827850597bb84204a3438521d78020a62263a6aa21a00241202a02a82cc0a208a43206c0a098843da28869c84129a103394875c020a07508b1d6aa43400a0902a0564e9454320d813131087b091e20a72104a6840ce521d7008281d422c76868010aa4240a81593a14422a19084098a08a3d6513a66dc77af9a31bdcd19d2d5387bc210250102d290ebc01050ed2114f940d001147ab1bac02495f34637411a31904471050631e931110810806062757cd18ddd140ff346796a9c3de108128081694875e0082876908a7ca068008c7ab1bac025c468c64111b41315c793c0bfc895e991d60013282a7cc42464d0819ca412873c020a07508b1d6aa43400a0902a0564e85108acd813130fc7c688b2cc30c8d1165c688b2e34459662457883fc86148253421bf008281d422c76868010aa4240a81593a14422a19084098a0843c14663441262b) (d 4 (d 2 (d 2 (d 1 (vA 0x224440) (d 7 (bKF 0x2084090c56a41bf7203e2fc03e21c07f5a07f8a17ea30a8a100be0c31c8d33aa72b12328ca02659413d59a54888190a8ac3c1424c30c32344587ed06ffeae434e32cc420225c520c78083fe0082896918d5216709571891004b17f017d11280c821028282a0f8d1161991a22c38d1161986191a22c38d1161c688b0cc198d104990a43145cb96f388701ff5a07fe2b8a104fea0c2a08516090c71ea8728c4832832a165013d16685482206828288f050930c30c8d11619eae434e32cc420225c52087c3dc40ddc041ff00414c66607be2354859ca244012c5fc05f444a032084da098ae3e34458664688b0e34458661864688b0e3445871a22c33066344127024314d4837f7207f4103fd681ff142fea185113aafff81428362a7ed8c1834c754729890ca1961e903ce59a2a4223862a2e0f050930c30c8d1161f1c1bf913398b73880ef74a831fd20ff882da342a14179828eab960c357da588e6da08e67cc65b407ac7c405ac5220c2088e20a0ce3e34458664688b0e34458661864688b0e3445871a22c330663441263a51) (bKF 0x243145c81fcaacbc9f03fd681ff1407e28413f50c2c10a25bc3076a8e531219432c3ee07d423268bdf39a2a422386282d0f050930c30c8d1161901d0619ffb3880779d2b02ae3f483ff1000a40033303df84c980010a94acb08bd04c58a0203a0c3301e9805f517cce02d6148818408d1a898e23e34458664688b0e34458661864688b0e3445871a22c3306634412619))) (vA 0x224410)) (d 2 (d 7 (bKF 0x20824314520a126186191a22c366549089ff6b3c9d0bc7f5970ef877993070734077094cd41c0fe7f4090827e000002b93f667e4b2836b4737c7312fc372472c2d7cc63701f9c9205fa92dc170fc01e129c3152307c688b0cc8d1161c688b0cc30c8d1161c688b0e34458660cc68824d218a29050930c30c8d1161b32c4840ffb59e4e85e3facb877c3bcc983839a03b84a66a0e07f3fa048413f0000015c9fb33f25941b5a39be39897e1b9239616be631b80fce4902fd496e0b87e00f094e18a9183e34458664688b0e34458661864688b0e3445871a22c3306634412690c50682849861864688b0c9634458664688b0e34458661864688b0e3445871a22c330663441264d) (bKF 0x208243146a0a126186191a22c3318d1161991a22c38d1161986191a22c38d1161c688b0cc198d1049a431467c03f27605f818769b5c0fe65c17f0000002393ca64bf97547221c49dad84b74adc00eb5bf9c1e31129bc57381be037d000795c8e0e280383e161c804e4499c025bcaebc243e628480f050930c30c8d11618a560174977108de9503fc5e800427f105b4cc44452c31e0cea6bc76352dd03d6bb5b66385e3466fc14fc104e3220c2088da0a8cc3e34458664688b0e34458661864688b0e3445871a22c3306634412690c50882849861864688b0cb634458664688b0e34458661864688b0e3445871a22c330663441264d)) (d 2 (d 7 (bKF 0x1041648629041424c30c323445867580ff4b4048fd64903ed9c44681de5410e0213f10b6b314474445a1aadd07a03f21e522184220262a290f8d1161991a22c38d1161986191a22c38d1161c688b0cc198d10499eac90c52082849861864688b0ceb01fe970081fac9207db3888d03bca821c0427e216d66288e888b4355ba0f407e43ca443084404c54521f1a22c3323445871a22c330c323445871a22c38d116198331a20933d59218a6380ff7207f10e03fd681ff142fea18502fcb45e0dc91aa394c48650cb36fac31f1ea5de49acd152111c31415c782849861864688b0c9634458664688b0e34458661864688b0e3445871a22c330663441267253) (d 8 (bKF 0x90c50882849861864688b0cb634458664688b0e34458661864688b0e3445871a22c3306634412619) (bKF 0x41218a35050930c30c8d116198c688b0cc8d1161c688b0cc30c8d1161c688b0e34458660cc68824dc4862bee09fdc81fcaacbc9f03fd681ff142fea18582144b7860d1421aa394c48650cb4fa8464d17be7345484470c50591e0a126186191a22c326aac46e13fd2b00ba4bb8846f4a821e0213f882da662232ee43305f2749180bd29a96e81ebcddc3cbc0c68644184111b4151907c688b0cc8d1161c688b0cc30c8d1161c688b0e34458660cc68824d218a35050930c30c8d1161a6351eae13fd2b00818d324bb8846f4a821e0213f882da6622662e2ff0124765f821cc0b7d4d4b740f5da1e232e5220c2088da0a8d03e34458664688b0e34458661864688b0e3445871a22c330663441264d))) (d 7 (bKF 0x82090c52282849861864688b0deaffbc420225c5207f80851e008298888d500cb1ab07ea7c8348488025b3bec8f60b4bea732250190426d04c581f1a22c3323445871a22c330c323445871a22c38d116198331a209348629141424c30c32344586f5721a71966210112e2903fc0428f00414c4446a930b57afe41a4244012d313030b090c25f191280c821368262c8f8d1161991a22c38d1161986191a22c38d1161c688b0cc198d1049a4315720ff5a07f8a17ea30a01fa308718202f926a9cac48ca32d82ed873d8e1eb03e4e69522238428268f050930c30c8d11619eae64dc420225c5207f80851e008298891c40fcae22715ef788bbe795e41a4244012d9268d1581697d4e644a032084e2098c63e34458664688b0e34458661864688b0e3445871a22c330663441264d) (bKF 0x243157207f185337b703fd681ff176a851d430af4512ff88718c1b92794c482aa777bb0554eef7682572bb3cf0e721b790d6b034f39a2a4223c628388f050930c30c8d1161bd40fefd7b92f10811203b9481fc0428e0105622658a7038805051623fef0fd0d424402618f72779d57f09c12819084c9898c63e34458664688b0e34458661864688b0e3445871a22c3306634412619))))) (d 2 (d 2 (d 1 (vA 0x224440) (d 7 (d 8 (bKF 0x10243143de0dff883fc868c9a101f9485fc020a07408d51d86a4042a90902a0564e85108a494a10262a260f050930c30ce3837f2267316c7106101ded9506bfa41ff105b46854282f3051d572c186afb4b11cdb411ccf98cb680f58f880b58a44511c41419c7c688b0e34459664688b2e34459661864688b2e3445971a22cb30663441263a1b) (bKF 0x42048629341424c30c31263445871a22cb323445971a22cb30c323445971a22cb8d116598331a20932181218a4d050930c30c498d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e34459660cc68824e248628e9f55b1c3ffe20ff21a3268407e5217f0082b11a03a877008552120540ac1660a21149294270c504f1e0a1261861902dfa64c3ffea07f1c40fcaf0840c811203794835c041fe010565a40521a185b09c57bde4d7cd371d1220138e8304ab82d205c66894a13a626390f8d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e34459660cc68824d1810b8224106c0d6e51)) (bKF 0x125130c30c15450e69ffd2b4152001553bbdddb8b201e3f1e23cfaa0ffd40c2905680008fedcd18001ec9c9230000d55ff4e200713dc1fca02a8a1cd38224c0277ef6db800329e1f271668522451324c7c688b0e34459664688b2e34459661864688b2e3445971a22cb306634412615))) (vA 0x224410)) (d 2 (d 7 (bKF 0x41048629641424c30c3165d5c3ae7ae07fa5a024c0b24d710c22340df2a08f456e2cbc0084fc42dacc608b12c646ab741e80fff428fff522511c3151807c688b0e34459664688b2e34459661864688b2e3445971a22cb306634412690c52c8284986186342dd21e279aafc5ec170eb9eb84ac08d815501bca9811e5d42e398e909f9847b98854229618fcb2836b4686b945da86de07a807fcac791da2a228ce18a8f63e3445871a22cb323445971a22cb30c323445971a22cb8d116598331a209348629541424c30c31a9b8fa4b83fe970080fd2422c710c22340df2a0970109f885b598a3c3acafc88b4355ba0f6000a352e665f6ba7722511c31518c7c83412a18f88ff42db817ff804004e8d241f24d710c22340df2a0970109f885b598c00ad727279017bc7857a3540342db81707a806825431ec02ea171ce00ad2691cea44a34662c468f5a79794a0c0384a82502030597c688b0e34459664688b2e34459661864688b2e3445971a22cb306634412653) (bKF 0x1041a7559c854a0647d79b24047941c0c49105dc040563b4eab24a2618618e1008798384ff4ac02e92ae20c211bb2a08f8cbb90ce00213f882da6624604222c86a5ba07af0194fff826471cce322288e20a8ca3e8716d8d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e34459660cc68824f7c98d43a100a7e934cccac22f)) (d 2 (d 7 (bKF 0x820b24315120a12618618bb1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc198d10499eac90c54482849861861d603fd2e0103f59240fb4710c22340df2a0970109f885b598a23a222d0d56e83d01f90f291288098a8a43e3445871a22cb323445971a22cb30c323445971a22cb8d116598331a20933d59218a55050930c30c1e1d657f03fd2e0101fa488adc597c710c22340df2a0970109f885b4181231822d0d56e83dc84720bf046341d7522511b3151907c688b0e34459664688b2e34459661864688b2e3445971a22cb30663441267253) (bKF 0x1041a8d59c854a0647d795da438aff00028c4042bb51ab247fffc0fe02fe10784b20100a660d4f30c30c709aab11b84ff4ac02e92ae20c211bb2a0978084fe20b699888cbb90cc17c9d24602f4a6a5ba07af3770f2f031a1911446d054641f438b6c688b0e34459664688b2e34459661864688b2e3445971a22cb30663441267a934cccac22f)) (bKF 0x1218a55050930c30c44c0a7710c207780df2a08fe90a3885b59893260854a565917a29bc77fba3545b40f77bebc6be1697d4e7522511c31317c7c688b0e34459664688b2e34459661864688b2e3445971a22cb306634412619))))))))
  h (by decide +kernel)
end C1247
namespace C1252
def p0:=vN 0x2007001180040d
def p1:=vB7 0x800f0801c0020e0040e
def p2:=bk3 0x21032087146c5206e830e020523a04412ba10aa43400d0902a056ce85108a0d81314
def p3:=bk3 0x21037407f146a5206431e020523a04412ba10aa43400d0902a056ce85108a0d81314
def p4:=bk3 0x4087d045407f16ab3219720081169226c1645a910642644e426d5d01f8a501260820e02313
def p5:=vN 0x2007001140040c
def p6:=bk3 0x1021f410f63a640af061c817a5a52c8b59c24e426d5d05a0b63c9750820e02313
def p7:=bk3 0x10205780ff636643e863c817a5a52c8b59c24e426d5d05a0b63c9750820e02313
def p8:=bk3 0x1021f40af01fec6cc865c817a5a52c8b59c24e426d5d05a0b63c9750820e02313
def p9:=vN 0x20070011a0040c
def p10:=bk3 0x1026c40ff636645a87d0c3902f4b4a59bc24e426d5d05a0b63c9750820e02313
def g : Lean.RArray Formula := (efJ (l (y (b 16 (b 8 (b 4 jW61 (b 6 (b 5 jWi jWBG) (b 7 jWX6 jWSy))) (b 12 (b 10 (b 9 jW4 jWCy) (b 11 jWAI (l jWl4))) (b 14 jWAUi jWAUj))) (b 24 (b 20 (b 18 (b 17 jWj jWh) (b 19 (l jWl5) jWAK)) (b 22 (b 21 jWLf jWLb) (b 23 jWLc jWDl))) (b 28 (b 26 (b 25 jWbu jWC9) (b 27 jWEm jWJX)) (b 30 (b 29 jWDU jWFb) (b 31 jWJ6 (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 (m (-50661113) jWG)) (m 25358173 (v 9))) (m 38378251 jWE)) (m (-35406658) jWB)) (m (-9647644) (v 7))) (m (-2971593) jWF)) (m 16219711 (v 6))) (m 856917 jWD)) jWBw) jW7m) (m 8672181 jWQ)) jW7n) (m 284965 jWH)) (m 443267 jWJ)) (m 1425091 jWP)))))))))) (l jWuL) (l jWl6) (l jW7t) jWIN jWAUn jWA16 jW9 jWAa)
private def bKG:=tree85 d (fun i=>[p2,p3,p4,p5,p0,p1,p6,p7,p8,p9,p10].getD i p2) (fun i=>[(bk3),(vB2),(vB3),(vCg)].getD i (bk3)) vA 4 4 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (bKG 0xc63318c45500d8023fc640a82958f318065c0000190082bdf42498a7134649b83d9e141ae8598940ddc25e0d5d7de2010ccdae150bbeda87e8ac7fb214d6cf720c6ad73f40d2e568750ea9e3c9c7039cfd4a2d5f2aa9296e21237407f146a5246430e001520a47408825620c15486801a1203f9d0a21141b02626229d0248a80fe2d5664be861c802045a489b05916a441909913909b57407e29404982083808c4c4a3b184206e80fe28d4a48c861c040a4740882574215486801a120540ad9d0a21141b02628221c8a42680c1c07ee203f196b1e781fe5428e226d2cb58f3f06224430813ea37db04e5d8f8351d34f40810102b6b1693715773f8f042c0e1b3141bcf1a23038d1121c68826d8c6104f123811ff5ee4894512a238c4a4f1a061c00000b80c177ae792e67abcf27d7b922e0ca9938bc0685b77064a1d1e69129dabe11cf8fb1c75b9f0e782739feea319f63de03fe8851a611c9e1f8e06e6894fc14af213030b4f03f8a35290cb800548291d0220940ca1060aa43400d0901fce85108a0d97313120e4b182a932781716a5991ff3fa70c3c8010216911360590b507d010643904d55d714a01260410385904c4c3c688c0e344136c6310208f16ab321f4115061c802045a489b05916a441909913909b57407e29404982083808c4c4a3a043e821c5aacc922a0c3900408b491360b22d48832132272136ae80fc52809304107011898947258c148a155c85c51986422860adca428f00054414474044094c418834005425e741441140d96413120f1a23038d1121c68826cc66318424640fe28d8a40dd061c040a4740882574215486801a120540ad9d0a21141b02628221c1058c211030b4f03f8a36290c7800548291d0220940ca1060aa43400d0901fce85108a0d97313120e45264f02e2d4f78276f321479002042d2226c0b216a0fa020c87209aabae294024c082070920989678d1181c68890e344136451c5c65ac79ef09a03077950a3c426d165ac79f81884883080ac6156d0d43a54f40b46816605a340b3101a1f2f9d781bedc2aee7f1e042c070da0a0ea78c1141c50890e28413645) (d 3 (bKG 0x18cc6304097d03fd8e9902bc187205e9694b22d67093909b5741682d8f25d42083808c4c413b2cb18204721b66981fec74c863c817a5a52c8b50faf849c84daba0b416c792ea1041c34626229c8a385e05ec5cc19e6428f202f45a49642d41f54e41355740b40b51e45d41040e0241310cf1a23038d1121c68826c827415f239e3ff05f2101f0088426781f9480f8c8418000673f3ed00f5df8b805a027f344425017005aaf9181a00801f239e3403e473c704c8a804d319fc03c1deabb8e9f3e428441d154d72aeb56d5ff03f8101fb103f9901f30608320bd5a6592d47d0173913612a9742d0b404de5751044080850523a26c50890e28413621) (bKG 0x18cc6308274144640bf0203e198c73781fcc80fbe841905ea63c3cab25a80d9c89a09522552e85a168831325786759c032aea13842a2f1ee67abcfff6064037ab199dc0049eb09c0ff9977d083c80bd3790590b563904d06916917905d02d02d04120046e9f772027bbfc9b14489058703ab90c931ff80bd699a08665c07f8a03f52106a004a0ff2b8f242da203f926a80780c86498ec4802201d6b802201d6b83e504aab33870c570e57ea0404283c9d495481286db9b92f01fe0512a23eecbbb78ae1078000002f81283fcaf8a031201000d0b6ef8064a1d1fa9bb002739fefa98cfb1ef8088075af8088075afa24df852f8f19b4f4f81b9a253f81f3c8264e9e0649436dcdec40ff997d4fee67083c80bd1692590b507d53904d55d02d02d4791750410386904c4e38ad19a2a415f8a04f69cd499c28ea190f14eac42ad164a0ff2bbc91ab6250f90f923af023da3c2274e1888aa7a69630408b103fd8d9916a1f430e40bd2d2966f093909b5741682d8f25d42083808c4c403914e80a3205f8101f0cc639bc0fe6407df420c82f531e1e5592d406ce44d04a912a9742d0b403d0794583ace01957104427085460391902fc080fd881fcc80f983041905ea63d2c96a3e80b9c89a09522552e85a16809bcaea20884110a8a275658d1181c68890e344136c63209e24600d0b6ec0c943a380fe524726e68512a2312923937218700000161283fcac24df85281733d5e74654c9c5eb7d3d47f3d6e7c39c09ce7fb5c67d8f6088075ac1100eb586e6894f57ac5b1f649df8813c86d9a607fb1b32197205e9694b22d43ebe1272136ae82d05b1e4ba841070d18988a7858c75cacbbb78aff81fe0407f636648030e62a2c30e40bd2d29645a87da7213570a5d05a0b63c97508211a331414ce8cb1a209b6318204be81fec6cc915e0c3902f4b4a5916b3849c84daba0b416c792ea1041c04626209c4087d043d8d9922bc187205e9694b22d67093909b5741682d8f25d42083808c4c413c2c63a451c2f02f62cfa19b126cef321479017a2d24b216ac7209aaba05a05a8f22ea082070d20988e78d1181c68890e34413641)))
  h (by decide +kernel)
end C1252
namespace C1257
def p0:=vG 0x8a046841d40c404
def p1:=vGl 0x146503b8a5f92a8095503
def g : Lean.RArray Formula := (b 10 (b 5 (b 2 (b 1 (l (y (b 20 (b 10 (b 5 jWA17 jWA18) (b 15 (b 12 (b 11 (l jWA19) jWGZ) (b 13 jWga (b 14 jWgb jWAC))) jWA2A)) (b 30 (b 25 jWA2C jWAUp) (b 35 jWAUq (b 37 jWAUr (b 38 jWYW (b 39 jWYX (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWED (m (-50661113) jWU)) (m 25358173 jWB)) (m 38378251 jWJ)) (m (-35406658) jWQ)) (m (-63695879) jWD)) (m (-2971593) jWa)) (m 16219711 jWC)) (m 856917 jWG)) jW6) jW7m) (m 8672181 jWAy)) jW7n) (m 284965 jWk)) (m 443267 jW7)) (m 1425091 jWAU))))))))))) (l jWuM)) jWAUt) (b 7 (b 6 (l jWA2F) (l jWA2H)) (b 8 (l jWA2J) (b 9 jWgd (l jW72))))) (b 15 (b 12 (b 11 (l jWAU0) (l jWAU1)) (b 13 jWD1 (b 14 jWfH jWAR))) (b 17 (b 16 jWAF jWYN) (b 18 (l jW73) (b 19 (l jW74) jWLP)))))
private def bKH:=tree85 d (fun i=>[p1,p0].getD i p1) (fun i=>[(bk3),(vu),(vOD),(vAb),(vD),(vIF),(vBK),(vJA),(s 16 7),(vFG),(vAk),(vGm),(vB)].getD i (bk3)) vA 5 1 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (d 5 (bKH 0x186191a230b8d1185991a230b8d11819864688c0e34460664201204a0320c1385468521e78010e317760d7c48be8233b241a002e000fd66699df726031480a06cd2088aa1c420940c8609c2a38521e700438c5dd86be245f82204fd941a00484d0007eb3699df726062a0283668c44540e0f) (bKH 0x61864688c0e34460664688c0e34461661908048905294875e002f7f3a3980888c0f306c800886d0d7f83791870485bdbf89280c80281b34824280720859861439243f1875560080511014117e9200a909ab1b8a371a67e012553313b14b394b414b681b2e73be2caa3a04fa8087463bf29218780000013e06f9e7d5d822d20fd5e8546a824fb8277668762a582865f9621af36be4295a288fb9491334dcca464015bdb8f8029ee177e04d5773af8204083065079a2ce36790d8c28098417a7b1f4a4eff043812ad6f042b91af50e04ab58c8671abb5ad12b25c594d0c3d4035707806ba3230459251353cfaa81cb342a42140e9d4172103a4817f850498eb80ea984e9c4ea04e9ca495f42384f1366526e4313e47f830f000005bc0e080d890df9cad84d788d288e9a8d688640252f0c0e0d27c0de8109c4181fc38c31d221e57a85b17b00832ae7ec622b62fc188ad8be0af92b095529534f4ba153b246147980b0dc61382469feee8215308d0d6f90d710f5524f2a05e4544046c03dc074e20b1121e2841c71420b3396e1d480726927a7726927b015b83d09e77668740b7ceecd0e984c1baa428dd8f036a0bd6252905b8752061e000001a0278f59fb032b8ce974ec5d6cd49cf6d783944ac7731939e49f29f1ec20fc4968e8f464079c00a01d59dd306c473b880be6ffa2336784bb0a902288382ee3940b78e506cacb7cea47c2364a4b53fa187c819e13eb3814520e1494310d110ed52071135011100e301e3882c390750e4903ff77855f8272c503d7d8803c626c9b08f388f388f408f38c38ccb7532a1282533a91620c3dc060a0df1e0b7bdd63d0ae9c15cae2f893f113109937d30b02e6aa51177c6466c064405c4078ea0c1101c82b5c93ed925d24102853d6ec2a347bd40a14f58d3d9596d5c463565640430f103b54c645588d453082f4e07b5d96408f29106106d0386d05c720e9205fe041263ae03aa613a713a813a729257d08e13c4d9949b90c4f91fe0c3c000016f03820362437e72b6135e234a23a6a35a2190094bc3038349f037a042710607f0e1052622034d013770f27318500044f7e79856902b55ad0959171529b78fdd6f0f850335342a7c8284918208d30e2549bb8799c24350e4bc19a0a904280f1d5161dc3888101e028129ce588036efb3db08f408f02de23c02b707a1d4ca84a094cea458830f70182837c7830a8d1ef42ba927e2262133cc544605cd54769932c8cd80c880b880f1d4161f83fe80cd9e12ec2a408a20e0bb8e502de3941b2b2df3a91f08d9292d4fe861f206784face05148385250c434443b5481c44d40444038c078e20b0e41d449028d40ee297e145404c317054fef2452037cdd25268aed6719e2bb59c678aed6718181fa8367eb6c07fb45c6abca1561f2421a8397dd9520de48a4061e0000021037188a19d48f81dd86e4e7957f01953bbdbc1195de46e54d8ed53b28c98f04a5d6dced560dd41d36b2049eb74808e8fe96020dec45d81a85d0879a427b24ba4c2482bee231ab2b202187880089efcf09cf2aff95c51609c4c60c4c05be02ac46a47b4d55ff5729106106d0386d0586c0e70815ae4e4ec930920b7a48119843beae231ab2b202187880148021d926105e9e46322ac46a47a8ad72611ace34b06e5220c20da070e20b0dc1dfa02b5cadfd854a054816f1520279c476ea47c2364a4b53fa187c8089f9853c0a2859e62a2390e1494310d110ed56cca8887226a022201c603c75058780ec30202f509212fb88c6acac80861e200ad00eb86c9e615311ab80e3bf6b70934114780ab15122194647b4ac10a3b94883083681c3882835073858804747de1b88f03fe57ca6542504a67522c4187b80e1f212bc0c124947a15d493f1131095b017356c69a9732336032202e203c750506d0e1052622039a01aabfe9dcc281ff15a5ad12b25c594d05fea5d6383831ea0bc78d16f4d1854d8b05e030459251349bb8799cb342a42140e9d4141a83bcca0083c812c4a27dd2425f7118d5959010c3c4015a03ae1b2790a988d5c4c624d0451e02ac46a47b5582147729106106d0386d050620e4230e2e49b52991e60c3c00404392fa88cec8008868a401bccc02647f991b60881b79f0379783389280c80281b368242f87222c4136208444494a66e0c9d5e07f80841e00049ffa5c1a045dbe5fa433303df730086b386ca84c22fa703c685cbf4e44a03200a06cda090ce1e2c448664688c0e34460653)) (d 5 (bKH 0x186191a23038d1181991a230321082806ca439c03cfebdb9d6e2c3e0144408cec98bb9b200a1b04813b5fe0df0c3a25064050d9921214839864698c0e34c60664688c0e3446060f) (bKH 0x28c30c8aa01b18647e7e04f00ac798c61cf00000032e3c939e510ac3f57e698335a9c3c935600099c337940a076c0ed808eed89e0f98bf520d11c806ee12f601abafbc707441020313230388404919ac521cf01101311463b6506801023fca0c6e50dc408c2f068940c805070e18888e1cc6188820a61f23272104a466b14873c05dac4518ed941a00484815e3eb9fe3018dca1ba1900a0e1c3111243e6822120e8139dc6878817f21de4e1ef87b2edfdfe42cf0365ce760015bdb8c1248ff09b8087463b083c73818f418a8d5049a89f1a960a197241a0fd114ad14464c3d976fdd058c14f70bb81355dceb03a75050960f501079c8412919ac52107ed0638184518ed941a00484ef96314c640283604c443f0ef328020f71a186907881ff422725e713e0b3eb43342be264177c50e7d4241e3d1713e11822c90d5189229a73b23a908503c71050580ef6882fca6816e2216f7112258c3ddabe950e7888b1998e1142ac8d47493d02bcc0fc64b0f457f48d3086d074e9898b61d1f1f18bd60ad59191812bf1420e38a1059dcd0cd8de0bfbb0010af81dc44599d9e16f1b2e73b0056f6e316bc26fabe087463b073c000004d8546a824e8a0dff272622ccecd0a582865e9886bcdae04160a8c695a288c3c648b703c648b71127a8ada203f29ee17701355dceb82dabc4105262203720687880ff422725e713e0b3eb43342be264177c50e7d4241e3d1713e11822c90d5189229a73b23a908503c71050580f701e65873c9718c9ef26074e1de4f5ab0f859f21012807506603394841fedc006112900a21d60187b2edc5b220d00084254efb27db8c6400a03871450780e3c4bc00e6d5e7fcd80d9739d8002b7b71826322fd58c043a31dc039cc2032a354126161ecbb7e109f074b050cb8483407e8252b45119482c1853dc2ee026abb9d601d38c26450779940107b8d3c7cb8aaaf19ee2141a7908128011e92d6e521cf805da6233b241a002212462f1f5cff198c80281c388242987a1dc3cd888a5000000368605a7d08248c09ca8606828421840101d0c1b0723a020f39082523358a420fda0c703035fe0dcfc831db2adff178e00484815c6298c80506cd9888981de650041ee3430c60b4ab3bf9914cfdc4f82cf2102503a83301b94821e27c147805da6233b241a0022124f32299f7e9541a598c80281b3682631878a1071c5082ce90101ffb42ce420948cd6290e7813b488a31db283400909df2c6298c80506c09890841e3446066191a23038d1181991a63038d3181986191a23038d1181991a23032101f29082838c03cfebdb9d6e2c3e0144408cec98bb9b200a1b04813b5fe0df0c3a25064050d9921214839864698c0e34c60664688c0e34460659)))
  h (by decide +kernel)
end C1257
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uC2L {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:psiSpec.low*H+psiSpec.penalty*min 0 (4*(k-r+w))≤yW) (mjet:ujE.low*H≤yJ):
 0≤Line53.price ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+(1571394)*yW+(0)*yJ:=by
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
 let aux0:=min 0 (4*(k-r+w))
 let aux1:=max (T-2) 0
 exact ubX.IP.C175.test (tYrH G L T a aux0 aux1 b c e i k p r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrR h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrS h,⟨hrK h,hrA h⟩⟩,⟨⟨hrO h,hrP h⟩,⟨hrH h,hrM h⟩⟩⟩⟩,⟨⟨⟨hrZ h,⟨apD h,
  (show 64+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨apY e v i src,
  apl r w hw⟩,⟨(show (-384)+aux0+(-1)*yW≤0 from (by clear * - mix;simp only[psiSpec] at mix;omega)),hrN h⟩⟩⟩,⟨⟨hrW h,⟨hrD h,hrJ h⟩⟩,⟨⟨hrE h,
  (show (-64)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-100000000)*v+17200736*k+100000000*r+(-102077604)*u+42165442*e+2077604*w+20919644*c+4564158*p+114103950*aux1+(-52363171)*T+(-75543325)*G+15132688*z+8923922*L+2962280*xT+784503*yT+1571394*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨(show (((k+(-1)*r+w≤0∧(-768)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨(16+(-1)*k+r+(-1)*w≤0∧((-16)+k+(-1)*r+w≤0∧(-768)+(-1)*yT≤0)))∨((32+(-1)*k+r+(-1)*w≤0∧(-960)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((80+(-1)*k+r+(-1)*w≤0∧(-256)+(-1)*yT≤0)∨(112+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨ap2 k r w,
  apAb T⟩⟩⟩

theorem uC2P {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near psiSpec G H a r w i L xT yW) (mjet:Near ujE G H a r w i L xT yJ) (jl:G=H → (0≤L → 2*H≤L)∧(4*H≤L → 6*H≤L)):
 0≤Line53.price ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+(1571394)*yW+(0)*yJ:=by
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
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 obtain ⟨u2,fl2,ma2,mb2,mc2,mv2,mx2⟩:=mjet
 let M_m:=min (min u0 u1) u2
 let aux0:=max (T-2) 0
 exact ubX.IP.C180.test (tYrI G L M_m T a aux0 c e i k mG mG2 p qT r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrR h,hrC h⟩,⟨hrF h,hrB h⟩⟩,⟨⟨hrS h,hra h⟩,⟨hrO h,⟨(show G+(-64)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+64*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨(show c+(-1)*G+64*mG+(-128)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-64)*mG+128*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrP h,hrM h⟩⟩,⟨⟨hrZ h,
  app h eq gap vv⟩,⟨(show 64+(-1)*G≤0 from (by clear * - hg;omega)),⟨apY e v i src,
  apo k r w eq⟩⟩⟩⟩⟩,⟨⟨⟨⟨apn k r w eq,
  apB h eq gap vv⟩,⟨ap1 L hl,
  (show (-64)+(-1)*xT≤0 from (by clear * - hx;omega))⟩⟩,⟨⟨(show (-64)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1 ma2;omega)),
  (show (-128)+M_m+(-1)*xT≤0 from (by clear * - mb0 mb1 mb2;omega))⟩,⟨hrN h,⟨hrW h,hrV h⟩⟩⟩⟩,⟨⟨⟨hrD h,
  (show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega))⟩,⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),⟨hrJ h,hrE h⟩⟩⟩,⟨⟨hrX h,
  (show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apG h vv,⟨apE h eq gap vv,
  (show 1+100000000*i+(-100000000)*v+17200736*k+100000000*r+(-102077604)*u+42165442*e+2077604*w+20919644*c+4564158*p+114103950*aux0+(-52363171)*T+(-75543325)*G+15132688*z+8923922*L+2962280*xT+784503*yT+1571394*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1 fl2;omega))⟩,⟨(show ((-64)+G≤0∨(-192)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),⟨(show (((-63)+G≤0∨(65+(-1)*G≤0∨((-64)+M_m≤0∧(-320)+(-1)*yT≤0)))∨((((-128)+M_m≤0∧128+(-1)*L≤0)∧((-1)*xT≤0∧128+(-1)*yT≤0))∨((((-192)+M_m≤0∧128+(-1)*L≤0)∧(64+(-1)*xT≤0∧576+(-1)*yT≤0))∨(256+(-1)*L≤0∧(192+(-1)*xT≤0∧576+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=64;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  (show ((-64)+G≤0∨(-128)+2*M_m+(-1)*yW≤0) from (by clear * - mv1;simp only[psiSpec] at mv1;omega))⟩⟩⟩,⟨⟨(show (((-63)+G≤0∨(65+(-1)*G≤0∨((-64)+M_m≤0∧(-256)+(-1)*yW≤0)))∨((((-128)+M_m≤0∧128+(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yW≤0))∨((((-192)+M_m≤0∧128+(-1)*L≤0)∧(64+(-1)*xT≤0∧(-1)*yW≤0))∨(256+(-1)*L≤0∧(192+(-1)*xT≤0∧384+(-1)*yW≤0))))) from (by clear * - mx1;simp only[psiSpec] at mx1;by_cases hx0:G=64;(specialize mx1 hx0;rcases mx1 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),⟨(show (((-63)+G≤0∨(65+(-1)*G≤0∨(1+L≤0∧(-255)+L≤0)))∨((1+L≤0∧384+(-1)*L≤0)∨((128+(-1)*L≤0∧(-255)+L≤0)∨(128+(-1)*L≤0∧384+(-1)*L≤0)))) from (by clear * - jl;omega)),
  apAS T⟩⟩,⟨ubK mG2,⟨sep85 mG 1,ubK qT⟩⟩⟩⟩

theorem uC6N {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero psiSpec H (k-r+w) z L xT yW) (mjet:Zero ujE H (k-r+w) z L xT yJ) (dz:H∣z) (ps:z=0 → 4*(k-r+w)= -2*H → -4*H≤yW):
 0≤Line53.price ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0+(1571394)*yW+(0)*yJ:=by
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
 let aux0:=max (3+v-2*i) (a+3-4*w)
 let aux1:=max q_sz (3*a-5*w-2*r+1)
 let aux2:=max (3*r-2*a+3) aux1
 let aux3:=max aux0 aux2
 let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w)
 let aux5:=max q6 q12
 let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5
 let aux7:=max aux4 aux6
 let aux8:=max (3*(1-e)+v-2*i) aux7
 let aux9:=(if a≠1 then (10:ℤ) else 0)
 let aux10:=max (T-2) 0
 exact ubX.IP.C465.test (tYrT (0:ℤ) L T a aux10 aux4 aux5 aux6 aux7 aux8 aux9 b c e i k p q12 q6 qT q_sz r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrQ h,⟨hrR h,hrI h⟩⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,⟨hrc h,hra h⟩⟩⟩⟩,⟨⟨⟨hrT h,hrK h⟩,⟨hrA h,⟨hrO h,hrb h⟩⟩⟩,⟨⟨hrP h,⟨hrH h,hrM h⟩⟩,⟨hrZ h,⟨apd h,
  apa⟩⟩⟩⟩⟩,⟨⟨⟨⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),
  apB5 r w a⟩,⟨apB0 r w a,⟨apj r e w a i,
  apg r e w a i⟩⟩⟩,⟨⟨apm r e w a,
  apq r e w a⟩,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),⟨hrN h,hrW h⟩⟩⟩⟩,⟨⟨⟨hrV h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),hrJ h⟩⟩⟩,⟨⟨hrE h,⟨hrX h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-100000000)*v+17200736*k+100000000*r+(-102077604)*u+(-57834558)*e+2077604*w+20919644*c+4564158*p+114103950*aux10+(-52363171)*T+(-75543325)*(0:ℤ)+15132688*z+8923922*L+2962280*xT+784503*yT+1571394*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,hre h⟩,⟨apU h,⟨apP h,
  (show ((1+(-1)*T≤0∨1+T≤0)∨(k+(-1)*a+2*w≤0∨(-16)+40*k+(-20)*w+(-10)*a+(-10)*e+(-42)*i+(-20)*aux8+aux9+(-2)*p≤0)) from (by have h_0:=h.pay.litZ67;clear * - h_0;by_cases t0:T=0;(rcases h_0 rfl t0 with hh|hh;(right;left;omega);(right;right;change 5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*aux8+aux9≤2*p at hh;omega));(left;omega)))⟩⟩⟩,⟨⟨(show ((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yT≤0)))∨(16+(-1)*k+r+(-1)*w≤0∧((-16)+k+(-1)*r+w≤0∧(-256)+(-1)*yT≤0)))∨((32+(-1)*k+r+(-1)*w≤0∧(-512)+(-1)*yT≤0)∨((48+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0)∨(16+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨(show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yW≤0)))∨((k+(-1)*r+w≤0∧((-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∧((-1)*xT≤0∧(64+(-1)*z≤0∧(-1)*yW≤0))))∨((16+(-1)*k+r+(-1)*w≤0∧((-16)+k+(-1)*r+w≤0∧(-192)+(-1)*yW≤0))∨((16+(-1)*k+r+(-1)*w≤0∧(-16)+k+(-1)*r+w≤0)∧(64+(-1)*z≤0∧(-1)*yW≤0))))∨(((32+(-1)*k+r+(-1)*w≤0∧(-384)+(-1)*yW≤0)∨(16+k+(-1)*r+w≤0∧((-64)+(-1)*xT≤0∧(-128)+(-1)*yW≤0)))∨((16+k+(-1)*r+w≤0∧(64+(-1)*z≤0∧(-1)*yW≤0))∨(32+k+(-1)*r+w≤0∧(-384)+4*k+(-4)*r+4*w+(-1)*yW≤0)))) from (by clear * - mix;simp only[Zero,psiSpec] at mix;rcases mix with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),
  apI r e w a⟩⟩,⟨apr r e w a i,⟨apK r e w a i,
  apT r e w a i⟩⟩⟩⟩,⟨⟨⟨apQ r e w a v i,⟨(show ((a≤0∧10+(-1)*aux9≤0)∨((2+(-1)*a≤0∧10+(-1)*aux9≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux9≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux9,aa] <;> omega)),
  apAX T⟩⟩,⟨ubK qT,⟨apEf T,sep85 q_sz 1⟩⟩⟩,⟨⟨sep85 q6 2,⟨sep85 q12 2,ubK e⟩⟩,⟨ubK u,⟨ubK q12,
  ap3 k⟩⟩⟩⟩⟩

theorem uC6P {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→psiSpec.rest*H≤yW) (mainW:G=H → Main psiSpec H (k-r+w) L xT yW) (ruleJ:2*H≤G→ujE.rest*H≤yJ) (mainJ:G=H → Main ujE H (k-r+w) L xT yJ) (jl:G=H → (0≤L → 2*H≤L)∧(4*H≤L → 6*H≤L)):
 0≤Line53.price ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+(1571394)*yW+(0)*yJ:=by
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
 let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i)
 let aux1:=(if a≠1 then (10:ℤ) else 0)
 let aux2:=max (T-2) 0
 exact ubX.IP.C467.test (tYrK G L T a aux0 aux1 aux2 b c e i k p qT q_div r r_half u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrR h,hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩,⟨hrA h,hrO h⟩⟩,⟨⟨hrP h,hrH h⟩,⟨hrM h,⟨hrZ h,
  apD h⟩⟩⟩⟩⟩,⟨⟨⟨⟨(show k+(-1)*r+w+(-16)*q_div≤0 from (by clear * - hb;omega)),
  apB3 k r w _ hb⟩,⟨(show 64+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩⟩,⟨⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩,⟨apW k r e w a _ G b v i hi,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩⟩⟩,⟨⟨⟨hrN h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),
  (show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega))⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-64)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-100000000)*v+17200736*k+100000000*r+(-102077604)*u+42165442*e+2077604*w+20919644*c+4564158*p+114103950*aux2+(-52363171)*T+(-75543325)*G+15132688*z+8923922*L+2962280*xT+784503*yT+1571394*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,
  apN h⟩,⟨(show ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega)),
  (show ((((((-64)+G≤0∧(q_div≤0∧128+(-1)*L≤0))∧((-64)+(-1)*xT≤0∧((-768)+(-1)*yT≤0∧(-384)+(-1)*yW≤0)))∨(((-64)+G≤0∧(-1)+q_div≤0)∧((-1)*xT≤0∧((-768)+(-1)*yT≤0∧(-384)+(-1)*yW≤0))))∨((((-64)+G≤0∧(-2)+q_div≤0)∧(128+(-1)*L≤0∧((-576)+(-1)*yT≤0∧(-384)+(-1)*yW≤0)))∨((((-64)+G≤0∧(-3)+q_div≤0)∧((-384)+(-1)*yT≤0∧(-256)+(-1)*yW≤0))∨(((-64)+G≤0∧((-4)+q_div≤0∧128+(-1)*L≤0))∧((-64)+(-1)*xT≤0∧((-192)+(-1)*yT≤0∧(-128)+(-1)*yW≤0))))))∨(((((-64)+G≤0∧((-5)+q_div≤0∧5+(-1)*q_div≤0))∧((-1)*xT≤0∧((-1)*yT≤0∧(-1)*yW≤0)))∨(((-64)+G≤0∧6+(-1)*q_div≤0)∧(128+(-1)*L≤0∧((-256)+(-1)*yT≤0∧(-192)+(-1)*yW≤0))))∨((((-64)+G≤0∧7+(-1)*q_div≤0)∧((-512)+(-1)*yT≤0∧(-384)+(-1)*yW≤0))∨((((-64)+G≤0∧8+(-1)*q_div≤0)∧((-768)+(-1)*yT≤0∧(-384)+(-1)*yW≤0))∨(128+(-1)*G≤0∧((-192)+(-1)*yT≤0∧(-128)+(-1)*yW≤0)))))) from (by
         have hL:=h.q.hL;have hX:=h.q.hX;have hdiv:4*(k-r+w)=64*q_div:=by clear * - hb;omega
         rcases h.step hg with g1|big
         ·have top:=mainT g1;have mid:=mainW g1;have low:=mainJ g1;simp only[Main,Mode53.spec,ubL,psiSpec,ujE] at top mid low;simp only at bin7;have splitq:q_div=0∨q_div=1∨q_div=2∨q_div=3∨q_div=4∨q_div=5∨q_div=6∨q_div=7∨8≤q_div:=by clear * -  top hdiv;omega
          rcases splitq with caseq|caseq|caseq|caseq|caseq|caseq|caseq|caseq|caseq;(left;left;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega)⟩⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(left;left;right;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(left;right;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(left;right;right;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩);(left;right;right;right;exact ⟨⟨(by clear * - caseq hdiv g1;omega),⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega)⟩⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(right;left;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(right;left;right;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩⟩);(right;right;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩);(right;right;right;left;exact ⟨⟨(by clear * - caseq hdiv g1;omega),(by clear * - caseq hdiv g1;omega)⟩,⟨(by clear * - caseq hdiv g1 top hL hX bin7 jl;omega),(by clear * - caseq hdiv g1 mid;omega)⟩⟩)
         ·have tlo:=ruleT big;have wlo:=ruleW big;have jlo:=ruleJ big;simp only[Mode53.spec,ubL,psiSpec,ujE] at tlo wlo jlo;right;right;right;right;exact ⟨(by clear * - big hL hX tlo wlo jlo;omega),⟨(by clear * - big hL hX tlo wlo jlo;omega),(by clear * - big hL hX tlo wlo jlo;omega)⟩⟩))⟩⟩,⟨⟨apk r e w a v i,
  (show ((a≤0∧10+(-1)*aux1≤0)∨((2+(-1)*a≤0∧10+(-1)*aux1≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux1≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux1,aa] <;> omega))⟩,⟨apAT T,ubK qT⟩⟩⟩,⟨⟨⟨ubK u,sep85 k 41⟩,⟨ubK e,sep85 r_half 22⟩⟩,⟨⟨sep85 w 83,sep85 r_half 23⟩,⟨sep85 r 46,ubK i⟩⟩⟩⟩

theorem uDCd : JRulesB72 .z .psi 64 ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ (1571394) (0):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb hz cost mix mjet jd dz ps
  exact uC6N h lev hb hz cost mix mjet dz (ps rfl)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb hg src hw edge bin cost mix mjet
  exact uC2L h lev hb hg src hw edge bin cost mix mjet
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg src eq gap vv hl hx cost mix mjet jl
  exact uC2P h lev hg src eq gap vv hl hx cost mix mjet (jl rfl)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb hi cost ruleW mainW ruleJ mainJ jl dp
  exact uC6P h lev hb hi cost ruleW mainW ruleJ mainJ (jl rfl)
theorem uCwU {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:auxSpec.low*H+auxSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ k r e w a G c b v i p T u z L xT yT e+(1425091)*yW:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 exact ubX.IP.C1242.test (tYrA G L T a b c e i k mG p r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrS h,⟨hrK h,hrA h⟩⟩,⟨⟨hrO h,
  (show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega)),hrP h⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨hrM h,
  apD h⟩⟩,⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),⟨apl r w hw,
  (show (-768)+(-1)*yW≤0 from (by clear * - mix;simp only[auxSpec] at mix;omega))⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show (-128)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-50661113)*v+25358173*k+38378251*r+(-35406658)*u+(-9647644)*e+(-2971593)*w+16219711*c+856917*p+100000000*T+(-34709934)*G+8672181*z+2198342*L+284965*xT+443267*yT+1425091*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨apO r w a G i edge,
  (show ((-32)+k+(-1)*r+w≤0∨((64+(-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∨96+(-1)*k+r+(-1)*w≤0)) from (by clear * - bin;omega))⟩⟩,⟨(show (((k+(-1)*r+w≤0∧(-1536)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨(32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-1536)+(-1)*yT≤0)))∨((64+(-1)*k+r+(-1)*w≤0∧(-1920)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((160+(-1)*k+r+(-1)*w≤0∧(-512)+(-1)*yT≤0)∨(224+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨(show (((-127)+G≤0∨129+(-1)*G≤0)∨((-31)+k+(-1)*r+w≤0∨(33+(-1)*k+r+(-1)*w≤0∨(-1)*xT≤0))) from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega)),sep85 mG 1⟩⟩⟩

theorem uCwZ {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→auxSpec.rest*H≤yW) (mainW:G=H → Main auxSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ k r e w a G c b v i p T u z L xT yT e+(1425091)*yW:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i)
 let aux1:=(if a≠1 then (10:ℤ) else 0)
 exact ubX.IP.C1247.test (tYrB G L T a aux0 aux1 b c e i k mG p qT r r_half u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrR h,hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,hrY h⟩⟩⟩,⟨⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩,⟨hrK h,hrA h⟩⟩,⟨⟨hrO h,
  (show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega)),hrP h⟩⟩⟩⟩,⟨⟨⟨⟨hrH h,hrM h⟩,⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩⟩,⟨⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩,⟨apW k r e w a _ G b v i hi,
  apX k r e w a _ G b v i hi⟩⟩⟩,⟨⟨⟨apL k r e w a _ G b v i hi,hrN h⟩,⟨hrD h,
  (show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega))⟩⟩,⟨⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),hrE h⟩,⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-128)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-50661113)*v+25358173*k+38378251*r+(-35406658)*u+(-9647644)*e+(-2971593)*w+16219711*c+856917*p+100000000*T+(-34709934)*G+8672181*z+2198342*L+284965*xT+443267*yT+1425091*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,
  apAE h⟩,⟨(show ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega)),⟨(show ((-255)+G≤0∨(-384)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((((-127)+G≤0∨129+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨(((-32)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨(((-64)+k+(-1)*r+w≤0∧64+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1152)+(-1)*yT≤0)))))∨((((-96)+k+(-1)*r+w≤0∧(96+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0))∨(((-128)+k+(-1)*r+w≤0∧128+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-128)+(-1)*xT≤0∧(-384)+(-1)*yT≤0))))∨((((-160)+k+(-1)*r+w≤0∧160+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨((224+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(((-192)+k+(-1)*r+w≤0∧192+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-512)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=128;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩⟩,⟨⟨(show ((-255)+G≤0∨(-512)+(-1)*yW≤0) from (by clear * - ruleW;simp only[auxSpec] at ruleW;omega)),
  (show ((((-127)+G≤0∨129+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-768)+(-1)*yW≤0))∨(((-32)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-768)+(-1)*yW≤0))∨(((-64)+k+(-1)*r+w≤0∧64+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-768)+(-1)*yW≤0)))))∨((((-96)+k+(-1)*r+w≤0∧(96+(-1)*k+r+(-1)*w≤0∧(-1)*yW≤0))∨(((-128)+k+(-1)*r+w≤0∧128+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-128)+(-1)*xT≤0∧384+(-1)*yW≤0))))∨((((-160)+k+(-1)*r+w≤0∧160+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-256)+(-1)*yW≤0))∨((224+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yW≤0)∨(((-192)+k+(-1)*r+w≤0∧192+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-768)+(-1)*yW≤0)))))) from (by clear * - mainW;by_cases hx0:G=128;(specialize mainW hx0;simp only[Main,auxSpec] at mainW;rcases mainW with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩,⟨apk r e w a v i,⟨(show ((a≤0∧10+(-1)*aux1≤0)∨((2+(-1)*a≤0∧10+(-1)*aux1≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux1≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux1,aa] <;> omega)),sep85 mG 1⟩⟩⟩⟩,⟨⟨⟨sep85 r_half 44,ubK e⟩,⟨sep85 r 89,⟨ubK i,ubK v⟩⟩⟩,⟨⟨sep85 k 83,⟨ubK qT,ubK u⟩⟩,⟨sep85 r_half 42,⟨sep85 r 85,sep85 r 86⟩⟩⟩⟩⟩

theorem uCwf {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near auxSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ k r e w a G c b v i p T u z L xT yT e+(1425091)*yW:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 let M_m:=min u0 u1
 exact ubX.IP.C1252.test (tYrE G L M_m T a b c e i k mG mG2 p r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrI h,hrC h⟩,⟨hrF h,hrB h⟩⟩,⟨⟨hrc h,hrS h⟩,⟨hra h,hrT h⟩⟩⟩,⟨⟨⟨hrK h,hrA h⟩,⟨hrO h,hrb h⟩⟩,⟨⟨(show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+128*mG+(-256)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-128)*mG+256*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨⟨hrP h,hrH h⟩,⟨app h eq gap vv,
  (show 128+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨apo k r w eq,
  apn k r w eq⟩,⟨apB h eq gap vv,
  (show (-128)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1;omega))⟩⟩⟩,⟨⟨⟨(show (-256)+M_m+(-1)*xT≤0 from (by clear * - mb0 mb1;omega)),hrD h⟩,⟨hrE h,hrX h⟩⟩,⟨⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-50661113)*v+25358173*k+38378251*r+(-35406658)*u+(-9647644)*e+(-2971593)*w+16219711*c+856917*p+100000000*T+(-34709934)*G+8672181*z+2198342*L+284965*xT+443267*yT+1425091*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (128+(-4)*G+M_m≤0∨4*G+(-1)*L≤0) from (by clear * - mc0 mc1;omega))⟩,⟨(show ((-128)+G≤0∨(-384)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),
  (show (((-127)+G≤0∨(129+(-1)*G≤0∨((-128)+M_m≤0∧(-640)+(-1)*yT≤0)))∨(((-256)+M_m≤0∧(256+(-1)*L≤0∧256+(-1)*yT≤0))∨(((-384)+M_m≤0∧(256+(-1)*L≤0∧1152+(-1)*yT≤0))∨(512+(-1)*L≤0∧(384+(-1)*xT≤0∧1152+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=128;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩⟩,⟨⟨(show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega)),
  (show ((-128)+G≤0∨(-512)+2*M_m+(-1)*yW≤0) from (by clear * - mv1;simp only[auxSpec] at mv1;omega))⟩,⟨(show (((-127)+G≤0∨(129+(-1)*G≤0∨((-128)+M_m≤0∧(-256)+(-1)*yW≤0)))∨(((-256)+M_m≤0∧(256+(-1)*L≤0∧(-1)*yW≤0))∨(((-384)+M_m≤0∧(256+(-1)*L≤0∧384+(-1)*yW≤0))∨(512+(-1)*L≤0∧(384+(-1)*xT≤0∧1920+(-1)*yW≤0))))) from (by clear * - mx1;simp only[auxSpec] at mx1;by_cases hx0:G=128;(specialize mx1 hx0;rcases mx1 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),⟨sep85 mG 1,ubK mG2⟩⟩⟩⟩

theorem uCwk {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero auxSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ k r e w a 0 c b v i p T u z L xT yT 0+(1425091)*yW:=by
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
 let q_div:=4*(k-r+w)/128
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 let aux0:=max (3+v-2*i) (a+3-4*w)
 let aux1:=max q_sz (3*a-5*w-2*r+1)
 let aux2:=max (3*r-2*a+3) aux1
 let aux3:=max aux0 aux2
 let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w)
 let aux5:=max q6 q12
 let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5
 let aux7:=max aux4 aux6
 let aux8:=max (3*(1-e)+v-2*i) aux7
 let aux9:=(if a≠1 then (10:ℤ) else 0)
 exact ubX.IP.C1257.test (tYrF (0:ℤ) L T a aux4 aux5 aux6 aux7 aux8 aux9 b c e i k p q12 q6 r r_half u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrQ h,⟨hrR h,hrI h⟩⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,⟨hrc h,hrS h⟩⟩⟩⟩,⟨⟨⟨hra h,hrT h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩⟩⟩,⟨⟨hrA h,hrO h⟩,⟨hrb h,⟨hrP h,hrH h⟩⟩⟩⟩⟩,⟨⟨⟨⟨hrM h,
  apd h⟩,⟨apa,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),
  apj r e w a i⟩⟩⟩,⟨⟨apg r e w a i,
  apm r e w a⟩,⟨apq r e w a,⟨apu,
  (show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega))⟩⟩⟩⟩,⟨⟨⟨hrW h,hrV h⟩,⟨hrD h,⟨hrJ h,hrE h⟩⟩⟩,⟨⟨hrX h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-50661113)*v+25358173*k+38378251*r+(-35406658)*u+(-63695879)*e+(-2971593)*w+16219711*c+856917*p+100000000*T+(-34709934)*(0:ℤ)+8672181*z+2198342*L+284965*xT+443267*yT+1425091*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,hrd h⟩,⟨apU h,⟨apV h,
  (show ((1+(-1)*T≤0∨1+T≤0)∨(k+(-1)*a+2*w≤0∨(-16)+40*k+(-20)*w+(-10)*a+(-10)*e+(-42)*i+(-20)*aux8+aux9+(-2)*p≤0)) from (by have h_0:=h.pay.litZ67;clear * - h_0;by_cases t0:T=0;(rcases h_0 rfl t0 with hh|hh;(right;left;omega);(right;right;change 5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*aux8+aux9≤2*p at hh;omega));(left;omega)))⟩⟩⟩,⟨⟨(show ((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yT≤0)))∨(32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-512)+(-1)*yT≤0)))∨((64+(-1)*k+r+(-1)*w≤0∧(-1024)+(-1)*yT≤0)∨((96+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(32+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),
  (show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yW≤0)))∨((k+(-1)*r+w≤0∧((-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∧((-1)*xT≤0∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))))∨((32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-512)+(-1)*yW≤0))∨((32+(-1)*k+r+(-1)*w≤0∧(-32)+k+(-1)*r+w≤0)∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))))∨(((64+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yW≤0)∨((32+k+(-1)*r+w≤0∧(-32)+(-1)*k+r+(-1)*w≤0)∧((-128)+(-1)*xT≤0∧(-512)+(-1)*yW≤0)))∨(((32+k+(-1)*r+w≤0∧(-32)+(-1)*k+r+(-1)*w≤0)∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))∨(64+k+(-1)*r+w≤0∧(-768)+(-1)*yW≤0)))) from (by clear * - mix;simp only[Zero,auxSpec] at mix;rcases mix with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega)))⟩,⟨apIx r e w a,⟨apEP r e w a i,
  apEs r e w a i⟩⟩⟩⟩,⟨⟨⟨apGK r e w a i,
  apEa r e w a v i⟩,⟨(show ((a≤0∧10+(-1)*aux9≤0)∨((2+(-1)*a≤0∧10+(-1)*aux9≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux9≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux9,aa] <;> omega)),⟨sep85 r_half 15,ubK e⟩⟩⟩,⟨⟨ubK k,sep85 q6 45⟩,⟨sep85 q12 44,⟨sep85 q6 43,sep85 k 1⟩⟩⟩⟩⟩

theorem uDCv : MixRules62 .aux 128 ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ (1425091):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uCwk h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uCwU h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uCwf h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uCwZ h lev hb hi cost ruleW mainW
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

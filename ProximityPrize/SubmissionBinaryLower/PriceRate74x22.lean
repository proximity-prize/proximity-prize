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
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bka:=rows85 37 0x58dc8bcc03e5f4cf6016bf274f009845c91804bd6842c025d01c1c01cb8f8d3009018b77806db1378402a8e8424038dde24701db811ab80b83c1b6c0508d994a028ca11090126b3ef600a99bda84064188bda024ad1fe90191662e28089b6df2c0ac55bbfe04920cfaf04920cfaf8480c5bbfc36d89bc3e2b0ff0fff190622f6f963691f7fce4d3567fe0002d940000026470a80016ca004000ac5d1200077cd4d00032883e8001352cbc00080601e000a20eac00040a8ac8003066abc0012c4aae000b87ac300065bd84800413e6dc003ece262001a7b37d00087a75b80040a2e74006922c1e0028a73090010a5699000ace37e400453ecaa0038685270015bf79f8008b16068005767ad800370fda9001ca41fb80002e53440098f47f4005a4e6ab0037916978019ef44d400cc3fcce0062fef64003d275120012367208016c1edf600015e05400009a85d8026dbb2d0011e693d60093090f5006db137800466a639c038d9270a01ad9ddc30001cfc318000c0902c04ec3574e0004d42ef00022b2c10001c270041b6c4de1e0008a63c400071d25f000309e7440019c6e94000897a31000452e09000561fe1c002b91da2530fdedff001c9a6ac800a61fbd800653e21a002af62f900165f7900009da7c3d63691f7fe0040de5ff0001350bb80120316ec00881c216006b6777000264bf6680221b98f401db811aa0082fc68d00022363a800116e1e8001ecd57e000bc788b000c14c8b80046172bc09018b77e0011038420009da7c383351587fc0005ba6ca002f1e22f00021e9d680117e730cbe88e5dfe00a8ff5570056ae6078038c5c40400026a596000100c0300000157680039483f40243956ae01dcd64ff000d193da80009625540005c3d600000f4f9d0015e73db800067744400be88e5c0044c137d0031da340801382c8d40083cf9e6004bcc34008d5a68ff85587937fc0104f9b7e00b5f93a70068f6b2580042c6a3c002b7ef3e001987f99242f7637f8000420b38000c8fa120023cd27a00067e4a3825f0ca7fc017d783fe00c5b76db0071b24e100012f86500046ad34600274bb900001372948000020324001231c20006615191000859c6e8025eb421402038a3b600066a2b0002c7cafe8009bd6f5c00b60f6fa001bc8b4b000af39ed8015b3aa140004d4b2e00020180700078cb5f8002e7e590001a327b40037916970002054560163e57f7c0009625560005c3d61000132385004445c9e400f1237be0ac3fc3ff00043d3ad800a58871c002f1e22e0046ad34700e377891805c1e0db4001f6713000097c329000309e74000881c21400661fe660056ae607002faf07f8011e693d4000e7e18e0006048170085760fc800384e00c00b1b48fa00417e346000cb7b09800452e094000ac3fc2000ab0f2600046172b8014c3f7b4215d83f3e0010eb4af0000b7bb60035b3bb8401325fb3600026cb9a0000b74d9000349160c00074af7c00096bb8e00003d3e7000112f46000827cdbe0110f5d7b000230b9580072907ec00019dd1000022363a000191f4200004dca5000b5f93a60055ec5f3
namespace C311
def p0:=vEJ 0x16a7a003ff70fcd1902831c2c1052c1fc7ce82ee416093c00000300ad9d50a11bcc0fe020bb90580e3cb4ec41f9a3204049ed3fc385a9e80084a34b30017d4bd56003e0be6b9980cddc021caa920878015039e81
def g : Lean.RArray Formula := (efL (l (y (b 14 (b 7 (b 3 jWARr jW5t) (b 10 (b 8 jWII jWfr) (b 12 jWARt jWARu))) (b 21 (b 17 jWAyl (b 19 (b 18 jWCC jWPI) (b 20 jWARv jWE7))) (b 24 (b 22 jWJ4 jWsy) (b 26 (b 25 jWFX jWPJ) (b 27 jWE0 (l (a (a (a (a (a (a (a jWAym (m 2242107 (v 6))) jW6) jW5u) (m 3292805 jWJ)) jW5v) (m 847497 jWF)) (m 1274517 jWH)))))))))) jWVI (l jWAyo) (l jWkx) jW9 (l jWAyq) (l jW5w) jWAF jWAZ (l jWARx) jW0)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (d 3 (bka 0x12e03f2914dc7c24c44465d84b8073e467d3d0df00d1728558b527a0178f00f607fd9fd10f98abc1ae06681a20e1c211) (bka 0x4b810c9a6761f0931111805acf0f03abd49f44ba3817e80dbd50e3be1560545035f283ed88f00f6a6be9fd13a7543c1ae06681a20e1c211)) (d 3 (d 2 (bka 0x9a9cb39c5d824f9058505d809a88aa812fd99cfc3b9ac9ffc8c5807380e68cee802b2074bc48480cb80d380f1e412) (d 2 (d 10 (vkt 0xf798bee61bff9a32100bb1c2c1484b07f1fc07c4c22e48e1260000193bcc0fe22611724701c7969df7e68c84056cea85c289d2b7b829d5be0964f69fe1f028d2cc0c17d4bd578f82f9ae701fa81cf49) (d 9 (vKY 0xc3ff028f101651052) (d 8 (d 7 (bka 0x8f0d9775974a64a53dd844223307fcd5534442e9e47726e093c82112026e03923542123102e609afeab8c49295044e9c413) (d 6 (vZB 0x4c74be8794419628040505) (d 5 (vF 0x468860406402) (d 4 (bka 0xbb807c52807c2405cb522e0b302114760949ca056840d053818a45992ea4959155001213) p0)))) (d 4 (bka 0x1fa718e07fc529c254b42d42df008444748240428c14684034451857463489f80545001413) p0)))) (bka 0x480fcb0e3b9e1670009d11123a82424c9d61d82a0d05b40b49dc78db7cda9e800c7281505a0d9b311))) (bka 0x13a7d08bcf03f250934261094fda76596b6a5244a900f11a3e571374cd0e99212)))
  h (by decide +kernel)
end C311
namespace C313
def p0:=bka 0x240996577c0fe2b7ef3f08b804448009731c045cb92c8a82d645c510160ae6d80ab66c340a7018a8ad892b73ca0d9b311
def p1:=bka 0x27404f04ffe07f31a08ba058412819e5ba335f09592364e94488a9823420a748f70e20e9c312
def p2:=vG 0x86886041c405400
def g : Lean.RArray Formula := (efK (l (y (b 15 (b 7 (b 3 jWARy (b 5 (b 4 jWky jWQ5) jWARz)) (b 11 (b 9 jWAR0 (b 10 jWr (l (a (a jWL9 jWAD) jWX)))) (b 13 (b 12 jWHg jWHh) (b 14 jWh jWi)))) (b 22 (b 18 (b 16 jWAl (b 17 jWCC jWHL)) (b 20 (b 19 jWPD jWXq) (b 21 jWG5 jWGy))) (b 26 (b 24 (b 23 jWbK jWDe) (b 25 jWCU jWCJ)) (b 28 (b 27 jWCP jWFX) (b 29 jWXr (l (a (a (a (a (a (a (a jWAym (m 2242107 (v 6))) jWBw) jW5u) (m 3292805 jWJ)) jW5v) (m 847497 jWF)) (m 1274517 jWH)))))))))) jWfu (l jW5x) (l (j jWAR1 jWAyr)) jW9 jWAR jWAF jW0 jWEy jWAZ)
private def bKE:=tree85 d (fun i=>[p1,p0,p2].getD i p1) (fun i=>[(bka),(vs),(vXC),(vOr)].getD i (bka)) vA 4 2 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKE 0x2318d28110366b1b709fd62addffe07f12e01f803b7b81e11710907100de166cc8009b660606680d13282628c002b156ef20026d98181560033f251f80a9b10d9d0d71048f6152d2040626461cc700fc4281fe2954240a82d0cb804450ee20660a6848691464ba63493f04004c444238c7388504be1202a05af421578022243ac40c60a61a228c4ba31a24fc0700a08080775197c11c3060d103fe473148307d0fbb9bb01fe12e0edee0708bc0004618b98088ae90a81689572c680562addc834080827a0178e0307d0fb33c8e99b880f9f9bc0f9b4131c4fc6340983fcbb807e2954240a82d0cb8044497552ae44e44d014e16234d090d040420874766059b20366242a9e4dcafaf7bc3e822ff3d6d77bff5001e8bec006774478007a7cef389d1e8422f981088d8ebc43f4428229e10c323e84f00f1033aa392f12202c15e43a714447c3922cf94f7ad04749fd001e8bec006774478007a7cef389d1e8422f980440582bc0111b1d7887e88504225a3f27c478430c8fa13c03c40f44cd73ce74e2888f877315c6340983fe5dda1202a05af421578022225d4a55c44e42680a70b08d30d02020821d1d980b331b36822299e45b5f72779391eb6bbdfea120150169e842af8011110e90ab8a0a30d010100bc842cc436694404c3d68b43703fb43e8ab0778481505a03fa10ab802b6bbdf81143b88b982b0d029c0bc900266bf86cc9880a4755319504dd80fe1203f1dbdc0e117001cb2f9b0228748a82d645cc14158ab7741a05380c52391a5a67a2482392faf92e0f9931217cfff39d0c03dc40058008a00102c0f7c5081ecc63090478149657c22e01110149657f00f65ecf009d2d4722a0b482ec3dbd80cef95cdce95add868174608389ec9677ae50004909307087dcf46cd9890ec7113189d01bd655981fcc6822e816104a0679e68dd5c25648d93a51222a608d0829d23dc3883a70c484c39165e75cc6822f405840940678803871b586680091bf47010251b23a501d72d5de18c40eb9d166eb7a382799762707103a75048653c50890e2840f635)
  h (by decide +kernel)
end C313
namespace C315

def g : Lean.RArray Formula := (efG (l (y (b 11 (b 5 (b 2 jWs1 (b 3 jWk0 jWAR2)) (b 8 (b 6 jWn (b 7 jWJI jWAE)) (b 9 jWAW (b 10 jWAs jWGw)))) (b 17 (b 14 (b 12 jWg (b 13 jWY jW5)) (b 15 jWQs (b 16 jWw jWk1))) (b 20 (b 18 jWEl (b 19 (l jWk2) (l jWk3))) (b 21 (l jWk4) (b 22 (l jWk5) (l (a (a (a (a (a (a (a (a (a (a (a (a (a jWAys jWCu) (m 24703256 (v 8))) (m 25336088 (v 9))) (m (-9186904) jWA)) (m (-10620589) (v 6))) (m (-16149184) jWD)) (m 2242107 (v 5))) jW6) jW5u) (m 3292805 jWG)) jW5v) (m 847497 jWE)) (m 1274517 jWB)))))))))) (l (j jWUA (j jWUk (y (b 1 jWCN jWWb))))) (l jW5y) (l (j (j (j (y (b 2 jWAR3 jWVM)) (y (b 2 jWAR3 (b 3 jWi (b 4 jWfv jWm))))) (j (y (b 1 jWk6 jWPK)) (y (efD jWk6 jWfv jWm)))) (j (j (y (b 1 jWk7 jWGG)) (y (efD (l (a jWAR4 jWD)) jWRD jWKl))) (j (y (efD (l (a jWAR4 jWD)) jWfv jWm)) (y (b 1 (l jW5z) (l (a (a (a (a jWCT jWIJ) jWEi) jWDR) jWL)))))))) jWJy jWAN)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (d 3 (d 3 (d 5 (bka 0xad1686e0670902a0b4117073c015b5defd8ebe900a0340a702f220099afdae53d0b4220d99310) (d 4 (jD 394247 0x74227a20a130a3) (bka 0x522e9d1c07e2150240a82d040c1cf002e92b223afa40280d35a6ca9fa2d6a220e1c310))) (bka 0x12e02ac06680d102820e788028a977b42e7a3cb85d62e7e5938172233f251f89c1646bc050bbbd64ad1686fa41c0e1c310)) (d 3 (d 2 (vA 0x22440d) (d 2 (vA 0x22440f) (d 1 (vJ 0x7002) (d 1 (bka 0x24b503f2fa0a7005d0aca1da597b82ce90140d441a2f600f150b4110d9a210) (bka 0x245a80fe6f5bd7e8aca6d626f5bd7853c01e5f554d8ebe900a03488322f6543e6a7c0a82d0220d99311))))) (bka 0x240d2d439c01752b247610a3a405841a2d64be9150b4110d81210))) (d 3 (d 3 (bka 0x24b50e7005d4ac91d8428e90140d441a2d64be9150b4110d81210) (bka 0x241507f839c08cc91d059ae90140d053818a8bf92568b4110d81210)) (d 3 (bka 0x240d07f839c08cc91d059ae901514e062a2fe4959150b4110d81210) (bka 0x124d33b0f0e702332474166ba40503414e062a2fe4959150b4110d99210))))
  h (by decide +kernel)
end C315
namespace C335
def p0:=vSR 0xffcf2d12010d
def p1:=vs 0x1001c002280040e
def p2:=bka 0x32447fc105f9a845c842b41459ca1020a203f210ca59498813603a505a909904109a1002313
def p3:=vs 0x10042002240040e
def p4:=vII 0x4010880100004220040f
def p5:=bka 0x57807e2f403fde45a5ffcaff3a1174192bfd64b784d68612b2694488a982343e4b88dd19a11a0314
def p6:=bka 0x17a3fe5f7117ff15e7f8479d8900c943fd0c947ad0184159069409100a6842320f740cd01183613
def p7:=bka 0xc103fc6481ffdff58831f3d041364d422f208568144ce4840814485a90841945944c404d8074a901a413
def p8:=bka 0xe1ee2258dfe46c07fd8b9a845e410cb088f10132a4531ed0b9333ef180e9194f9eac5d45d40c4726104134121d412
def p9:=bka 0x39467f0049ab581de24dd96fff03fed5c2422f0040109e13cb100270bf2bc0009be2f2f5000456581c0009c2fcaf6001e35d73c234001126ecb7100449bb2dc434441a0540b41224413
def p10:=bka 0x2c8d5fcc67f52c438f735603fed5c2422f00bb58394c680d9c5d0bee28bd3750739cdf4ab6dc23449384938034441a0540b4119a412
def p11:=bka 0x7a9c5f887f1d609fcd422f21ce47b42e56c488404489d40c4725314447804981041341182413
def p12:=bka 0x32433fc105f9a845c842b41459ca1020a203f210ca594988136042d05a909904109a1002313
def p13:=bka 0x17a0dffe457f15e07ff85e7422f40c94ff4c95eb41845646942442a508c89c43743341183413
def p14:=vZL 0xbfd04ffff13b860000572c8a0a2
def p15:=bka 0x1299294f07fc08f0d970dfd6444f4104d110ba791dcd5d844223306bc82112026e339326e72143102e609afeab8c492a0e9c412
def p16:=bka 0x21238d903ff8f0d97fff37419a103abddc39e74a126548b30019f2b4ef6809849fa3033e569d9eb44011e1b2f0d2846c80056bee27038a0f9f513
def p17:=bka 0x23603fec5cd422f2086590e47b42e60845d45d40c4725314447804981041341202412
def p18:=viC 0x3fffde048020e
def p19:=vFG 0x1fb0f7e0300022a0a40a82
def p20:=bka 0x4c27993397b03ff00423693f88ffa29cc27ffbed4e1278dd00200559528990742001f2afdf48284c08260400d08830400846d27e615016811a3513
def p21:=bka 0x2ab9706e33ff06e6a716ad10215a0288ce4420405139081942ca131009b00858e2640410268101b513
def p22:=bka 0x73847faecf5b3ffc0ffb5709710a06bc0200598b114c4005723b4b710a100499522ccc0034181eb08d1005767ad9c4015d9eb6700d11061914004deb7aec4540b41224414
def p23:=bka 0x1429d74723ff83735280997077e10215a02880349160f944080a278f0d17fe0650b284c4020f0d85c09f7ef21ce2640410268101d513
def p24:=bka 0x88d8ebffdef1e22fff72b609fc194c43ab71961dfc4b822f10fa4d7481662c4530e941e22172020e120e115670b30fbb8c46b8066806881020414
def p25:=vF 0x4c08b8407402
def p26:=bka 0x446c75ffdc5e3c45ffdc41827f025f1989f03fc0211b49fc47fab2a513ff09fc2422f01c744007cabf7d001309e64c6d48140448c08034c0108da4fc804c5429acc540b41122414
def p27:=bka 0xc103fc85827f1d21d3d041364d422f208568144ce48408145c841945944c404d945a884c89002413
def p28:=viC 0x4fffde848020d
def p29:=bka 0x7a9c5f9c4787ff1d609fcd422f21ce47b42e56c488404489d40c446d931484981041341182413
def p30:=bka 0xc105f9a845c842b41459ca1020a203f210ca594988136042d2ab9706e064889904109a101b313
def p31:=bka 0x5e88ff15e07ff85e7422f40c94ff4c95eb41845646942442a504683e45c43743341183413
def p32:=vTj 0x20dffff89de1800a50000b4
def p33:=vF 0x4e0898407402
def p34:=vFG 0x1757f461d028040280684
def p35:=bka 0xc702fe2141ff8fd06ff2f8653fff0540b44819c2422f00ba5076c146846840344518574a3489f890a1413
def p36:=vTR 0x15903a41dfefae4cafff81365cd400b7bb643135a118e1d2bdf411780000050d28843331185caf14c22e483811e1a2ffc2fae4ca86fae4ca8496bb8e831da3408006f9e79c66ea746600015ac57ef29d2ee422
def p37:=bka 0x4788ff23603fec5cd422f2086590e47b42e60845d45d40c446d931484981041341202412
def p38:=bka 0x1376887710221fe6d6f05ffe0bf84845e008024b38cac47f8c74c7f9c1400136b782e2009b5bc1710d0202000a83ba27a0018165b7cb940540b411a3413
def p39:=bka 0x280d9c5dc52c438f21fcd580ffb570908bc023b58394d07442fb8a2f40ac313cd0144938493803460c5550f4549afc2cc540b4119c412
def p40:=vGK 0x35d3ed3ff82fc48edae8117000000e20528e0a441b5b93119eaf6603d2aa460886e63d00fc554cd36b81ae9f6911ae9f6912f1a9ca0b0b1033012930b0b6e21b98f401df14513a90a4b0600c1fa060072d5200
def g : Lean.RArray Formula := (efh (l (y (b 19 (b 9 (b 4 (b 2 (b 1 jWBo jWFS) jWLX) (b 6 (b 5 jWl jWfM) (b 7 jWh (b 8 (l jW4T) (l jW4V))))) (b 14 (b 11 jWk8 (b 12 (l jWkL) (b 13 jWAI jWXt))) (b 16 (b 15 jWXu jWRE) (b 17 jWbL jWs3)))) (b 28 (b 23 (b 21 (b 20 (l (a jWkM jWWl)) (l (a jWsB jWZt))) (b 22 jWAl jWAyt)) (b 25 jWs4 (b 26 jWIL (b 27 (l (a (a (a jWH jWAi) jWc) jWBJ)) (l (a (a (a jWs5 jWC7) jWFm) jWO2)))))) (b 33 (b 30 jWAR5 (b 31 (l (a (a jWs jWEv) jWCS)) (b 32 jWn jWB9))) (b 35 (b 34 jWDJ jWPL) (b 36 jWfw (b 37 jWLa (l (a (a (a (a (a (a (a (a (a (a (a (a (a jWAys jWBK) (m 24703256 (v 8))) (m 25336088 jWE)) (m (-9186904) jWG)) (m (-13734875) (v 6))) (m (-16149184) jWH)) (m 2242107 (v 5))) jW6) jW5u) (m 3292805 jWQ)) jW5v) (m 847497 jWJ)) (m 1274517 jWP))))))))))) (l (j jWO6 (j jWPx (y (efD jWCN jWGj (l (a jW51 jWA7))))))) (l jWAR6) (l (j jWXv (j (y (l (a (a (a jWHt (v 8)) jWO) jWH))) (j (y (efE (l (a (a jWlA jWO) jWH)) (l (a (a jWs6 jWE) jWK)) jWI jWDm)) (y (l (a (a (a (k 1088) jWX) jWE) jWK))))))) (l (j (j jWIM (j (y (efE (l jWkM) jWI jWDm jWFE)) (j (y (b 1 (l (a (a jWXw jWO) jWH)) jWs7)) (y (efD (l (a (a jWbM jWO) jWH)) jWI jWFE))))) (j (j (y (b 1 (l (a (a jW52 jWO) jWH)) jWGY)) (y (b 2 (b 1 (l (a (a jWXx jWO) jWH)) (l (a (a jWZ4 jWE) jWK))) jWAyu))) (j (y (b 2 (b 1 (l (a (a (a jWHx (v 8)) jWO) jWH)) (l (a (a jWs8 jWE) jWK))) jWMb)) (j (y (b 1 (l (a (a jWs9 jWE) jWK)) jWFE)) (y (b 2 (b 1 (l (a (a jW53 jWO) jWH)) (l (a (a jWlB jWE) jWK))) jWbN))))))) jW9 (l (j (y (l (a (k (-1083)) jWH))) (y (l (a (k 1084) jWK))))) jWIC (l jWAR7) (l (j (y (l (a (k (-514)) (v 8)))) (y (l (a (k 515) jWX))))) (l jWAyv) jWAX (l jWAyw) (l jWAyx) (l (j (y (l (a jWkv jWB))) (y (l (a (k 271) jWL))))) (l jWAR8) (l (j (y (l (a jWev jWB))) (y (l (a (k 174) jWL))))) (l (j (y (l (a (k (-347)) jWE))) (y (l (a (k 348) jWO))))) jW0 jWAe (l jWAR9) (l jWtA) (l (j (y (l (a (k (-1079)) jWH))) (y (l (a (k 1080) jWK))))) jWAN jWEC jWAT jWBC (l (j (y (l (a (k (-307)) jWH))) (y (l (a (k 308) jWK))))) (l jWAyy) jWXz jWX0 (l jWAyz) (l (j (y (l (a (k (-553)) (v 5)))) (y (l (a (k 554) jWx))))))
private def bKF:=tree85 d (fun i=>[p4,p3,p5,p0,p1,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p2,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40].getD i p4) (fun i=>[(vs),(bka),(vD),(vXJ),(vFW),(vAX),(vBV),(veM),(vht),(vTT),(vQ6),(vhH)].getD i (vs)) vA 6 6 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (d 4 (d 4 (vA 0x22c415) (d 26 (vs 0x100420022c0040d) (d 25 p4 (d 24 (d 2 p3 p5) (d 2 p3 (d 23 (bKF 0x26488900e0c1831e14d2e39213f8db02feea2ffd8b9a845e4108921c8f685cc10a18b62909302082681d04820218f6d17a3ea6729a15ff15e7f8479d8900c943fd0c947ad01841590694091148c827103740cd0118361313c7861114d21acac2ba383060c7010214b2aa29453444080b00c092e6924522a0980408b142424a0b3c540b449b5bc16e121178042202740bac274f1a81a05b405a493bdf72b1a3b735187291b36822298f207c8f4c1d400e3207272387cc4139802cf89d75fab17fe7b8a59eeb1b48fb0d3c540b42d602584e81bf008450748b9804e9c1503459d51c96fca46cda088b23cf4e444080b00c092e6a62184451686948e0c1830c143c61bf9b102fc074af7de117b100420b3bc10d33062089826fb002003fcb04348cd465daf221ebaf7e096892d104b5dc77811ab4d1f839e023809b2e6bc005bddb3c223e626458f2514423a322a184453240ff1321bfe082fcd422e4215a0a24c181cb1020a203f210ca59498813603a505a9a084d080118a0a23c347a807e2fc13f81aa9f0c5fe3ac13f3508b914c181caed172f14d8a2102249d4189c9c23c5042684670c50551e53) (bKF 0x1c18306582a867454ccaaa30a0548c6c4c2c0be861114f21aea1b))))))) (bKF 0x4085c44bf9c3ef05234c802c3680b2f1e512bc074af7dc005bddb383c0775bf0cba8044b0349160fb1e69b01f26c65973e4b3fa262dc43d75efc04b5dc77028d079a6c07c8a3113a5dc870026cb9ae4f1e31121879c3ef05234c3100b0da026bc9724f402f1f0cb880472eb18f2a7573524b27971cd8b94156056d063ca9d5c1e50df3cf38f235c06680d103c78c445d1e07)) (d 4 (bKF 0x42e6cd0948abf3a374669e10cba098412bfd64a03fad4b2694488a982343e4b8a460cc48411f04f9b7ee29455f8480a81688ff065e0108a0ed829d0806817dc517c2195b32e8ad892b7056eb01b8f2920368222d0fe703fccfef147927c4b80cd01a203c419f1008a2fb8a2fed7597dc517f6a9c6c30d8b9415631e06f9fe17d2b67f435c8e9d31119878ad9d50bc93e4d40cb81a712ce0cbc81850bb319e62eccaa99d14316039c233531cfe103797ffa212478f1888b03d3502ce0cbc81870cf31766554ce8a18b01ce0734c5d81dd0ac81d2f24240cb81a703c68c444a1e09) (d 4 (bKF 0x1738684a45679d1ba78432e826104aff59280feb52c9a51222a608d0f92e27342306624208fad5cc0f03fdca68ffe0bf5f52f55c94e1205489e40f5e197010881d63ac7407e0acb68069ba5aad3e02ae525a0e1c3121807933c4b7e6e0e07130ab03a202eddf24a79d1ba78432e826104aff592b5975b29448829a84649c4e683a0cc443c1e07) (d 4 (d 26 (bKF 0x1f3c17e07f9ad15dcd433e421128727b45cdb1442dd4189c998a447809304109a11823121107ba48214fecd57ffeeba0bf8a507fe31c37784867e0108a0ec9030829d0806888324697280a8168203c824288f040885476bcffc3fff6a362a1bb857839e06a03ceb817e7891bde06b80000041099f409213b684588793ea386b49d1f89e246f7b00ccb861cec02151daf303886558203334576d80fd5e4e08801d18b40011399180a69e2463843de3aeadfffe1ffc0229f655e377c4b803c57011a0e0b7e84110711743ca00018da8d1a05c86011d756ff00ab04ad9033401a202346a223a0f110202c03024bffef1fde38709c201f1ca9fff95ffd78000064430ec0013101d7e0d) (d 2 p3 (d 25 p4 (d 24 p5 (d 23 (bKF 0x26488900e0c183403c29a5c444a3e4a71b62e32d7ec439aa22039c81ed0172208421886c50424c0104026803a09c40461eea23fe484fe36c3bfd8b9a845e410cb21c8f685cc10a18b62909302082681d04820218f6d2012d74ffcf045168a49ce06f1964df15ffd91cc54ffbf4d6878e1c48edae9100000070397ecce708579cf6e0b0eed27c382cb4177fc02012d7403f25f39204bc6a728000820590bc5ee699b70588f53a800307e81800396a90002d6f861114d21acac2ba383060c7010214b2aa29453444080b00c092e6924522a0980408b12125059e2a05a24dade0b70908bc0211013a31d313a70540d02da02d24af758458da9e800c3948d9b41114c7901d3d23d3178386c0c1ac5055b899e51e98a812c089428275cf4e444080b00c092e6a62184451686948e0c1830c15e30dfcd8817e03a57bef08bd88021059de02e4ff42f01185cafe00eff949600a92abb603fd5bf2e8c8e4eaef23c345ffe096892d104b5dc77811ab4d1f839e023809b2e6bc005bddb3c223e6264d0f2514423a322a184456481fe26437fc105f9a845c842b41459ca1020a203f210ca59498813603a505a9a084d080118989a3c35ea717e09fe06aa7c317fc75827f3508bc87391ed0b93c51b122101122750311c9611e14104d0467104c531e53) (bKF 0x1c18306582a867454ccaaa30a0548c6c4c2c0be861114f21aea1b)))))) (d 26 (bka 0x6b45673509a2c433e421128727b45c811c85ba83139331488f01260825182311) (bka 0x2522b3ce8cd3c219741308257fac9407f5a964d289115304687c9711ba5183312))))))
  h (by decide +kernel)
end C335
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uC4D {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.p.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let aux0:=min 0 (4*(k-r+w))
 exact ubX.IP.C311.test (tYrA G L T a aux0 b c e i k mG r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨hrK h,hrG h⟩⟩,⟨⟨hrA h,hrO h⟩,⟨(show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨hrM h,
  (show 256+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨apY e v i src,
  apl r w hw⟩,⟨(show (-1536)+aux0+(-1)*yT≤0 from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega)),hrN h⟩⟩⟩,⟨⟨hrW h,⟨hrD h,hrE h⟩⟩,⟨⟨(show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-95452030)*b+(-100000000)*v+24703256*k+25336088*r+(-9186904)*u+(-13734875)*e+(-16149184)*w+2242107*c+100000000*T+(-12188005)*G+3292805*z+501711*L+847497*xT+1274517*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨(show ((-64)+k+(-1)*r+w≤0∨(((-128)+k+(-1)*r+w≤0∧(128+(-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∨192+(-1)*k+r+(-1)*w≤0)) from (by clear * - bin;omega)),⟨ap4 k r w,sep85 mG 1⟩⟩⟩,⟨⟨sep85 r_half 128,⟨sep85 r 257,ubK v⟩⟩,⟨ubK b,⟨sep85 r_half 127,ubK e⟩⟩⟩⟩

theorem uC4F {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.p.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let M_m:=u0
 exact ubX.IP.C313.test (tYrA G L M_m T a b c e i k mG r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrF h,hrB h⟩⟩,⟨⟨hra h,hrT h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨⟨hrG h,hrA h⟩,⟨hrO h,hrb h⟩⟩,⟨⟨(show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrH h,hrM h⟩⟩⟩⟩,⟨⟨⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),⟨apY e v i src,
  apo k r w eq⟩⟩,⟨⟨apn k r w eq,
  apB h eq gap vv⟩,⟨(show (-256)+(-1)*xT≤0 from (by clear * - hx;omega)),
  (show (-256)+M_m+(-1)*L≤0 from (by clear * - ma0;omega))⟩⟩⟩,⟨⟨⟨(show (-512)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega)),hrN h⟩,⟨hrD h,hrJ h⟩⟩,⟨⟨hrE h,
  (show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apG h vv,
  (show 1+100000000*i+(-95452030)*b+(-100000000)*v+24703256*k+25336088*r+(-9186904)*u+(-13734875)*e+(-16149184)*w+2242107*c+100000000*T+(-12188005)*G+3292805*z+501711*L+847497*xT+1274517*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show ((-256)+G≤0∨(-512)+2*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),⟨(show (((-255)+G≤0∨(257+(-1)*G≤0∨((-256)+M_m≤0∧(-1024)+(-1)*yT≤0)))∨(((-512)+M_m≤0∧256+(-1)*yT≤0)∨(((-768)+M_m≤0∧1536+(-1)*yT≤0)∨(1024+(-1)*L≤0∧(768+(-1)*xT≤0∧1536+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=256;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),sep85 mG 1⟩⟩⟩,⟨⟨ubK r_half,ubK v⟩,⟨ubK e,⟨ap3 k,ubK b⟩⟩⟩⟩

theorem uC4H {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.p.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 exact ubX.IP.C315.test (tYrL (0:ℤ) L T a b c e i k r u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrQ h,⟨hrR h,hrC h⟩⟩⟩,⟨⟨hrF h,⟨hrB h,hrc h⟩⟩,⟨hrT h,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨hrO h,⟨hrH h,
  apa⟩⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨apu,
  (show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega))⟩⟩⟩,⟨⟨hrD h,⟨hrX h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-95452030)*b+(-100000000)*v+24703256*k+25336088*r+(-9186904)*u+(-10620589)*e+(-16149184)*w+2242107*c+100000000*T+(-12188005)*(0:ℤ)+3292805*z+501711*L+847497*xT+1274517*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨hri h,
  apV h⟩⟩,⟨(show (((((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(256+(-1)*z≤0∧(-1)*yT≤0))))∨((64+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0)∨(64+(-1)*k+r+(-1)*w≤0∧(256+(-1)*z≤0∧(-1)*yT≤0))))∨(((128+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(64+k+(-1)*r+w≤0∧((-256)+(-1)*xT≤0∧(-512)+(-1)*yT≤0)))∨((64+k+(-1)*r+w≤0∧(256+(-1)*z≤0∧(-1)*yT≤0))∨(128+k+(-1)*r+w≤0∧(-1536)+4*k+(-4)*r+4*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),⟨ap3 k,ubK b⟩⟩⟩

theorem uC4a {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.p.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C335.test (tYrE G L T a b c e i k mG mG2 qT q_div r r_half u v w xT yT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨hrY h,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩⟩,⟨⟨⟨hrK h,hrG h⟩,⟨hrA h,⟨hrO h,
  (show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩,⟨⟨(show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega)),
  (show c+(-1)*G+256*mG+(-512)*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*c+G+(-256)*mG+512*mG2≤0 from (by clear * - hg heq hc;omega)),⟨hrH h,hrM h⟩⟩⟩⟩⟩,⟨⟨⟨⟨(show k+(-1)*r+w+(-64)*q_div≤0 from (by clear * - hb;omega)),
  apFj k r w _ hb⟩,⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩⟩,⟨⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩,⟨apW k r e w a _ G b v i hi,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩⟩⟩,⟨⟨⟨hrN h,hrD h⟩,⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),⟨(show (-1)*qT≤0 from (by clear * - ht;omega)),hrJ h⟩⟩⟩,⟨⟨hrE h,
  (show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨(show c+(-1)*G≤0 from (by clear * - hg hc heq;omega)),⟨(show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-95452030)*b+(-100000000)*v+24703256*k+25336088*r+(-9186904)*u+(-13734875)*e+(-16149184)*w+2242107*c+100000000*T+(-12188005)*G+3292805*z+501711*L+847497*xT+1274517*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,hrd h⟩,⟨(show ((-511)+G≤0∨(-512)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((769+(-1)*G≤0∨(-767)+G≤0)∨((-960)+k+(-1)*r+w≤0∨((((-1024)+k+(-1)*r+w≤0∧1024+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-256)+(-1)*xT≤0))∨1088+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin2 bin3;omega))⟩⟩,⟨⟨(show ((((-255)+G≤0∨257+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-256)+(-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨(((-64)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨((-128)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-1536)+(-1)*yT≤0)))))∨((((-192)+k+(-1)*r+w≤0∧(-768)+(-1)*yT≤0)∨(((-256)+k+(-1)*r+w≤0∧256+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-256)+(-1)*xT≤0∧(-512)+(-1)*yT≤0))))∨((((-320)+k+(-1)*r+w≤0∧320+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨((448+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(((-384)+k+(-1)*r+w≤0∧384+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=256;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),sep85 mG2 1⟩,⟨sep85 w 1083,sep85 mG 2⟩⟩⟩,⟨⟨⟨sep85 G 768,sep85 k 514⟩,⟨sep85 r 513,ubK v⟩⟩,⟨⟨sep85 r_half 255,sep85 G 811⟩,⟨sep85 r_half 270,sep85 G 809⟩⟩⟩⟩,⟨⟨⟨⟨sep85 r_half 173,sep85 r 347⟩,⟨ubK i,ubK e⟩⟩,⟨⟨sep85 k 511,sep85 r 511⟩,⟨sep85 w 1079,ubK b⟩⟩⟩,⟨⟨⟨sep85 q_div 10,ubK mG2⟩,⟨sep85 mG 1,sep85 w 307⟩⟩,⟨⟨sep85 k 165,sep85 r 170⟩,⟨sep85 q_div 7,⟨sep85 k 276,sep85 c 553⟩⟩⟩⟩⟩⟩

theorem uDDj : Rules53 .p 256 ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC4H h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uC4D h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uC4F h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uC4a h lev hb hi cost
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

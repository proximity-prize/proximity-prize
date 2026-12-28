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
private def bkDP:=rows85 41 0x1208d050c00c0bf969e00499f6ac90024313bf7801923e5c3400833f1dfe005b126e7f00228ed10e80626f567fc0263e11ffe016c53bb7f0114e68fff80be36b57fc107e8f8ffe0eed9057ff0eed9057ff80002c4fc54000124e3d800008303150000ad47f180005f5e0fc000368633e00015a203300008aebb5000041778940003119a700001048b23000091a557800071557ec0002fe36c600017d7c71000143ef7480009ccd1d40006dd571a0003893e0700018777228000dd246680004122c8e00028eab5e0001d041558000bd619dc0004d68592000395099900014d94d30000bebd77400001402fe000687e76b0003169af980013b09c0c00087eca16000421407100029790b00001d85ea14000f738eba0004ab34bc00033a27ab800108d799c000b8c669600053c1bd700028f80660001c07be54000b44f828000715533f00023186098001336952c000a60c29a0004d688990005d946db8000072688c001740db98000a8247850006088441000207304dc0014d00546000a5e42c1000790172180024d33d54001eb60302000acc4b0f0004f018b5800306974a4003848e4f2001016b603000932820a80074ae32ec00314fd0c2001dcdb8e7000d9af3b9800772a1da40046d0cf5e002d998dfd0012ee0fb3800f8d6422c004a7ca34e002e94f22b0013b46f788009123a754004227176e004ec67b570020655d01801031e022c00f377183e0081a1cf57005968e5ed8000242fc4c0001dcc9060000bb2cad0000667870800023ecc4c02cb4177fe0108d799ff0083914397804ced44b0c0282afa45200010a66a90000eafe528000626f5640002b7e0dc00010ab21002d2085fff800082ef12c0004c7c23e00034c0623000115d76a8253e51a7fc1f0df6c7fe174a7915ff00001cf303800131f08fc000f3320d60005effcc100020d2c7f80018309be0000b0683e6000462b5731c247279ff80026c4ca9c0010c31146000ea3801f00062a805b80033da52ec001f6eb2a6000073cc0f46d0cf5fff80040caba00003b9b43f20000a5a00e000056880c8008c5ea49c00742d942e00241a1f0b0015ed8b43800d63a8c1800002fadb20001b006b80035a4e8ff80120d0f85c00035e327600052ba71b0002faf76080861c467fc001b76eff800094c86f30005a3bdbf800220129c40012d7d1860009809ab9000565f56080002d2085c00015b642e00109662e10008e7fb2280005a875f4000506e134000053985e00002459778011e1a2ffc000b83e2000007f986fb0002faf698800025b7eac000077324000016c49b900080954f7800689a750c003b9ac9fe000076dec2000020b9440000eed90540006744f560000cfaceb000374919a8001016b600000acc74540008d0aadb0004024e1a8000be36b540007e1596a00030013b70001ea2d4a8000c4669c40005aadc4a00002b9e8f00005a9dc0800020b944400720192ac0035a4e8ff0003ae5ef000001b2f53400031f33fc00005a8633002cb4177f8002b8ad2c40018d4366e000f86fb6300014d00540000b2cb62c0026b9dc0e0011e1c795000035a36a00088ceb0000016cd1d5400c004edff000bebc1ff8005662587c0008ea908001ea2d4aff00004299aa00c6a1b37fc0004ab5cc200004539a300002b6c85800003a28bc0f86fb63fe00019f89840000edc95d8000bebe38c00003c59760008c56ae70001c555fb800041638680008a463260001b4f0070011e1a2ff800020bbc480000e09c020000243f19000012b7aa80000a3f3e40000f5edda00001cf3030005663a2a8020cfc77fc00069d8256001a5040b70005f5e0ff8000e8390b800023480c600000beb6c000405ad808008089874000156c4134000135a1640002faf07f800020cfc74000047848c0011e1a2ff
private def bkDQ:=rows85 42 0x464c016d00100b6a72c004d7c6cff00186347cb800551d3a7f00140d93be400482341430016412a2340049564d4f001a51beddc00546d576d001a8e4dc3c0046d0cf5f001e572a3080040f5cc5f003e1d407fc00d869c3cb002411a0a1c01dd1f77ff0057ecb4ffc0317fe17ff00ee8fbbffc04490bf5ff0109a969ffc042bffcdff017fc5db7fc0506e135ff03d521bdffc11b6b64bff052d4bc27fc29344151ff1c247279ffc69a5a19fff2a36abb6ffc0000fa0d0800002547921a8e4dc3fff46d0cf5fffc00015d5609000063761640001b5b0f10000795f57c0001dccb9e00005a11a4c0002e6ca270000adf81cc0002fa94c20000fa7a80400025cdd730000960708400039aceb40000a609e2000036b61e30000a952fcc0002a3bd630000bf2630c0003cafabf0000a644b800003169af900011b6b6480004e4b01900017dd15780005d64ecf00010892f38000772ccfd00013ada4f4000da55c63000271902dc000016423400020d638e0000daece21000214c04bc000ac95034000477df244001b49ef7300051db0dac00100918ab000009390a000003cab9e00000dae164003e4636970009ba658bc0035ecdf570008c5ea49c002eca36df001c13087ac000057ecb400001dd1f74000054141500118bd493c00009390a3000020d3ab800000ed6cd00004fb66ac000192e46e00005477ac400001bfa2f0000bae4cf40003e75eed0000c3a1a040002faf07f00009f9164c000215ffe6000137c82dc0005304f11000138c816c000783b95900000a1c9a400054131fb0000005f01400003f245f00023a3a8cc000cc2aa6500038b30384000b0e83a30002dd79514000dbc15c500001a643d8000049c851000015739ac0013a6a133000449b958c0014a4b811000466e6bbc0000cc314700003870fec0000e1861000003e8e6ac0000dad87800003eb2470003141adc9000ecc4e4200001096779001b09c416c000134562b0022cb59bc400003ba3ee000084b9c3c00020bf6fd0000af67f4400020f11fb00009431ef800047376cd00001fd1c94000053985e000311f27cc000ab9647b00028ed86d4000b6f4397000233735dc0000c6fc9c0000212cef00000a730bd0005333144c001c5981c300077273e74001237562e00007882718000187434000006618a3c0001415bd9000041a75740001a983b700000e4d11c1b782b8bff0000dddd8b40002d69221119b9aefffc0007694b980001c563a4400061e179b00014c8970400009ab4e7000024fb1ac000830043b0002982788c0009be416f00000dfd17c0001a186ab000056fc0e400018bdff50005f4e89bc00105183570000d449df4003b939f3b036f05717fc00002c44fd000175c99ec0006e652970001b782b88233735dfff000004d51e400007a83f7000015d87ec001ae1450500081c87a040006e9acdf0000426a5a400000760d40002faf07fc1c563a47ff0000c73f0f400022e3d82000023bcd8c0000a2afe1000029a93ec001001b5af00015a169a80022485faf000e24b33640001bbbb1600007a03e9400016086eb0002f8ffb640000146b530000a1fefc4001f3447cb0001097387c000533314400004aed2a800010788fd000003b06a400001bdd740000039344400008d869400032dedf60000a66628900009b58788000053527d000002e6454001c531a5900017651b6c00319af29a00008ba3f5c000028d6a70002b42d354000055c53b0011e1a2ffc00773593ff00017d4a61400180bc06b00003430d5400009682a70006615532c0002a098fd0000613297400015a8fe3000021352d000011b0d290000072688c0007a16e4e000770d7970000037bae9000001dad9800004b41530000353076c00001439340169042fffc000bb28db700016de872c0000b482170000a0dc2680005f5e0ff
namespace C1115
def p0:=vF 0xcb8451405c02
def p1:=vIo 0xf63a0c8088
def p2:=vG 0xc88451440809808
def p3:=vF 0x8b8451440c02
def p4:=bkDP 0x1322bf85c0a317af863ec90e0b5e77c07e0a15f5088555d45b44688eaa1bada271620715f503ffe919d312
def p5:=vW 0xc88458451440809808
def p6:=bkDP 0xcd9ce427fb646d15c47f20b1c32c1bf205a540444f82058748414024824584058a501c40f
def p7:=vDH 0xcf8458440419409408802
def p8:=bkDP 0xcd9ce427fb646d15c47f20b1c32c1bf205a5c4f8205a34004014024824584058a501c40f
def g : Lean.RArray Formula := (efe (l (y (b 18 (b 9 jWBRq (b 13 (b 11 (b 10 jWAL (l (a jWBRr jWP))) (b 12 jWFo jWGX)) (b 15 (b 14 jWIS jWTH) (b 16 jWTI (b 17 jWj jWI))))) (b 27 (b 22 (b 20 (b 19 jWv jWBRs) (b 21 (l (a (a jWr7 jWP) jW38)) (l (a (a (a jWW jWG) jWf) (m 64 jWB))))) (b 24 jWBRt jWBRu)) (b 32 (b 29 (b 28 (l jWz4) (l jWpV)) (b 30 jWBRv (b 31 jWBRw jWKJ))) (b 34 (b 33 (l jWpW) jWGR) (b 35 jWDU (b 36 jWLn (l (a (a (a (a (a (a (a (a (a (a (a (a (k 1) (m 57947579 (v 8))) (m (-54142892) (v 5))) (m (-85917901) jWJ)) (m 19090096 (v 9))) (m 23873978 jWG)) (m 1897220 jWH)) (m 60850860 (v 7))) (m (-25771198) jWP)) (m 8580883 (v 6))) (m 781165 jWD)) jWOG) (m 5123 (v 0)))))))))))) (l (j (y jWdw) (j jW0U (y (efD jWFe jWUD (l (a (a (k 4) jWP) jWBF))))))) (l (j jWVe (y (l (a (a (a (a (a (a (a jWxI jWK8) jWEQ) jWN3) jWyU) jWT4) jWxJ) jWV))))) (l (j jWRx jWBRx)) (l (j (y jWBRy) (y jWBRz))) (l jWAqy) jW9 jWLP (l (j (y (l (a (k (-76)) (v 9)))) (y (l (a (k 77) jWW))))) (l jWAuu) jW0 (l jWAux) jW8 (l jWAB2) jWAZ jWAa jWu (l jWxK) (l (j (y (l (a (k (-77)) (v 9)))) (y (l (a (k 78) jWW))))) (l jWAuv) (l (j (y (l (a jWQX (v 3)))) (y (l (a (k 52) jWd))))) (l jWAuw) (l (j (y (l (a jWC5 jWP))) (y (l (a (k 513) jWf))))) jWeU jWCt (l (j (y (l (a (k (-100)) jWG))) (y (l (a (k 101) jWT))))) (l jWBPO) (l (j (y (l (a jWQO jWF))) (y (l (a (k 53) jWN))))) (l (j (y (l (a (k (-186)) jWP))) (y (l (a (k 187) jWf))))) (l (j (y (l (a (k (-110)) (v 9)))) (y (l (a (k 111) jWW))))))
private def bKD:=tree85 d (fun i=>[p1,p0,p2,p3,p4,p5,p6,p7,p8].getD i p1) (fun i=>[(bkDP),(veL),(vO),(vB),(vg8),(vJ7),(vVN),(vEs),((fun t=>jD (t%268435456) (t >>> 28))),(vGN),(vba),(vF),(vVR),(vBw),(vTW),(vlx),(vB7),(vG),(vOS),(vAv),(vNW),(vNe)].getD i (bkDP)) vA 5 4 5
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (d 5 (bKD 0x110c30c63dc89ffe43be41690239231f915c31007b8d00201404a092c206980b33be7ca3ce20386202383c582342068123ec004edffe2bff516a57ff05b8e3059c4279403f007c056d300063e5946400773241c017f176eb8018009dbf445c0b680f516a57934e8026cf33fe802e2075bca2446204303c02a863cfe1e6256f89bd59ffe13f8849ee4a184fe4163865077e00000230b10aa50ce10642380666f1b502416386521048b23c035a4e8ffe01ad1b530189bd59c4626f5670d1ed017c017ec94f3f24b13c582342068123e4cb96d05ff73688bbe0ffc2b0281bede717b6480ff382857ea0885096f40d10ea90c302eae88e2ca33c8242b0382f1c8bdfe42ce41690238f07e06e7e452f5178ee3400805012824b081a602cce565438b880e1880980ee13207f91b389d9080788de0a03f37816ed9300a15fa8221503fc23440ae18803e1aa430c0ba70a3a22c24b905e942e870ce890f2098d40ea0993c8d87c57f59fa81fcc0a0158238a71b2401433101e382d6a022144273a7acf046881d50861805d0e141d11960db00b8890eb098d40ed13901ff596a66fff03f80c5500b7e1f721000d7d4b43e28602390857c4279405700735d7e3c009cb0307e0d2911702d6d65a99bff900d65a99bc80c44e8d1e004856092f03fc80256011d7891218a13a0e2725cd3877e6f02deb89c3138f988472862086b10000bd0d3e0035a6b5720d7d4b43820773241c00e56d06e01a50445c016947e6f02dc1943b77de2213ac243f038d14208b118316a0bfa0b00ffe43be413c66030918fc8ae18803d8e91056125840d3016677cf9479c3e70c404b072c427f718cd2fc2ff4203f0f80ada60bf2108f805659a34242247c07b8379981124c208bddf087132037e9e060c904fb5f699c7f109d3111bc1cc2608603140c1d206c12178a1121aca0b615daff85fe1ce9b0c7714adb90784fe0936378b0efc813c6103121283c00c484a0c0213f0cc6205b0aed718d001005504d60bc5807437120c41ce9b0c6e7cfa081080e920719787caf1fe23f03f369c7303feb07fe7ff887e02024d33d56494807e4a4420a4980bc81787caf193c21e22f580d60ffcf900c67bd1700cf8bae2f41c7b3806da2446204283afcfc41b9a101fe246955ffef3582f17fee015643b6e1df802b34015643b6e067c077c48201a0428026b05e2e226ca02ac876de68912080dc0e4aba09097e011bb092941c708a90a4f4a29806810980028058a0863a694faf41556592c81f3481e2783a107c34c0fe45429f01201015201f8a915b0fee0da080d042cb629ddb2714011284cf9ba8c35bb59084e1878ae0e7f86fe8f02f7dff047414127a1010302681107d5104a7ff0bf815cd5507c6be02e03f32eff833a01f99d300aa2094f94101a08580e03f32ec89b3015cd5507800c748291802a0b9d83900e8c4faf95908d19889000e31) (d 5 (bKD 0x110c30c63c7227fc0bc0867e40b4b89f19011c68008028049048b0817b01ad19ab220048202003c582342068123f622bfd0b92b3921310859e00acd11f060aabfde022448201aa21c2fee62fb825e84e8e7484baa5a21388202b03841460880e035431e3a102cce39cce4053c08f02bee9b8c1db201691c4f878d00040050024209058401622501b6101301e2c11a1034091f991cb6afb9b445df7e146050046e1089c6c9007f87053cb79b50110a286881d50861805d17441c52519e61215c1c936e15014fcc78e44ff81e810b3c8169713e39c4e390ce3400401402482458406980598c4ee85274407104049078b046840d0247cc6a1b37ff15ffc37db1fff011e123411b84226c5965b170552fd5f338101ac0008f091a0af8000002c4c4669c602bca64379c00cb383b7231a86cde415b642f0047868bffdf86fb6388135cee07ed1fc0b18ca54f19141072048091f10c78e44ff817817010afc8169713e320238d10500920916102f6035a33564400904040078b046840d0247cb115fe85c959c909cd19c8423f0056688f829d0a053011220942545d84386631d7df06524e4bce284b5af442710405d078a1121d1009181feb9b18c78afc783f037c48c1a7200480824efcc0aff221f69b8f71a00402d6102c4c02e6d8ba74e1878b00f31d20414abc0d2dfef1ac8ff8fbf031b3da743e045b00166781100570c401f081ef1ac8e100adb217c047868bff80011e12372811ede98a023c31ad5402547d3fd9c0c4669c700217a8791a8e4178272a165cf4f56b5ff19be8380336e249ec008039d204d482007071f4f840a7ab5ae1410068084c1bdf158b003bd9db6ce0124743701f3ea203a839b70a80a7e3c1f23ffb40500201e080a1b8956b98788fa0301fca877a14abc0d2ff811caa02554a50691525140a302ac01e0255e06969a1005735541e03e06bbfc5d61c908911080da0ee820aaf380c0c2d2c207f85b0d6d9fee955c95d0afe021aefa0eb3a082abc1a78000000c532d1764ffc4cb3bd7865b0d6d9081cf303c17d783ff000beb6cc60265a2ec98947c033007c99de24082ef12c05117a5417e783f037fe32f950d780a55b8637fc08f2a4d4880783f03794101a08580956e18d9009ca859700063c322f00956b987d00295f8a185908911888f00e33) (bKD 0x2e6a218618c7ac1067e3b30f8804f0041818ac0074a351e8100d1e73645c0b40e303ca305de25ffa3be00aa2094fc01f78b52d01e060686502030e1a01c690dfe0bbc4bffc4ff00b61adb7700b61adb70cfcc900000500b3050cc264731f20ad0000beb6cf024a224a10091a557f0055fb95cb002b73708b302ea71d2f4448904087078b046840d0247ec457fa17156e210b3c015973ce0014ffc59637f6dbc0448904035443844d90a17acd645c40eb71426d040550780550c7841941d07740a09fe2b11c7dc26f0209b3f38041908e30cfe010c42a94381895849b10622bcd743c20f10bd025a225a1147b405f05fb253cf9427904078078b046840d0247d1d3a0705ff99f4b0ef07fc8c96f4028d693bee40c04a67f8477bd0afc0000008e25f505bc26f96536f12b6239601be52b211d694a7d0486e0704c78e44ff1dea9c6f89863b630b3c816980025246c7e421ffe4ab38d00100500920916101a601668407104053078b046840d0247e11af33ff83ff54bf57d06ff1734ec1ff500beb6c8084a8d9a70ee64839c9580474000beb6c82bf0000001844177896a4dfd6c6028f8066604235e67880e7981e0bebc1ff962e69d821f31cd2d822f5f7560552fd5f1cac6f19141072048091f118305a82ff4167817810cfc813c6301313e320231d210530916102f6035a335643e090404407b19ee319a5fdf42392b0e484790c6002b219a30c47c029d0a05300448261045eee30870298c75f7c03292725e1a284b5af1109d6111a81cc2608613140c1d206c12178a1121a151880c2bff3a6c31ffbca877e809c94ca8824451ab78915094500a300ab180e74d86389a10027668cf580119937ed981aeff175a224482036038bd619df8cfcef80ff47bb32fff00624f2f70f3805640ae01893cbdc01a58248f68203410c0147bb32e414147dbd803680b9960e29005dc215b88509880f40e104260ff8ff1f7c0101ffbff0864f4b07041033ba082abe0ff6960923fe23f023727a0e0bf00e0e3e9e0ff33e06f80b83a3aaff811c03838fa7b01a58248e5040682160383a3aad00dd0d6eb0003a0e0ec9c755908509889100e6dc2a029f88a817e2a41df01201011c5489c734101a08596c53bb64e280225099ec841f0d318d02fe7b59084e1878a60e9e114080c804062f908ff4e036fffc01529e202aae31))) (d 17 (vTW 0x1070bb7fbfc67e0146de7e2219f0000011151b8d5b67f811c028dbbbc0d808385dbfd8000140300fd4e62c00684ee17fc06841f7cc051b8d5b648055ad29228da321b020051bfe8fb90048fa730d31e6af980) (d 3 (bKD 0x645041c8120247c431e2050afe3975fe1dfc42bf80462154a1b8a401e2f0189764ee03975fe1c61cee87d99e10de812d112d0947b405f0bf64a79eedae7320c509d4101cc1e00582006800844010381387c004edfff15ffd45a95ffe07f91e63834e05c6334bf702fadb3823f00000038482ef12e74fe8eed001c4cb38014e6282840a79ff80618009dbf11284a8bcdea2d4af0816c4f848c277166628261fe28448609) (d 3 (bKD 0xa2a0cb8458451405c0203e3c20b074c78a5258fbc47f833f1dffe26f82c64c02e818d4366f077d4101058e1aeaba20135b074c0024d61c18005965b171094c0aece6374401067e3bc8020cfc77962a831e709ef342850488e078b046840d0247cd4db44bf0dff3274641217713ff0a505464813b19ed5ce0af1cb4cf4fda8110a2ae84b9b445dc26f500e3e2d510dd1b4438a946794486c0750c7998b046840d0247c8e8741ebca89f23216f4025e1c8188bd3d069b00000011c12fa146f812fe04096b1eaf08ad82d89cba47c62b20475894a81848660754db854053f0828c1101c11708b08a288180407c7a863ccc582342068123f323aa2305cbdeb996caeefc28c0a3e48e4bc0029f0c2992ceda808850aba088dc21138403832efe0ea84374368838a4a33cc243303aa6dc2a029f98f1c89fd6c8da2b01fad91b45619f20b4d01227c1d47003fc3a441404a092c2058a785c3b6e003ee9d7680e1880b00f1608d081a048fa227) (bKD 0x628a31e3913bccda059833f205a5c144b3fb07324b23c007dd3af58d00100500920916101624e7df947d101c4101501e2c11a1034091f1622bfd0b1356a8ce0b881d6ec42167802b2e79c05ee0e43298de65b8089120806a887089b2424fcf6d109b4101681cc7b913fc213fd4b71b01510c33f205a5c56ff2eb12351463c68e55d5f38d0010050092091610c0b62ebc10476fbf8407104061078b046840d0247c588afe840fe31f2ca3c4216700ac80fc95888c3207cdfc5dbac08924101b443889b402b2389a15271099426cc405b0731e3913fcd74fb9cdcda4e1edd8142cf205a61008c30dc7e523400442482444801d93c052e596fd35219e32c4ad1e0bfc901e4101941e2c11a1034091f2c457fa175fc5dbadd8dfdb6f6210b3c015973ce064276becc448904035443844d936cb8d4b14c6f32dc909c41016c1ca2a01420b074c786957625bc47fc4deacfff137ef60819c129815d9c2f74129f28d3c1df0000000471018855287700e84457b000dd04a8b0010c31147539601be100c4deacf200c4deacf21d6504b54c667344890489c078b046840d0247cd4db44bf0dff3274641217713ff0a505464813b19ed5ce0af1cb4cf4fda8110a3973688bb84dea01c7c5aa218602e974438a946794486c0750c7a18b046840d0247e3a1d07af2a27c8c85bd00978720622f4f41a6c000011c12fa1cbf8196b1eaf08ad82396006f852b20475894a698485d07acc100c5dc3da0348046bcdb854053f0828c1101c06a8f43d71b0f1a7cee785286d742bfdcec7f983c9c1ee7ff84ffb2e991a847fe66c1001b00000020272aca461c359fe08100ee6480301dcc9000090bf1303b9ac9fe112707b9c224e0f7383022c65b0414a1b5c393d4e87e15fe1fff91bece16c4c8c6440db3908d799f8e05f95b0d8bff829d743a63ecf681fff38694ece8f30e30e03b9920f9038c78b2c661ded9808172d4a7e38098584c609430a3e40568401b3da078401b3da078219d13d5f928103091320eb40bfe9fde1fff83fe4e832fb382433131838461fa0a95838f623fb9ef29affdc19040c01ef24093e3ff07fc27633dabe177814dbfe8e684bf9b4014dbfe807f8271b6568c1bf00000068924093e3fed4846a930816cc3705cb9ef29ae20caa51b8014dc937fe492049f120169715b3c813b19ed5eb0495cfb01933f91136dd538e5fc1ffe4e47fa13951fff3802b21e27f3108e50c4109e01658cc3bb620202090a193940104878cf826941117005a1007a13951e1007a13951e09a70a000b88a87869123099260e757f2941ffe52c3601ff8e0293bcefd8f8a7a537ffce02c2c0ae3cc03b99200e4a7f6931003b99201e037ddfe95b6000000903dc4fbf50e89b6ea902253fb49054b0d807041217e270003b9ac9ff858a7a537058a7a53702020458cb7925dcb926dc2a029f98f168ed927fe27fc61706b8f185c1ae3785c3b6c167800000802b3d1b2828c4b200ff88b3faf88008d82a996c6347d560e2189590c0168ed92445a3b6490cb19415c019dc55d4e0fb88a7f412a4f1608d081a048fa243)))))
  h (by decide +kernel)
end C1115
namespace C1118

def g : Lean.RArray Formula := (l (y (efN jWh jW4 (l (a jW2 jWx)) (l (a (v 2) jWx)) (l (a (a (a (a jWCX jWVb) (v 2)) jWEx) jWC)) jWz jWI jWAE (l (a (a jWX jWx) jWC)) jWAK (l (a (a (v 5) jWA) jWy)) jWpO (l (a (a (a (a (a (a (a (a (a (a (a (a (k 1) (m 57947579 (v 5))) (m (-54142892) (v 2))) (m (-85917901) jWA)) (m 19090096 (v 6))) (m 23873978 (v 8))) (m 1897220 (v 9))) (m 60850860 (v 4))) (m (-25771198) jWC)) (m 8580883 (v 3))) (m 781165 (v 7))) jWOG) (m 5123 (v 0)))))))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bkDP 0x1012924451ab78000c81d8c257d218a2828c156066dc4933a1d54db09e64c971e067e971c90e9d10d)
  h (by decide +kernel)
end C1118
namespace C1121

def g : Lean.RArray Formula := (efG (l (y (b 11 (b 5 (b 2 jWAqz (b 3 jWq (b 4 jWm (l jWACS)))) (b 8 (b 6 jWEk (b 7 (l jWBS1) jWAq1)) (b 9 (l (a (a (a (v 4) jWZ) jWun) jWk9)) (b 10 jWAC jWI)))) (b 16 (b 13 (b 12 jWi jWBS2) (b 14 jWBS3 (b 15 (l (a (a (a (v 7) jWV) jWG) jWHv)) (l (a (a (a jWc jWD) jWT) jWJi))))) (b 19 (b 17 (l (a jWT jWc)) (b 18 jWal (l (a jWhu jWB)))) (b 20 jWBS4 (b 21 jWBS5 (l (a (a (a (a (a (a (a (a (a (a (a (a (k 1) (m 57947579 (v 6))) (m (-54142892) (v 3))) (m (-85917901) jWB)) (m 19090096 (v 7))) (m 23873978 jWD)) (m 1897220 jWE)) (m (-39149140) (v 5))) (m (-25771198) jWG)) (m 8580883 (v 4))) (m 781165 jWA)) jWOG) (m 5123 (v 0))))))))))) jWU7 jWAZ jWA0 jWAa jWXn)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (bkDP 0x19d095800a920e91499d0d87576e02682068420000500b0dd81364aa2595d90dc729fe3e20e9d20e) (d 4 (d 3 (d 2 (vWZ 0x3de0d89fee12abe2c9709548925865e000001412acd2f00001e0508f78362442b6c85c047868bff008f091a0000f022007811fe0ab1cda8095c2b9a462425060) (d 1 (jD 5087760 0xc436346781fc008f5b1ff0ab000016500a0ecb00d380f7ca00230537bdd020047ad8ef01ef94000a2d6f67810c388cffc2bf321800e121a38486ff002f1ddf07c04c07e0bd9b58017078addc) (bkDP 0x12ae132b01fe964a7ff0ab01950d4a03a5929f00f410342100001402c3761040c74d29fa553e20f1e20f))) (bkDP 0x4aba093cab5cc3c3af0092aaf29e62a448201a0420000500b03760410f9122d78255d668ccf880f9b40f)) (jD 4289040 0xe964a7ff885800003212559091555883103a5929faafc4f82ab1061cf303c0bebc1ffc09f9580028058500bfe0047a40ae05e50741c0fd7117c8078106062bc)))
  h (by decide +kernel)
end C1121
namespace C426

def g : Lean.RArray Formula := (b 1 (l (y (b 6 (b 3 (b 1 jWE5 jWe8) (b 4 jWJI (b 5 jWAs jWGw))) (b 9 (b 7 jWY (b 8 jWBc jWEl)) (b 11 (b 10 jWI3 jWOE) (b 12 jWI2 (l jWBTM))))))) jWBTN)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 1 (vA 0x224440) (bkDQ 0x2942ac19c4688f4019c867db5bb36866830412a53dd9e865d388e1c10e)) (d 2 (d 1 (bkDQ 0x1220349081c78d76e19e400669c910b0e83a38b949958db09c416e15a0e90738ef10174e1ae1150f1e10f) (bkDQ 0x10c94fe03694348819fc0e6c7a021929fc721aa9e4ecda14c8cb9c596c2839a5ff1df5197b1065d388e1c10f)) (d 1 (bkDQ 0x61806e9442daec3c33c44f539145b8e731b419a060812a22ffe2e7174710e1c20e) (bkDQ 0xa6806d28691035b7bfd8f4019c86ed9e7b36866830412a536db5c65d388e1c10e))))
  h (by decide +kernel)
end C426
namespace C428
def p0:=vTn 0x1ffdfffc49f28b
def g : Lean.RArray Formula := (efI (l (y (b 13 (b 6 (b 3 jWzP (b 4 jWBG (b 5 jWGb jWIo))) (b 9 (b 7 jWJY jWAhb) (b 11 jWAhf jWAhg))) (b 19 (b 16 (b 14 jWh (b 15 jWm jWBc)) (b 17 jWRn (b 18 jWTA jWJe))) (b 22 (b 20 jWC9 (b 21 jWB5 jWEm)) (b 24 (b 23 jWHo jWHk) (b 25 jWVg (l (a (a (a (a (a (a (a (a (a (a (a (a jW1 (m (-34338558) (v 5))) jWAv) (m 22894090 (v 9))) (m 27246823 jWD)) (m (-18550058) jWB)) (m (-49976515) (v 7))) (m (-8696765) jWF)) (m 8705205 (v 6))) jWBw) jWArq) jWArr) (m 483541 jWH)))))))))) jWRW jWdF (l (j jWPe (y (l (a (a jWFq jWEQ) jWK))))) (l (j (j jWEF (j jWPd (y (b 1 jWFs (l (a (k (-10240)) jWK)))))) (j (y (efD jWPf jWES jWMr)) (j (y (efD jWMs jWES jWAl4)) (y (l (a (k 30720) jWK))))))) jWAa jW9 jWABc)
private def bKK:=tree85 d (fun _=>p0) (fun i=>[(bkDQ),(vHx),(vUl),(vAy),(vG)].getD i (bkDQ)) vA 4 1 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKK 0x9084408e628c6180fe7a407f102c5cc3042ee0029a324c3172738040fd11fa237c068868b35606540a98212e624278ec301fe77ce204fb982d3be085de0014d19cb0081e89e88df00d106899ab0195015302330822258e461807e79c07f10203fe085dc005344f49ce01658406f80d10d166ac0ca815304204c40461e1e21c105d0150000f9cc3f4e584e702a6666e8aaa772e137800000278045f177f88af0ac3a0e8f88cf230a14bc158783d228227a5dc4654f87e664877809d01f3c81e388e52b8afd969dca89f4426f100558441851b0d29e2e29fa8414051c92c0e10f0ca3d40b82e81c3681e280e4628c7c6241782f9e901f88100fe080f97304d81092618bd3202fba0fd23f48df03452abf129829f747ec85974b8d24e16e2134422328ff18905e0bf9df388139b982d3be085de02ccaee81e89e88df00d1133f81cd80a7dd1f8d1927ef82b5a7b7823348202e8e46e6529781fcf380fe20407fc10bb800a689ea99bbacb080df01a25a2a8c93f7c15304268c3c4b1cc44ff39efc1ff1fa72c271c0a9999b91554ee5c26f0000002790af112900cf0822f8bbfc88190646cb41e07186d54f52500faa7809d01f3e81e390e9503ff4aeafd969dca89f4426f1084188e41c445589b5066806097b34c4382e81c3281e238f4a4a8817fa213711083112a2e2455859bb851c4b03843c7ec19a03054ecd310e1741c3661e250e4c808d0b105fd884dd402baac13cfaa13e241461a651eb910ea3ad2965ef8f8b3deb4fe0bd81e3a61e290e840a505440bfd109b8805588832390e2966ee1472db0828147412a111008b385d070e18788c3998a278c07fa5c11e87830e203f0044ce184dc402ac1b994a5e04930c5e8e6b682be257c48281475a29b61b85d088d9888b83f8c07fd2b8a48e0e6fa21378802ac2124c31791c838a36815f095f0905014720950444022ce0ba088e2088aa394001a0008b000409041f8b1141c5881ed08418ad545400fc00efe8807f1fcce0e04dc000005c2baac13c07166070e31cfc3dc1fcce0ec751277dc07a83f7c1b3017ece0721e81f4c47c9f3f1e300c2c0c157415e11df7c91e08c5cb113f007e12be2e01fc7a83f609b80000082baac12039aceb48c73f0f03d41fbc751277c03d41fb06b30861c0e43d034c47c9f38e8214903055d05423bef9220803d59135205fd884de7a15e036c49480cf012e2364481a18902f285dc0b4809d03e14c40451d59019e1620bfb109bcf42bc06d8929112e2364481a18902f285dc0b4809d03e14c40441d085640d4817f621379e85780db1252033c04b88d9120686240bca17702d202740f853101147309070f1603f10203f8729ef984dc047a0e53df3ccc8c101f3671ef7615d560985752fe341ed495655c4367c65b21678af3ae5f06cd1880da3c588a0e2c40f63b)
  h (by decide +kernel)
end C428
namespace C438
def p0:=bkDQ 0xa502d8e2570f7125d03c4a4470289e283061a35a6d25257b06681826d1917575c41060e1c20e
def g : Lean.RArray Formula := (efE (l (y (b 9 (b 4 (b 2 jWze (b 3 jWq jWz)) (b 6 (b 5 jWJI jWAs) (b 7 jWGw (b 8 jWY jWAC)))) (b 14 jWBTO (b 16 (b 15 jWGa (l jWk3)) (b 17 (l jWk4) (b 18 (l jWk5) (l jWBTM)))))))) jWAqA (l jW5y) (l (j (j (y (efD jWdT jWI jWi)) (y (b 1 (l jWzf) (l (a (a jWBTP jWAHi) jWO))))) (j (y (b 1 jWpK (l (a jWArt jWO)))) (y (b 1 (l jWBK8) (l (a jWArt jWO))))))))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (d 3 (d 1 (vJ 0x6044) (d 1 (bkDQ 0x408c115ad3dbc0ffb84021c2dc011c4e40c7791a07a6403d2e6eb9ddd0014116c82ad79b6092151e3d0d9a20e) (bkDQ 0xa51c415603b0a19346c2ec4061927db357d3900f35a5b409fc892c3782568d911f635e1060e1c20e))) (d 2 (vA 0x224409) (d 2 (vA 0x22440b) (d 1 (vD 0x110202403) (d 1 (bkDQ 0x102053b815c0ffbfc6abc2dc00e477e1e63a6600a08b712e6eb9ddd47c981f80eb7043d0d9a20e) (bkDQ 0x2940a7702bc07e34d4022670e46982de2001672cd68b6982fdbf7981f80eb80016ef3871020c0e1b30f)))))) (d 3 p0 p0))
  h (by decide +kernel)
end C438
namespace C442

def g : Lean.RArray Formula := (efO (l (y (b 13 (b 6 (b 3 (b 1 jWE5 jWe8) jWBRZ) (b 9 (b 7 jWMv jWcm) (b 11 (b 10 jWHH jWO0) (b 12 jWNW jWY)))) (b 19 (b 16 (b 14 jWj (b 15 jWBc jWPp)) (b 17 jWdM (b 18 jWzM jWdN))) (b 22 (b 20 jWdO (b 21 jWdP jWBd)) (b 24 (b 23 jWB6 jWBM) (b 25 jWMU (l (a (a (a (a (a (a (a (a (a (a (a jWBTL jWAr) (m 22894090 (v 8))) (m 27246823 jWA)) (m (-18550058) jWD)) (m (-49976515) (v 6))) (m (-8696765) jWB)) (m 8705205 (v 5))) jW6) jWArq) jWArr) (m 483541 jWG)))))))))) (l jWAKk) (l (j jWIv (y jWGM))) (l (j (j jWFx (j (y (efD jWTp jWI (l (a (k (-10240)) jWT)))) (j (y (b 1 jWdQ jWFw)) (y (b 1 jWdR jWsX))))) (j (j (y (b 1 jWzV (l (a (k (-13312)) jWT)))) (y (efD (l jWAqB) jWI jWIy))) (j (y (efD (l jWAqD) (l jWAqE) jWFw)) (j (y (b 1 jWpU (l (a jWV5 jWT)))) (y (efE jWAqG (l jWAKl) jWI (l (a jWPc jWT))))))))) jWBC (l jWpE) (l jWzc) jW0 jWAN (l jWBRg) (l jWAqH) jWAe (l (j (y (l (a (k (-684)) jWA))) (y (l (a (k 685) jWM))))) jW8)
private def bKL:=tree85 d (fun _=>(vAy 0)) (fun i=>[(vAy),(bkDQ),(vCL),(vBV),(vJ),(vbF),(vDL),((fun t=>jD (t%268435456) (t >>> 28))),(viT),(vZ)].getD i (vAy)) vA 4 1 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKL 0x318c641c5981c3fff0908115112e0dbc809e84881ce048ca46907025622b4074a91d01ae29931880923c428249ab1fb83ffe6099011a02c41bf507aa13e038405eb08711763e9522f1d8b92142294e9878943dceb00ffd2a45e382ffe6099011a02c41bf507aa13e038405eb0871176a2e48508a53a61e238fb4b589f83fe75504086083820438d304dc007a4e60d3401265c47c9a6d69eae6312f75f06c4529c3101347a940c98238105c82641240702f3c83fe6f905bc2ce204304a2474a381de6427e003d532a658e2e6499dd63e54d781b113668c3c4b1e63e07c97bffc681e0b0408075140dc768072ba8bc9aebbb4fd502aed7ff10084cef80016f8be6018900cb24030f0bcc98000001000956f4b8089f37678000cd6fee01ad2747e0430f0bcc10030ab2dc282aa055da0e0131d0b73c204dd610279fc30bd058707ffcc1320234058810e2e4137507aa13e038405eb087117638770b55f0a114a74c3c4c1ee1d63e1dc2d57bfc904c80234016280b904df501ea213e00e1005e8c21c117640a10529d50f1287da92717324e03f32e0b3d2871236602fd81fed089feb09b880418054cd0264e5054cd0275b5a0bf6fdf5f4f500f0ba4e1c30f1847a1c0783e17fff8d1e012c500c1b0403afcb7058f83000e548c106e50837ff304c808d01620438b904dd41ea84f80e1017ac21c45d88eb5c2f4161d253861e238f74010113a3aec2641bf507a829201e6c8d0e016a5eacc94b0292b12c73a9603d521bdc8830043b820bf1f57a62ff248e0bd808d04878c40651e7ce13202c41b7507aa13e038405eb087117623acc5c8c93563f702840468253a61e218f877880ba612f2e6252c1b7401a70b122c3a0e8d58b38b303867613882da27e144db3b2d9476c36b4ee4e7cec0198628f074e9878cc3dc2ae591ee03fa26d9d960ef2e6252c1b7401a70b122c3a0e8d58b38b303867613882da27e851db0dad3b939f3b006618a3c1d3a61e348f6084a40e2cc0e1fffd2b22002eb933df037923051c000000009e05780db0002c3a0e8fb1b6ac206c8801312f1e8c0015dc59eee8028206455c09d019e09d39880f43cad00fceaa88103820438d304dc007a608aa85706989e48bf4caf647e0c00932e23e449f9dce75f6ce084a6cc445a1f2789a0015c41a9081a020a2f4df20b782bc408a2474a381ff7426e003d1326654cb1c5cc933bac7ca9af03621820d9a30f1287ba008089ec74ac72080709030710c143e6121022a025c1b79013d091039c091948b256241c85680e9523a035c4f0430f0f87890809706de404f42440e70246522c958907215a03a548e80d7022a078218787c3cc63090889706de404f42440e70246522c958907215a03a548e80d7022a078218787c3c70e39029348c963ac112e295a324fdf86d880830c4008ab4e66200455b3a6a1336666825eb6c6bc02e03f9c04f65f4196ae8e21c3641e2c0f320875c07f1320bba83d414900f36468700b52f5664a58149589639d4b01ea90dee4418021dc105f8fabd317f924705ec0468243c620340f400160008900040b0403a000b000450002050201e2840e643)
  h (by decide +kernel)
end C442
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uCuJ {k r e w a H G c b v i p T u:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 128 H) (hb:H∣2*(k-r+w)) (hi:EvenHigh66 k r e w a H G b v i T):
 0≤Line53.price ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ k r e w a G c b v i p T u 0 0 0 0 e:=by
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
 let q_div:=2*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i)
 let aux1:=(if a≠1 then (10:ℤ) else 0)
 exact ubX.IP.C1115.test (tYrH G T a aux0 aux1 b c e i k mG mG2 p qT q_div r r_half u v w)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrU h,hrR h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩⟩⟩⟩,⟨⟨⟨hrG h,hrA h⟩,⟨(show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨(show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show c+(-1)*G+128*mG+(-256)*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*c+G+(-128)*mG+256*mG2≤0 from (by clear * - hg heq hc;omega)),⟨hrP h,hrH h⟩⟩⟩⟩⟩,⟨⟨⟨⟨hrM h,
  apAn h⟩,⟨(show k+(-1)*r+w+(-64)*q_div≤0 from (by clear * - hb;omega)),
  apIO k r w _ hb⟩⟩,⟨⟨apGM k r e w a _ G b v i T hi,
  apCA k r e w a _ G b v i T hi⟩,⟨apBv k r e w a _ G b v i T hi,⟨apBw k r e w a _ G b v i T hi,
  apBE k r e w a _ G b v i T hi⟩⟩⟩⟩,⟨⟨⟨hrN h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),hrJ h⟩⟩⟩,⟨⟨hrE h,
  (show 1+(-1)*mG≤0 from (by clear * - hg hc heq;omega))⟩,⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-128)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+57947579*i+(-54142892)*b+(-85917901)*v+19090096*k+23873978*r+1897220*u+60850860*e+(-25771198)*w+8580883*c+781165*p+100000000*T+5123*G≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,⟨hrd h,
  apB6 h⟩⟩,⟨⟨(show ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega)),
  apR r e w a v i⟩,⟨(show ((a≤0∧10+(-1)*aux1≤0)∨((2+(-1)*a≤0∧10+(-1)*aux1≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux1≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux1,aa] <;> omega)),sep85 mG 1⟩⟩⟩,⟨⟨⟨sep85 q_div 1,sep85 k 76⟩,⟨sep85 r 102,ubK e⟩⟩,⟨⟨sep85 r_half 50,ubK qT⟩,⟨sep85 r_half 42,ubK b⟩⟩⟩⟩,⟨⟨⟨ubK mG2,⟨ubK i,sep85 q_div 2⟩⟩,⟨⟨sep85 k 77,sep85 r 103⟩,⟨sep85 aux0 51,sep85 r_half 51⟩⟩⟩,⟨⟨⟨sep85 w 512,sep85 r 85⟩,⟨ubK v,sep85 r 100⟩⟩,⟨⟨sep85 a 28,sep85 r_half 52⟩,⟨sep85 w 186,sep85 k 110⟩⟩⟩⟩⟩

theorem uCuM {k r e w a H G c b v i p T u:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 128 H) (hb:H∣2*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r+i):
 0≤Line53.price ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ k r e w a G c b v i p T u 0 0 0 0 e:=by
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
 let q_div:=2*(k-r+w)/128
 let qT:=T/4
 let mG:=G/128
 let mG2:=mG/2
 exact ubX.IP.C1118.test (ubX.b 6 (ubX.b 3 (ubX.b 1 (ubX.l G) (ubX.b 2 (ubX.l T) (ubX.l b))) (ubX.b 4 (ubX.l c) (ubX.b 5 (ubX.l e) (ubX.l i)))) (ubX.b 9 (ubX.b 7 (ubX.l k) (ubX.b 8 (ubX.l p) (ubX.l r))) (ubX.b 10 (ubX.l u) (ubX.b 11 (ubX.l v) (ubX.l w)))))
  ⟨⟨⟨hrU h,⟨hrC h,hrS h⟩⟩,⟨hrG h,⟨hrA h,hrP h⟩⟩⟩,⟨⟨hrH h,⟨hrM h,
  apEH k r e w _ G v i hb hg src hw⟩⟩,⟨⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩,⟨hrX h,
  (show 1+57947579*i+(-54142892)*b+(-85917901)*v+19090096*k+23873978*r+1897220*u+60850860*e+(-25771198)*w+8580883*c+781165*p+100000000*T+5123*G≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩

theorem uCuQ {k r e w a H c b v i p T u:ℤ}
 (h:uba k r e w a H 0 c b v i p T u 0 0 0) (lev:ubJ 128 H) (hb:H∣2*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.even.zero H (k-r+w) 0 0 0 0):
 0≤Line53.price ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ k r e w a 0 c b v i p T u 0 0 0 0 0:=by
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
 let q_div:=2*(k-r+w)/128
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1121.test (tYrL (0:ℤ) T a b c e i k (0:ℤ) (0:ℤ) p q_div r u v w)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrI h⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hrG h,⟨hrA h,
  (show (-1)*(0:ℤ)+2*(0:ℤ)≤0 from (by clear * - c0;omega))⟩⟩,⟨(show c+(-1)*(0:ℤ)+128*(0:ℤ)+(-256)*(0:ℤ)≤0 from (by clear * - c0;omega)),⟨hrP h,hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,
  apFU h⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show k+(-1)*r+w+(-64)*q_div≤0 from (by clear * - hb;omega)),
  apIO k r w _ hb⟩⟩⟩,⟨⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),⟨hrE h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+57947579*i+(-54142892)*b+(-85917901)*v+19090096*k+23873978*r+1897220*u+(-39149140)*e+(-25771198)*w+8580883*c+781165*p+100000000*T+5123*(0:ℤ)≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨apKK k r w,ubK e⟩⟩,⟨ubK b,⟨ubK q_div,
  ap3 k⟩⟩⟩

theorem uDDK : EvenRules53 128 ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb hz cost
  exact uCuQ h lev hb hz cost
 ·intro k r e w a H G c b v i p T u h lev hb hg src hw
  exact uCuM h lev hb hg src hw
 ·intro k r e w a H G c b v i p T u h lev hb hi
  exact uCuJ h lev hb hi
theorem uC5i {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 1024 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.f.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/1024
 let qT:=T/4
 let mG:=G/1024
 let mG2:=mG/2
 exact ubX.IP.C426.test (tYrQ G L T a b c e i k r u v w yT)
  ⟨⟨⟨⟨hrL h,⟨hrI h,hrC h⟩⟩,⟨hrB h,⟨hrG h,hrA h⟩⟩⟩,⟨⟨hrH h,⟨(show 1024+(-1)*G≤0 from (by clear * - hg;omega)),hrD h⟩⟩,⟨⟨hrE h,
  (show (-1024)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-34338558)*b+(-100000000)*v+22894090*k+27246823*r+(-18550058)*u+(-49976515)*e+(-8696765)*w+8705205*c+100000000*T+(-19820218)*G+1338196*L+483541*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩,⟨(show ((256+k+(-1)*r+w≤0∧(-15360)+44*k+(-44)*r+44*w+(-1)*yT≤0)∨((-1)*k+r+(-1)*w≤0∧(-15360)+(-1)*yT≤0)) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et;(left;omega);(right;omega))),
  (show ((-1)*k+r+(-1)*w≤0∨(a+2*G+(-1)*k+(-2)*w≤0∨2*G+r+(-1)*i+(-2)*k+(-2)*w≤0)) from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩

theorem uC5k {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 1024 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.f.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/1024
 let qT:=T/4
 let mG:=G/1024
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 let M_m:=u0
 exact ubX.IP.C428.test (tYrR G L M_m T a b c e i k mG mG2 r r_half u v w yT)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrC h,hrB h⟩⟩,⟨hrS h,⟨hrT h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨hrG h,hrA h⟩⟩,⟨⟨(show G+(-1024)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+1024*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+1024*mG+(-2048)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-1024)*mG+2048*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨hrM h,
  (show 1024+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨apn k r w eq,⟨apB h eq gap vv,
  (show (-1024)+M_m+(-1)*L≤0 from (by clear * - ma0;omega))⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-1024)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-34338558)*b+(-100000000)*v+22894090*k+27246823*r+(-18550058)*u+(-49976515)*e+(-8696765)*w+8705205*c+100000000*T+(-19820218)*G+1338196*L+483541*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show (1024+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0;omega)),
  (show ((-1024)+G≤0∨(-6144)+5*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩⟩,⟨⟨(show (((-1023)+G≤0∨(1025+(-1)*G≤0∨((-1024)+M_m≤0∧(-10240)+(-1)*yT≤0)))∨(((-2048)+M_m≤0∧(2048+(-1)*L≤0∧(-2048)+(-1)*yT≤0))∨(((-3072)+M_m≤0∧(2048+(-1)*L≤0∧6144+(-1)*yT≤0))∨30720+(-1)*yT≤0))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=1024;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),ubK mG2⟩,⟨sep85 mG 1,⟨ubK r_half,ubK v⟩⟩⟩⟩

theorem uC5u {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 1024 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.f.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 let q_div:=4*(k-r+w)/1024
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C438.test (tYrQ (0:ℤ) L T a b c e i k r u v w yT)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrR h,hrC h⟩⟩,⟨⟨hrB h,hrG h⟩,⟨hrA h,⟨hrH h,hrM h⟩⟩⟩⟩,⟨⟨⟨apa,
  (show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨apu,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrD h⟩⟩⟩,⟨⟨hrJ h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-34338558)*b+(-100000000)*v+22894090*k+27246823*r+(-18550058)*u+(-49976515)*e+(-8696765)*w+8705205*c+100000000*T+(-19820218)*(0:ℤ)+1338196*L+483541*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,hrg h⟩,⟨apV h,
  (show ((((-1)*k+r+(-1)*w≤0∧((-1)*L≤0∧(-1)*yT≤0))∨(256+(-1)*k+r+(-1)*w≤0∧(-36)*k+36*r+(-36)*w+(-1)*yT≤0))∨((256+k+(-1)*r+w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0)∨(512+k+(-1)*r+w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))) from (by clear * - cost;simp only[Mode53.zero,udL] at cost;rcases cost with et|et|⟨et|et,ab⟩;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;omega)))⟩⟩

theorem uC5y {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 1024 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.f.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let q_div:=4*(k-r+w)/1024
 let qT:=T/4
 let mG:=G/1024
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C442.test (tYrL G L T a b c e i k mG r r_half u v w yT)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrI h,hrC h⟩⟩,⟨hrF h,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨hrK h,hrG h⟩⟩,⟨⟨hrA h,
  (show G+(-1024)*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*G+1024*mG≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,⟨(show 1024+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩⟩,⟨aph k r e w a _ G b v i hi,⟨ape k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apX k r e w a _ G b v i hi,⟨apL k r e w a _ G b v i hi,hrD h⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-1024)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-34338558)*b+(-100000000)*v+22894090*k+27246823*r+(-18550058)*u+(-49976515)*e+(-8696765)*w+8705205*c+100000000*T+(-19820218)*G+1338196*L+483541*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨hrd h,
  (show ((-2047)+G≤0∨(-6144)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩⟩,⟨⟨(show ((((-1023)+G≤0∨1025+(-1)*G≤0)∨((k+(-1)*r+w≤0∧((-1)*L≤0∧(-10240)+(-1)*yT≤0))∨(((-256)+k+(-1)*r+w≤0∧(-3072)+(-1)*yT≤0)∨((-512)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-1)*yT≤0)))))∨((((-768)+k+(-1)*r+w≤0∧(-13312)+(-1)*yT≤0)∨((-1024)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-2048)+(-1)*yT≤0)))∨(((-1280)+k+(-1)*r+w≤0∧(1280+(-1)*k+r+(-1)*w≤0∧(-3072)+(-1)*yT≤0))∨((1792+(-1)*k+r+(-1)*w≤0∧(-15360)+(-1)*yT≤0)∨(((-1536)+k+(-1)*r+w≤0∧1536+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-12288)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=1024;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),sep85 mG 1⟩,⟨sep85 r_half 358,sep85 k 665⟩⟩⟩,⟨⟨ubK i,⟨ubK b,sep85 k 853⟩⟩,⟨⟨sep85 r 682,ubK e⟩,⟨sep85 r 684,ubK v⟩⟩⟩⟩

theorem uDEp : Rules53 .f 1024 ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC5u h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uC5i h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uC5k h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uC5y h lev hb hi cost
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkDJ:=rows85 40 0x25a5cc5c002534299a002495edb700268f60bf0036b11aff002455dc150020ea6e53006b49d1ff0071a716ce007833165f005e31934f006945dcff006ea14b7100d693a3ff00896fa2cf01433343ff014b9e0d5f0216096bff0ab68bdfff0e1072d3ff08dc3517ff000076281f000050b0590000437b880000e057460000d1bd3d0000a65ef80000ef73870000e0db770000bcaa850000f294190000bf2c6f0000eef78b0001bea2c00001b86c870001577fec000118e05200014b74cf00015d374900014b30290001a7263f00013e18c10003f6d373000235ff9100037a3b430003ba4a450002e972d300034aa4a10002c8289d000795916200056dd7e600054182e20006dda262000525aac300056028eb0005efdcb1000799454f0007051e8f0007ceb6a300070977590007f7af5a000586ee8d000b33302b000c330407000c8000d600085bff0d000e802239000a8305c5000fe3a52f000012537e00001eb635000f11a42f001eb9fdcb001a4da0bf00138006350018959e54001ebee00f001dcdb2890014b3029f00002475a6000039a71e000000ac3300225be8b30026687d3e00007d9c5d0062567953007959162f000065100200005dbe6d0000872f510000a047720000dac46b0000ef87db000133ba2d0001672d4b00015149330001e0d6580000009b1302c5aa77ff0001637e1000015108ad000000d7400001d9fd6b0001c160e700037b980d0002132f1c00028f7fd000031e52fe0002ba6e930002e82aef00023bbeef000213c5ca00021c47b700055b45ef00060b62bf00064d7d0200043a34ad000021d83500054919ef00059cfbca000693682f0000001f030004b0047d00052ce76c00056b7cb40004278b95000874695b000be5045a000f32e1cd0009ca8937000ee6b27f000dac46bf00093b906b000ae05608000043b06b000047b0a9001116b0600010b7fe1b00104f52cd0012710453001f94f57f0000b45e1c0000b396a50000a8a49900009afc7b0000c928180028c457010000186f5300014a5165000168bc39000294a2cb00030cc1010002570a2f0000002b0c0007eda6e700075ec71600064829a3000708396900078821af0005834da4000625ac1b00007cfde703922e9fff0009c0031a000c572213000a5cf06a00001e8b280000fe9cb50000e22ddb0000c68c29001ded5d97001a3c3de10000005d0b0014b2488700122aee0a000162d53b00014d39a0000288519100007058390000777bc5000017e58d0004dd1fb00004b5adc30005437e3f000788d21700063bd997000427035e0006971fa30000fdb4dc00009c3d6100000b4811000d2a9287000005a408000005c43f0001c45bb700107537290002507cc6000231b9210023c345ff0000edc5b000075ca9ef00003bdce100003836dd00072020830000061bd40001c9174f0001fb69b9000ccd7f1400001dee70000b0afee7000152467b00082f4bbb000a584b27000ad6f969000184fdbd00014ddc5c00006e1b21001ebc5c8b0003ae54f70000370d90000036b11a0000a9233d0000ecfeb500000056190005b23aca00001c1b6e00053be8420005d055df000510a323000001273f000695494300001f3f79000048eb4d0000767f5a000e1072d3000afd7bda000262fbbd0002c377460000ca2005001615fdcf0014b21a0100052cc0a700071156510001d72a7b000029040407202083ff0007ae7f720005857f7300041d0b5b000164144e00000e95750000002e850034a2ee7f00005f9637000010ec1a001dcd64ff00361eb5ea000340010800021d1a5600025b1cc50000286ccd000a86fc7f0005f5e0ff0000a6ccff00000c37a9000059cb52000054524c0009ba3f6100010353d30000a528b200057caf280011e1a2ff000bebc1ff00000375bf00003e7ef3000118efd4000309fb7b0000e0b073000ad2f12e000892e2b500002fcb1b00042dff8600002bc061000079466900034acf7e0003c43f5d000a59814f002078d38c
private def bkDK:=rows85 42 0x176476ffc006584699300188d008bc00b2d05dff00462d64ffc010186abff0076bc8e47c01a4a03dff0068e6199bc01675ecf9b00e9eca9ffc03049403ff009bcbb17900349407bff00b9dcc64440607ae8fff01bd2da72c0059d7b3e6f02bdc5fdffc08daada1e904244b67ffc16fe6583ff0476ba47ffc000082f9d700003d8b3fc0000d159f1000039f87500000e0574600005d9557c000199e40700005fcce2c0001c138bf0000563bfec0001ec59ff000070df08c000133ba2d00006acbcbc00010c2f530000f313ed80002fafca60000a6c8e700002fafb420000d368d6c0003e1aaa90000c22984400028d7e5d0000c0f5d1c0002a2eed80000aab44e40003831f930000dd18f9c0003bd1a02000003c722000072b4bef00013acf08800057b8bfb0001db63fec0005e7763b00023c3354c000fd674f900030604ddc000ab626730002780cd54000cba568900032f3c204000dc2ce430000044fcc8000bdab3f30002001ceb40008fa17cb0002b8cd8e80012467d4700056633bec0014ff1d0f000565ba38c001aed4d510005ed59f9c0012e7a61b00041f596fc001534952600060124f14000028fd3300000e35c6c000033bd9800000fb38b80021225b3f000ee6e84ec00264f8899001ac76021c0049a891a3001da6cef140041ec20bb00001fb620000006897d100001a915d800dc81e97f000034da358019bcb47ff00e09c5fffc0001d3d95300004daa34c000191aed500006e2860400001c6b8d0000bebfd4400021982e700009a2f01c0003235dab0000de6c98000034567c70000c8dfe4c00078c0f8b00012d432040007a87b1900011497bb000047d0be500014cad8cc274800dfff0002b319df40008f0f1c80002f869b34000b0c7c3e0002dfccb040008ed748f000388c77cc000a56f6c100034c3af9c00005a1f8b0004cd4dc940013b3a03d00077b5a92c001c7b25f60000386f8440022863f7b0000623b61c0001a6d1ad00191d5a58000038ac23500009acdc5c00037b980d00015983d24000066f2d10000176555c0000667901000107cb4cc0007cd015f000214338e40009f1d49700025a8640c000c5d879b01c463be7fc000c66ea59014aded83fc0d30ebe7ff0005660f49c001b9e06cd00047868bfc00016aafff00005f5fea00000256eef00000c97c740001b903d2046a30c3ffc0003fbf3970000e2af82400030604dd000011f85c400007af79b0000152415400007d9c5d00012467d4400053fc7430001301770400052145450001596e8e000065e7840000152fbb5400084896cf0003f4302b0000ee6e84e00000a920a80008d46187000057292ec03922e9fff0006b1d80840013a4006f0134d875ffc003b4d9de2000935123440035e2420100002b1dff40000872f5100011003ffc00064c88b70001845308c00075da82900014aded8000069875f3000076de6240009a36a9d00047878e44001618f87d0000834f4d8002022735b00000284c140001c55fb600007984e6008d46187ff0002b307a4c00086918910000e8fe9ec0000fdb1010005f5e0ffc0006401a6f0008f0d17fc000134d87500a56f6c1fc000bdc52c60002be1dd94069875f3ff000005a1f880000edbcc40000e834a8c0000704ccf0000116ea2c00046906f000007245d3c0005b23aca00000a77b2400001e3911000026d51a40001d1fd3d000051860300000e0c7e4000019decc40000227e6500004d66e2c0001a2b3e30000344be8c000012b7770000051fa640001f9ed670001c463be40003d248260000741a5440001c18fc900003a7b2a400002d0fc500010a19c700004d1780f00000e0999c0008d20de100000f5ef3400010cc173000026b3714002394f8540004044e6b400055b133900e231df3fc0002bdc5fd0000c99116c0005f5e0ff00007158468000bebc1ff0001598cef8000014ef64
private def bkDL:=rows85 37 0x176a817300f3ea87f8067d0617c03fbdb50601923f1ff008f2020580572e2cb402c338c6e018d535f9008bbb0cf808f72975c050820436022cb20b7016eae38f80fe74351c08f0d17fe047b94baf0235ddb7f8176459934098ac1fde0eb0a0c7f08fd7243fb6cbeefffef2f6bdffe0003adb610001114338001e7a5240009cf3ae0007b2bff00058ffcf800241f8ec002fc67d6001b51747000abea3a8004d0d094002dc61a0001322c1900086fe91800622149c00548e42a0029519c30017d70d0000dc419b0005df57ce0027bb898001ffb56e0015b010c400db2fbbe0053641a500206b0b7001c9bd05000be895ee0065b53a3002520d3e8016e5294c013b15dea00e11fc6c006bcece080284d8aec023dca5d6017e86e8f00bebc1ff806000a570020a399f0017dab00f00e8e26af806f66bf1c02520d3ee0003cd910000163ff380008e813c0004acccc0346be7c2011e4040b809bb1424c0742236fe03847f1b3000306e2f8001eb4e6000000946407f3a1a8f00062b8f58003e235e80016ac820000f5a7310007ae12400037c145837b35f8fe0000e7305000fecd478004c24040003e506f200116a8470009ce29700055fc370002da075400106c76c00092d66700000164240062b8f5e002e642b9001f40870000eaeaadc006f5250800215dd400031bd9a88012dcd35c0004e8106005ce82bf005491d8d0029f4a130015ef2b7c0096de1ee004dd8a12000000b21001646e58e000e39cdf00076cf7280072bc60400203e08a00365015d00115dd43800f31206000591b962002a20d7b0000106388001cade2401d088dbe0094834fb0065c81538022d7107c00113b99a018f7821f000120fc70000ad6444006be840a002e93aef0003110a480012b3334000222866004c41e4500210f0020019f07e4400bea2bf6000b6ac4a00058fa3500009cf3ac013955c5c00107428f00001308580000fdc4c02fb47aba00075c18b001101619000a9f9e280065c1ea6003265118001426c570000236e1c001e49b5a006b58059002a190c8001d1c4d5c0094449e2007989031000daccee002fb5601c014a8ce1e00a6503dd00689de978005548e780002b59100000179eb00007619b805308664c03f9d0d46000073982008b5c41f800e73e29c007352f3600305d0d1001ed023a8000a7cbc400075c18a020b150c401896ebfc8018decd4c00decd7e20007d8c5b005fa1ba3802faf07fc0179ce52c008bbb0cf0018b5ba900083c9384001fd9a8e00013a041000037ee900112a49c800000cb0200045ea3d0022eec338098ac1fdc003d0dc3600182e868004e714bb8000523fd401619c636000d13f43000407c11000acc06f403ee7e2e80131583fb00096f7880006e2ef5c002e93aee001db3dcb0000a765c80849aa54c014b0bc460033e0fc800000831c00149770d0008ff5b220065c81530005b5e6b0001ccabd0006b580580031bd9a800572e2cb00058fa354009d003320367cdbf201ba037c580000bcf5c003da047400083a147005432190800022286400bed580600591b96300006fdd280004e79d40022bba8600041d0a300014ecb98001fd9a8c001ccabd200000cb03002fd0dd180145be6980020f24e0005f5e0ff
namespace C326
def p0:=jD 1184644 0x1ff7ff857ca6
def p1:=vF 0x880417407402
def p2:=bkDJ 0xe701fcbd807e3940bf15dbc6f538110afa8cf79068394c28040e111c221208582a36e040c1118313
def p3:=vG 0x86886041a405400
def p4:=bkDJ 0x7380fcbd80fcd180fc5406f78dea70442bd400f3de834399860107091c2424214161ca51d82061118214
def p5:=vs 0x1001e002280040b
def g : Lean.RArray Formula := (b 6 (efG (l (y (b 14 (b 7 (b 3 (b 1 jWBp jWARZ) (b 5 (b 4 jWGU jWMm) (b 6 jWMJ jWJr))) (b 10 (b 8 jWCn jWwO) (b 12 (b 11 jWRG jWRH) (b 13 (l jWADq) (l jWADr))))) (b 21 (b 17 (b 15 jWh (b 16 jWAl jWKY)) (b 19 (b 18 jWSL jWV7) (b 20 jWGy (l (a jWft jWR))))) (b 25 (b 23 (b 22 jWFT jWB9) (b 24 jWGn jWMd)) (b 27 (b 26 (l jWABX) jWPU) (b 28 jWV8 (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-34506158) (v 6))) jWBK) (m 22886218 jWA)) (m 27117752 jWE)) (m (-18411477) jWG)) (m (-50000000) (v 8))) (m (-8710245) jWH)) (m 3970 (v 5))) (m 100003970 (v 3))) (m 8497642 (v 7))) jWAKx) jWAKy) (m 37792 jWJ)) (m 477883 jWP)))))))))) jWTd jWRM (l (j jWKj (y (l (a (a jWCT jWEQ) jWf))))) (l (j (j jWCp (j jWLI (y (b 1 jWDu (l jWASL))))) (j (y (efD jWFY jWCA jWJE)) (j (y (efD jWJ5 jWCA (l jWAD3))) (y (b 1 jWc9 (l (a (k 7680) jWf)))))))) jWAF) (b 9 (b 7 jWAX jWAAv) (b 10 jWEM (b 11 (l jWA7F) jWAe))))
private def bKD:=tree85 d (fun i=>[p1,p0,p2,p3,p4,p5].getD i p1) (fun i=>[(vAt),(bkDJ),(vPQ),((fun t=>jD (t%268435456) (t >>> 28))),(vs),(vF2)].getD i (vAt)) vA 4 3 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKD 0x121082498a819d12d5ce01fa1d02fcd1b0a83903f88857d465a835b0a0170b04b5e02410905439451d810304468c484c3db033925af38e874f1ca70a80e5e2215fd419688346c22011c2c12d7802404230511b700818088d288892784cb16a9d800820c9ab8a72ebb75c677f0d1e11f800e8c3cc7a5ae1d13a110760d7a80008a65fc0097980462068401ff2a25c21c0a096a9e6ac0ab79b6361d13a3677a82098c1969ab4c165a0bbfe00820824513eac41064d7b94b3dc847ea19684888681c8088b0900a048108489de88e902081e34824229f61d20d78a929605fdc847d465a24486839022584a16fbf1780181222cf2097c48bbd4820f1e312134f651080fd0b7df8bc2de2a04401f6a60982fc0fec8c4c23ea32d1224341ca61403024c88216fbf1757a6b2b105dc130b667383c78c4c683f7d3c5cc32505090010bc5e81bc5494b02fee423ea21263224341c8112c249f800c09042246d8a23dfc2083c6cc48483ea0445294ae7c17f7211f5109319121a0e530927e0030241089177a47482083c6cc48443d085414b02fee423ea21263224341c8112c249f800c09042245de91d20820f03312100f34a0e231516a47380ff2f607fc55c7aa8527bdc847ea19ef10681c8088b090080e108e1084810a0e50e8f1b19f0410447504c583ca2003c004580081407ce18b1141c5881ed0841b6066c50238aa0e003f813e7af6211f0000ec0589a12ef046523e2390f31e96bc04fa6027e027bd326f016fcce5988a65fc0097980474330e270f9a753c80ee9ed9d531e01d13b532a92567c2cb4177fe010d8c48a87caf018008e5507080fff2f0a023e00001008d51f2a0719f0372184fdbd807cc7cb403e410120251cb7900dd6f879466842883182985c75e4698ae4426001742528b1d4a423c345fe0905cd08f19f0360bf3e208fa0c6e8149045205c43f8322459408281a541aa051c0009b13884c09e813b03a60c48573c6840c88521382705f9f1047d063740a4822901710fecb28105034a83540a380009b13884c09e813b03a64c48583d083421c67c0d82fcf8823e831ba052411481710fe0c89165020a069506a814700026c4e213027a04ec0e9831215cf36c0cd8b01f8af01800ff577e1208f8000010b2d19e08613f6f6055e26d5034acf7e901badf03ca3340bb4b7738f0e8c2e082f4bba083f7c350002e8449c47a4456c89af845156d641203c588a0e2c40f645)
  h (by decide +kernel)
end C326
namespace C331

def g : Lean.RArray Formula := (efD (l (y (b 8 (b 4 (b 2 jWxN jWG4) jWBRk) (b 12 (b 10 (b 9 jWY jWAl) jWyw) (b 14 (b 13 jWBv jWPJ) (b 15 jWDo (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAql) jWAt) jWAqm) (m 27117752 jWA)) (m (-18411477) jWC)) jWHr) (m (-8710245) jWE)) (m 3970 (v 4))) jWAqn) jWAqo) jWAKx) jWAKy) (m 37792 jWB)) (m 477883 jWG))))))))) (l (j (y (b 1 jWzx (l (a jWBNS jWT)))) (y (b 1 jWSk (l (a jWMc jWT)))))) jWkh)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 1 (vA 0x224440) (bkDJ 0xa98430a8b90932441a00c9b2c0fb804122148af5f68fe89c8239088f1d111)) (d 2 (d 1 (bkDJ 0x501bdd0742cb8f861c88dd0a59ced9c45571042838fa2882540001362714affb3b9ded100dc8105e8c50f1d211) (bkDJ 0x3080ddd0c720814eb97c374029c6a272280321323f473e867eadf1c709456ce0001362741f1ef5bb2f04165d0217a628f1e111)) (d 1 (bkDJ 0x501b15321c931f0c3511262440d49f80102421244bd0748410e4110f1c211) (bkDJ 0x3e601b2a18c401a912b70206a7a700003e07188241b997a9c4a00e740000f81cbebb27dd1f2ed29ccae9368e9d111))))
  h (by decide +kernel)
end C331
namespace C345
def p0:=vF 0x860418408404
def p1:=bkDJ 0x374c53c435e43b452ce76cea2c0a01faa3eca209520004d89e52bfeceef7b4403720417a4f1d211
def g : Lean.RArray Formula := (b 9 (b 4 (ebE (y (b 13 (b 6 (b 3 jWARr jWTb) (b 9 jWzz jWBRl)) (b 20 (b 16 jWBRm jWAqp) (b 23 jWAqq (b 25 jWo3 (b 26 jWFX (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAql) jWAf) jWAqm) (m 27117752 jWC)) (m (-18411477) jWE)) jWHr) (m (-8710245) jWG)) (m 3970 (v 4))) jWAqn) jWAqo) jWAKx) jWAKy) (m 37792 jWF)) (m 477883 jWH))))))))) jWBNT (j jWE1 (y jWHM)) (j (j jWIM (j (y (efD jWHL jWI jWASU)) (j (y (efD jWSt jWl jWPu)) (y (b 1 jWbJ jWh1))))) (j (j (y (efD (l jWAoD) jWs0 (l (a (k (-3328)) jWK)))) (y (efD jWWF jWI jWGu))) (j (y (efE (l jWBNU) (l jWAdJ) jWl jWPu)) (j (y (b 1 (l jWAdK) (l (a jWMc jWK)))) (y (b 2 jWAoE jWAlK))))))) (b 6 jWAJE (b 7 (l jWAJg) (b 8 (l (j (y (l (a (k (-142)) (v 9)))) (y (l (a (k 143) jWW))))) (l jWAEV))))) (b 13 (b 11 (b 10 jW0 jWu) (b 12 jWAZ (l jW1h))) (b 15 (b 14 (l jWAZr) (l jWAJi)) (b 16 (l jWBNV) (b 17 (l jWA6C) jWAF)))))
private def bKE:=tree85 d (fun i=>[p0,p1].getD i p0) (fun i=>[(vs),(bkDJ),(vCL),(vDc),(vD),(vLG),(vF2),(vBV),(vx),(vZ),((fun t=>jD (t%268435456) (t >>> 28)))].getD i (vs)) vA 5 1 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKE 0x1861862883841cb4fff0d0819112ca0d7a006e8149000a57fd9d800050b059ab98076956973041446a81471000004d89c27a04ec00001710fe51a33121c078412c24cf7bf786fea60a81102641b75016a0d04740848c8b0122a44d38c8a20e44ac0e4a33a624250f507b807e69c17fa982a04409906dd405a83411d0212322c048a9391441c89581c9460cc48471e939141872e2fffd6aa00858c0284b100cd7288c9e543682ce0db881342fb07c2e4c52fb0001eea6126af04ae7480007c0e97d6c9e73b88d23b8651d24e1c31117078f417e3542a7950da622b11cc0ee621371026a3147dccde0a49c12b9d20007c0f0e58328e9270d1888a23c83f21cd3dff8d03c1588100ca30059182422afee03fda5df1c709fd4c1502204c836ea02d41a08e8109191241c4048a9391869c4e4a33a624258f5860fca2be1bfa982a044099021c83825ea02d41a08e81091916024548e1dad9af32349581c94674c48511ea7b9fd7f915b84fe39cf5282a02202641b7a805a41a00c93f5bc0ebd029b99925031f10111529b4c3287e07228cea088bc3d279c463814bb8488fe534f53b65bffd2541b440213a19381fe7a12f8809a462e4a20153b65bc6758e581943a450a14111707f87e0729fff8d1d810c600a1b040375ccb02441060828413407d010179e413c911f07f8e700fea60a8110264087324a063e12f5016a0d00c93f5bc1d7a0537a0245488f7660fb2e8e4e4a33a622300f110202c030253920885a5436e204d052e114726247c0727e0faa128286668793e60aff504720003e07452c9d17359d84170ca3a4368426cc48621ea9c2a04c835ea02d41a08e810919160245488f7191441c64cf7bf78256072044233a624238f2963ac17f2fa033ee817a3e21af907680528a815ea87d4a208da09728138a0f043111047a8254e46c13f97d66e80bd0f886bf20768028a29029ea83e928a8971408e281e08822218f68209822fa01fa194dd02f47c435f20ed00a51502c7d1aa544095412e23ac204e284810c48421ea21bf29a01fa174951d20b3810e1212f1026a31612c94a370d45f33b0f4cee9e28f0ca5b4243a624280f2930850221310582780f05238d51f3b794d192a0748244562399f5a5c359ca2009a01f7026211f7061bc1493804a51e80ca0b68070e3088ac3c44080b00c094f2baf63804038381848880a3f2352963ac17f2fa037ee9f10d7c83b40294540af543ea51046d04b940817a18a0f043111047a8254e46c13f97d6ee8f886bf20768028a29029ea83e928a89714080bd06281e08822218f49008238c22fa01fa195dd3e21af907680528a8163e8d52a204aa09711d610205e86284810c48421e788bcc3de6e8fd879ca68e85c5950167402425f8804d1188c2464a146e1a8be19d12884f433ba78a3c3d206d0243aa26300f7d70e2d0348434203db92f07401681c781abc82817e39c06f1520ace95bc0ff00d4a45c25ea02d01fd9189c86a0fec8c4f00511b86a2f07e90787f3a3fbb4f0820e40883c74c44691e22040580604a78f939dd0883a18040984050f9412d813e0fe5f406fbaf886bc87680aa2c0b0971aa3eca209500d8eb22f462878f10888c3c8c30d470df9029338cd63b0112e951b4a28901f86b88268c3275f74c66191bf7b395126f662b2cde12cf9d6d4701ad804e8000f81c03f5f2462eb29d29c36422328f18a20453403f44203fca85bc409a0fa89891f01c9f83ea84a0a199a1e4f982bfd411e14b36c7cd677087c328e90da109b31217878800b001120020681e1c40058008a0010300f0e62840f65d)
  h (by decide +kernel)
end C345
namespace C353
def p0:=vF 0x850412409404
def p1:=bkDJ 0x4a815ad3f7d09122157105f5d17dc8000f81c0000f81c98a21e04a6740000f81efcec625c7486d09a0e1b311
def g : Lean.RArray Formula := (efF (l (y (b 11 (b 5 (b 2 jWAoH (b 3 jWN6 jWAVC)) jWBRn) (b 17 jWBNW (b 20 jWBNX (b 21 jWWH (b 22 jWMw (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAql) jWAr) jWAqm) (m 27117752 jWA)) (m (-18411477) jWD)) jWHr) (m (-8710245) jWB)) (m 3970 (v 4))) jWAqn) jWAqo) jWAKx) jWAKy) (m 37792 jWG)) (m 477883 jWF)))))))))) jWWI (l (j (j (y jWAGO) (y (b 1 jWAhL (l jWAKR)))) (j (y (efD (l jWAGQ) jWBNY jWpT)) (y (b 1 (l jWzD) jWpT))))) jWAP (l jWAa3))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 2 (d 3 p0 (d 1 (d 1 (vD 0x110202c03) (bkDJ 0x14d4951d21b42ba4f8fc07fe1f8e9f0a788118e813e1e2086becc510f02500003e071073ef67d02a1b1f49a0e1b310)) (d 1 (bkDJ 0x73a0a8390221870e707887ebbc29ea0a592443e06a39a00202410e36e45a0f1c310) (bkDJ 0x14d4951d21b416750905341571032c31443c094cee39649a0e0130f)))) (d 1 (d 1 (vD 0x110202c03) (bkDJ 0x9502b5a7ef01fbebb27dc29c44f10816740003e074c529a0878256740000f81e231c0a5e40a7745ce91b44d0e1c211)) (d 1 p1 p1))) (d 2 (d 3 p0 (d 4 (vJc 0x13da030e08003) (d 1 (d 1 (vD 0x110202c03) (bkDJ 0x1a338e728a820af775f8695136be14fa8440c41a473400201204220a976bc6dfc0e40440b40f1d411)) (d 1 (bkDJ 0x1f03e03f29ab2a45ce111f2964910eafae0fde14f1298a21e04a17d783fe0910d6de4a6a1d8d5a3c7486d09a0e1b311) (bkDJ 0x73a8a908b68ddf80a167512090b42961f00f13e5d68e6843c24ca1809043a1c5482fc1c81105a0f1e310))))) (jD 3854865 0xaf018408b68ddc31c00491e1a2ff2e8402d0770101e293fd0a59814f47051e8f21e10f0d03c43f5d0892e2b52e84017871520bc000dd6fc01e519a40c27edec)))
  h (by decide +kernel)
end C353
namespace C1328
def p0:=bkDJ 0x2b41a0008470d31016208f800e26c1e88f022c2f7ee58f08a91577fece0c3422c9b936e9be4ec1560e9d210
def g : Lean.RArray Formula := (efE (l (y (efU jWC2 jWAG jWj jWEw jWBG jWAO jW4 jWDn jWg jWn jWBh jWNf jWCH jWEE jWBN jWBv jWIP jWTh jWDo (l (a (a (a (a (a (a (a (a (a jWBRo (m 11820573 (v 7))) (m (-45079465) jWE)) jWAqr) jWAqs) jWAqt) jWAKz) (m 369673 jWG)) jWAK0) (m 1961585 jWB)))))) jWI0 (l (j (j (y (b 1 jWPm (l (a (a (a jWxC jWCr) jWDN) jWL)))) (y (b 1 jWc6 jWIz))) (j (y (b 1 jWc7 (l (a (a (a jWxD jWCr) jWDN) jWL)))) (j (y (b 1 (l (a (a jWno jWA) jWO)) jWN9)) (y (b 1 (l (a (a jWmc jWA) jWO)) jWIz)))))) jWAP)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 2 (d 1 (bkDJ 0x590236a35c29c2cc846393f2124195d4a682d1dd850f682c5b0f682c5b28464174d0c47434e8c56f5888d550e1c211) (bkDJ 0xb259dcf9b01ff50b32118e4a7849065750e7985294a52852220d49550e99211)) (d 1 (bkDJ 0x59087ed92301f8b92dc4c2cc846393f2124195d4e93d053d850e883a228568a0683cfdc708fd550e1c211) (bkDJ 0x1642a201ff50b32118e4a7849065750e7985294a52852220d49550e82211))) (d 2 (d 3 (vF 0x85040f405402) (jD 3953169 0x4b23fbd603613a47a245d39e70a1a740e2d5847c1bbfc82b090839c91d41fcb086884ee443b2ee182493f254b407674bc929a14cd494d0a66a3a83f961a670e9cca127200d4)) (d 2 p0 p0)))
  h (by decide +kernel)
end C1328
namespace C1332
def p0:=vF 0x87841e40b404
def p1:=vIl 0x40708068041f0411
def p2:=vC 0x101c02200410
def p3:=bkDJ 0x2bd73a6ba051c56bc2044d8423c01e2096900788480c618603c81e4e6ec242a00ab00e01511
def p4:=bkDJ 0xaf3ea48cf7fce74d702566fd738ad784208f0078825a401e21203084d8226c118603c81e4e6ec242a00ab00f1e513
def p5:=bkDJ 0x3ae54f7fbea48cf7ff388ff7df5f701c0d3e1ce825e7087ec03aa08581a30a603aa1027ac429e22a609530400b4811f006f0370a600de06e14ce71aaa1f78802b5a24f020701020513
def p6:=bkDJ 0x2bcfbcaa85fe73a6b8ab1c56bc20412b37eb8847803c412d200f1090184814140a08c301e40f27376121504e9d513
def p7:=bkDJ 0xeb953dff767b28b4fb9e91d04bce04a9847ec00a04772f09ca1ec95802811dcbc41287dade600b4811f014100a08fdbceef9e20d47d62f020700f1e511
def p8:=bkDJ 0x235ff91fe03e8ed9cfb707f24607b510381a7c3c45c14437b07c2d2449c3e0ff0914624be3d24f492aa07c81f204e806c628945bf0162785fc2420f9f213
def p9:=vCL 0x1c31e50a4da1658ec
def g : Lean.RArray Formula := (efX (l (y (b 17 (b 8 (b 4 (b 2 (b 1 jWC2 jWz) jWG4) (b 6 jWv6 (b 7 jWh (l jWA0b)))) (b 12 (b 10 jW62 jWACi) (b 14 (b 13 jW4 jWCy) (b 15 jWr jWAh4)))) (b 25 (b 21 (b 19 (b 18 jWcc jWZA) (b 20 jWm jWBh)) (b 23 (b 22 jWET jWPa) (b 24 jWV1 jWTW))) (b 29 (b 27 (b 26 (l jWve) (l jWvf)) (b 28 jWGq jWDb)) (b 31 jWAms (b 32 jWIP (b 33 jWTh (l (a (a (a (a (a (a (a (a (a (a (a (a jWnl (m 54526217 (v 9))) (m 60662106 jWD)) (m (-77339305) jWB)) (m 11820573 (v 7))) (m (-45079465) jWF)) jWAqr) jWAqs) jWAqt) jWAKz) (m 369673 jWJ)) jWAK0) (m 1961585 jWH))))))))))) (l (j jWBL (y jWcg))) (l (j jWcX (j (y (l (a (a (a jWRg (v 9)) jWV) jWF))) (j jWMq (y (l (a (a (a (k 68) jWW) jWD) jWN))))))) (l (j (j jWFy (j (y (efD jWJZ jWI jWFK)) (j (y (b 1 jWhd jWFK)) (y (efD (l jWnB) jWI (l (a jWOd jWK))))))) (j (j (y (efD (l jWAiB) (l jWxB) jWLu)) (y (efD jWYv jWI jWcg))) (j (y (efD (l jWAiC) (l jWxE) jWv)) (j (y (b 1 (l jWn5) jWFK)) (y (b 2 jWAiD (b 3 jWI jWGI)))))))) (l (j jWFy (j (y (l (a (a (a jWMe (v 9)) jWV) jWF))) (j (y (efD (l (a (a (a jWEV (v 9)) jWV) jWF)) (l jWn5) jWDY)) (y jWhF))))) jWAF jWAa jW9 jWAP (l jWA7N) jWu (l jWy5) (l jWBQE) (l jWAiE) (l jWBHt) jWTR jWAS (l jWyZ) jWA0 jW0 jWEC (l jWyL) (l jWAE9))
private def bKF:=tree85 d (fun i=>[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9].getD i p0) (fun i=>[(vC),(bkDJ),(vCL),((fun t=>jD (t%268435456) (t >>> 28))),(vMy),(vF),(vMT),(vYg),(vBV),(vAX),(vIg),(vKq),(vhx),(vVK)].getD i (vC)) vA 5 4 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (bKF 0x1861ac8550544177200c7129e2920657aa75073d614528a514348881a943a08c443d1f2ca320718115088208eb2a8889a48a20380450081e0607062841461b) (d 3 (bKF 0xcd3081453c06f13e1f20ef7f4c61770088521120e5734f347f489282dcfe0ee8bf02d605ac2c69044055c600bcb6e1b366222e8fe50f64ac1ffc105fe6e2f43de9230121015ffeddf0bbd413d6222e02fe22fe22ae62aa037e037e793b7904e027d7828cce9d41119c782b01fbc47e831f2c502f00149380d27913f8869c913511400344418a2008030c084fa0b2866403f8f0d17ff81fc57850ece12f24624ba1dc230bba800e87ab9e002a7445e88b81bd20592a225a2aec55482c956fd74fc488a8f09081f3e6203a8f49286786f715162eaee27412fac89aab921b0bbc8018e34901921927502beb9ebeb0a083573d0c106ae7a1bc4451a6b35503a75044681ea100f88b04b89f0f217e000a9233da76488903383effc75d125198cd767882c0262fc056d547e39df21c384202c8f121f7032e51da1658ec04cb8213) (d 3 (bKF 0x2144ca1da6bc93f62ff8cfd9365fc1df189b6351073bef87dc2ee000009510318d5329c03fc25f982404083e5eb00d0fbe85da05df9410b407e119fb26cb91a70ea2801c69c5b3a00e34e2d9d011412e4a7b03d760bd4482e1aff18b20f0261205cd792229151e285bdf5e0fff9caf0a1d99a2b409595c20226c108f0049c1aa8c21620c8f851860845853d1055803a758405a1e22a1c5887142defaf07ff9e2bcb9bd1a2b409595c20226c108f062c4191f0a30c41e882ac01d3ac20288fe91bbc0e3c39a09961b40527b323ba9c15fd959cc3ff8b33c4e8f2c001427fd5900f905ff20228c24900c8c11cf9615ce12c001426085420915408912888c63de824a5e8d3022fbc6e279cb3c45a513e0477bfa63b800442803fa006401120cfe832dcfe0ec517e00b5802d62fe403871844611e511502fe7ae28427fd7850ecf45684ac82ef1044d8847824e0d54642c4647ca30c422ce7a42ac070da080a63d152e7a38a16e2bcbd92adfacd15a04acae10113608478016208588323e14618a3d085580386d8404f1f33af63205038680878880a4779c39aeb14a7a1ff11e88777c1dc6504bd44480db77585d80000068c75ade2404b4b98b94b9cdc940259dfbbed9924d075305ed0e0098447a21dd413099e4342180c8342180c8031b17b1380f8cb84cdbf85edc9680a67e531dcdbc989fa3f01ba0933f47128c2edc4a9a3f62f63db0dc8f899a6e2d17873e33bbded70170169023e1b906e43ae54f7f01fae473caf207078e9088f03cec9f3ae1c58af1161e811dcbf3c64d13e04e768567b8004428211219945316005f8a3d0be403871840521e28417e22c12e27c3c85f80885076488903383effc75d1251a35faa5882c0262fc056d547e39df21c384202a8f160ff48bdc0d7884b102d8403fdc008130b08cfa487e834f146b11a00d03602cde1e106f04d02c0c5e1f) (bKF 0x642c389d00fd1181ceb215495105dc8228c9240caf54eb112df45998514a2968437a2ef044424046c49c4074c48551f53453076c13e64c0e627c7c8f217e022148c8224a0d562b8fc2f180b9dd02fd5880ff4a2085a47fb8fe9f344222a0f57b0dff844f400142405a2444067795b75f9b85fcc980fe3206713e1f21e42fe0110a422450695897c5b07fe9dd017e5624eda0e7e7bfe268b7d2767ce1890c03d4510b2f2b0ff95702fc5980fe7956b43c24eb2154aa0b22bf0bb90451924819427335b4d8c165443b0a837593a3a754834f1d31119c7a23f1782ffea80a60cc14810061b8403c7c56ffe7a9b00000641584b0026101bce66437f13a093ac85503e417f200c7141ab9e872920652931ce51a751329a18df61409e82c13febd56d9e3c6202c8f04820840e08c2a110411d655111345257ca08b5f82fc7cb2c85fc8228c9240c801d54b89c03a6ce3b64fc882e3d8b574a0842aa1c2239008d807313e41d2a84080c44651e0a07349b417f01fa2302bd6495106dc8228c9240caf54eb112df45998514a2948437a2ef844424046c49b55080e9890b43ca23af0d10f81fc4184469ad086b0fc0750025401bf0000004097c8f4b46b6537a001ef7a180d929bc103335fc505529724c5ff24d2e508ebc3442006588a050907e5b00feb27758a40fcf6e60262fcc38f98abf15ff05ef94116bf81fe1913fd29d49180d5837f504f5888b840a042e01802a52e49b90be5045ae05552068f9e9bc0004833a79121021428203c8f6ab6ebf370bf99301fc6689f0790df804429089141a5625f16c1ffa77405f95893b6839f9eff89a2df49d7c83e70c485d1e2c421bdf0bfaf94116b84fc57817e33d945a745680d00042386fc4226c847818b137e062c80943ed6f0c35282735440196c5581e3c622368f062c450641c118815088208eb2a8889a08a4880e011602078181e2c414649))))
  h (by decide +kernel)
end C1332
namespace C1338
def p0:=bkDJ 0x9184084495607e8b92dc4c2ad417bf72c787ac0abbff6708ba37a090a80f92fae1571f230a61c2aa84ea68a0683e7ee3847f0e9d211
def p1:=bkDJ 0xc180faa7c3b03ff50abb035e085835a089a25a0c0ad4b7b3df0a18336099ac18e0832a0f9e211
def g : Lean.RArray Formula := (ebE (y (efW jWi jWPn jWn jWeg jWCn jWq jWLz jWl jWBh jWTq jWc4 (l (a (a (a jWD5 jWAD) jWDE) jWBt)) jWI jWJa (l (a jWDp jWy)) (l (a (a jWD jWM) jWW)) (l (a (a jWAw jWS) jWW)) jWbF jWXl jWJf (l (a (a (a jWB2 jWC) jWDE) jWBt)) (l (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY jWAr) (m 54526217 jWA)) (m 60662106 jWC)) (m (-77339305) jWD)) (m 11820573 (v 8))) (m (-45079465) jWB)) (m 61756664 (v 5))) (m 3607953 (v 3))) (m 11084606 (v 7))) jWAKz) (m 369673 jWF)) jWAK0) (m 1961585 jWG))))) (j jWART (y (l (a (a jW5Y jWBF) jWs)))) jWBDN (j jWBDO jWBDP))
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (d 3 (d 3 (vA 0x228408) (d 3 (d 2 (vA 0x228448) (bkDJ 0x33601f30601ff50abb12160d682268968106605ec04ae8d4cb39f795d28649983560d58c18e0832a0f9c212)) (bkDJ 0xc181f54f87607fea1576242c1ad044d12d060559cfbcaf0a18336099835e0d78c18e0832a0f9d212))) (d 3 p1 (d 3 p1 (bkDJ 0x4f810fe42ac00ecbc16c10a2479837c112049f4aece6858a37e6c8125930928102501305fab14afb1a0d2e416c30d1a211)))) (d 3 (d 3 (vA 0x228408) (d 3 (d 2 (vA 0x228448) (jD 3818001 0xaf1f03c80f843587e203e4251cd1855c03f4755f42f91e96c6f6958ec0f7bd0c5eda01024151a99ec07e7b736c175c78440a0972d019622868483f2dc0de61f0431ef0396)) p0)) (d 3 p0 (d 3 p0 (d 2 (bkDJ 0x1645501f2fe0cb20336a200c1462844908bc9d0320aec04b01380f92fac75616a14f432f4b4a6dfb3b0e1c210) (bkDJ 0xc6e5d8c30201f31601f2fe0abb02965a8df0858c1089813ebc147283219afc04e03e4bebc286499ac14cc2117fd01a6102f0f1e211))))))
  h (by decide +kernel)
end C1338
namespace C1343

def g : Lean.RArray Formula := (efF (l (y (b 11 (b 5 (b 2 jWyM jWAg2) (b 8 (b 6 jWBG (b 7 jWAO jW4)) (b 9 jWDn (b 10 jWg jW5)))) (b 17 (b 14 (b 12 jWTl (b 13 jWw jWK6)) (b 15 jWEE (b 16 (l jWxt) (l jWAFV)))) (b 20 jWg0 (b 21 jWIV (b 22 jWIW (l (a (a (a (a (a (a (a (a (a jWBRo (m 75423342 (v 7))) (m (-45079465) jWE)) jWAqr) jWAqs) jWAqt) jWAKz) (m 369673 jWG)) jWAK0) (m 1961585 jWB)))))))))) jWTn (l (j (j (y (b 1 jWPm jWy4)) (y (b 1 jWZL jWN9))) jWBGp)) jWAa jWAP)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 2 (d 4 (vF 0x858413406404) (d 3 (bkDJ 0x27403f067ee00f5642a82fe31eee18f201329cd17692002419d385cb045f707b8802588505b40b6a491c3a3f228c0e9d310) (bkDJ 0x1f8144b3d590aa0bf8c7bb863c804ca7345da480090674e172c117d8a163dc4012c4282da05b4285c91c3a3f228c0e9d311))) (d 1 (vA 0x22040a) (d 1 (vA 0x22040c) (vME 0xd185160b60039f407c589e6c2853800003045a85ceb0dc9f11301815ef68543c42475842a0cf3d9dabc2407ab5a13be1f23388a58e01f871161e4c4c008024ffb58c)))) (d 2 (vZ0 0xef73861a0008470c7000006076e2d874ae3ab1515ef01d901b86c8783d5a8c9af7ee58f0a4b55870b4811a3ae54f7e30226e2b6520f73836dd8152467bc) (d 2 (bkDJ 0x4f8790c7011cf82c5962421f6eac1120030226e0267441496ab0c17eac51d60393b1fb79b73e410a0d9b210) (bkDJ 0x3061a8d70a7c31ec855dffb3d22689686ebd9d7b8f71004bc266108a2312c42288c4b304567fbc7b404833a7cd7c9b49f0c082160f1e211))))
  h (by decide +kernel)
end C1343
namespace C1130
def p0:=vF 0xc70449405c02
def p1:=vL 0x84c112482cc03
def p2:=jD 1590411 0x401bf47f99aeffef270045e2000c0d7fe0a5
def p3:=bkDJ 0xfb0b9d425bd907815b230a86340598197014a42947f47ebc66ea59c4b99c54ed11c30f
def p4:=bkDJ 0x6140bf1f6173a84b7b20f02b601f98d0166065c05290a51fd1face1841fbf3ded11c30f
def p5:=vO 0x30902180c48307481b
def p6:=bkDJ 0x1f607f985079d425bd808cf45f83ec7d0264c2a98d0166065c05290a51fd1fae4d31a7f84b99c54ed11d310
def p7:=vau 0x8ac6894ff0ffa292f7603ce000000802ba292f761454c65d0c56344a083853b7001dcd64ff8068acf8591565480915654836883023028d35240075764f1463e7780
def p8:=bkDJ 0xd00c770e0bfa1b03fe70ce70c1a78000004715396414ec2a105d4c0dddf027b865637d7046200bc6a8ce0574457424bc04bc8d8b4b47cd21d410
def p9:=jD 4703247 0x295bdb07f82ffa61d7cffe13f936459a1d703e0f9c029dec8097c000000021c18fc893bd1a020757ed1a854aded80402d0fc405f5e0ff2b4c3af9979ebc5d00ed84edc3
def p10:=bkDJ 0x1f607f95b00fcad834ea12dec83cf529feb786340598197014a42947f47eb65b8799c7bf4db4ed11c310
def p11:=vAY 0x109822c112482cc03
def p12:=bkDJ 0x49a634fe0bf43607f9666605703fa31059c000002395396414f8adba3bf84dde20f60b33302be0cac6fae42f1aa3382ba4574497812f499271aeed21d310
def p13:=vG 0xc70458450405802
def p14:=jD 5363215 0xfe781b277c035a4e8ffefddca2604bca1c27d7ffdf1a1bc4c8f05e35462c000001181fce0e19866b010f002d1696b6851958df58000d693a3ff8694384fafff040128709f5e30049d97d4d43
def p15:=vG 0xc70458449405c02
def p16:=vO 0x30902184c48307481b
def p17:=jD 5228049 0x7f3c0d937c03d011281f794384fafff742f1aa3004b440fa87eb8530320178d5189000000440fe7070c86c35301104418b0e61465637d40006b49d1ff8694384faffe080250e13eb8c00b31c322e0356918182
def p18:=vW 0xcb8461458419403802
def g : Lean.RArray Formula := (b 13 (b 6 (ebG (y (b 18 (b 9 jWBRq (b 13 (b 11 (b 10 (l (a jWBRr jWP)) jWHg) (b 12 jWHh jWIS)) (b 15 (b 14 jWbU jWVT) (b 16 jWj (b 17 jWI jWv))))) (b 27 (b 22 (b 20 (b 19 jWBRs (l (a (a jWr7 jWP) (m (-128) jWB)))) (b 21 (l (a (a (a jWW jWG) jWf) (m 128 jWB))) jWAl)) (b 24 jWBRt jWBRu)) (b 31 (b 29 (b 28 (l jWz4) (l jWpV)) (b 30 jWBRv jWBRw)) (b 33 (b 32 (l jWpW) jWGR) (b 34 jWFX (b 35 jWPJ (l (a (a (a (a (a (a (a (a (a (a jW1 jWL3) (m 31855513 (v 9))) (m 43604762 jWG)) (m 1476579 jWH)) (m (-1539600) (v 7))) (m (-45081341) jWP)) (m 14731237 (v 6))) (m 1372005 jWD)) jWOG) (m 63021 (v 0))))))))))) (j jWVe (y (l (a (a (a (a (a (a jWKT jWK8) jWEQ) jWN3) (m (-18) (v 1))) jWT4) jWV)))) (j jWRx jWBRx) (j (j jWRx (j jWQ3 jWOe)) (j jWAqx (j (y jWFe) (j (y (l (a jW2N (v 2)))) (y (l (a (a (a (a (a jWi8 (m 80 (v 9))) (m 5 jWP)) (m 40 (v 2))) jWC3) (m (-90) jWG)))))))) (j (y jWBRy) (y jWBRz)) jWAqy) (b 9 (b 7 (l jWA7c) (b 8 jWu (l (j (y (l (a jWUc (v 3)))) (y (l (a (k 103) jWd))))))) (b 11 jWAVa (b 12 jW8 jW0)))) (b 20 (b 16 (b 14 (l jWxK) (b 15 (l jWBD5) (l jWBD4))) (b 18 (b 17 jWCt (l jWxr)) (b 19 (l (j (y (l (a jWev jWG))) (y (l (a (k 174) jWT))))) (l jWBK3)))) (b 23 (b 21 (l jWAJi) (b 22 (l jWABQ) (l (j (y (l (a (k (-214)) (v 9)))) (y (l (a (k 215) jWW))))))) (b 25 (b 24 (l jWAfU) (l (j (y (l (a (k (-345)) jWP))) (y (l (a (k 346) jWf)))))) (b 26 (l (j (y (l (a (k (-175)) jWG))) (y (l (a (k 176) jWT))))) (l jWBMr))))))
private def bKG:=tree85 d (fun i=>[p5,p3,p0,p6,p7,p1,p8,p9,p10,p11,p12,p13,p2,p14,p15,p4,p16,p17,p18].getD i p5) (fun i=>[(vSq),((fun t=>jD (t%268435456) (t >>> 28))),(bkDK),(vII),(vB),(vG),(vEC),(vIo),(vF),(vL),(vlx),(vTW),(vQ2),(vmW),(vAp)].getD i (vSq)) vA 5 5 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 5 (bKG 0x10d08208a242940ff8e8576b5ee3b7c9967f0c104bea08fd393355aa46203815d1ba8950668ce94e887c13911601f04e4459cb19857de250d23e2f92240820399748888040c02538c505fee427f26b93c8ee72dc0212f80302c0143a53c0e5ef0e588e52956b21162b501151125a8e68cde88cea078b65d21ae109effefb0737c004852ffc150cc01c100c230504e3f4fa492f71d0fbc0409b99c40170678fc0ff01093c415173a8ac957121625d249009bae2faf8f11954cc1f244790405d2e90d792ffff7d070f881229ffc161701208058d828241e34fa492e78efc0200d98c01e338a0032080a88ed26033f8242c12e84920049797b213780a5dc32b806bc12238c202e171224410612ca247d1971eb8fdfa398666fffe0ffc061be2b775ce01f67de00df7000586bba77e00000000b038403327494d9c204773147abe007d1971eb8f1807ecd52b41840650f4eee7cc1ff2ef5c1ce100174ce6eaf02030901827cc03e642a54a225c9748888040c0253b15f1f42f97cf7213fe7f137079cc3ae03c00302186c8b9d6025a196303df709d6c13e3188b093c3f34198448ea5d1e90c48cea880d25c0c48880cbfe1ff83c07fec5c3528087800004c81f6ee3420822890548888040c025398abdcce3546d09d601940060472e07c1f609ad00182ba87c11160ad40111444859485d41e11cb028ceb078ac5ce12c2890e502fc52827f66660570d3a847e8d999815e1dd00e3955380fc4a866818213aa74cc8998a979997688d9880ae5d222201030094e74fc37a037bfa6eb9ca19bb8040437154f99c40e4acc3bbc0424f881510a632df0e716612e8924012515252438a222e97c9846044941f80303d7a890548888040c02539529b829c71d5ede06347ffcc020005d150b4719c400000bbf07e780c8202a20802f510fbf1c018b3adc784ba12480122805bc0c68f180109afe9b86952b088fc5c489104184b2893e203f92903fc13a88edf83fc03c7b043839c0000008392ca48050bed0fccd909a3c00ce006c97113c3ee20381dfe7c0a12142240c0819e25e156a789909888fc5d00222002000108401034143e38c7c7d0be5f8e38538c7e1123bf2ae080a88462418069d1818061c08e20c5078446412787e6838c45c2bf422dd7847240a43cc2034970312220340e456344a6f8bb366bc16f456344a61afa813a01b280bdc4dd7740db8702ba37512a0cd018259909923075066649395cf4c8f1d40f1a0b99524f85bfe1bf8122aca91b8180493c5879e2040904bda88016b48f1880a927c2d8a480484ad8480005df83f9224481c2f9713cbb289c07e8ac6894e2271040a256c4ac8b4820a6da480912b4a927c2dc1524f85bb8e4393af20177e0fe8f1e30e178b97fc27f00bf0b020f63038d013d022600a600a19860543ca447280501fc1700f0e4b) (d 5 (d 4 (bKG 0x1a104114490a444402060129ce9c2585123291110081804a73a7aece82fdfd37436dcd7dc0201135d43cce2058df227de02127c40a89c65dcfd708b3097449200928a92921c511174b955129481ff1032eb2aee06644773f834031dc384be00000041c4b2981347801980885d9fa7702e78442e1896401ffc00acb701380a110a108faa21ae301f54435c686e57b6c1cd321410240ba444402060129f9c0bf8cf04df2a0555a273d89c81340243df12aae873095093cc1362954beed5e0e3771e0c48d888a83556351861fb2fc111fb34a750446e2e2448820c25125281fec16c57f80fd82d8aff03fe6849d423f58ee9ea53fd6f04a88c109d53a6644cb65b8799c7bf4db4ed11c310170ba444402060129d8b7b909fe4d916699d703e0fb792d1c0780060526b40bd31f66c222c23be308916e78da97032387f463467143c5a2f1222032221) (d 13 (bkDK 0x3b4ab327fc47c04bb0be5c34c002b0129872038094d2f2ed01da55993004b504406c04fb7292c013edca4b8020f5c27c02d30e63740978a676d81112220f) (d 2 (bKG 0x489104184a2479c0ff1ca05fa0d049c000001dca2d3f08be2a54a63f05cf471c60728a4d31a7fc0a8fb267213a06eae08e911d121a04352f401b51da53c620391748888040c0253f1ae38413fc0a3134f73123caf040a899af4f1f602cc2b81845e7bc3e0ca6d5f7848c8473f0ea7311720e48290da878bc5e24440609) (d 2 (bKG 0x18618639cb092940ff39a05b9cd04bd423f58ee826bd448e03f12a19a06084ea9d332265b3223b9e25cce2a7688e1880a65e88269229e011a39b3f7c7984e63feff687107fff600495f695ca0030248024afb4ac2ed0ad40110dda1c41ffe0803b43883c200468e6cf822208480000b817cb091a3611204ba644602032010191cb34e486cf3c1de0a55c875f0279e071ff7c188567dfff78545ddb01c00697551e720646ff261c545ddb09000001b204017ed472031c0a1c37789b0400c65d354b080604f3c0e30a65f6e9a000a26c333ff0c0c42b3efff04c42b3ee1c00faed570f0814f5848cc1eb2ef85c77ffbf3fffef020c4ebc600cf82ef0e9fffc1004fe20c0227040490c1a208f6ac529cb5214a07f9b35490e07f49a634fc2cea11fac08cf45f833e96b4c9cd512a19a06084ea9d332266706cdfced11c310168bc43167c75f3d2780477120ee562c98e032080b5030a2f24d42aee58008bd5eec15d0924009088f8223e0880073ad82d029ff4c1ca82c8ce1a53ac263a978092bed2bf1ee071543d71d7cfc8f26e38047714006410240a18ee562c9c03c20d7424900242069280f719257da57c35730f8ff043663007c0447984c772e6c73af1eb8ebe33cf00806cc3389119034038e032080a8922cc12e849200487d208a90d783c66b806bc12538c242d978c11418d14201b458c50449405c0203d78c33e3190941812fe2840263450820c2614494a444402060129d8a7430bd4efb909fe0a3134de4b46ca6d5f6801e00181339386ff05f5e0ff0fcd5a0b108b08ef8c224a466543c5a2e9628440631) (bKG 0x1144bce07f8e5079c000001dca2d3f08be2a54a63f05cf471c60728a4d31a7fc0a8fb267083402740dd5c11d223a2434086a5e8036a3b4a78c406f2e91110081804a71c605fc70827f0b09266dc0831e2be95097c4151635a006b69ffca97b862b1232249009522e833596d4c521c40f16cb8c30c31c25849ed1045a6585d655733736407f2a6959dbff17fe9f4925fff85fc07d9c5c0b38000002c401fc1d3f5f37887d088806b4fa1aaa55c510054d2b3b7410e5ea30008f0d17ff400d3e924be801a7d2497e002cdc36399009344f7616525f459a5a3701f8d0de267fe2ffc1e12b7ffc2fe0216730804c91477f80030b321344e400049e8327400686f133922a1aa80183c256f400c1e12b7c016afe335c815f084b36d22431023cbfebc02573ff7fffc5eff0c0340e1b05848280b13060543c839837f406ff7ff8bdf66011805162b2114069102c2a1e28e3914380f9750af8e703f9f505f80859988d0dedb7813939446d1151ab1b746dc027aadf5e0fff802efc1ff233c420301780e0118e4deffe3d27affc280180242286500018370b0b07aea11ff00a69977238e0045c386235c739fb5b40657ffde0361809b1120061e7f3bb00014a432c46091b0445406a86b5b40657ff04016b680cae10029a65dc8c300823fd311869d3b089265cafbb0d5f1c3cfad09bd71ce7cfaaf01b0c04d8872ea049c82236088a80d50f03d747ffc136e0c15f761abc236a00165559ebc246898446d2ed5895396a5c9174ffff07fd532a6287133ba2d9da018ee00b3c000002e16f7301b9023c345ffe23815d1b03650dfa8e2406dda8f10fb38bb80e48ba7e23922e9f86d91d6560b647595900c198d6f264a578862cf8ebe7a4f008ee241dcac5931c0641016a06145e204886a15772c0045eaf760ae845cc191f0447c11000e75b05a053fe9839505919c34a7584c762f01257da57e3dc0e2a87ae3af9f91e4dc7008ee2800c820481418484772b164e01e106ba1173060d2501ee324afb4af86ae61f1fe086cc600f8088f3098f05cd8e75e3d71d7c679e0100d986712232068071c0641015110244166097422e613a411521af078cd700d7824a718485c2f1822831a2840378a089280b8040647186828112482cc030367c50804c645041c811025384709614494a444402060129c629cb90db2df7370cbd82307fe4b4f01e0018133546d0980c254afc234567c60bb238ff088b08ef8c224a466943c5c2e5628440641))))) (bKG 0x43420822890548888040c0253e282fee43ee0212f00c0e3546d098184a95f90d159f189ae4f23911656a04688953d532a3a39628cd9878a85ce12c412527b4456364c08c222c189220cb8060af739cb104949ed1158d930230a0b06248832e0182bdc444841c811025384b2893e203f92903fc12e6715383fc03c7b043839c0000008392ca4804c134780198213e9f1fe82d587147c3ee20381dfe7c0a12142240c0819ca44b549f89909888fc5d222201030094e6765a393fef016713b7df3c1f49b87ff84df15f50f49053ceca35c1a2b3e2e000000241463e7788400b389dbee38f2a34700916cb6c04330edfe071f223bc1006765a39310062d3c04998020fa4dc3d4506f831222032ff87de1101ffb170d4a021e000013207dbb420822892148888040c02539d384b0a2465222201030094e74f5d9d05fbfa6e86db9afb4042226ba8799c40b1be44fbc0424f8815138cbb9fae116612e8924012515252438a222e972a91daf2391fffe0ef8004b260de5880b72620b8fb005def915f780046ebeb263f007b8918d4780004b260de5849e000000031de201cf35ff45f200e91aafc5ea00463b9599e01294735dffe0001baf35e2e081c481c27b407b46003c97926ce8a952091885d82a6959dbfe7bf0447eafa7d2497fffa03ece2e05000e75a313a06eac0a341eb69c107f4eb0007d9c5c093e000000504a895eba4bf8f320407ad844883534aced0810e5ea200047868bff1b4fa492fff0e9f4925ca2a739d3cd0090f7b8cf740426cc67179c959877000849f102a2916600485744920091f484548d4683d6dc694ea890b05c489104184b2896980d1c8bf7e234022fffe0ffc0667ad0147380a6391b9ff7000f7e9b69f800000002938402fe36ac071034c068e45e3003032c040c60650f4eee79037a05dd76708005befe63e041e120f04fd807ec30682b3bc47c8a142889645d222201030094e38c7c7d0be5f8e38530c7e1123c12ae080a88462418069d1818061c08e20c5078446412787e6838c45c2bf422dd7847240a43cc20349783122203224f)))
  h (by decide +kernel)
end C1130
namespace C1135

def g : Lean.RArray Formula := (efE (l (y (b 9 (b 4 (b 2 jWAqz (b 3 jWq jWiA)) (b 6 (b 5 jWAkq jWh) (b 7 jWiB (b 8 jWAG jWI)))) (b 14 (b 11 (b 10 jWn jWBR0) (b 12 (l (a jWsm jWE)) (b 13 (l (a (a jWpt jWE) jWPH)) (l (a (a jW5g jWO) jWRa))))) (b 16 (b 15 jWAl jWBR1) (b 17 jWKf (b 18 jWIV (l (a (a (a (a (a (a (a (a (a (a jWCw jWAt) (m 31855513 (v 7))) (m 43604762 jWA)) (m 1476579 jWC)) (m (-1539600) (v 5))) (m (-45081341) jWE)) (m 14731237 (v 4))) (m 1372005 (v 8))) jWOG) (m 63021 (v 0))))))))))) jWAB jWAR jWAZ)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 3 (bkDK 0x592d7d187b880d12a69bf23000f62cf13b2920492a769db55a449cd510e1b20d) (d 2 (bkDK 0x3140f6580fc53739bc35c400f003d8b3c4eca48124a9da768344abfd4d3d510e1b20d) (d 1 (bkDK 0x1594c3edc009d9f1f79448657fc2df00c0003d8b31012890cacad40440040061d48c7001875231c005c3293b1015fea69c604102040e) (bkDK 0x2aa0b701014007b1660d124bc0096a08a55c15730df6efb109c818e0028eaac81101b20f))))
  h (by decide +kernel)
end C1135
namespace C1140

def g : Lean.RArray Formula := (efJ (l (y (b 13 (b 6 (b 3 (b 1 jWAH jWwv) (b 4 (l (a jWQr jWG)) (b 5 jWRB (l (a (a jW6K jWXm) jWVF))))) (b 9 (b 7 jWh (b 8 (l (a (a (a (a jWBx jWFn) (v 3)) jWAz) jWF)) (l (a (a jWHu jWAi) jW2)))) (b 11 (b 10 jWAq1 (l (a (a (a (v 4) jWZ) (m 256 (v 8))) jWxd))) (b 12 jWAC jWI)))) (b 19 (b 16 (b 14 jWm (b 15 (l (a (a (a (a (a jWAq0 jWCK) jWww) (v 2)) (v 5)) jWM)) (l (a (a jWO jW2) jWF)))) (b 17 (l (a (a (a (a jW4W jWDw) jWQ0) (m 13 (v 5))) jW2)) (b 18 (l (a (a (a (a (a jWMV jWfO) jWPA) (m (-13) (v 5))) (v 6)) jWNS)) (l (a (a (a (v 7) jWO) jWF) jWda))))) (b 22 (b 20 (l (a (a (a jWc jWE) jWN) jWZb)) (b 21 (l (a jWN jWc)) jWIi)) (b 24 (b 23 (l (a jWhu jWG)) (l (a (a jW2t jW2) (v 5)))) (b 25 (l (a (a jWO (v 5)) jWCS)) (l (a (a (a (a (a (a (a (a (a (a jWCw jWAv) (m 31855513 (v 7))) (m 43604762 jWE)) (m 1476579 jWB)) (m (-72128992) (v 5))) (m (-45081341) jWF)) (m 14731237 (v 4))) (m 1372005 jWA)) jWOG) (m 63021 (v 0))))))))))) jWAR jWQt jWAS jWAZ jWa0 jWLo jWAe jW8)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 8 (bkDK 0x6ccfb1717b00845d30723b251dc09ed411004003d8b30f191d2f77b074bdded3f25f6b55fea69d2160d9a20e) (d 7 (d 6 (d 5 (vJ8 0x4c78fe9b01fcc77c5d9ff11b80000054802e3ad97fb0131df17660cbed51861efad810020c8557fe0399255a001527dd0a93eeff8197daa302a733e3e15399f1f097946d7981066591d11366558b0) (d 4 (d 3 (bkDK 0x1a207fe8fc0af6f14dce6f0dbc412769490090950003d8b381d10f68769abfd4d3c4e780e1b40e) (d 2 (bkDK 0x1b33ec5ef847e32f72760bbc40256a490090950003d8b381d10f68769e398734c4e780e1b40e) (d 1 (bkDK 0x64a286305fc089933bfdc0611f8cbdc979e995b19ffc26f11895912402425400001ec59c0e884047f6eb2c0047f6eb2d4e78112240f) (bkDK 0x2aa09b0286f54f58028d100792f0025a822800f62cc3c64ab82ae80018a1e2139031d216101b210)))) (bkDK 0x55403fb430d0187dc024bc2cde0b9e868ada8110020007b1660f18da8b57beeaf77242c101b30f))) (bkDK 0xe1ab98389dd40630fc43c914c02b3012ce4cac09cf0657612ce4cad0950cd0304000b8a1b82e286ffe48f0b3ff823c2cffef300a7c392a53a35e0f1d310)) (bkDK 0x9397b8fc56c807d1055b175f3fdb1466f14702304397a8c1b60b58002e286c2e286ffd237d8ffc237d8ffd14288cac03ca94e8d70e9c20e)))
  h (by decide +kernel)
end C1140
namespace C154

def g : Lean.RArray Formula := (efD (l (y (b 7 (b 3 (efD jWBD jWMo jWAG) jWBSD) (b 11 (b 9 (b 8 jWY jWAq) (b 10 jWNf jWBN)) (b 13 (b 12 jWBv jWRY) (b 14 jWDo (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAq5) jWAt) jWAq6) (m 27646912 jWA)) (m (-48839408) jWC)) (m 48709984 (v 7))) (m (-9952924) jWE)) jWAq7) jWAq8) jWAq9) jWAK5) jWAK6) (m 3799 jWB)) (m 473475 jWG))))))))) (l jWBSE) jWkh)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 1 (vA 0x224440) (jD 4043025 0x2b59110256666831800000528b7cd3060ba1a0b2372c61177619f22d7107f4cecedc262b07f79ed023a9e6240c4b2372c62a20d7b1cf137048002c8481d7062c)) (d 2 (d 1 (jD 3997969 0xa2df34d80d0120fc76103ef15e18c002400c284d8ae937628498e8e26af9d088dbf8b67ff34bf9d0d4789d00333894449e3894834fb9c23f8d9b1ef043fa519403110a4e) (jD 4030737 0x12b333403520fc7419400002420f52afe0a1362ba264c07263a389abe742236fe20711ed2fe74351e1a112ece3240058e2520d3ee1447d166c124a1fe0094653110a4c)) (d 1 (bkDL 0x145be69b80d1da64ee55ae18d400782317884b9df98455b2423c16218880832c26a0c90f1c111) (bkDL 0x394034056b223c32d82822339b091089879c8b5c41ff13d0d50f8e983da0475e3cc4818f11305441af7dcde83d160002c84f01d7062f8f9e111))))
  h (by decide +kernel)
end C154
namespace C155
def p0:=vNg 0x401c2006801064040b
def p1:=vc 0x401c008a0040a
def p2:=vF 0x860417406402
def g : Lean.RArray Formula := (b 4 (efE (l (y (b 13 (b 6 (b 3 (b 1 jWz jWjc) (b 4 jWi (b 5 jWCe jWMm))) (b 9 jWz5 (b 11 (b 10 jWGP jWF0) (b 12 jWR3 jWT2)))) (b 20 (b 16 (b 14 jWh (b 15 (l jWAHZ) jWAq)) (b 18 (b 17 jWDv jWU8) (b 19 jWTM jWF1))) (b 23 (b 21 (l jW8p) jWAjm) (b 25 jWAn6 (b 26 jWFL (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-32009756) (v 6))) jWAv) (m 22356895 jWA)) (m 27646912 jWE)) (m (-48839408) jWB)) (m 48709984 (v 8))) (m (-9952924) jWF)) (m 31145420 (v 5))) (m 131145420 (v 3))) (m 8452131 (v 7))) jWAK5) jWAK6) (m 3799 jWH)) (m 473475 jWJ)))))))))) jWNz jWAqX (l (j jWFf (y (l (a (a jWCQ jWEQ) jWR)))))) (b 6 (b 5 (l (j (j jWB1 (j jWGQ (y (b 1 jWCY jWAUk)))) (j (y (efD jWDA jWA4 jWFW)) (j (y (efD jWHU jWA4 jWUY)) (y (efD jWBs jWPY jWAd2)))))) jWEM) jWADL))
private def bKN:=tree85 d (fun i=>[p0,p1,p2].getD i p0) (fun i=>[(bkDL),((fun t=>jD (t%268435456) (t >>> 28))),(vc)].getD i (bkDL)) vA 3 2 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKN 0x511149cd9d42f9ffde440ff1327e170121732e12f800046722ec015e4a5f8ca880003b5b3173a0afe4e2003a85f3c40750be78825f7a6f00a847bfe45ac00ae59c3c4aae67b189d3a826459c54814d75ff81fcc68a3022a04388b05bc818200bbeaf9e73616b01ea542c0814d75e1141053073e47659220830ab93e7cc44623b15106bdf50231d2bc819ca7bde0ff5526e1212fa80244268c1e224d403242394025c592823c02c4068c832c278da090bc789947684649c7b5afbfb8e7b2aa371cf91d9612fa80244068c3e224d44394025c592823c02c4bac9e945c4f1d411170f3da32837c4305f8484bd44623c49350192239404b81871c9823c058818b202032c04881e36624261fb40648516a09cc17e1212f51188f124d48728097030e39304780b10316404065809103c6cc484c3c47684a0df10c17e1212f51188f124d406488e5012e061c72608f0162062c8080cb0122078d98909874ec6a15f23b7ff01f3103f14601f11601f00d9166384b9000d3568cecd48aa2d60679d3b1750802be476f4057c8edea28414843de342e058c1a9d851a394d34f9f213200f2a2803801160081206dd857c8edf71da7f2086db709097d401221310f1126a019211ca012e2c9411e01620313202019613c69048533c588a0e2c40f7110d19c09204fcef801f819bc3ad097000481426c57698ff78af0e8e26afa946500622149e742236fe84f90eb13f9d0d478098d5364350c6a9afc84a41a7de2b1a1b2a1128910735bf1f18a07a24244d3ca4809c039df1f03f0275e31c25c40859278b693c1d2400076b7091a24241e0498307b804c5283422462362c56c1b005cfcac70ee8d3870848713ef44e352ecb05f8484bc000004f06144b28177100128cbc1ad064ca231c96302ea2565354d90d707a40b9996103aa27ce1890c87de81ad0515d0dac17e1212f0000013c18512ca05dc4004a32f2c99446392c605d44aca6a9b21ae0f4817332c207544f9c312190f1037a00e352ecb05f8484bc0000009e0c2896502ee20004a32f06b409d00333e0d536435e0b1817512b2a98a268bf05cccb08503e0217c9f3e624399db4d41bbc07e28c07f053b5fbe12f206092b34648e074607c1805d6a43608a808b01661e6d60cf80f529e82c4174c6810333b5d08ee177d236793a74c48793c588a0e2c40f633)
  h (by decide +kernel)
end C155
namespace C163
def p0:=vF 0x850417408404
def p1:=bkDL 0x31828c08a808b02d6c0005939811e09390145b342799b8d28d08450415a13950d75820e9c310
def p2:=bkDL 0x4c80510d32ea281db5b8984bc008354667243c0878cae26e2e271490f49f6239380001dad8e115a0d9b311
def g : Lean.RArray Formula := (efJ (l (y (b 14 (b 7 (b 3 (efD jWq jWBD jWDY) jWAXQ) (b 10 (b 8 jWJY jWAFH) (b 12 jWyY jW6k))) (b 21 (b 17 jWBJi jWBJj) (b 24 (b 22 jWDb (b 23 jWB5 jWFF)) (b 26 (b 25 (l jWzI) (l jWAHw)) (b 27 (l jWAHx) (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAq5) jWAv) jWAq6) (m 27646912 jWD)) (m (-48839408) jWB)) jWHr) (m (-9952924) jWF)) jWAq7) jWAq8) jWAq9) jWAK5) jWAK6) (m 3799 jWH)) (m 473475 jWJ)))))))))) (l jWAHy) (l (j (j (y (b 2 (b 1 jWRn jWI) jWTO)) (y (b 1 jWh5 (l (a jWAkc jWR))))) (j (y (ebD jWAIJ jWAlY jWAK7)) (y (b 1 (l jWAkd) (l jWAK7)))))) jWAP jWBC jWAS (l (j (y (l (a jWI6 jWC))) (y (l (a (k 26) jWS))))) (l jWAGD) (l jWxF))
private def bKO:=tree85 d (fun i=>[p0,p1,p2].getD i p0) (fun i=>[(vD),(bkDL),(vJc),(vj6),(vIY),(vx)].getD i (vD)) (vD) 4 2 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKO 0x421460137ebb3c2ce4247868bfe0818e6809a69468422820a240cc318283b889f92dae08a808b0c1074e9888aa79a021398a422e8990867f93bd0d7886df4aae12780487c1ca7021e01d2726e1fa23d978e2890f262c7a0dc000076b61c215a06cda088c279c6062c110c8164096028297971c1ac380fe2ccc4e2607f2c8dcb1fd00ad644781510c60fd28b7cd37a15745201849ec68a4f3a2291b88336793a625b94a53fcbad181d300002c84f003ae0c5f0182e868f07cf989124792b1ae08301fc76ceff1c17e51ae9f0fa09ef141620ba35c91985ce6f424e00000153d056ab789002c427d63b3a0282f9df54a593cd9c918bf31d378d22d01183ecf590d8f1ae67d600028cf201afc5ab058aa980815539e88ce3b07f90c59fc7a0241f8ecb0d5e0ff8a2de46ed7dc333810938004a9d1c4d5f2145b342616f1802b3fce86a3c1dcd64ff0216cd4bc8a2d9a13855c8bf3c4a328018885270284d8aec12ef9dbdc27f2344c88cfd4b9ca2d9a13469c12702cae26e2e217d783fc0d5ebb7a0003b7b6894131e0000ed6c708ad06cd1888c478945be69b84fcc68a303df0df2c08eca78475849c847b3afb1acdc69468422820a412f0a0b03b045404586083a70c445d3c44082d034091c6f5e0c681000c0d5c48214c88d2384c80a21a6580ffd9e6b7c24e0035e0f679adee568001dbd826e2e2717440e15180003b5b1c22b41b346202c1e222041681a048e61095443b67b97e14900003b5b82460aa8a5ff01ffb37435c24e20438124d87b3afb1b1d2c92d667723dc000076f61e866ac7a207818688581c36620389e22041681a048e229)
  h (by decide +kernel)
end C163
namespace C178
def p0:=vF 0x85841940a405
def g : Lean.RArray Formula := (b 7 (b 3 (ebD (y (b 14 (b 7 (b 3 (efD jWBD jWFv jWz) jWbA) (b 10 jWBIk jW5G)) (b 21 (b 17 jWBKM jWBKN) (b 24 jWBKO (b 26 (b 25 jWCD jWCi) (b 27 jWHP (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 jWAq5) jWAf) jWAq6) (m 27646912 jWC)) (m (-48839408) jWE)) (m 48709984 (v 7))) (m (-9952924) jWG)) jWAq7) jWAq8) jWAq9) jWAK5) jWAK6) (m 3799 jWF)) (m 473475 jWH))))))))) (j jWCa (y jWD2)) (j jWBSF (j (j (y (efD jWh9 jWAHG (l (a (k (-832)) jWK)))) (y jWBSG)) jWBSH))) (b 5 jWArA (b 6 (l jWAxN) jW0))) (b 11 (b 9 (b 8 jWAN jWTV) (b 10 jWhq jWu)) (b 13 (b 12 jWeU (l jWBSI)) (b 14 jWLV jWAZ))))
private def bKP:=tree85 d (fun _=>p0) (fun i=>[(vc),(bkDL),(vCL),(vBV),((fun t=>jD (t%268435456) (t >>> 28))),(veD)].getD i (vc)) vA 4 1 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKP 0x84211067c807e52d07780e711820b3a005f804816a41287d889b01062aa059b11901e2456c5083312128fe0ff61b31e27f22601ff585063ff83b4064801ffb56e70b7a80488f8829a00732f3eed84ca649b739240eb0a0c7915af6585f818643853b26a28509888f07d31a07fd6bd96170bf8f4ebcd701f9d14146022c0cf82de40c139a55494d11ea34247585063b29a8a742787d91514074c48613f587306f98d9e17f01f853ab80fc1ab6d1ce0bfc1e450ffc1321c205282de00ad32a40bebc1fe4037c4fd6dc48183c8a1ce2900df13f5900df31b3b051ff547a00001dad93e7cc4c8a3c86fe91f74509fe45c200a27bc17fa4b4abff41320e11025f7a6f0b3c00ad19550117110292d2af1c5335e3280d4f8f200003b5b13c790486f3c4e80199e17f1fec6a9c1fe73d04c870814a0b7802b4cab452f9e85f397128fd72439c528a5550ecb0fce2f72d77740001dad94270c4c6c3d0f0796fff1a3101103614024141abec38f81e37fff00430cc19060206c100ece2fae1a0e07f7e2e33ac37f220671321c205282de00ad00225500bb470d53c38bc5869c9035cb8f0027408190000ed6c9c38624331e4c75d8a482de20216061ad3cb81d222198b658362448447b808d776de45281a11918cef9fdb8a325b96d0000ed6e09181f38624329e745851819f059c818207a75e6b19a55494d11ea3424eb0a0c72634481a62eff9163fd86cc74454045820386242c9e8a1e20bf8f9019c77815b11820b3a005f804816a41287d808301364aa059b11941ce07419888927ca067c807e52d077815b11820b3a005f804816a41287d889b01062aa059b11901e2639c1083312128f720c03e77fd767c24c51822a40fe9c898599060b9b03dc3c079861f431b4308fd724306f3db85c0f70f01c1bd9afc70d33257327b5334580788b074e9090f4789d00333c07e3fd8d5383fce7a09900000ed6c0a505bc015a655a297cf42f9cb8947eb921ce29452aa876587e717b96bbbbe1084e1898d879f8b8ceb7addc4dbe0ffc8e099000003b5b1346dfcde1678015a00212a4026b470d53c1c4f1515bb89b791035cb8f03fb41bde5c2074ea090e07d8e9d8bc0c0e0e061622828f923bc0e70304166802fc11702d504c0e494e5820c09b4aa0b3263c02f5cb0b65a62415b274e1088987a191901f8f901b8ef2304166802fc0482d504ca2cc9e1820c09b4aa0b300ffc4d018715b039c1d38422281ea314b51de2304167400bf022e02d48250fb1136020c5540b3131e8624078915b01ce08419890927c5c07f9ffc9dfff4a488149bd52f0b38808588e9391248447b8813ff93bf003e89e44c8005f08331230130a73a78030034f86800003b5b824608509890f2793a040dd55e4744c805282df002b417d7faf612a4bebfd7b234e0aa294238389e2bf085484c800076b61c206cda088ba792108ef2304166802fc11702d504c3ec083026d2a82cc98f00998903c515b039c1d06422219e5189b75b3c5859c818208cc6997c66a180e3397276669c4607a81431f78f8a1446e912fe4323d80bc10348c5450df645404581e3c622361e385dc61499c68b1da08ae4418476cf72f80f9d701f9490498810b06c40e922198b6586c512123dc08d776de8a5068403693924439464b72dc0003b5b848c1f38424349e802801100081e068e802801120081c068e624411641)
  h (by decide +kernel)
end C178
namespace C454

def g : Lean.RArray Formula := (ebD (y (b 9 (b 4 jWBQc (b 6 jWhQ jWBRU)) (b 13 (b 11 jWxf jWAnd) (b 15 (b 14 jWBd jWB6) (b 16 jWBM (b 17 jWE0 (l jWBSK))))))) (j (y (b 1 (l (a jWSn jWCX)) (l (a (a (a (a jWMa jWko) jWVV) jWnD) jWN)))) (y (b 1 jWRA (l (a jWnD jWN))))) jWADK)
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 2 (d 1 (vI 0x1120881000) (bkDL 0x5a5c85d884c822828ba145bd27c590f4110c893b8b84f96a2483a0a910f527f0e1b212)) (d 2 (d 1 (bkDL 0x55806f44099887f385dc8c2af22897a0a9021c0cd02740a729a09f1623a97e6ec81f0f9f212) (bkDL 0xf6bf8701bd10bf9021a10d430041a6f5d7914419c506f707081c23cd22afecf06687ce2c9e748c82508c4d04f8b11d45a7099ff0f1e212)) (d 1 (bkDL 0x37177afc06cb408ce3dc385d888885b414f046c1250b21e82208556a2483a0a933df2c9f0f9f212) (bkDL 0x5c80d806fdd2f0bf301b397da60006581f7a43da0540148b82c7d1abca864321e0006581f196d4e8fa3ae7054c3d6000bcf5f8053b2e7c0e655e9e2742a27f0e9d212))))
  h (by decide +kernel)
end C454
namespace C455

def g : Lean.RArray Formula := (efK (l (y (b 10 (b 5 (b 2 jWXj jWBQi) (b 7 (b 6 jWAG jWg) (b 8 jWFa (b 9 jWj jWh)))) (b 15 (b 12 (b 11 jWBG jWIo) (b 13 jWJY (b 14 jWAO jWAL))) (b 17 (b 16 jWCy jW5) (b 18 jWY (b 19 jWpF (l (a (a (a (a (a (a (a (a (a (a (a (a (a jWBSJ jWAv) (m 23998673 (v 9))) (m 28210141 jWD)) (m (-17273457) jWB)) (m (-52156841) (v 7))) (m (-10988656) jWF)) (m 51972 (v 4))) (m 100051972 (v 2))) (m 7547637 (v 6))) jWArB) jWArC) (m 96748 jWH)) (m 458195 jWJ)))))))))) (l (j jWJk (y jWBQj))) (l (j jWQ3 (j jWOe (y (l (a (a (k 1) jWF) jWV)))))) (l jWAp1) (l (j (j jWOQ jWM4) (j (y (efD jWSH jWSe jWl)) (y jWAka)))) (l (j (j (y (b 2 jWzJ jWApu)) (y (b 1 jWAp2 (l (a jWAkc jWR))))) (j (y (b 1 jWAp3 (l jWAK7))) (y (b 1 (l (a jWYI jWMy)) (l jWAK7)))))) jWTi jWEy jWAP jWU7)
private def bKQ:=tree85 d (fun _=>(vB 0)) (fun i=>[(vB),(bkDL),(vV),(vF),(vI),(vD7)].getD i (vB)) vA 4 1 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKQ 0x294236e857407f32077aa02859809a84a0d702dc6a80b8c32434308284468d24b1274f86cd1090907ad0a880fc9580dc758113a42cc4456820e09d823a04405c42a24e1241d0549624e9f870d90909679b742ba03f9903f050b301350941ae05b8d500fd5461921a1841422346925893a7c3668848483c5a15101f92b01ff4859888ad041c13b047408c3ac08a2151270920e82a4b1274fc386c848493c461ba15d01fcc81dea80a166026a12835c0b71aa02e30c90d0c20a111a349b5150f0d97212120fb42a203f2560371d6044e90b31115a083827608e81101710a8938490741536a2a1f0e18212128f30dd0ae80fe640fc142cc04d42506b816e35403f5518648686105088d1a4da8a8786cb909090796854407e4ac07fd2166222b410704ec11d0230eb022885449c2483a0a9b5150f870c1090907a846e8393f9260e64e4ea80a166004a41a84a8db1aa02e02db40eab8c20a111a34825f9b9e1b34424271e6e8393f9260fe0a166004a41a84a8db1aa01faa139002fc19d858c20a111a34825f9b9e1b34424271e2211089179037f740a108d0a47fac08ec20973533275402859c044a06b80b70d5a30c646b53b69274a98909c7a1004442088153c91e4040be0df053e5e00046dc300fb18b45ac19905ac1a90835f4205012a719f504b91e4040bb004c214316b752059c0000022d065f2c2fb560101dc7d7e30009842a85f44af7d5660378495bd08022210440a9d122f206fdd05088d0d9808e77f24b607e4a51aa4e4ea80a166044a8db1aa02e417f1a3986694e9b212140f420088841102a7a1cd011795e40dfdd0284234291feb063b0a3533275402859c044a06b80b70d5a30c646b53b69274a9890967a1004442088153c48808e0e421104fee814211a291feb01fcc86105f82859c026a0940d7016ec30c4869b493650c40443d9e04f80a7cbc60011b70f007d8c5b91ac1990e9583521607584a9c67d60bfed0b3904f781a0cbe5e0bed58071dc7d7e3e326a2b301bd93a70c40743d042322f8363b671ee8050811a0366400bc948e0a167c009a8094236c12723088215123bc4d2136694444e3e1a102d0210100c7c45d0a565d77ba028411a229d1bb7732603fd85c142cf004d40943542fa583cea41cb3bb6691366d040523e244047439a022e4407df92c965817ee828446854d698bc20c142cc04d42506d806cdf7bad18be960f3cee3ebf1eb0cd29d3a4202c9f0f081a812048e39)
  h (by decide +kernel)
end C455
namespace C456
def p0:=vc 0x114008810000
def p1:=bkDL 0x2d01f1fa017154af827c40db81141649075b9575590f4110da925a8c5999beaff0e1a213
def p2:=bkDL 0x2d01f1fa01b1500857989c27c4445059241d6e55d5643d0440a30226f4c890abea3af0880da7fd85ee2a7f0f1e213
def g : Lean.RArray Formula := (efF (l (y (b 12 (b 6 (b 3 jWAif jWaZ) (b 9 (b 7 jWby jWAig) (b 10 jWAW (b 11 jWDC jWIu)))) (b 18 (b 15 jWBRC jWBRV) (b 21 (b 19 jWDe (b 20 jWTk jWCU)) (b 23 jWAAN (b 24 jWCV (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-99948028) (v 6))) jWAf) (m 23998673 jWA)) (m 28210141 jWD)) (m (-17273457) jWE)) (m (-92696974) (v 8))) (m (-10988656) jWG)) (m 51972 (v 5))) (m 100051972 (v 3))) (m 7547637 (v 7))) jWArB) jWArC) (m 96748 jWF)) (m 458195 jWH)))))))))) (l jWyg) jWGN (l (j jWhG (y (l (a (a jWAAL jWEQ) jWK))))) (l (j (j jWnF (j jWnG (y (b 1 jWyh (l (a (m (-160) jWC) jWK)))))) (j (y (efD jWyi jWdK (l (a jWNY jWK)))) (j (y (efD jWyj jWdK (l (a (m 96 jWC) jWK)))) (y (efD jWyk (l jWAG6) (l (a (m 480 jWC) jWK)))))))))
private def bKR:=tree85 d (fun i=>[p1,p0,p2].getD i p1) (fun i=>[(bkDL),(vLt),(vC),(vK),(vEN)].getD i (bkDL)) vA 3 2 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKR 0x9110444c2d01f1fa01b15010af31384f8888a0b2483adcabaac87a08828c089bd322455f51d78880da7fd98b15ffe1d3a4262e0ead2a4c5a03e3f402e2a95f04f881b702282c920eb72aeab21e8221b524b518b27c41d02426220e8a00883800005bec28a00883000005be45682381666a5e02e2a8bc42abe13e2033b7d6782282c920eb72aeab21e8220bd0f31e98feb1df4c9625bea7aeb9fe1c38426318e5a2483a0be41c13e2039517ff8228280bdcabaac87a08834dd75fa58c7747d2cbeed782a140221fe1c384242b8e220040b800005af6ac5f745e07f3217e222216d053d2483adca46c1250b21e82308556a0a9bc6f9fe1c34426248e5a0e81b5c7ffc0fe642fc44442da0a7a49ae52360928590f411842ab5054bebc61fe1d3a426258f11680c5f745e07f3217e222216d053d2483adca46c1250b21e82308556a0a937d855fe1e3c426258f16205b22261bf74b00fb95bc4c037ccabd310af31304f800000c08fbee490032c0e420f24e1c05e7af053b2e72291feb2ae5c596dc9cec285902e9a6006581ca6868481117132b9619c637b3162bffc25675695261680fc7ea8a92be09f88014108130223a5a481d3724568ac83d02208ef1a5b24b4a344721327c40e9c31315474500441c00002df614500441800002df226b407c7e805c552be09f1036e045059241d6e55d5643d04436a496a31661d302ff0e1c21312071140220c00002d78b110188b01102000016bc443158a1d901388e4d29807f5bc67fc17e00000b2435e017b3a172a5eee6084dcf70eb672c682035a1c18f531ddc549c906170283cb2cec71ec153e6011d7d981058ac7be94156d7a79afe139fb8143e8d10c8c6db15fe156788d013849fe0ef80f810ccfc785fa884380137bdb0bd0205025174fb822489bddf638f6fca1ae0cf036a2e8fe9c570d37a23934a7e34a4986795241688eff878f1099083b4537203f3520bf91855e613e2c481944bd0ca82d2066a2fa0bd94d1d4ac736bff87cf9098923b4537203f3520bf91855e613e2c481944bd0ca82d2066a2fa0bd94d1d49d2c16ff87cf9098923c434437203f3520bf91855e613e2c481944bd0ca82d2066a2fa0bd94d1d48de4c1ff87cf9098923c58816d843e0557c07c46807c158269dc2fd4443d36d1e0578411f0125c4b1c17a040806b018db8b39d929419e8ef285bac1d1b64d3624a92b3103ffc3c7884c781e2c450645)
  h (by decide +kernel)
end C456
namespace C461
def p0:=bkDL 0xb42de03b150b3102823a627e09515a49e823e44425e0ad1e87596a2483ac642f2ff0e9d212
def p1:=bkDL 0xb41d0b780fc542cc40a090549f82557527a08f91109781ace7ac65a893586e0dff0e9d212
def g : Lean.RArray Formula := (ebE (y (b 10 (b 5 jWoz (b 7 jWys jWAnJ)) (b 15 (b 12 (b 11 jWCB jWEj) (b 13 jWY (b 14 jWSl jWU9))) (b 18 jWBJg (b 19 jWB6 (b 20 jWBM (l jWBSK))))))) jWoF (j jWo0 (y jWWL)) (j (j jWo1 (j (y jWAG8) (j (y (efD jWdI jWg (l jWAG7))) (y (b 1 jWyl jWpR))))) (j (j (y (b 1 jWym (l (a (m (-208) jWA) jWN)))) (y (efD jWAHA jWI (l (a jWNj jWN))))) (j (y (efD jWyn jWg (l jWAG7))) (j (y (b 1 jWdJ (l (a jWnD jWN)))) (y (b 2 jWyo (b 3 jWI jWcJ))))))))
private def bKS:=tree85 d (fun i=>[p0,p1].getD i p0) (fun i=>[(vC),(bkDL),(vK),(vHS)].getD i (vC)) vA 2 1 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKS 0x36d925a258a374076ea01c9bae13857c842af30ab2a28a9021c8cd02740a709a09f5af36a767e2244424273d1a040810ea42120af5012a7b5810499112764a54678f506988905eaeefec6dfc4080848477a2d0742de03f150b31028241527e0955d49e823e44425e0359cf58cb5126cb9902ff0f1e212129f52b683a16e30d0e08672a59ef8578808a0a02d2e4de133f5baf2ed7d457efa22215123ce0ef6daae52c14f1e24a2a03d9017e1c3842434bc440081700000b3a491a03fa908482bd404a8062d6ea5e8104992ce764a54678f503fe0735322417a0409b41857dfc4080848537a3407f52109057a809500c5add4bd02093259cec94a8cf1ea07fc0e6a64482f40813be90e77f88101090a6f45a16f01d8a859881411d313f04a8ad24f411f22212f02b47a1d65a8920eb72dbcffe1e3c42425bca45ba1b301f9ca967bc2bc0354054169726e133f5bae3586d9d510a891e61f7001bca5829e38284468d2357f02bc366c8486078880102e00001671a209f03741df210abcc2aca897a0a9021c8cd02740a709ad88ea40100df0f1921210df8d12c41ba0ef90855e6156544bd054810e466813a05384d04f9752a8aef9fc3c78848447b441ba0ef90855e6156544bd054810e466813a05384d04f8b11d4eacde0f878d909086fdb3451ba0ef90855e6156544bd054810e466813a05384d04f8b11d4b42a7f5f87cf909088f68a3741df210abcc2aca897a0a9021c8cd02740a709a09f1623a99ba7495f0f9f212111e3879c8024c2312c3b3f00a7f450816d2511a01ba908482bd404a9ed6041264449d929519e3d41a622417a0409cbb0ffffc4080848477a2402206000017788d00dd4842415ea0254f6b020932224ec94a8cf1ea0d31120bd0204fb708defe204042423bd120110300000bba88d00dd486fc15ea0254f6b020932224ec94a8cf1ea0d31120bd0204e04882ffe204042423bd120110200000bbc234037521bf057a80953dac0824c8893b252a33c7a834c4482f408137c4350ff0f9f21211de22404408000059d2846806ea437e0af5012a7b5810499112764a54678f506988905e810269f86d1fe1f3e42423be2444071422031140220400002ce41)
  h (by decide +kernel)
end C461
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uC4S {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.f.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C326.test (tYrH G L M_m T a a2 b c e i k mG mG2 r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨hrI h,⟨hrC h,hrF h⟩⟩,⟨⟨hrB h,hrT h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨apH a,⟨hrG h,hrA h⟩⟩,⟨⟨(show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+256*mG+(-512)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-256)*mG+512*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),
  apo k r w eq⟩⟩,⟨⟨apn k r w eq,
  apB h eq gap vv⟩,⟨(show (-256)+M_m+(-1)*L≤0 from (by clear * - ma0;omega)),
  (show (-512)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega))⟩⟩⟩,⟨⟨⟨hrD h,hrJ h⟩,⟨hrE h,
  (show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩⟩,⟨⟨(show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  apG h vv⟩,⟨apE h eq gap vv,
  (show 1+100000000*i+(-34506158)*b+(-100000000)*v+22886218*k+27117752*r+(-18411477)*u+(-50000000)*e+(-8710245)*w+3970*a2+100003970*T+8497642*c+(-19629336)*G+1324647*L+37792*xT+477883*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega)),
  (show (256+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0;omega))⟩⟩,⟨(show ((-256)+G≤0∨(-1536)+5*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),⟨(show (((-255)+G≤0∨(257+(-1)*G≤0∨((-256)+M_m≤0∧(-2560)+(-1)*yT≤0)))∨(((-512)+M_m≤0∧(512+(-1)*L≤0∧(-512)+(-1)*yT≤0))∨(((-768)+M_m≤0∧(512+(-1)*L≤0∧1536+(-1)*yT≤0))∨(768+(-1)*xT≤0∧7680+(-1)*yT≤0)))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=256;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),ubK r_half⟩⟩⟩,⟨⟨ubK v,⟨ubK mG2,sep85 mG 1⟩⟩,⟨apM a,⟨sep85 r_half 63,ubK b⟩⟩⟩⟩

theorem uC4W {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.f.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C331.test (tYrL G L T a a2 b c e i k r u v w xT yT)
  ⟨⟨⟨⟨⟨hrL h,hrQ h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrB h,
  apH a⟩,⟨hrG h,hrA h⟩⟩⟩,⟨⟨⟨hrH h,
  (show 256+(-1)*G≤0 from (by clear * - hg;omega))⟩,⟨apl r w hw,hrD h⟩⟩,⟨⟨hrE h,
  (show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-34506158)*b+(-100000000)*v+22886218*k+27117752*r+(-18411477)*u+(-50000000)*e+(-8710245)*w+3970*a2+100003970*T+8497642*c+(-19629336)*G+1324647*L+37792*xT+477883*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩,⟨(show ((64+k+(-1)*r+w≤0∧(-3840)+44*k+(-44)*r+44*w+(-1)*yT≤0)∨((-1)*k+r+(-1)*w≤0∧(-3840)+(-1)*yT≤0)) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et;(left;omega);(right;omega))),
  (show ((-1)*k+r+(-1)*w≤0∨(a+2*G+(-1)*k+(-2)*w≤0∨2*G+r+(-1)*i+(-2)*k+(-2)*w≤0)) from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩

theorem uC4h {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.f.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C345.test (tYrR G L T a a2 b c e i k mG r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),
  apH a⟩⟩,⟨⟨hrK h,hrG h⟩,⟨hrA h,
  (show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨(show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega)),⟨hrH h,
  (show 256+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨aps k r e w a _ G b v i hi,
  aph k r e w a _ G b v i hi⟩,⟨ape k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apX k r e w a _ G b v i hi,⟨apL k r e w a _ G b v i hi,hrD h⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-34506158)*b+(-100000000)*v+22886218*k+27117752*r+(-18411477)*u+(-50000000)*e+(-8710245)*w+3970*a2+100003970*T+8497642*c+(-19629336)*G+1324647*L+37792*xT+477883*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,hrd h⟩,⟨(show ((-511)+G≤0∨(-1536)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((((-255)+G≤0∨257+(-1)*G≤0)∨((k+(-1)*r+w≤0∧((-1)*L≤0∧(-2560)+(-1)*yT≤0))∨(((-64)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-768)+(-1)*yT≤0))∨((-128)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-1)*yT≤0)))))∨((((-192)+k+(-1)*r+w≤0∧(192+(-1)*k+r+(-1)*w≤0∧(-3328)+(-1)*yT≤0))∨((-256)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-512)+(-1)*yT≤0)))∨((((-320)+k+(-1)*r+w≤0∧320+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-768)+(-1)*yT≤0))∨((448+(-1)*k+r+(-1)*w≤0∧(-3840)+(-1)*yT≤0)∨(((-384)+k+(-1)*r+w≤0∧384+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-3072)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=256;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩,⟨⟨sep85 mG 1,
  apM a⟩,⟨sep85 r_half 115,⟨sep85 k 142,sep85 r 230⟩⟩⟩⟩,⟨⟨⟨ubK e,ubK i⟩,⟨ubK b,sep85 r 180⟩⟩,⟨⟨sep85 k 166,sep85 k 213⟩,⟨sep85 r 170,⟨sep85 w 340,ubK v⟩⟩⟩⟩⟩

theorem uC4m {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 256 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.f.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 exact ubX.IP.C353.test (tYrP (0:ℤ) L T a a2 b c e i k r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrQ h,⟨hrC h,hrF h⟩⟩⟩,⟨⟨hrB h,⟨hrT h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩,⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨apH a,hrG h⟩⟩⟩⟩,⟨⟨⟨hrA h,⟨hrH h,
  apa⟩⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrD h⟩⟩⟩,⟨⟨hrJ h,⟨hrE h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-34506158)*b+(-100000000)*v+22886218*k+27117752*r+(-18411477)*u+(-50000000)*e+(-8710245)*w+3970*a2+100003970*T+8497642*c+(-19629336)*(0:ℤ)+1324647*L+37792*xT+477883*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show (((((-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨(64+(-1)*k+r+(-1)*w≤0∧(-36)*k+36*r+(-36)*w+(-1)*yT≤0))∨((64+k+(-1)*r+w≤0∧((-64)+(-1)*k+r+(-1)*w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))∨(128+k+(-1)*r+w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))) from (by clear * - cost;simp only[Mode53.zero,udL] at cost;rcases cost with et|et|⟨et|et,ab⟩;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;omega))),⟨apM a,sep85 r_half 31⟩⟩⟩

theorem uBC8 : Rules53 .f 256 ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC4m h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uC4W h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uC4S h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uC4h h lev hb hi cost
theorem uCxy {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 16 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:psiSpec.low*H+psiSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/16
 let qT:=T/4
 let mG:=G/16
 let mG2:=mG/2
 exact ubX.IP.C1328.test (tYrL G L T a a2 b c e i k r u v w yT z)
  ⟨⟨⟨⟨⟨⟨hrL h,hrC h⟩,⟨hrF h,⟨hrB h,hrS h⟩⟩⟩,⟨⟨apH a,hrK h⟩,⟨hrA h,⟨hrO h,hrM h⟩⟩⟩⟩,⟨⟨⟨(show 16+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩,⟨apl r w hw,⟨hrN h,hrD h⟩⟩⟩,⟨⟨hrE h,
  (show (-16)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨(show (-16)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),⟨apC h hw edge,
  (show 1+100000000*i+(-100000000)*v+54526217*k+60662106*r+(-77339305)*u+11820573*e+(-45079465)*w+61756664*a2+3607953*T+11084606*c+(-21588657)*G+369673*z+1842031*L+1961585*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apO r w a G i edge⟩,⟨(show (((k+(-1)*r+w≤0∧(-192)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((-4)+k+(-1)*r+w≤0∧(-192)+(-1)*yT≤0))∨((8+(-1)*k+r+(-1)*w≤0∧(-240)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((20+(-1)*k+r+(-1)*w≤0∧(-64)+(-1)*yT≤0)∨(28+(-1)*k+r+(-1)*w≤0∧(-192)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),
  apM a⟩⟩

theorem uCx3 {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 16 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→psiSpec.rest*H≤yW) (mainW:G=H → Main psiSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/16
 let qT:=T/4
 let mG:=G/16
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 obtain ⟨ruleT,bin2,bin3,mainT,bin7⟩:=cost
 exact ubX.IP.C1332.test (tYrA G L T a a2 b c e i k mG mG2 r r_half u v w yT z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrL h,hrR h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨hrY h,hra h⟩⟩⟩,⟨⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩,⟨api a,
  apH a⟩⟩,⟨⟨hrK h,hrA h⟩,⟨hrO h,⟨(show G+(-16)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+16*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(show c+(-1)*G+16*mG+(-32)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-16)*mG+32*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrM h,
  (show 16+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨aps k r e w a _ G b v i hi,
  aph k r e w a _ G b v i hi⟩,⟨ape k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩⟩⟩,⟨⟨⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩,⟨hrN h,hrD h⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-16)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-16)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-100000000)*v+54526217*k+60662106*r+(-77339305)*u+11820573*e+(-45079465)*w+61756664*a2+3607953*T+11084606*c+(-21588657)*G+369673*z+1842031*L+1961585*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,
  (show ((-31)+G≤0∨(-48)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩,⟨(show ((49+(-1)*G≤0∨(-47)+G≤0)∨((-60)+k+(-1)*r+w≤0∨((-1)*L≤0∨68+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin2 bin3;omega)),⟨(show ((((-15)+G≤0∨17+(-1)*G≤0)∨((k+(-1)*r+w≤0∧((-1)*L≤0∧(-192)+(-1)*yT≤0))∨(((-4)+k+(-1)*r+w≤0∧(-192)+(-1)*yT≤0)∨((-8)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-144)+(-1)*yT≤0)))))∨((((-12)+k+(-1)*r+w≤0∧(12+(-1)*k+r+(-1)*w≤0∧(-96)+(-1)*yT≤0))∨((-16)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-48)+(-1)*yT≤0)))∨(((-20)+k+(-1)*r+w≤0∧(20+(-1)*k+r+(-1)*w≤0∧(-1)*yT≤0))∨((28+(-1)*k+r+(-1)*w≤0∧(-192)+(-1)*yT≤0)∨(((-24)+k+(-1)*r+w≤0∧24+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-64)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=16;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  (show (((-15)+G≤0∨17+(-1)*G≤0)∨((-27)+k+(-1)*r+w≤0∨(((-28)+k+(-1)*r+w≤0∧(28+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0))∨32+(-1)*k+r+(-1)*w≤0))) from (by clear * - bin7;simp only at bin7;omega))⟩⟩⟩,⟨⟨ubK u,⟨ubK mG2,sep85 mG 1⟩⟩,⟨apM a,⟨sep85 w 17,ubK i⟩⟩⟩⟩,⟨⟨⟨sep85 k 7,⟨sep85 r 12,sep85 r_half 5⟩⟩,⟨sep85 w 20,⟨sep85 k 10,ubK v⟩⟩⟩,⟨⟨sep85 k 9,⟨ubK a,ubK e⟩⟩,⟨sep85 r 10,⟨sep85 k 12,sep85 w 21⟩⟩⟩⟩⟩

theorem uCx9 {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 16 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near psiSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ k r e w a G c b v i p T u z L xT yT e+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/16
 let qT:=T/4
 let mG:=G/16
 let mG2:=mG/2
 obtain ⟨u0,fl0,ma0,mb0,mc0,mv0,mx0⟩:=cost
 obtain ⟨u1,fl1,ma1,mb1,mc1,mv1,mx1⟩:=mix
 let M_m:=min u0 u1
 exact ubX.IP.C1338.test (tYrP G L M_m T a a2 b c e i k r u v w yT z)
  ⟨⟨⟨⟨⟨⟨hrF h,hrB h⟩,⟨hrc h,⟨hrT h,
  apH a⟩⟩⟩,⟨⟨hrK h,⟨hrA h,hrO h⟩⟩,⟨(show 16+(-1)*G≤0 from (by clear * - hg;omega)),⟨apY e v i src,
  apo k r w eq⟩⟩⟩⟩,⟨⟨⟨apB h eq gap vv,
  ap1 L hl⟩,⟨(show (-16)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1;omega)),⟨hrN h,hrW h⟩⟩⟩,⟨⟨hrV h,⟨hrD h,hrE h⟩⟩,⟨(show (-16)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨apE h eq gap vv,
  (show 1+100000000*i+(-100000000)*v+54526217*k+60662106*r+(-77339305)*u+11820573*e+(-45079465)*w+61756664*a2+3607953*T+11084606*c+(-21588657)*G+369673*z+1842031*L+1961585*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega))⟩,⟨(show ((-16)+G≤0∨(-48)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),
  (show (((-15)+G≤0∨(17+(-1)*G≤0∨((-16)+M_m≤0∧(-80)+(-1)*yT≤0)))∨(((-32)+M_m≤0∧32+(-1)*yT≤0)∨(((-48)+M_m≤0∧144+(-1)*yT≤0)∨(64+(-1)*L≤0∧144+(-1)*yT≤0)))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=16;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩⟩

theorem uCyF {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 16 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero psiSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ k r e w a 0 c b v i p T u z L xT yT 0+(0)*yW:=by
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
 let q_div:=4*(k-r+w)/16
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1343.test (tYrL (0:ℤ) L T a a2 b c e i k r u v w yT z)
  ⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrR h,⟨hrC h,hrF h⟩⟩⟩,⟨⟨hrS h,⟨apH a,hrK h⟩⟩,⟨hrA h,⟨hrO h,
  apa⟩⟩⟩⟩,⟨⟨⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨apu,
  (show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega))⟩⟩,⟨hrN h,⟨hrW h,hrV h⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨hrX h,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-100000000)*v+54526217*k+60662106*r+(-77339305)*u+75423342*e+(-45079465)*w+61756664*a2+3607953*T+11084606*c+(-21588657)*(0:ℤ)+369673*z+1842031*L+1961585*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apV h⟩,⟨(show (((k+(-1)*r+w≤0∧((-1)*L≤0∧(-1)*yT≤0))∨(4+(-1)*k+r+(-1)*w≤0∧(-64)+(-1)*yT≤0))∨((8+(-1)*k+r+(-1)*w≤0∧(-128)+(-1)*yT≤0)∨((12+(-1)*k+r+(-1)*w≤0∧(-192)+(-1)*yT≤0)∨(4+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨ubK u,
  apM a⟩⟩⟩

theorem uDDa : MixRules62 .psi 16 ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ (0):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uCyF h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uCxy h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uCx9 h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uCx3 h lev hb hi cost ruleW mainW
theorem uCuZ {k r e w a H G c b v i p T u:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 256 H) (hb:H∣2*(k-r+w)) (hi:EvenHigh66 k r e w a H G b v i T):
 0≤Line53.price ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ k r e w a G c b v i p T u 0 0 0 0 e:=by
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
 let q_div:=2*(k-r+w)/256
 let qT:=T/4
 let mG:=G/256
 let mG2:=mG/2
 have hg:=hi.hi
 have src:=hi.src
 have hw:=hi.hw
 have hw1:=hi.eq
 have hw2:=hi.w2
 have hw5:=hi.w5
 let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i)
 let aux1:=(if a≠1 then (10:ℤ) else 0)
 exact ubX.IP.C1130.test (tYrH G T a aux0 aux1 b c e i k mG mG2 p qT q_div r r_half u v w)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrU h,hrR h⟩,⟨hrI h,hrC h⟩⟩,⟨⟨hrF h,hrB h⟩,⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),hrK h⟩⟩⟩⟩,⟨⟨⟨hrA h,
  (show G+(-256)*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*G+256*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)+mG+(-2)*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨(show c+(-1)*G+256*mG+(-512)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-256)*mG+512*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨hrP h,⟨hrH h,hrM h⟩⟩⟩⟩⟩,⟨⟨⟨⟨apAn h,
  (show k+(-1)*r+w+(-128)*q_div≤0 from (by clear * - hb;omega))⟩,⟨apFi k r w _ hb,
  (show 256+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨apGM k r e w a _ G b v i T hi,
  apCA k r e w a _ G b v i T hi⟩,⟨apBv k r e w a _ G b v i T hi,⟨apBw k r e w a _ G b v i T hi,
  apBE k r e w a _ G b v i T hi⟩⟩⟩⟩,⟨⟨⟨hrN h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),
  (show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega))⟩⟩,⟨⟨hrE h,
  (show 1+(-1)*mG≤0 from (by clear * - hg hc heq;omega))⟩,⟨(show (-256)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),⟨(show (-256)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-100000000)*v+31855513*k+43604762*r+1476579*u+(-1539600)*e+(-45081341)*w+14731237*c+1372005*p+100000000*T+63021*G≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,⟨(show (T≤0∨40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p≤0) from (by have h_0:=h.pay.fixed;clear * - h_0;omega)),
  (show ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega))⟩⟩,⟨(show (((1+(-1)*T≤0∨1+T≤0)∨(2+(-1)*e≤0∨e≤0))∨((1+(-1)*i≤0∨1+i≤0)∨((-1)+a≤0∨((-2)*r+w+a≤0∨(-152)+80*k+5*w+40*a+(-4)*p+(-90)*r≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega)),⟨apR r e w a v i,
  (show ((a≤0∧10+(-1)*aux1≤0)∨((2+(-1)*a≤0∧10+(-1)*aux1≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux1≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux1,aa] <;> omega))⟩⟩⟩,⟨⟨sep85 k 153,⟨ubK i,sep85 aux0 102⟩⟩,⟨⟨ubK mG2,sep85 mG 1⟩,⟨ubK qT,ubK e⟩⟩⟩⟩,⟨⟨⟨sep85 q_div 2,⟨sep85 r 170,sep85 w 341⟩⟩,⟨⟨ubK v,sep85 r_half 86⟩,⟨sep85 r 173,sep85 p 820⟩⟩⟩,⟨⟨sep85 k 213,⟨sep85 q_div 3,sep85 k 214⟩⟩,⟨⟨sep85 a 10,sep85 w 345⟩,⟨sep85 r 175,sep85 a 7⟩⟩⟩⟩⟩

theorem uCue {k r e w a H G c b v i p T u:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 256 H) (hb:H∣2*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r+i):
 0≤Line53.price ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ k r e w a G c b v i p T u 0 0 0 0 e:=by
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
 let q_div:=2*(k-r+w)/256
 let qT:=T/4
 let mG:=G/256
 let mG2:=mG/2
 exact ubX.IP.C1135.test (tYrQ G T a b c e i k p q_div r u v w)
  ⟨⟨⟨⟨⟨⟨hrU h,hrI h⟩,⟨hrC h,hrB h⟩⟩,⟨⟨hrT h,hrK h⟩,⟨hrA h,⟨hrP h,hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,
  apAn h⟩,⟨apEH k r e w _ G v i hb hg src hw,⟨(show k+(-1)*r+w+(-128)*q_div≤0 from (by clear * - hb hw hg src;omega)),
  (show (-1)*k+r+(-1)*w+128*q_div≤0 from (by clear * - hb hw hg src;omega))⟩⟩⟩,⟨⟨(show 256+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩,⟨hrE h,⟨hrX h,
  (show 1+100000000*i+(-100000000)*v+31855513*k+43604762*r+1476579*u+(-1539600)*e+(-45081341)*w+14731237*c+1372005*p+100000000*T+63021*G≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,ubK q_div⟩,⟨ubK v,ubK e⟩⟩

theorem uCuj {k r e w a H c b v i p T u:ℤ}
 (h:uba k r e w a H 0 c b v i p T u 0 0 0) (lev:ubJ 256 H) (hb:H∣2*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.even.zero H (k-r+w) 0 0 0 0):
 0≤Line53.price ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ k r e w a 0 c b v i p T u 0 0 0 0 0:=by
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
 let q_div:=2*(k-r+w)/256
 let qT:=T/4
 let q_sz:=(7*a-12*w-4*r+3)/2
 let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6
 let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12
 exact ubX.IP.C1140.test (tYrP (0:ℤ) T a b c e i k (0:ℤ) (0:ℤ) p q6 q_div r u v w)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrI h,hrC h⟩⟩,⟨hrB h,⟨hrS h,hra h⟩⟩⟩,⟨⟨hrK h,⟨hrA h,hrb h⟩⟩,⟨⟨(show (-1)*(0:ℤ)+2*(0:ℤ)≤0 from (by clear * - c0;omega)),
  (show c+(-1)*(0:ℤ)+256*(0:ℤ)+(-512)*(0:ℤ)≤0 from (by clear * - c0;omega))⟩,⟨hrP h,hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,⟨apFU h,
  (show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩⟩,⟨apj r e w a i,⟨apg r e w a i,
  (show k+(-1)*r+w+(-128)*q_div≤0 from (by clear * - hb;omega))⟩⟩⟩,⟨⟨apFi k r w _ hb,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),hrE h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-100000000)*v+31855513*k+43604762*r+1476579*u+(-72128992)*e+(-45081341)*w+14731237*c+1372005*p+100000000*T+63021*(0:ℤ)≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,ubK q_div⟩,⟨sep85 w 1,ubK v⟩⟩,⟨⟨ubK e,
  apKQ k r w⟩,⟨sep85 q6 3,⟨ubK i,ubK r⟩⟩⟩⟩

theorem uDDq : EvenRules53 256 ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb hz cost
  exact uCuj h lev hb hz cost
 ·intro k r e w a H G c b v i p T u h lev hb hg src hw
  exact uCue h lev hb hg src hw
 ·intro k r e w a H G c b v i p T u h lev hb hi
  exact uCuZ h lev hb hi
theorem uC1d {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.f.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C154.test (tYrL G L T a a2 b c e i k r u v w xT yT)
  ⟨⟨⟨⟨hrL h,⟨hrQ h,hrC h⟩⟩,⟨⟨hrF h,
  apH a⟩,⟨hrG h,hrA h⟩⟩⟩,⟨⟨⟨hrH h,
  (show 64+(-1)*G≤0 from (by clear * - hg;omega))⟩,⟨apY e v i src,hrD h⟩⟩,⟨⟨hrE h,
  (show (-64)+(-2)*c+G≤0 from (by clear * - hg hc heq;omega))⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-32009756)*b+(-100000000)*v+22356895*k+27646912*r+(-48839408)*u+48709984*e+(-9952924)*w+31145420*a2+131145420*T+8452131*c+(-19246287)*G+1286210*L+3799*xT+473475*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩,⟨(show ((16+k+(-1)*r+w≤0∧(-960)+44*k+(-44)*r+44*w+(-1)*yT≤0)∨((-1)*k+r+(-1)*w≤0∧(-960)+(-1)*yT≤0)) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et;(left;omega);(right;omega))),
  (show ((-1)*k+r+(-1)*w≤0∨(a+2*G+(-1)*k+(-2)*w≤0∨2*G+r+(-1)*i+(-2)*k+(-2)*w≤0)) from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩

theorem uC1o {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.f.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C155.test (tYrA G L M_m T a a2 b c e i k mG mG2 r u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨hrU h,⟨hrC h,hrF h⟩⟩,⟨hrc h,⟨hrS h,hrT h⟩⟩⟩,⟨⟨apH a,⟨hrG h,hrA h⟩⟩,⟨⟨(show G+(-64)*mG≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*G+64*mG≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show c+(-1)*G+64*mG+(-128)*mG2≤0 from (by clear * - hg heq hc;omega)),
  (show (-1)*c+G+(-64)*mG+128*mG2≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨app h eq gap vv,
  (show 64+(-1)*G≤0 from (by clear * - hg;omega))⟩⟩,⟨⟨apY e v i src,
  apn k r w eq⟩,⟨apB h eq gap vv,
  (show (-64)+M_m+(-1)*L≤0 from (by clear * - ma0;omega))⟩⟩⟩,⟨⟨(show (-128)+M_m+(-1)*xT≤0 from (by clear * - mb0;omega)),⟨hrV h,hrD h⟩⟩,⟨⟨hrE h,hrX h⟩,⟨(show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-32009756)*b+(-100000000)*v+22356895*k+27646912*r+(-48839408)*u+48709984*e+(-9952924)*w+31145420*a2+131145420*T+8452131*c+(-19246287)*G+1286210*L+3799*xT+473475*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega))⟩,⟨(show (64+(-4)*G+M_m≤0∨4*G+(-1)*L≤0) from (by clear * - mc0;omega)),
  (show ((-64)+G≤0∨(-384)+5*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩⟩,⟨⟨(show (((-63)+G≤0∨(65+(-1)*G≤0∨((-64)+M_m≤0∧(-640)+(-1)*yT≤0)))∨(((-128)+M_m≤0∧(128+(-1)*L≤0∧(-128)+(-1)*yT≤0))∨(((-192)+M_m≤0∧(128+(-1)*L≤0∧384+(-1)*yT≤0))∨(256+(-1)*L≤0∧(192+(-1)*xT≤0∧1920+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=64;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  apM a⟩,⟨ubK mG2,sep85 mG 1⟩⟩⟩

theorem uC2E {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.f.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 exact ubX.IP.C163.test (tYrA (0:ℤ) L T a a2 b c e i k q12 q6 r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),⟨hrL h,hrQ h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩⟩⟩,⟨⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨apH a,hrK h⟩⟩,⟨⟨hrG h,hrA h⟩,⟨hrH h,hrM h⟩⟩⟩⟩,⟨⟨⟨apa,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),
  apj r e w a i⟩⟩,⟨⟨apg r e w a i,
  apm r e w a⟩,⟨apq r e w a,
  (show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega))⟩⟩⟩,⟨⟨hrD h,⟨hrJ h,hrE h⟩⟩,⟨⟨(show (-1)+e+i+v≤0 from (by clear * - ez;omega)),
  (show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega))⟩,⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-32009756)*b+(-100000000)*v+22356895*k+27646912*r+(-48839408)*u+(-50000000)*e+(-9952924)*w+31145420*a2+131145420*T+8452131*c+(-19246287)*(0:ℤ)+1286210*L+3799*xT+473475*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apS k r e w v i hz⟩,⟨(show (((((-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨(16+(-1)*k+r+(-1)*w≤0∧(-36)*k+36*r+(-36)*w+(-1)*yT≤0))∨((16+k+(-1)*r+w≤0∧((-16)+(-1)*k+r+(-1)*w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))∨(32+k+(-1)*r+w≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))) from (by clear * - cost;simp only[Mode53.zero,udL] at cost;rcases cost with et|et|⟨et|et,ab⟩;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;omega))),
  apM a⟩⟩,⟨⟨sep85 k 1,ubK v⟩,⟨sep85 q6 25,⟨sep85 q12 25,sep85 r_half 7⟩⟩⟩⟩

theorem uC2N {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 64 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.f.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C178.test (tYrR G L T a a2 b c e i k mG r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrR h⟩⟩,⟨⟨hrI h,hrC h⟩,⟨hrF h,hrB h⟩⟩⟩,⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),
  api a⟩⟩,⟨⟨apH a,hrK h⟩,⟨hrG h,hrA h⟩⟩⟩⟩,⟨⟨⟨(show G+(-64)*mG≤0 from (by clear * - hg heq hc;omega)),⟨(show (-1)*G+64*mG≤0 from (by clear * - hg heq hc;omega)),hrH h⟩⟩,⟨⟨(show 64+(-1)*G≤0 from (by clear * - hg;omega)),
  aps k r e w a _ G b v i hi⟩,⟨aph k r e w a _ G b v i hi,
  ape k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apW k r e w a _ G b v i hi,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩,⟨⟨hrD h,hrE h⟩,⟨(show (-64)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-32009756)*b+(-100000000)*v+22356895*k+27646912*r+(-48839408)*u+48709984*e+(-9952924)*w+31145420*a2+131145420*T+8452131*c+(-19246287)*G+1286210*L+3799*xT+473475*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show ((-127)+G≤0∨(-384)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show ((((-63)+G≤0∨65+(-1)*G≤0)∨((k+(-1)*r+w≤0∧(-1)*L≤0)∨(((-16)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-192)+(-1)*yT≤0))∨((-32)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-1)*yT≤0)))))∨((((-48)+k+(-1)*r+w≤0∧(48+(-1)*k+r+(-1)*w≤0∧(-832)+(-1)*yT≤0))∨((-64)+k+(-1)*r+w≤0∧((-1)*L≤0∧(-128)+(-1)*yT≤0)))∨((((-80)+k+(-1)*r+w≤0∧80+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-192)+(-1)*yT≤0))∨((112+(-1)*k+r+(-1)*w≤0∧(-960)+(-1)*yT≤0)∨(((-96)+k+(-1)*r+w≤0∧96+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-768)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=64;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩,⟨⟨sep85 mG 1,
  apM a⟩,⟨sep85 w 70,ubK e⟩⟩⟩,⟨⟨⟨ubK a2,sep85 r_half 22⟩,⟨sep85 k 41,ubK i⟩⟩,⟨⟨sep85 w 85,sep85 k 53⟩,⟨sep85 r_half 21,ubK b⟩⟩⟩⟩

theorem uBDZ : Rules53 .f 64 ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC2E h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uC1d h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uC1o h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uC2N h lev hb hi cost
theorem uC6B {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.f.far H (k-r+w) G a k r w i xT yT):
 0≤Line53.price ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C454.test (tYrP G L T a a2 b c e i k lh r u v w xT yT)
  ⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),hrU h⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),
  (show (-1)*xT+(-32)*lh≤0 from (by have h_0:=h.q.hX;clear * - h_0;omega))⟩⟩,⟨⟨hrI h,hrC h⟩,⟨hrF h,⟨hrB h,
  apH a⟩⟩⟩⟩,⟨⟨⟨hrG h,hrA h⟩,⟨(show (-1)*G+16*lh≤0 from (by clear * - hg;omega)),hrH h⟩⟩,⟨⟨hrD h,hrJ h⟩,⟨hrE h,⟨apC h hw edge,
  (show 1+100000000*i+(-99948028)*b+(-100000000)*v+23998673*k+28210141*r+(-17273457)*u+(-92696974)*e+(-10988656)*w+51972*a2+100051972*T+7547637*c+(-18210116)*G+1371322*L+96748*xT+458195*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨(show ((k+(-1)*r+w+4*lh≤0∧44*k+(-44)*r+44*w+(-240)*lh+(-1)*yT≤0)∨((-1)*k+r+(-1)*w≤0∧(-240)*lh+(-1)*yT≤0)) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et;(left;omega);(right;omega))),
  (show ((-1)*k+r+(-1)*w≤0∨(a+2*G+(-1)*k+(-2)*w≤0∨2*G+r+(-1)*i+(-2)*k+(-2)*w≤0)) from (by clear * - cost;simp only[Mode53.far,Mode53.spec] at cost;omega))⟩⟩

theorem uC6C {k r e w a H c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.f.zero H (k-r+w) z L xT yT):
 0≤Line53.price ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ k r e w a 0 c b v i p T u z L xT yT 0:=by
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
 exact ubX.IP.C455.test (tYrA (0:ℤ) L T a a2 b c e i k lh qT r r_half u v w xT yT)
  ⟨⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),
  (show (-1)*c≤0 from (by clear * - c0;omega))⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),⟨(show (-1)*xT+(-32)*lh≤0 from (by have h_0:=h.q.hX;clear * - h_0;omega)),hrI h⟩⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,⟨hrc h,hrY h⟩⟩⟩⟩,⟨⟨⟨hrS h,
  (show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega))⟩,⟨(show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega)),⟨apH a,hrG h⟩⟩⟩,⟨⟨hrA h,
  apa⟩,⟨hrH h,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),
  (show 1+100000000*i+(-99948028)*b+(-100000000)*v+23998673*k+28210141*r+(-17273457)*u+(-52156841)*e+(-10988656)*w+51972*a2+100051972*T+7547637*c+(-18210116)*(0:ℤ)+1371322*L+96748*xT+458195*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show (u≤0∨(((-1)+u≤0∧(3+(-1)*a≤0∧1+(-1)*k+(-1)*i≤0))∧(2+(-1)*r+(-1)*i≤0∧((-2)+T+(-4)*qT≤0∧2+(-1)*T+4*qT≤0)))) from (by clear * - ht;omega))⟩,⟨apEv k r e w v i hz,⟨apFc k r e w v i hz,
  apGU k r e w v i hz⟩⟩⟩,⟨⟨(show ((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yT≤0)))∨((-1)*k+r+(-1)*w+4*lh≤0∧(-36)*k+36*r+(-36)*w+(-1)*yT≤0))∨((k+(-1)*r+w+4*lh≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0)∨(k+(-1)*r+w+8*lh≤0∧44*k+(-44)*r+44*w+(-1)*yT≤0))) from (by clear * - cost;simp only[Mode53.zero,udL] at cost;rcases cost with et|et|⟨et|et,ab⟩;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;omega))),
  apHI r e⟩,⟨ap3 k,⟨apM a,
  apJm T⟩⟩⟩⟩

theorem uC6D {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.f.spec G H a r w i L xT yT):
 0≤Line53.price ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 let M_m:=u0
 exact ubX.IP.C456.test (tYrR G L M_m T a a2 b c e i k lh r u v w xT yT)
  ⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),⟨hrU h,hrI h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hra h,⟨hrT h,
  apH a⟩⟩,⟨hrG h,⟨hrA h,
  (show (-1)*G+16*lh≤0 from (by clear * - hg;omega))⟩⟩⟩⟩,⟨⟨⟨hrH h,⟨apo k r w eq,
  apn k r w eq⟩⟩,⟨apB h eq gap vv,⟨(show M_m+(-16)*lh+(-1)*L≤0 from (by clear * - ma0;omega)),
  (show M_m+(-32)*lh+(-1)*xT≤0 from (by clear * - mb0;omega))⟩⟩⟩,⟨⟨hrN h,⟨hrV h,hrD h⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨apG h vv,
  (show 1+100000000*i+(-99948028)*b+(-100000000)*v+23998673*k+28210141*r+(-17273457)*u+(-92696974)*e+(-10988656)*w+51972*a2+100051972*T+7547637*c+(-18210116)*G+1371322*L+96748*xT+458195*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show ((G≤0∨(G+(-16)*lh≤0∨(G+(-32)*lh≤0∧((-1)*G+32*lh≤0∧(-1)*c+32*lh≤0))))∨(((G+(-48)*lh≤0∧((-1)*G+48*lh≤0∧(-1)*c+32*lh≤0))∨(G+(-64)*lh≤0∧((-1)*G+64*lh≤0∧(-1)*c+64*lh≤0)))∨(((-1)*G+80*lh≤0∧(-1)*c+G≤0)∨((-1)*G+80*lh≤0∧(-1)*c+G+(-16)*lh≤0)))) from (by clear * - hbuck;omega))⟩,⟨(show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0;omega)),⟨(show (G+(-16)*lh≤0∨(-96)*lh+5*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega)),
  (show ((1+(-1)*G+16*lh≤0∨(1+G+(-16)*lh≤0∨(M_m+(-16)*lh≤0∧(-160)*lh+(-1)*yT≤0)))∨((M_m+(-32)*lh≤0∧(32*lh+(-1)*L≤0∧(-32)*lh+(-1)*yT≤0))∨((M_m+(-48)*lh≤0∧(32*lh+(-1)*L≤0∧96*lh+(-1)*yT≤0))∨(64*lh+(-1)*L≤0∧(48*lh+(-1)*xT≤0∧480*lh+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=(16*lh);(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega))⟩⟩⟩

theorem uC6J {k r e w a H G c b v i p T u z L xT yT:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 2048 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.f.main H (k-r+w) G L xT yT):
 0≤Line53.price ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ k r e w a G c b v i p T u z L xT yT e:=by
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
 exact ubX.IP.C461.test (tYrP G L T a a2 b c e i k lh r u v w xT yT)
  ⟨⟨⟨⟨⟨⟨(show 128+(-1)*lh≤0 from (by clear * - lev;omega)),hrU h⟩,⟨(show (-1)*L+(-16)*lh≤0 from (by have h_0:=h.q.hL;clear * - h_0;omega)),⟨(show (-1)*xT+(-32)*lh≤0 from (by have h_0:=h.q.hX;clear * - h_0;omega)),hrI h⟩⟩⟩,⟨⟨hrF h,hrB h⟩,⟨apH a,⟨hrK h,hrG h⟩⟩⟩⟩,⟨⟨⟨hrA h,
  (show (-1)*G+16*lh≤0 from (by clear * - hg;omega))⟩,⟨hrH h,⟨aph k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩⟩⟩,⟨⟨apX k r e w a _ G b v i hi,⟨apL k r e w a _ G b v i hi,hrD h⟩⟩,⟨hrJ h,⟨hrE h,
  (show 1+100000000*i+(-99948028)*b+(-100000000)*v+23998673*k+28210141*r+(-17273457)*u+(-92696974)*e+(-10988656)*w+51972*a2+100051972*T+7547637*c+(-18210116)*G+1371322*L+96748*xT+458195*yT≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  (show ((G≤0∨(G+(-16)*lh≤0∨((-1)*G+32*lh≤0∧(-1)*c+32*lh≤0)))∨((((-1)*G+48*lh≤0∧(-1)*c+32*lh≤0)∨((-1)*G+64*lh≤0∧(-1)*c+64*lh≤0))∨(((-1)*G+80*lh≤0∧(-1)*c+G≤0)∨((-1)*G+80*lh≤0∧(-1)*c+G+(-16)*lh≤0)))) from (by clear * - hbuck;omega))⟩,⟨(show (1+(-32)*lh+G≤0∨(-96)*lh+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega)),
  (show (((1+(-1)*G+16*lh≤0∨1+G+(-16)*lh≤0)∨((k+(-1)*r+w≤0∧(-1)*L≤0)∨((k+(-1)*r+w+(-4)*lh≤0∧((-1)*xT≤0∧(-48)*lh+(-1)*yT≤0))∨(k+(-1)*r+w+(-8)*lh≤0∧((-1)*L≤0∧(-1)*yT≤0)))))∨(((k+(-1)*r+w+(-12)*lh≤0∧(-208)*lh+(-1)*yT≤0)∨(k+(-1)*r+w+(-16)*lh≤0∧((-1)*L≤0∧(-32)*lh+(-1)*yT≤0)))∨((k+(-1)*r+w+(-20)*lh≤0∧((-1)*xT≤0∧(-48)*lh+(-1)*yT≤0))∨(((-1)*k+r+(-1)*w+28*lh≤0∧(-240)*lh+(-1)*yT≤0)∨((k+(-1)*r+w+(-24)*lh≤0∧(-1)*k+r+(-1)*w+24*lh≤0)∧((-1)*L≤0∧(-192)*lh+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=(16*lh);(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega))⟩⟩

theorem uBDM : Rules53 .f 2048 ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb hz cost
  exact uC6C h lev hb hz cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hg src hw edge bin cost
  exact uC6B h lev hb hg src hw edge bin cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg src eq gap vv hl hx cost
  exact uC6D h lev hg src eq gap vv hl hx cost
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb hi cost
  exact uC6J h lev hb hi cost
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
open ProximityPrize.SubmissionBinaryLower.Ar85
namespace ProximityPrize.SubmissionBinaryLower.ubX.IP
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
private def bkBY:=rows85 41 0x258724a08018d3dfb3400c3093fd0006d7b8d640024286e77801f73188c400b6d5e6200058e146b3003f620302802fced3a80012225a3d000c19477d3007e6944530031467499c0171c83d76009a23a1370063a16c278023f0658a4027ae55226016da6a97300a3978a5b807a84d040c03a3367ee6011ddc34e10166787f3f81c306a7a4429153a4dfe36bdc6b27f7466cfdcff800033117d80001573ade0000e1421400005938b280002d5fe9c00033ac4a2000144bea80000a3929d00007059ae00002f31b1e000185d38100009d86f3800054788ac00039db68200024b463d00017e83f50000f4782d80005d95d28000399d5d40001accf0e8000ad47a5c0005d77fec000390daa3000144cfee00008358478000591970c0002df6245000134e82f8000cfcdd98000b96fd000006e1d2b90002a21a1500011b2a2bc000a655a640005f079c500031853f80001389102c000d440e160005f74a280003a7ff2000017a68500000c1c1e520007371860000230ffe8000188d496c000f50becc0004798e330003a1e3f10001985f39c000af6bfa6000f9ecd4a0004f202c10003bc49e5800002d5fe8000ddba9fd0005066d2c8002faf080400157d2b660008f647ea000440fdef80033f58194001fcd2e1e000ad888ef000b95f0f980059c5372c0033c8e24600108fbfe1000891d12f0004eddac10002b25959a001f6c59c60008b3548580041546bd800271874d2001194f4f70011c80d4080080ef046c00764c821c002f7624910010cda5f6800810da53400c8666fd8009521725100473136da805d945c82007e2e52ec6021c1db17f0000b9357e80005bec488000269d05e0002c29ffa0001d568f08000c08752000049154e60002761bcf00011b8c8380008f4b4ac00057b5fd2082a8d7b7f0002c29ffa8001ea41df4000043fc3e00041effcf0002a563de0433697dbfc00087076c40004ca79c5000387e0e180039bd03a400127d36440008bef92f000762536f8002513031c001194f4f600005938b2000f5c411180047ba4da000243d406600120ce694000ca1fb378004aec6a40002043694c0000ed992c001f8248128008de71e140041546bda00001f81630000b9fa6300000a14b480004e2bcce0002715e660002207ef780001bf4a3c0000fc0b1e0008a11deb000009e9da80002207ef40001e3e1e210551af6ff00009c57998000646e51c0048fd08ec0022c4f70500017953d98000c8dca3c0082062a8a0048fd08ed000028daca8000112957c0008dcafc600041effc900004df71980007d06cdc0005ab59a8000395b65d001040c55100011423bd4247e8476fe0000258b0200026210d4891fa11dbfc001ced692000100ce5c8000e6f40e98000c78d61400013385360000440fde00003c7c3c00006f3bbd0000a9a4ce000049e45500001c469e0800678d670c0022c4f70400042df59b0000944fa680036c6f8640005cfd31a065459147f0000fd69a08001289818c000191b94600005abfd30001422d7480022736934001cd3f4c200014f77af0003aa0d9a00002252afc0007541b3600211f7fc3000004f4ed0000258b02c0001f8163e00045bde540000385084000009e9dac00007e058e0002692457036c6f867f80028739af800195164500000962c0d00030fc4858001d71551c00219b4bec0002f83ce20000b57fa780000a36b28000044a55e0000a36b2b000678d670800d12483e4002379c784000137dc67000026fb8c8000fa0d9bc0001f41b360001cadb2e00086d6af40004383b62c000e56d9760000e142110003b129b78219b4bedfc0006bdef2800005e842b0004cfc04d80002f4215c00096a57ae00025a95eb00000edec80000440fdec000076f64200017a10af0001103f7b80001ea41800000cdf01e0000f520c1000066f80f800133f01340001d3ca9a0001d3ca9b00017714698001771469c000ac12318000ac12319
private def bkBZ:=rows85 39 0x5809c7ea00b66358f40190707e20023517f05004e8743840086d6af380157d2b678030e7c99c0061ad50ee008d1991dc01252440b802168b01300477bd0460087b30490018957ea6003287ecdf00765025de00dabb6b0c015617a4a00329081ba0047868bfe0085f90d7401f1d49aa00210c2f330048d7ef4e00944c0c7c03b501b4a807d3b244f00ceb588de013b76b04c02540be3f80599ecf2d00d9da04fc01840501f802084f6e50047a171eb0181e2a23803e76d33f007ea0409080d3b50d67017bb1248e020feaecf407121e26900e9eeff1f01af77d816020248c16c060a0fa8480832e7c07015bdfecce02dd6455bc04c031b85808f0d17ff020837587e04470d344c0c141f50981346b230202814718060b5dbf0c4413a1d0e17800068087f000099d1860001b431a000046ac75800086a6170001fcd9b60003850850000737d528000edec8700014296960004f79f24000e0b35c0001798d8f000574cd26000db12ef4001dcff7480034346ce0004e7bcb6000f1bce800016098eb00027287e80005e842be0009ad805c0019964218003d4830700066f80fe000f98f86c001accf0e80063a12e600089ce5b2001374e4440026b2434800639d4be000d215e1c00116fd85c002e758da0006eb4417000a6e9b4c001d3ca9bc0051e6a7e800ce1bdab0010ec3fe600288e1518007cc7c37800abe95b3001142f6160043119c500081205d680108fbfe1002e1078c8005dc51a7c0096a57af801cd8e0b400276ed6080086d6af44012290adf00211f7fc300589be93e00ac12319c0170e212e802f7624910000fe6cda000193f24403b129b7f80678d670f0001533bce0003a8e72c000440fde8001cd74970002faf07e00056a3d2c000ec1bdc00000393e700002aeede0009c0cbfc001fcd9b780024609f90005853ff4000afd9f880033114fb8007736ebb000f70fdd40000ea39c8002faf07f8004d6c02f0009dc03260016098eb4002513031800f5ad2ed001cde81d20001cd7494000055ddb8019d6b11b003e9d92260041799ddc008f0d17f80107c6f510039faa77600027032fc0004c842a8032670ded0042afcbce0162f1e7d40275af4f68001dcdbae0003ef4f5400001a06680000393e780002d5fe903e9d9227e00003345d40026556c000074bd59a000ceb588c00105e67740003c7c3c00093bd380000022ad7e00007113ec00689f12380084395840012d61d58003c3dc638007af60648000a84f9d00016f7b9c0074bd59ac008b60a8f001d940977000069f7ec00002ce20400107bff200025a95eb0006475f1c0001d199b4003adcd89800762536f00019f13040020e098b0004dd391180084ae3120002a13e760005abfd3c00f37f4498016e012040021b5abd000010d4c2c001b3677400029be6160004cfc04c00939169cc0005abfd38005e9a14000033114fa0025cda5cc0002d5fe980133f013700210e5612000861ca3800010d4c2800027a76b00537cc2de00b841e32400242552300013b0de70017d783fe00028dacac00044a55f801ee1fbab002c6f84cc00012c5818002c29ffa8007ad69760002207ef60004df719c000142969000b0a7feb00003b7b20000fa0d9bc00191b9478002761bcf00099f809a001cadb2ec0e645de5780001f816300064cf0f600018660500003d4830000066f80f0000edec8600004e134000bd342818011423bd7000881fbde00030117a400074f2a6802379c785000440fdee0000d010fc000133a3080003b7b210002082a7e0006a02b0c000f520c180019be03f0000a99de6000aa39b440018d61bc0002ee28d300074f2a6e002f37b804004cfc04d80096a57af00013de7c80003d4830400066f80f8006d20071000ac123180012d4af5c001496a7c000009e9da0018521d58002b107c80000ae99a4800cf1ace1001771469e002f4d0a04000e9e54d8000882e290039917794006382a4e002379c78580158246330004dd391000089ce5b00108c67b28024ca076300678d670e001771469c000146d6500002252af000191b946002b048c6400026fb8c800013d3b50033c6b3860003e8366c000e56d97000051b5950000894abe00026fb8cc00228477a8001f41b37000323728e0001f8163c001cadb2e80017a10af0011423bd60002f4215c004ec379f800ec4a6df00258a3fba0013b0de7c0001f8163801d894dbf
namespace C1243
def p0:=bkBY 0x6e8bd5ff831170048934d5a4f3d2e3b14990da80c91b9580e2977f31471685c9a204baa20d4545e7be951f4710d9b213
def g : Lean.RArray Formula := (efG (l (y (b 13 (b 6 jWAbq (b 9 (b 7 (l jWAC3) jWcm) (b 11 (b 10 jWCl jWv) (b 12 jWAE jWY)))) (b 20 (b 16 (b 14 jWn (b 15 jWHV jWEP)) (b 18 (b 17 jWAK jWGH) (b 19 jWCH jWE6))) (b 23 (b 21 jWEE (b 22 jWRi jWBN)) (b 25 (b 24 jWC8 jWBv) (b 26 jWDX (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAV (m (-13163684) (v 4))) jWAt) (m 16607649 (v 8))) (m 80931932 jWA)) (m (-92618742) jWC)) (m 2460419 (v 6))) (m 11686810 jWE)) (m 30071599 (v 5))) (m 4129480 (v 9))) jWAbr) jWAC4) (m 16387484 jWH)) jWAC5) (m 2249392 jWB)) (m 649691 jWG)) (m 2677451 jWF)))))))))) jWZE (l (j jWBa (y (l jWBAE)))) jWEh (l jWAC6) jWAbt)
private def bKA:=tree85 d (fun _=>p0) (fun i=>[(bkBY),(vC1),(vP)].getD i (bkBY)) vA 3 1 2
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (bKA 0xd5544c40dd0236d8ec4987b802449a6ad279e971d8a4c86d40648dcac0714bbf98a38b42e4d1025d5106a2a2f3df4a8fa3886cd9098c6727a76b9c4df719f878de741c35f000003813c3e23b030cc3ae42246547524812393428dacae1962c0b81eee0f27316aff4fc3f02c7e03e8366fc0ba2ff2703ab2c592a1f15630894abf85cadb2ef0276f1822c3a1ba077810eaa1af008f931d613245884dac067a3a602043143a81ae2394c7484a87d0e20d1a313138e3741f9fd0581fd5435e011f263ac2648b109b580cf474c040862875035c47298e90950fa1c41a34626291eaa88485f89bee303fa8c98c770d78005c1df3721c27a191a5bd6c0cc468f32d8fbf95c077cdc872c119a3fd0cc2f9cf0057e1e5c21648bac9cf3b0b89d825607d83c7884c863b745eaffc181fc8934d5c35c0017c526436a03246e564c1dab5cc52641bcee8812ea8835a63e39b083d2d8eca8fa3886cd9098ca735078de741c0fe0d10a56c35d401731085096d4b0727bebae9c311cb14db3d2d4244580e4a17acefd70d3b2d627f70d1d044010f1e2131b4f46a8af01fc1a214ad86ba802e6210a12da960e4f7d75d386239629b67a5a8488b01c942f59dfae1a765ac4fee1a3a088021e3c426341c9252cf53021e7652f35bdc0b3f196704fb27c025f000001d90e2a119bb839396c90099347930dc6bbf6006b3525e3c1918fe5001068f58c261d4d9847c42f13b66f94ce49278904627b1e76280b613f04917a85c035c5af81c0b17e4821e6f378c3ee059f8cbee00b4faf612f98878de741e005c1681612220a72c8760545d39be005c1681602f0115f66f22334558023b760a3b8e3ee3d21020ca078f20990e7df021d16fd85f81fc02d3ebd84bc467940f1bce8381c6031c4192372b84675d39e0718025e22a762f446a95c8aa0530c0001aac8c5017e02e40e9d3131e4e1b)
  h (by decide +kernel)
end C1243
namespace C1248
def p0:=vN 0x20080011a0040a
def p1:=vN 0x2008001180040b
def p2:=vN 0x2008001140040b
def p3:=vF 0xc90449405c02
def p4:=vL 0x8581124822c03
def p5:=bkBY 0x53a2cc1c2f9f300f43d74f7705e6e407cf3831800000238a680498d05380a599a2e47a6f75b5ba8ab6380f11b8c83f522a749b8032b211d16d518536ccdec03e5ee45e180336e18b129e114
def p6:=vG 0xc90470449405c02
def p7:=vW 0xca8479470415403802
def p8:=bkBY 0x11201ffe82fca68a9d101f9e863c800a0dd99c819572b36248b521a394f8aed24a5182314
def p9:=vG 0xcb8449c07405c02
def p10:=vEC 0x3ffb83c02ff421fb47120a0e0000132
def p11:=vEC 0x3ffb04402ff421fb47120a0e0000132
def p12:=bkBY 0x2f41fc840fcd431d400423200f2d13531e3d6610133104690928413a8b881fa474111183214
def p13:=vAX 0x3877e382919e18161d4
def p14:=vO 0x30a021e0c483064817
def p15:=bkBY 0x1b203f9916210344077350638dd043d4003486809f4a28d84352f97b00985175e976390afc8db41e601251576d9a4bfa1d022129e314
def p16:=vO 0x30a021e4c483064817
def p17:=bkBY 0x17a03f6aeef5f05f2103f3501b610ab50010132d135cc50ba19ea03e6208d2125082751a7c4cfc1fa47411119b214
def p18:=bkBY 0x16728842fc86bbcba039ff257f1488503b9e821d4429e4005872064ac13d2d79132023d280d282bb43bce7cab27d50d82502a121e316
def p19:=bkBY 0x17a07e46407e4207e6a18ea0020265a26ac0e41a8cf501f3104690928413a8ad8b522922622cec5e707411119d214
def p20:=bkBY 0x56c13ef40f91901f2103e6a18d4008092d2680360720d46f501e6211a00612a109d007b5229226459d8bce1d08919d114
def p21:=bkBY 0x7fae5ccf592a883622a7b3ae9ca410ae3d828853f2000a43900c80ca8264c9a5006850486f402500a81218516
def p22:=vG 0xcb047844941c803
def p23:=vW 0x8b847844941c807c02
def p24:=bkBY 0xba82ff3e672b6714b3345f03fcdc80ff3ce0c7c0000011c0a690c680538509e8a90c2b3def25dc46e320fc29153a4dc4ac808e8b6a8c0536ccdecf060bc64c4db80c58129e414
def p25:=bkBY 0x15ac4b407f21032c0773503f98855d40030b42681560404d0cb0c900928a49f821721d0221303314
def p26:=vDl 0x223c5b40ff80ffc04e00e05f93268f2407f094b3d4831e000001d000d716be071544f5ae00180ec185c0c1c1e50367ba15e00270ff989d29d1660d0ec4a6de00223c5b40cf536611c1db260dc08b0aac8301769e1352480b613e0922f50b0
def p27:=bkBY 0x1ce07f11201ffd05f290171574407cf431c80143764e619ae6cd013492d50d395f1bb5255182215
def p28:=jD 1053195 0x3fe07e02fc21e200dd08001da
def p29:=bkBY 0x16728842fc86bbcba039ff257e1481510a06f3d04ba8853c800b0e40c95827a5af2264047a501a505768779cf9564faa1b04a521e316
def p30:=bkBY 0x1410297f703ff268f1e4ffd8979c02c4df49fd4dc80c58006a6d5691f4f3812f25e0a7c000000011c0a68403cae6c53c8c680008a45db7c001d407bf6c0016ba5692c001ecb5807e4064d1e3c9c0ac8400e1f8387d001b772b1bc0db85326416
def p31:=jD 1053963 0x3ffef2f087f021a10102050c2
def p32:=bkBY 0x7fae5ccf592a883622a7b3ae94a402a08569ec94429f9000521c8064065413264d28034282437a01285218516
def p33:=bkBY 0x19a17f8893a13b9e0c17f295151d173d0c7c80050672d91f99c80c95cba485a8868728f896e37a2bc494519b414
def g : Lean.RArray Formula := (b 8 (efI (l (y (b 15 (b 7 (b 3 (efD jWA3 jWDm jWBp) jWAbu) (b 11 (b 9 jWAbv (b 10 jWAb jWD6)) (b 13 jWAay jW9k))) (b 23 jWAaz (b 27 jWwz (b 29 jWw0 (b 30 jWCo (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWAY (m (-13163684) (v 6))) jWBK) (m 16607649 jWA)) (m 80931932 jWB)) (m (-92618742) jWG)) (m 2460419 (v 8))) (m 11686810 jWH)) (m 30071599 (v 7))) (m 4129480 jWD)) jWAbr) jWAC4) (m 16387484 jWU)) jWAC5) (m 2249392 jWJ)) (m 649691 jWP)) (m 2677451 jWQ)))))))))) jWPg jWcU (l jWAC7) (l (j (j jWCk (j (y (b 2 jWha jWAbw)) (j (y (b 1 jWVH jWs7)) (y (b 2 jWBAF jWBAG))))) (j jWBAI jWBAJ))) (l jWAby) (l (j (j jWCk (j (y (b 2 jWha jWAbz)) (j (y (b 1 jWVH jWAb0)) (y (b 2 jWBAF jWAC9))))) jWBAK)) (l jWnS)) (b 12 jWBAL jWBAM))
private def bKB:=tree85 d (fun i=>[p1,p2,p12,p13,p0,p14,p15,p16,p17,p18,p19,p5,p20,p6,p21,p7,p22,p3,p23,p4,p24,p9,p25,p26,p27,p28,p8,p29,p10,p30,p31,p32,p11,p33].getD i p1) (fun i=>[(vN),(vBV),(bkBY),(vK0),((fun t=>jD (t%268435456) (t >>> 28))),(vB),(vKw),(vAY),(vAp),(vdw),(vZ),(vL)].getD i (vN)) vA 5 6 4
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 4 (bKB 0x41041861864698b0e3445871a62c33234c5871a62c330c3148153a20673d0f39001409b339032ae5668b5692834729f13fa3b49293808c4c402f1a22cb8d1165991e7ec1c0524c0c02c0e880a8f8d1041868690914304828090040008b0020501c1e2c410621) (d 4 (bKB 0x41861864698b0e3445871a62c331482502a7440be7a1ef200281366720655cacd16ad25068e53e27f476b3808c4c402f1a22cb30c323445971a22cb8d1165989142240ff2967a0940a9d10e79001409b339032ae566c4916a434729f13fa3b5a304628221701118d10419861864698b0e3445871a62c33234c586a4e881bcf43be4005026cce40cab959a2d5a4a0d1ca7c4fe8ed24a0541c04626201730c323445971a22cb8d11659891ff09fb077c007e06312224280760387c463441062d) (d 4 (bKB 0x1861864698b0e344586820c64c23ca0b812bc641ff1d6c9909511decdd0f3c007101f23102355216202363c527501ae11ca21d227d0360504c4d2f8eafe7703329095d10333d0f320054dda391f1139075cd9a5a807a4c1a72be376c2a1c36426259759da1272904a7440ce7a1e7200281366720655cacd16ad25068e53e27f58a83808c4c432ea24890299484ae88199e8799002826c01e720cd7366809a496a869caf8bfa76c2a2304428231724a48817bca9cfbf7fdc0b91022cf85204a143a7a1e79000a0045c407db33901933d21cd4491012a73efd8068a0980ff7ae1cc85411a34141c0b89c03f9097a68d6001900301c48349cc8d1165c688b2cc30c8d1165c688b2e344596624508903fca61e8253a21cf200281366720655cacd8922d4868e53e27f476a1508c118a0885c044634410623) (d 4 (d 2 (d 2 (d 1 (vA 0x224440) (d 7 (bKB 0x820d243145dc0ff7a03e5c403e66c07e4207e6a18ea00316c9a84d6e2e33d62ea0133104690928413a00fc6494dd68e822233a42a3017010530c30c8d11618cc688b0cc8d1161c688b0cc30c8d1161c688b0e344586608c68820c75218a2f5d2db133fb99b01fe4207f9ab96853ea000aac29ffaf109adc5c61ea45d48620234212142027478c929bac474044119d414194b80829861864688b0c6634458664688b0e34458661864688b0e3445871a22c33046344106d243145dc0ff7a0fe4207e6a18ea00211925b26a63c7acc20266208d21250827517103f48e822230642a2717010530c30c8d11619293999714809371e831e28410f9000aa214240c265c211ef46e6227c857401a282211e638ce1d89c6e3644a02a090f20a0c45e34458664688b0e34458661864688b0e3445871a22c330463441062a51) (bKB 0x243157a07e35f7a75c0fc840fcd407cb429d400405d614ffd7aaa34258cf501f3104690928413a9e9678f3953952f4c2eed96ce0e822233a4283717010530c30c8d11618d902d9083440766a0c637410ea00202e434199074bfba260b54623fc975013de8db0098f3012a2a6445c004f87c3a08894f10a0ce5e34458664688b0e34458661864688b0e3445871a22c3304634410619))) (vA 0x22440d)) (d 2 (d 7 (bKB 0x82090c51080829861864688b0d1d2a4c10f39080f571a81fe4b409214fa800285a09a0264068467e09f87d8a780245146a4692fb844772ea721d01104a75058652f1a22c3323445871a22c330c323445871a22c38d116198231a208348628840414c30c32344586219b4bedffe0bd08578376c82c9bb129b7e0baeaeb860f520c18008de71e1703b81dbd90c07fc8ff0ca805e842bc14f00000058560918cd0881fbde133f013713a7ff200c9e4550c047010cda5f6e1771469e296a57af1f4bf2211866f80fc074f2a6e063b78d1161991a22c38d1161986191a22c38d1161c688b0cc118d1041a43145e83f9081f9a863a80080bfaa63c7acc350f37b0e1686208d21250827519b03f48e82223384282697010530c30c8d11619f761e2044c3d09e26201fcc833a03bee821c78829e0071a3ae2aa393ad368bc8c50b8d645898812599e1fcc3a9106270bc3298c6a65c7d4a87d088e18b0f65e34458664688b0e34458661864688b0e3445871a22c330463441064d) (d 8 (bKB 0x90c51480829861864688b0c9634458664688b0e34458661864688b0e3445871a22c3304634410619) (bKB 0x20b1abce1ea43145a020a6186191a22c3398d1161991a22c38d1161986191a22c38d1161c688b0cc118d1041d96023ca0e0624882ae0182b1d63579c48628c40414c30c32344586b2ca2ebae5210bc7a07f9bf028853e4002a1c80c811f09a14d28068a088ff0ecc0a3d60c902c7381280a8243882c2e178d1161991a22c38d1161986191a22c38d1161c688b0cc118d1041a43145a020a6186191a22c31febdd5f0fa6f593289d74e5208571ebcdf80a214fc800290e4032023e09a1269401a14123240b1ce02500a8121c51617cbc688b0cc8d1161c688b0cc30c8d1161c688b0e344586608c68820c42c08e0449208b00c117e57))) (d 2 (d 7 (bKB 0x820b22bc90c52880829861864688b0d0503fe7827def81fd66a8926acba088b1488503b9e821d4429e40058720649331132023d280d2834940a84874c585c2f1a22c3323445871a22c330c323445871a22c38d116198231a20834d815564579218a51010530c30c8d1161a0b90503fe57c07facb28813532e8111314842f1e821ea214f9000a87203224cc226514a01ae4a02a090120b0b05e34458664688b0e34458661864688b0e3445871a22c330463441069b024ac8af24315ce6ae3a785ffa8860525ffb6297fc81c01ecf7eea700065f738d2c0ff001daef77dc0ffe67d23b3e297fc8029f0000173000a6b1a012e0027035eb4398020f7b003e00254a125c7900df6aa8eeee0042ea0b7d800d4430292e2016b5bc6af8006ba6ad9362008aba17fd88053511088640031e027bf8001c52c471e07c4f010530c30c8d1161a2bd3c2c2c783ff2e7b7b0607f91d324b90f029001f51b1080f571a821e9214fa800204832bed665a09a20c79bcf6249e4550f053c012e3a022094f20b0f45e34458664688b0e34458661864688b0e3445871a22c33046344106825d) (d 8 (bKB 0x90c51480829861864688b0c9634458664688b0e34458661864688b0e3445871a22c3304634410619) (bKB 0x105915e70f5218a2d010530c30c8d11619cc688b0cc8d1161c688b0cc30c8d1161c688b0e344586608c68820d8b043cc1c082c41540a200c17aeb22bce2431462020a6186191a22c3229176dfb807f4eb95df66787f3ff3629c02761bcfe718e000bd34281dc37d0c50a7e2005c829a23ca0802c52502c000fdcd6bb0131240599e1fce017a08d51002018799e018a00bf011a3516264bc688b0cc8d1161c688b0cc30c8d1161c688b0e344586608c68820d218a2d010530c30c8d116196ba5692ee5ccf593289d74e5208571ec14429f9000509bf08e403f735aec065413264d28034282437a0128054090ea8b0c25e34458664688b0e34458661864688b0e3445871a22c330463441069a57))) (d 7 (bKB 0x82090c51ef5226280d90587c38dad381fe08e59c3c0fe3f32d41e03f2260a7800001978402887c0ff91fd24128fdc808ce0fd8a0703f22874502936b3c87f8f883a2df0a0f18b10c5c0414c30c32344586b31a22c3323445871a22c330c323445871a22c38d116198231a208348628f7b1130406c82c3e1c6d69c0ff0472ce1e07f1f996a0f01f913053c00000cbc201443e07fc8fe920947ee4046707ec50381f9143a28149b59e43fc7c41d16f85078c58862e020a6186191a22c3b338f2336fcdc8398a405bb8f40ff490abc80054390193156143661a600d1412d083a46981dff4ca4c494054129f41417cbc688b0cc8d1161c688b0cc30c8d1161c688b0e344586608c68820d218a09010530c30c8d11618b3387caa5937c5202ddc7a07fa4855e4002a1c80c890708ab08efcf7646c34c01a282201726afd843d9c4ebe44a02a095020a0cc5e34458664688b0e34458661864688b0e3445871a22c330463441064d) (bKB 0x41048629740414c30c32344586b31a22c3323445871a22c330c323445871a22c38d116198231a208348629740414c30c323445862b40b6420cb01d9a81f98855a8008099689a0f954b26c1d6245a584b55b1e73dfc06c6480951527e39c91214f0e822263e42832978d1161991a22c38d1161986191a22c38d1161c688b0cc118d1041a43157ae57dbb305dcc811007781fe4207f9ab18855ea000a1682689ad31207b0f5811a109016e10de62f6563a76b84cbc5183a45cb80e808823428283a17010530c30c8d11618b33dc90deddbbd66488fb1480b771e81fe921579000a8720323eb5d335e22ad034c01a2824834258404a02a094f20a0be5e34458664688b0e34458661864688b0e3445871a22c330463441064d))))) (d 2 (d 2 (d 1 (vA 0x224440) (d 7 (d 8 (bKB 0xd24314e703f88903f9480b8aba203e7a18e400a09b2730cd7366809a496a869caf8bfa76a4aa30442a2617010530c30c2527332c290150126d3d06bc50821f20015442848184cb8423de8dcc44f90ae8034504423cc719c3b138dc6c894521e414188bc688b0e34459664688b2e34459661864688b2e3445971a22cb30463441062a1b) (bKB 0x83490c5308082986186319308f282e04af379c84af82fc6c80fe6450840881a20379a835c6e821ea001c015fc38b07aef7e2b22050776f2387b3f9f236d0798049455a712591f43a529f3141d4bc688b0e34459664688b2e34459661864688b2e3445971a22cb30463441063ad24314c2020a6186184a4e573c3e96e40c85202a024da7a0d78a1043e4002a88519970ccf65289889f215d0068a094d704cf181fc3b2338928a43c82833978d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e344596608c68820d84862bf417e5040ff99afa477807fba18f003881f2620407592aa16298a08d8ba81ae23948748ca94404c50512e020a6186196ae96afcec2066a23b9f1509e804ac044669096897821fc001f6185aba5abc274818ef301070480852759922b322100858245c22862f71582492d949612760a63ea2a42978d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e344596608c68820e14089822410640dbe53)) (bKB 0x932986186317dfbf40e0bfc3fd4393fe0a727a04ac00684ee51181bc8481ae000cc2f9cc21f001f62003f798b2d8071fc61c3040c402e2e81e9a0157b7d7f64002d5d2d5c0187fa8726085891710035b2aa6ec9d8a54a62852971bce4257c17e36407f269506cf8420440d101bcd41ae37410f5000e1d9d635b0bd63bcb6060ab20be0db41e60125149c3d9fcf8fda09a3f43a529e3141e4bc688b0e34459664688b2e34459661864688b2e3445971a22cb304634410617))) (vA 0x22440d)) (d 2 (d 7 (bKB 0x82090c5348082986186166a8923ecba2fbd579f0a40a8850379e823e87fc57e14429e4005872065899133ed4a034a09933f395b25290d98b0ba5e3445871a22cb323445971a22cb30c323445971a22cb8d116598231a208348629a40414c30c30b394411f65d17deabcf8520544281bcf411f43fe2bf0a214f2002c39032c4c899f6a501a504c99f9cad929486cc585d2f1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc118d1041a43154103fcc80bbea3bc03fba18e00e20f90098eb4ab0b1474c08118a11b2ea0d723950e932aa2024282797010530c30cfbb0f102261e84f1315990fa0ce80dfba0971e20a7801c68eb8aa8e4eb4da2f23142e3591626204966787f30ea44189c2f0ca631a9971f52a511c3161e0bc688b0e34459664688b2e34459661864688b2e3445971a22cb30463441064d) (bKB 0x2082c6ae1ea502618618fb1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc118d1041ac6a93c9861863ac688b0e34459664688b2e34459661864688b2e3445971a22cb304634410693898618636c688b0e34459664688b2e34459661864688b2e3445971a22cb304634410647)) (d 2 (d 7 (bKB 0x20840aab22bc90c542808298618620b90503fe57c07facaa8893532e811121480a842e9e825ea214f9000a87203224cc226514a01ae4a290120b0b05e3445871a22cb323445971a22cb30c323445971a22cb8d116598231a20834d815564579218a85010530c30c41720a07fcaf80ff59651026a65d0222429015085d3d04bd4429f200150e4064499844ca294035c945202416160bc688b0e34459664688b2e34459661864688b2e3445971a22cb30463441069b024ac8af243142c417f28207fccd7d23bc03fdd0c7801c4226485fb102125e9b26956c2773c19c5046c5d40d711ca525e9b1e654a2346283117010530c30c457a785858f07fe5cf6f60c0ff23a649721e052003ea342101101ead3504bd2429f50004090657daccb4134418f379ec493c8aa1e0a78025c74529e4161e8bc688b0e34459664688b2e34459661864688b2e3445971a22cb3046344106825f) (bKB 0x2082c8ae1ea502618618fb1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc118d1041ac8a93c9861863ac688b0e34459664688b2e34459661864688b2e3445971a22cb304634410693898618636c688b0e34459664688b2e34459661864688b2e3445971a22cb304634410647)) (d 7 (bKB 0x82090c53480829861860ad60195845b811c9fa10811032c06f3504798855d40030b426815604269ee5b76f1872bfc324024a2af7be6013a1d298f98a0ca5e3445871a22cb323445971a22cb30c323445971a22cb8d116598231a208348629a40414c30c30599c52372c5dc0b9357ed0a405405bb4f411f490abc8005439019027ff10db116234f732cdaf88d361a600d1412890dd2cf22514a790506e2f1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc118d1041a43148903fca68a9d101f9e863c800a04d99c819572b36248b521a394f89fd1da494a3046282317010530c30c15a725ac210110196d35047cc42af500050b413405580808d0c9864802451449f810b88745303414140bc688b0e34459664688b2e34459661864688b2e3445971a22cb30463441064d) (bKB 0x4104a04c30c3056987a490a2dc077e7bb234210110196d35047cc42af500050b413450d8439dad243c0c90048a28961052d6bc50721d14c85050672f1a22c38d1165991a22cb8d1165986191a22cb8d1165c688b2cc118d1041a4ca618619f1387589169784f404ac088da42408f92f055f000fb201985f39e0454041c240452ebda145b221010b091708115d03e60c7cb103f913b0a6408283a978d1161c688b2cc8d1165c688b2cc30c8d1165c688b2e344596608c68820d27130c30c1667b921bdbb77acc911f429015016ed3d047d242af200150e40647d6ba66bc455a069803450490684b08094529e41417cbc688b0e34459664688b2e34459661864688b2e3445971a22cb304634410641)))))))))
  h (by decide +kernel)
end C1248
namespace C1253
def p0:=bkBY 0x2448105d80df2419d541ecc995ad013a93a6116b6469a74d501379043811eb04f90e82214
def p1:=vB7 0x400f1001c0020f00409
def p2:=bkBY 0x2448103fc905d817d541ecc995ad013a93a6116b6469a74d501379043811eb04f90e82214
def p3:=bkBY 0x244176037c920418d541ecc995ad013a93a6116b6469a74d501379043811eb04f90e82214
def p4:=bkBY 0x244aa81bf247488105faa83dcc0754594d6ca96704b6434a9d1ab1e48cd2c1068c0e82314
def p5:=bkBY 0x1081103f9a815205fb683dd416240570c1d624458444a2d063024a2912e04844f03313
def p6:=bkBY 0x1081520379a811063b683dd4402b860eb15e2c2225168318122c40c1119e025c4f03313
def p7:=bkBY 0x1081102a406f35067b683dd4402b860eb15e2c2225168318122c40c1119e025c4f03313
def p8:=vN 0x20078011a00407
def p9:=bkBY 0x1085b5a6a01d008ddb7ca02c4202214e0169c4882c2089198902428a126e092300f03513
def g : Lean.RArray Formula := (efI (l (y (efi jWAG jWg jWFa jWi jWAL jWCy jWAI jWFo jWGX jWTH jWTI jWj jWh jWS5 (l jWl5) jWAK jWET jWLf jWLb jWLc jWDY jWDl jWbu jWFr jWVo jWYi jWC9 jWB5 jWEm jWJX jWDU jWFb jWJ6 (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jW1 (m (-13163684) (v 5))) jWAv) (m 16607649 (v 9))) (m 80931932 jWE)) (m (-92618742) jWB)) (m 2460419 (v 7))) (m 11686810 jWF)) (m 30071599 (v 6))) (m 4129480 jWD)) (m 5947348 (v 3))) jWAC4) (m 16387484 jWQ)) jWAC5) (m 2249392 jWH)) (m 649691 jWJ)) (m 2677451 jWP)))))) jWIN jWab (l jWl6) (l jW7t) jWAUn jWA16 jWZF)
private def bKC:=tree85 d (fun i=>[p2,p3,p0,p4,p1,p5,p6,p7,p8,p9].getD i p2) (fun i=>[(bkBY),(vPc),(vN),(vPE),(vOM),(vt),(vHl),(vmT)].getD i (bkBY)) vA 4 4 3
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 1 (bKC 0x2108631833b4e8e807e322fe4a03391c3ac74c1ec00000a03e44f164644bd677a59907a7047e241b64377fa719b87a995bb95b8535e31565e727d88f4aa9b10376e13fb39562869c7f1072dac84c492306080269e3c9cb74fe373f8e026599e69ac61221540df923a44082fd541ee603aa2ca6b654b3825b21a54e8d58f24669608346074118a09239943480fe471ffc2ec08f9207f5507b980ea8b29ad95234a74862049c12d973a3563c919a5820d181d2e6282a0f1a23038d1141c6881ed8c6122c081be4a2ec0beaa0f664cad6809d49d308b5b234d3a6a809bc821c08f5827c874110a0923924b182ab480fe46e488118ed67cc17eaa0f731329ad9523a508b2d973a3563c810e023cb047c83a64c504c1e3446071a207b63184881fe49020bb02faa83d9932b5a0275274c22d6c8d34e9aa026f2087023d609f21d04428248e48902077928bb02faa83d9932b5a0275274c22d6c8d34e9aa026f2087023d609f21d04428248e4b1829946901fc8e81117e038c07f9207f5507b98994d6ca91d284596cb9d1ab1e4087011e5823e41d32628278f1a23038d1141c6881ed08631848b02077920bb02faa83d9932b5a0275274c22d6c8d34e9aa026f2087023d609f21d04428248e082c609133ba0d981de4831aa83d9932b5a027527490288b5b234d3a6a809bc821c08f5827c874c90a09a39943480fe440ff9207f5507b98994d6ca91a53a431020ffe17604596cb9d1ab1e4087011e5823e41d2e628298f1a23038d1141c6881ecca9101fb480ff240feaa0f7313296bdef29e2c29ffafc034a7486204007ff0bb01bf4a3fc8944fa6f1b2e746ac790334ffb4f2ef84e2bccde0e9d3141d878c1161c588a0e2c40f645) (bKC 0x210863186241cac69efd9bff03fc11cb38407f1f996a0b35b0a6543e20e8b601f802ca8aa1383dc00000ca1af35fb9001dcb78a7f0014e0f57ae487d396420090a1b9de007ab1a7c4d36b3c87cc01b096e47ccccfff90887d396434dc7efc000c69efd9b2018d3dfb364031d0b613c805007e957c36ff60ca3be9ffd62789b46900e24fe63781fe42ea86338010721f7bdf60db6d607bc00000d600025cc2d0f900aed01b3ac0d9e8a080007174d1fb800132476b7c0032c609dd64e7ae23f18017ff1871c6d4bd4902367a2820678bceb4000c19477d388060ca3be9c401a5f6f73e200a97a2a5f439374450946a1ffd29025063cf5c55c8481ef2040ea7cb9980280067379032390039bd03a6a004b1606c284735124c050946a18068a0981cb168b304285050781d4baeffd893a30c40f3b7b21c7689241f33c36b57a3f80000170258b037055824633c5cde81d3e01103f7bf1e6f80fe0074f2a6f8885beb37c3c284238817a10afe42ee28d3f092d4af5f84755a3c3c243fc3f80535e8403a0113b161c44779a9e050c9059db7ca02c4202214e0169c4882c2431204851424dc124601d3aa26298f080e808e9acbc88daa70bbd40b1082254ed600265a0454c2442c286281228a0301c10cc9f7b2e4b81d3a8242b8f2cac61cb9d6ba0fcd288a681b8df0dbf43044477c6da37c8c0be7e69445341ec00000b211dd25e24a1510e85a0087f870d884cdb5cff3b843807c3e8f6603ad3b5e95188247752d0043fc39b0f3d63804c57e8c8d7a234ec8d3d0d9a552b7171399507105d77fedffbca5e7a71538036aa309f880000962c0d840274d195c000eab4786122a01c8c946010b7d66e1cd22480e18270c10d0a0800b9ac9edc405d5e47ee04489454861cbaeffdbffbc85e6a701738d0859db7ca02c42013a68caf10a700b463a01110910584862000baeffdb8402ebbff6e1090a2849b8248c0468d454731d1863446071a22838d103db18c108074022d350a193adb1dd0c9d6d8fca02c4048c00110a700b4e2441610680a49738cc4812145086cdab4388f1e51317c71081102a406f35067b683dd41624050a702d63ac488b0889663024a2926e248c0f0331311c7758c660ad12483e7fe0bf21a6a40189db35182fdb41eea2015c307408a15e2c2cb418a892122c40c1119e025c52a53141607200780118004080397863440f6c630424440de6a454817eda0f75100ae183ac578b088945a0c6048b10304467809713c0cc4c471c420440ee6a454817eda0f75100ae183ac578b088945a0c6048b10304467809713c0cc4c471dd6319328449c84c220d7032dece6af6df28201170907462bc16119680c48120b100c104678025c13c7144c4e1e3446071a22838d103da10c630424440ee6a054817eda0f750589015c30758911611128b418c0928a44b812113c0cc4c461d5558c4238e46cb303b9a831db41eea0b1202b860e811424458444a2d063024a2912e04844f1c3131287328449c84f738d0859cd5edbe50162101170907402221220b08cb40624090a2844b8048413c7144c4d1e3446071a22838d103d9950712ebbff6ffe07f1ea418301fc1dbd90d97d00ff80e9e54dc03f0e1421403dc000002c04b1606c0082254ed6274d195d00847dff0e866f80fce16facdc470a108cd103f7bc0bd0857c2ebbff6c6ebbff6c6ee28d3c65a95ebcc065deb0c60ba7fe4fff3ff03f9903fdd01f01e2e309c07c9c81ec0803466cc78154a3d7b800cac25b6547d8032ae42745890018656fd10231400f93ffcd00f93ffcd754419007dc69de40808548c1d12007801160040703978c1161c588a0e2c40f65f))
  h (by decide +kernel)
end C1253
namespace C1258
def p0:=vG 0x8d848041d40a404
def p1:=bkBY 0x5246804f037949126a7a14f1420979004fed66b806a8bcf6189494eb904c410ef84298db66ab7036d9aadcf21af70711a04fa8694102b9281500a0e9d315
def p2:=vGl 0x146503b8cff9368095503
def p3:=bkBY 0xf006aadd18e372dfa03d1be0a7816aff4e12f1023f4eaf6845db0f3a21404f1c200a14b4bc64cb01ec0bd11aa6bd681a591d71b04e0c5017e02e40e1c313
def p4:=bkBY 0x3b403f1933c3de13718e2f5ec0c9e8df023c76817e02d5fe9c25e200fe09e7e01bc85a3b3a6a463ec1f777ff811e79b9b0f81c2a0b05cabc0bd11aaa3ccca13e0c5017e02e40e9d315
def p5:=bkBY 0x38c040fb9d4f13b0de7f839f9548bcc2b623160bf615b118b10a95aebf644af4d0a07dc90478e307bcc4b7a3a8b767426813d1423bd7f3c919aa7d046fd61d3bd434df48810ca0f1e317
def p6:=vAb 0x28d40ee33fe1a5404c317
def p7:=bkBY 0x510115062576cbaebaebaeba14c584199f4a46154f411f51710861799e1af902051d8a0ec823c345ff99c90c98e27c635b01bb2057762324bdebbc23583450689405401410a141a
def p8:=bkBY 0x92e43c0e61ddd0dba4d0961bf49a12c305bc8447a94d411f497b841e3261afa8ae4fca5bc8b489b47a4fb8953048a2af2e3ffa70ad3b10b6421376f1c0740440040f1d417
def p9:=vDL 0x167061f8b0048005
def p10:=bkBY 0x789c98820f3ae599133a5dd7a238546c1ecd85cf81e20f7c001ce1e40d064840a85a99d44419d3b8064f1226b213c2541f41c40e1c415
def g : Lean.RArray Formula := (efX (l (y (b 21 (b 10 (b 5 jWA4g (b 7 jWATX jWBAN)) (b 15 jWACW (b 18 (b 16 jWF7 (b 17 jWRX jWg)) (b 19 jWY (b 20 jWAb jWWg))))) (b 32 (b 26 jWATa (b 29 jWA0f (b 30 jWgL (b 31 jWOl jWgM)))) (b 37 (b 34 (b 33 jWgN jWOm) (b 35 jW8s (b 36 jW8t jWOn))) (b 40 jWATb (b 41 jWVj (b 42 jWYL (l (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jWED (m (-13163684) jWA)) jWOo) (m 16607649 jWB)) (m 80931932 jWP)) (m (-92618742) jWU)) (m (-97431989) jWD)) (m 11686810 jWk)) (m 30071599 jWC)) (m 4129480 jWG)) jWAbr) jWAC4) (m 16387484 jWB3)) jWAC5) (m 2249392 jW7)) (m 649691 jWAU)) (m 2677451 jWAy))))))))))) (l (j jWBa jWUf)) (l jWBAO) jWVk (l jW67) (l jWu7) jWVl jWb5 (l (j (j (y jW9r) (y (efD jWg4 (l jWAb1) jWQa))) (j (y (b 1 jWhD jWaK)) (j (y (b 1 (l (a (a (a (k 96) jWL) jWP) jWAM)) jWNN)) (y (b 1 jWb6 jWA99)))))) (l (j (j (j (y jWAbo) (y (b 3 jW9s (b 4 jWBR (b 5 (l jWADA) jWMK))))) (j (y (efD jWg4 (l jWAb1) jWOu)) (y (b 2 (b 1 jWg4 (l jWAb1)) jWAb2)))) (j (j (y (b 1 jWhD jWMK)) (y (efE jWb6 (l jWAa6) jWMA jWOu))) (j (y (b 2 (b 1 jWb6 (l jWAa6)) jWAb2)) (y (b 1 jW9t jWMK)))))) jWVm jWKA jWVn jWFd jWbj jWD1 jWAR jWY0 jWEb (l jWBAP) (l jWAa7) jWLD jW8)
private def bKD:=tree85 d (fun i=>[p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p0].getD i p1) (fun i=>[(bkBY),(vEb),((fun t=>jD (t%268435456) (t >>> 28))),(vDL),(vB),(vAs),(bkBZ),(vOy),(vV),(vDK),(vNN),(vQq),(veS),(vEJ),(vGh),(vD),(vC1),(vDf),(vEU)].getD i (bkBY)) vA 5 4 5
theorem test (xs : Int.Internal.Linear.Context) (h : present xs g) : False :=
 close xs g
  (d 8 (d 8 (bKD 0x92494808f2e40479694808f2e4047869252023c39011e1a44c87512a1f41fad341cdd147802faf07fc0962c0de102133f013604f16a98ac419844de9db9e838b71331def6dc41b346243183a8b0b3836fc00f060418203ed303dd87b807e3dd87b89e932103a0441a9435147a81a2d9f1394cad375f4b526d5406158644aa1890928ac355e22dbf117f3170041e3a62e3703987318771870ab151e5f32101d0110352435147d408f0d17fee5a00eb1bc4c520586dbb8952188848a299c4a06eb3f117f316802074ea0a8de0ee0cf3d17dde297e07f26b3d3a701f985630a05f985406622fb700ab9d6fe030ba703c5ab21e33c018c8a370af81c5bf2384be4113f727360472dea14fa5c3eeb25959be0326787b92712205f23ec4f33f98542764c527bcbabc47b23f57078f18b1760f05198d0ddb17711c6ac28f21a9f4b199080e80881b356f75d0d42bf1ba097d4091f7e7edd10d389520db0848a2b6e34a1edc1c4a06e3e80207cfa098ec0f205efd3bbddcd8c0dc0b6b045ee55cc55c0bf957201988bedc00ab9d6fe00c2e9c0f05ab21e33a0063228dc2bf01c5bf2384bf202ede4373e0b7900c03f5368ac96566f40326787b889c48817c43ec4f33ed16c75da7523d91fab81f3e82c5e83c147b97ce17f8716fc8ce642541f424473f469ba15f98304be0013904b973e0c0385084ec944c0c7916a41da175110675a7fe85a3881b3682638039a5e4008ee716fc906e5b4c5b40bf96d2028dacaf802252aff804df719f8488e7e8fa009e9daf857e79412fb8064f6e8cf0944c0c7f31423bd7e80a14b4be05513d6c603e8366fe2323728fee0b0bd2f6872b6cbbe078f20a9620e6f1afd7739e639e05fce78053e970f98c700c500bf024473f4741be0afc05abfd384be2036de2f0b810a91c2402852d2e22f42354d2805d70c107f28bba0b901d3a82a43039a447e001a44782fc006911f2644a87d03f5a6839ba15f4cfc04d84bc0161848670125c6fbc4e405716a98a5d48836a2e2aaf89c3dca9c7106cd98a0ee0e6054c0817e6054840e811276172fbd9a8a3d40b7d8b3cc25fbd40bc5a08a809e2550c48483547b30643e79511e9c8c075f0041d3a6283603b4e2c39bd03a7c0be420740880fb5c47f86a28f501dc405bd847f3e1a300fc977af4b526b4d09a84aa189090080c229603b3a784c07eb53645570041e3c62a3c83b04579e705a2bcf38209112d1e8e5138a5d5417798140ba00aea15bc9112d1e8d3458541015fcf8bc18f9265202895eac8c0cb3a09051e0000028127d196b3438c0a3cf75d1171e6062a2e63e80fc557270392b0e6e565c50bb90388a030b7ee44056ac8701faddf00acb092fa350d0087a630720bbcf043479483fbef292314938a48a087f82b9b001c8ecc6fc01037a628701dac111d4c8020fe4cdb0afe01a6404af7cf59434ffea0000003530c1edb636acc0c4765acf11513854d9cee5c1bcab7202dd44f3bc2340354b2f08a71f9473ce5b125d583217dc85e1ac08d1a8a9a40e2d2792718939c49c508efdc6600782167e0110e0dae0376f1b364022b27e615fe1ae4221bfd744a17d580e08a682302bfc07cf2cd497f73578cfa2e7206e44ddf09b597d0f095f821ef3dc5e19bb2322ff92301d3aa2a56839e71dfd607f9e131e171e129481280a850a1e877ee6f40e982be403d744a160be879718142483ceb08fbfe1d46a248868a0be0bb06a680a070e20a8ec0ea8eef3bb90c29fd7621853fae0091f7ffd89853febf0247dfff5290250150a143d147c81194910a60db0fb09d4e4865e35124434505e35b2c39a0281d3a82c3f039321742703f8013b35f8009d9af03b8013b35f4a4128151430f451e408f0d17fc0758de278e50c80fe362490d282de36c5b77d37e29dc05070e18a8ec0ecd192320af19a520940a9540e7e4d9e8a3c802daa21b87ca8c20c1b23bd0f4e50c80fe362490d083924c791c1fc77f562abf870141c3862c3803b8b0e6b1cd021e7d522d9fc7350840e811206f3bbd3b35147a8465deb0f741a396bd1b2d49ac6a385cef0351c2e77a12a86242422811c3c59b01f01a64bd6db01081018b90a0ef3cc0d09828cff063a27644e023ca879ec1d9482502a06cd5bdd70f42be28412f203edc0821c0fc7a558c09e215464130c5663609f10d283b5eb36a1f4141f3e62a3e83ba5ddf3831e3ac6f13b0eb1bc4f0316430598c700c500bf008720df057e3212f881a4a78b9b92740272f4b62384838c22f42354dcbd6d738505d510682e4070e20a9060f00c3f075188ec2f5edc33831e0dd225c3a83748970fa6bc06b405fc12b4bca11a1df057e72c12f8000001060c4b200ff8637c73cb7265f44897a00936c3d6451c86ac255425acee2b8795fa1530204082a4f83b3d59a30dcf2e6fe460bf969296969dd01db01c700ae389ead00368634615f9a76a1acc25fa0522cb908610642abff53cb9bf91b939115121c5097b088a17b0bdec74846ee859407cfa0a92a0f16c15206e0b57fa86e5f4c5f40bf97d02dec83dd99080e80881a921a8a3ea017d783fdb96926b8952188848a2b8e6d2c47a0081e3c82a36838c13d208f2cfcceaea0dcceaea2fcceaea00411ec9dc68efdc6007821678110e0da80fdf2baf4822b27e02bf93d9f647cc3ea255a800000c0d24d46913a070a2bb4bc67d1732234878808dacbe8708afc10f73adedf8421917fc9101681e8c79cee23394318a1ae50c0524629760c604e32c88d800836489bf00254ebdf0e08ea3ff374c8012f99d2d857f032fe3f1bde0ea3ecd17d40000003d30b5f36d83a601c2ddbd9bcc34a97bf55a50846345b72004a7b525e10ef4f064bc21807651e7b06dc8f0feb02448a2a6b83ad0e8a53734e634e05fcd3822e8950b99ed01eb01d9013cc40934018c8a3615fb01d830b097d015ceb1b56179cbd0ed5b9a3fcdd16321d709a508fb13ccf7cbf8fc6e85e4074ea0a9200f352b49701f8013b35fc004ecd7c17e004ecd7e1482502a2861e8a3c810a37341c03363ad3c7286407f1b1248698851d4d61d5f495dd7b5182df4141d3a62a3e83b066d5ce39d66d5ce3992cea59c4b380de891d12f7a7740ed81c7195c1620fb00da18d18a3e82766978236446783e340f98f86f28f4d8983023951438a25ec0c7c36246482b789e78e07b9fa70b281f3e62e510384495492817e4954f681eb03b22234573ad80c6451b0efdc9e76f7057a06ac0e215e0e2df91e0113ab0b924a01f96343ae26940727675f802c4dc1e03f610bb6b70bc81d3a62a4583b2ac65bf72ac65be4b1f484f4b1f484e07f9e3475bd18e031405f8f25d419d8df077cc882f360af10eabbfbbf246858ed229d199c07e38507188bd0920a75b95fd34cbe8744153c172070d98b1320e4d) (d 9 (d 9 (d 9 (vA 0x240478) (vA 0x240478)) (d 9 (d 6 (bKD 0x6234210c098124ea0c4c688a0d858519e7a55d416e0c75c01767e5c0176781dd94dcb7e80ed8853c0b57fa612f0003c1b2bc1c01deecd7daaa7ea513031c07e1eab27726a059aa495d7678544fcc2154228366cc5487376a6dd82fe6a58d4813d58868f30ae691df1a900fcfd8a08c7eaaea0d09fe82d6f8481304c9ba43767748d3b50d6603f103a2309933200ad47a5fa6e44dbae02a609cc31c09eaad9f903b6069c0f9f318274dc21f3199fdfe0ffc1b134bab9dc140a38c0398140a38c03b808aaeb31686344916ae494021a6d466853f032726ca82f50ee9313ff5d901431323d2aa507cc667f7e11d8348c706700d5c25d560765562087e03a95d52436000306af91a50d4340ca2e10aa753e2cea01d20abdbe004229f2d0601856681a2a004ca5163dc5f29ad5d8e0ed8853c140fe7fc0af00a49d1e664a580c9030f2425c0cf4f83233835c92576889534de4c01ce434c21542283870c4c683791a6d88ff84fe28ca28c228dc28cc52224ca7a14f8a104be40c0e23f9b76c7796af03e105adc23404f94345056809305b8088bd4b732501500503a75058790742817e28c16f9926cd77429e60c12f00d34ef18c8a501dce880b501daaea441aaf43a97c01c8f1ddca87d0e20d9b31317c1d0147378f82fcd4b07abfc6a583d5f81dcd78a1553be0a79cb04bc0000008331a5d45ad9dee8632bc07e65f44897d08dcafc7c9470356a5544b59a579cf24e868d988af66b40bf815304080c5499078d1141ac3031a228319a71e7a4cc84b141e0249c6f39095f7809b2dfce294614a38a558a4224c53d0a7e28412fc8098940d8811a013e2868504be3235a780156b567192805400a03a714546e07367527bdc5298529c52816f29112653d0a7c50825f204c4a44298d8823404f94345057c646b4f0055ad59cc940540140e9c4151981c8226e703fc8256feb85bca4a381fe8ba7a27f208f69d5ef20c70736d1cc19c5e330b8c46849a1a505b3525d2b311a9bc8e1281500a0e9d3141b41d1b95f8ff07f8dde073910b7bb5deef873682eddcd1ccfa47021e203eba54407f11a9bc804bc00000b808a94af3fc1573d7ce9a11b95f8fd913826dd7d9b2d5729c32287debb05c966de516b5bc6ae448f82793815d8f013de1c52c471029ac6804a0c42f8b1071c5882cde7a4cc84b141e0249d0a07f84ce14de84ce14dc07e133853705fcc9366bba14f3060978069a778c66026cb7e0773a202d4076aba9106a969dfef00723c7772a1f4388366cc547a07906cea4f788bf3226ccbba14f98304be00f803556dc5284519c5a807695d44419709380ee00723c7723a209507d0710366d04c64075bd71f63d00779e318f19c78c73da0b9f2f109940319146c29f80e2df9184bf400224adafe0afda4feb8963000c99e1eca69410fb13ccf2aa755c7f8d7d4a62fc07ac03b2017900f1e5152541cbb1c857dc6194619c61817f29112653d0a7c50825f204c486d4b507bb88531b1046809f2868a0b0156b56732501500503a75054670779e9848bfabeff07baf1165cf9608728aa51408728ac064dc252794e132c7bbe8061e5529e14f009d1476fc25e000000277882c6840d4e8245fd5f7f07d113c1df01faa9b83bd3e010fd89dbfa26951991f90f7f05a6fe1f518fd4ec5a9d8152f089fe0180f4105f046ccd1c0784890c58dd070a4cc84b141e0249c4af3ca1fe78535e51bfd83d49f00f70296294b40a58c0955ff6370e77d0ca69ca0243f08b70a7e0786d3cd77d72bfa9ffea0000003a7382579e50fd47d407e34559b7800dbe9dcce51c920e12f845bccd6f3e3a0237bf6d980fafca6fe008e87bb8780d1b62c7ae0468d458d707f33c8b9403ccf22f000f33c8b98ee83dcc146ab2806d0c68c29f9c53c3771e21f5a00279abe6f028eaf878c43072f897021a68da1d9eb6eb16f015118bd822285ec2f3971e479ec476c038e016500f9f51528c1e4d36c47fc27e28d451810e28d8a489353d0a78a104bc830388fe6c07ed8ef2d5c08e3e105adc46813ea1a506d01260b70222f52dd9281500a0e9d3151dc1c4c773671e0bf37588927c17e26c137afd13609bd7c0fe6bc50aa9df053ce5825e0000004181fd8002dc3dea7d6b6077033ac4a3cd1398e87e0a381ab52aa25ad61408028f86b40bf815304080c549c0797a9c65e07f186a30c087186c42468a9a853c6e825ea056d640669c1b6bcb80fc86b6d1f81e7025406da8494578d12a6cf0e8110020f1d3151c41e34450643) (d 6 (bkBZ 0x194e34b747ed8823d9f9bb361ef012f054ade8db01ce0279a8058c00d27b092575a9f5a3eccec11f3c1e685a1db085508a0d9b313) (d 5 (bKD 0x28a194e34b747ed8833d9f9bb361af012f054ade8db01ce0279a8058c00d27b092575a9f5a3eccec11f3c1e685a1db085508a0d9b3131a4dd18108604c092761655c79e688412d9c05c05c0406b9866bbd461544b811f21711e0d7ec3ffba67e375853ff5f517216d69d1d13d448fb2311e5fc81b34b5875670f10dd08103e790647a3751906aa5044371171105fc4409097244449440811f19710e0d7d4032c4bfb722983988f52b612c0d606f74d6691b948b35ba235c509505903c7905c7537508f75bd2dc25c260bf98bf9c240901f4e3541199551047c15c71835f10c8e9ceb8aa8f530211d63112d344cf381c8838cf40e40940e1c4191c4dda42e02035cc334e334e335dea30aa25c08f90b88f06bf610e1ec460d8d09c5c85b5438b9eb4613a3a26507574371857c81cd819dda451cfc43742040f9f4191f4dd452e2ae2a0bf8a816528c5089328d1023e521ef9801e847f2c40ad5893a8f506ac8912a9ba6d37015a1156331b95db633b047cfd061805a805280e9d4171e8dd1690825b300b80b8080d730cd77a8c2a897023e42e23c1afd874b12dd4b72c29ffafa8b90b6b4e8e89a23c216ec43cbf903604b5875673f10dd08103e7d0647b3751906aa5044361171105fc4409097244449440811f19710e0d7d43b4b952b352b612c0d606f74d6691b9332c4bfb7223e3c509505903c7905c7037508f75bd2d825c260bf98bf9c240901f4e3541199551047c15c71835f10c8e9ceb8aa8f530211d63112d344cf381c8838cf40e40940e1c4191c4dde7b0a0943fdf03b9b1331efc10f4b264b2e3f61486541a047cc29cee835fa0492d94da63dc56dd7353cb9bf91b858207ddc4cc98dc84db8c2b051c7e469c769b333f203b6034e03e7d05c923718d8c1141b0a08001f47db1b1331efc10f2a262a2e3f61486541a047cc29cee835fa0021e43ca6550ab37177287bd50ba9750337aa978c0cc98dc84db8c2d912e46c7e4076c069c07cfa0b91a6eb0c0c608a0dc79e19ac1a0729c729c72a113b4f085129500811f30605fc43825f0000be295d2954453c453c088c0644175455d4d684d59510852088ef80e280ce810154191dcdd459810479647389f1c4fae27c06c311cb9504246c55188b35c9c825f881f381b2b84638a58c91d31884b46455e7c72ab0b869c07a03901280e1b5171d8de56031c3047f38dd1c6eae3746c9099b1440a24ad7316097ea00f7330c18a8a02a7b959097d5f841d8834f9b06d167b8134cd21b91a92353e336282540b203c7545c83378c1141b430b300fe09e7ec27ce27ce27d1ea141c7ea0891b2a8823e2cc0bf93904be2096d2b50e6c171f8ba889882ae451ae04b9146b812e196db2d780eb18896aaf0191ce87a07204a070e20c9226f18228352371907c0f97eb1f3633e733e84525452833e09bf93c96d40b7d891716a6d5691d402c9c597047c08dc641f0f7c0000004702afcab8adc1985f39f02b4dc2bdd8577452af24daa0d4bd84653d3df10e1f8387d45541eba73723a831cc009a7417f0057b5fd3c0810da53704081064dc3710103987c5bfb649d7425fe0a0bc9e42d90ca10d950da10c9813268f278d8b072cef5012967a9e08f90107be0000003be02a89eb5f9180ec185f42035a8d6e502e181a7d87536611f88bc4ed9bf580514ad3e03bbe77eac844e035ad80202d84ff00922f50be06b8b5f03c10a1419374dc66b0671ca71ca71ca844ed3c2144a5402047cc1817f10e097c0002f8a574a55114f114f0223019105d5157535a13565442148223be038a033a04055064773750b3006f1afd7309f1c4fae27c010c0f49ca8212362a8c459ae4e412fc40300678ee82c646238066e01d31884b4a955e66f813033dcf19e80e404a0387145c7c372560c70c11ff0dd00fc6e817e375b2499b510204792b02fcc5825ea03dccc306a8a02a7bd6425f57e41d8834fec1b459ee137349b96a48d4f8f628950b20f1d317208de304506f3c3095805aaeb65ee374137e4899b2881023e4ac0bf98b04bea00d099b77c1f021886f22513031f74d6691b952646f10788cc1644bc613f644fe18a12a0b207cfa0a9026f18228319bb8f101c8a9cb54f0844580e2c222c073dc166b8835224915b28da18d144ddc7882e7cc7c3412fc00000a802ba9b3df075d485f6c6a0a4412f1856889ffcc2c172ac25eec49239855f4ad9e11142f61794a732bb6e3e58dfc4381798d8f81accf0ec0276ed60980cf3f8c11418a10189119cec2a4137b288e12d8823e284e36c1af80053ae18d80b90838d9af6e3ae2aa3b9ab248aea9751d51b70860c20aa08a070e20a8de6e45) (d 5 (vA 0x230c04) (d 5 (bKD 0x28312e2d0bcf34c321a5f9a49b88b88b88b88c1212e488892881023e320bf95f04bea1a6321b140a90a6b348dc9d1d8a0ee2794047c78a12a0b2078e20c8d86e2c04b8480bd31c770bd0bfc3fbeea82332aa208f8282fe99858cb84be21f0999f0e8b03581b818148eb18896b113b8f0e41f87b5981e81c81281c388303d1bd029ac1d967090000e4f9e62ceb96700ba8a821992a8c416e29c12fc41f86d3cd6417650e98c425a343cd9edc441c33d01c8094070e28b8dc6ed302b84b848697e69276fa5e8f4eff4bd1e9db4bf349389eb2a08ccaa8823e0a0bf8a704be21a37de88b4176838e11d63112d5299dcdf6022771e1c81f87b5981e81c81281d3a834469b8a082001cfd824000393e7b1670219e0fbb66aac2c17c86783eec6029dacbaa08ccaa8823e0a0bf8a704be2017d3f0177176a1d63112d9786d3cd607a07204a074ea0c10c6f4e12709b8480f58a821992a8c416e29c12fc40109cf0bc5291a8a320bb2874a71c0310968d98a076e1a67737d90f407202501c36a2e359bb4c3216cf4dc0d845c45c45c4609097244449440811f190f7d434c6410e2d5515214d6691b9351d8a0ee2794047c78a12a0b2078ea0c8d26e28085ab30ec12e1207a4cebd7f11f1e90d0ff8afea82332aa208f8287be218c720e3018109e338eb18896c90701e81c81281c38830351b944350af5782407e120bf0907ad504ccd510478287bc46475071818113c601f8ee3125ad0ec3fe7441ccf41c825070e18b8c46ef3ca101e758f66e2a4107949d2026aca2384b6208f8a107be00004e660e50b0c697a0db00e7414310b6606ac922bb20c4c12983082a82281c3882a399b9407e12107172a82666a8823c1417e29c12f103d87eaee84b9f31382ec0571da6f40c496d047821edc311281e0f41c825070e18a8d06e506f582420e2e5504ccd510478287bc4734a8188e0e304ee0193e04f1d4a1885b3d9892dc7a481624f4b83d0720941d3a62a321bb8f3cd30b2b043d3204d590c5e387020c0b27e4098a86e7b888398777436e9342586fd2684b0c16fc911125102047c65cd7835f520438b55d359a46e57971ffd381d5e5eeb2109bb78e18a12a0b2078ea0b8fc6f90ca005da603f110002aeedf8eca04bbc17e765025de068bcd12ee49112a20408f190f7a8ed28f6d0e0872d501fa6e69372ccb68dc9d11f3c512a1641e3c62e3f9bb4c2c29e700ebeda61f1d894dbfe14e7b5f3bd1d62e69d84c2c8ac03f456c98403f3c231bce3c2fd4020479e707bc0000005f4cc5bdd5fd0881fbdfd133f0137f480d6a35b26458d689ab5611a7ae4c45ed14b1ecef81c5033a081018d1686eea2d30b32c87c4b8d17611711711711ec911125102047c65c90835f50ca390438b5545485359a46e4e74c459589e5191f06284a82c81e3a832349be412e9845c45c4416fc911125102047c65ee05bd1186bea1a5f208716ab15b026b348dc99d48e77b54b2d868618a12a0b2078ea0b8d26f44350af5782407e120bf0904560b91d4133354411e0a1ef1191d41c606044f1807e3b8c496b43b0ff9d10733d0720941c3862e331bbcf0cb30148720ff713e09bd0448d954411f166711c5ae4e07f93904be201981288782c6881d5262e03ac6225aa251a637cc70be6ff81e81c81281d3a82a3b9bd080c900fc54826eca470ad8823c50817e39c12f0053ae18da1c6cd7b85dc04f17206b924aed2ea77b024ce1842a84506cd18a8cc6e31a71c284e2a41078c92b288e12d8b9bd04c0bfda702841ef80a29c436d46ac922baa73879038c451f0ae20b127a583082a82281c3882a341ba84e2a41078c92b288e12d8ba9ac1d9722840bf8e704be001ec3f576059c2175fee3a17751ab248aecc8f8a0ae0c20aa08a070e20a8d46e70a138a904deca2384b6327b0fd5db8a102fe39c12f8022e4252c85dd46aa3240922baa7f4eb959c02fea4e0c20aa08a070e20a8cc6fa39a022399097584426f92444a881023c6407e41f1bd461af500ee4da01a8e8c4b77821cb5711104dcd26e409e4c2f1f963144a859078f18a8d26e43) (bKD 0x2837803556ea09b96fd01ea8831d932c07b04393904bc414d3bc63a1176c3ce963013c7402852d2f4c496e9ff66a0c23aca8ce8f41c825070e1898e46ee2d0bcf34c108a7c9edd360170170170181ae5f5185512e047c858d1810fe6f40e9e12fd8051ce6850122dad3a3a2a5a467041e21ba10207cea0c8d66e290beae861661538a9c560584518a08931468a252686bfcd0e1aa12fcc00c71c5894244615a08ab1c9d83a9c22978061802d4014a01d38a2e389b8a425d332459854e2b715016514628224c51a28949b560d1c386a84bf30031c716250911856822ac727609bad105e018600b500528074e28b8e26ed304209f27b74d805c05c05c0606b97d461544b811f216346043f9bd03a784bf6014739a14048b6b4e8e8a96919c107886e84081f3a832359b8a40faba1859854e2a715816114628224c51a28949a1aff34386a84bf30031c716250911856822ac72760ea708a5e018600b500528074e28b8e26e290174cc91661538adc540594518a08931468a2526d583470e1aa12fcc00c71c5894244615a08ab1c9d826eb44178061802d4014a01d38a2e389bb4c1083ef5926360170170170181ae5f5185512e047c85bbc26dd186df6051d8a0ef2ce1bdabe823c4364a122dad3a3a2a5a49e21ba10207cea0c8e46e65c45c45c4410f35e5c911125102047c659aa5e70d86dea041d3dab3316cac52e621c056c299858cbdd359a46e66510db3d86284a82c81e3a82e3a1b94829d2e296c2ae2a0bf8a816528c5089328d1023e52d7339f0586de601bf11c920f5013b0b32c843ee244c2b422ad430c02d40294074e20b8e26ed0a1015e1026e0b3c311826cef3c540481018a80d74060c4a320e65410cc954620a6b0a7fece029c12fc4046fbd116717650e98c425a7ba9f873c34ef38dd80f407202501c38a2e399b8a400e6faa5b0a841e584a314224ca34408f94b52ea1f83043f5425f3021aff33fb8b1509130ad08ab3cee0193f191d2475e030c02d40294074ea0a8ee6e52096885d4d85420f2c2518a112651a2047ca595bd097186de60435fe67f71ea09dc0327f224454310b67cc568455a647491d780c300b500a501d3a82a3d1bb8f3cd30b17a10af0099380eaee404e404e404e40410c5c3257f44d842379c785a8af023e005e842bdc3ea5fc5186be40023c345ff716e0039bd03a6a2df5164bc0597410c788961f172b0a16e11212901e9a3b860264022c17a0850a0d1646f7a10afc0437f3b48b9d894dbfee762536ffb9d894dbfe0421cac27b2e1078c9fc7a9060f0c6f38f0bea1dbd90f023e5e842bf32a84c5e2a1b7800000bc07fdd33f18a44d4724b103f7bf1133f0137ebeb5a5db0b3c6b387ec2ee28d3f8896a57afeb54c7651219be03fc0e9e54df015824633e073afc214e2fd776e02056cc444e4440b7fa8c2a897023e42cc9b45e6603341afd809bce23c4364edad3a3a333f26b03e1e21ba10207cf20b8d86f0814ff0dc1b80815b311102fe444068bcd12ebea30aa25c08f90b5001211186df6026f388f10d93b6b4e8e8c94a1991f87886e84081f3c82e389bb4c2c32405e1cf7b6cc4e8b0fe04a7d5826c9b4e9b40611dbd26c335c0cc45f6e3d902644ea0319146e08f8c9341fd8cc586df2145da922991ebbabcb90716fc8f820bfad25a8b91d64b2b37b1389102f88fb13ccfd02ae75bf806174e07823d91fab81e3c832641bc6e320f014a37eb759626fa4fe04fec8e3768092305bbc049182dc267ce804d1462d4bbe5bec48b0ea6d5691d45938b2c08fa37190799ce3f69e21b78000011899ad1913248fd1f12d2cc2f9cf110e25865545c20f192336a8352f62329e9ef88e1f8387e934e82fc15ed7f4e04086d29b81c6aeea901136381b0ab8a82fe2a11582e47518a112651a2047ca588e836f300df90e4887a809d860b923fee244c2b422ad430c02d40294074da0b8e06ed30b32210ce9d8666c02e02e02e03dea30aa25c08f90b1a300d706bf60147388f10d92848b6b4e8e8a96919c107886e84081f3a832321bc214e454ee6c02e02e020b7fa8c2a897023e42cc99ee6f61702de88e1afd8097ce23c4364c5fc0dad3a3a333f519f1e1e21ba10207cf20b8de6f4829d2e296c2ae2a0bf8a822b05c8ea314224ca34408f94b5cce7c161b79806fc472483d404ec2ccb210fb89130ad08ab50c300b500a501d3882e3a9bbcf2104d670109bfd461544b811f2168e8c4b7605441afd809a4e23c4364c99c0dad3a3a329941e21ba10207cea0a8b46e71d2ca70c2cce27c137a0891b2a8cc54562eee2ccc789934380882c59e07f93904be2096d2b50e6cd31c3ba879ddc6edf62109f80eb18896d1e81c81281c3882a3c1bd09c54826f6511c25b19dbd4b31b8a1326d1e93c0a580ff1ce097c01cf6b195b17751ab248aea98d5736cf69f64ee0c20aa08a06cda0a8da6fa39a02239084d6c02137f530b44b811e43a3a312dd82a20d7d8134807e23c86cb26706dd3a74409e9943c46e88107ce98a8b46e43)))))) (d 2 (bkBZ 0x41062701fa633d510c7891269ab07788563ebbb3e1c6453ad2c9bef81d052104adfd7e2da91c12299e83904a0f9d313) (d 3 (bkBZ 0x1360e113342b08b515e0a7c4d80343dc141df204fa5e8f4c01c62c29c8fedaf3dcc1cb1901e6860849664a77d0c261cb038cc4c804582f40f1e412) (vEJ 0x17385a6040470f5e14e2a052104055b44d3f0053f80cbc14724b463d03be000024416291c31f4907990fdbdd0bd37ea63729cf2503430034b7f892a041251658c83914b39aeb2858625cf036f664b63981381ff07c01627f8a3604132e4cd90))))) (bKD 0x2494808f0e40478694808f0e40479607))) (d 8 (bKD 0x4924a4047872023c34a40478620c328b96fd01eb10a3816aff4c25e00367527b97028bb5e2d5188f91338537ef006aad83502cd524aed1bb020983a070b7b610aa1141b36626381b936066856116c2bc14793600d0f705077c8222660e58c80f0fa5e8f4c2845fdb5e7ba7089092da923b6f0b17807d66264022c17a074ea090de6e82301fa633e510c3891269ab07788563ebbb3e1c6453ad2c9bef81d052104adfd7c3125b523824533d0720941f3a6262f9ba494818f0e40c78694808f0e40478613) (d 8 (bKD 0x4924a4047872023c34a404786ca03fb10bd5ff8313780587eb08f86d82095bfac82e05ec2a983500b524aeb4ffb1b59f79ca7b838e087bb610aa1141b36626329ba494818f0e40c78694808f0e4047860f) (d 9 (bKD 0x2494808f0e40478694818f0e40c78607) (bKD 0x124b87e8cb4181ca934bf1b6ac1a82770000058137cdb0b37a1f5f50c9d0436b579d1f137a65975f765b02b010dad5e745dd05e50149db407812b38da36e09824c2d896a21aba007f11e2d65ccdeecaebc035e7d8f984f5062dfa0b2978efdc6436b2fa1c5e83baa7f04564fc84ee000001a50e82501abf46e7e093d9f65c5507095ac194c943040a33557e78cfa2e70653250c609128d075f821ee023d41c8ab88f042cf8221c1b581917fc9182863d228a28e39c166b8f02f31b1fe28fcc1b431a3d51e891d80ff091827e61af800000af54722376a46e02f234473832e29ec0ca367a5c2bc50913ba351b599e1df049a0407504c82371bfd5dd2e06b4265fc28cc61efacc5ca87c243a7c26da116f352480dc25f8000018e8470572fc28c414f2322f123f10c070a770125829d4af3a4313c09240427144c8237ca0c22734d62b6ab2be3239607fcd49203612f81080f8f6b130e12afda79b1aa028a4818708b49b9be9541140d9b41217cdcea06dc57cc47153f24314000ee59ddc40a1ada99d0c0ff05513d6b03fcc5825f5084a491feddbce4257e13500f1f0f1c5a40111068bc03a4254bc5b8af988d5f485056ce541640f1e414240df4a153c4d804c80f69c57a0d981ff737a074c25f208244fcd75847dff0ea8506478405e8085847797e0880ef31160bd03c7104c6637a447084904c097f38e7059ae3c0bcc6c7f8a3f306d0c68f547a047d1d8024609f986be000002bd51c88dda91b80bc8d11ce0cb8a7b0328d9e970af14244ee8d46d667877c1268101d413208dc6ff5774b81ad0997f0a33187beb3172a1f450e8109b6845bcd492037097e0000063a11c15cbf0a31053c8c8bc48fc4301c29dc04960a752bce90c4f02490109c513208df2818427346b12daacaf8e272d0352480d84bf01080f8f6b098704abf69e66352028524061c11693737a95408a0366d448613738612316e6503d23497c303c57509588d4470a8a9df8c7ffd346e3de9c2d2ea6c403fd212a91a097c00000e282220d17861270f99f8c08c3b53967af7ea62e9305e88108deb41eef1165c9041eef6ad68fbcc22b809938198ab35db02d61c4103d18b7ec2fd946063bae758da7043c65825f1214e8a7bb10962c0dc45898750a44c44b5e70f72a733902503871048603711c212413025fe30c046514f3d6202f439630db89441b7e616ff51e24d13e247fc25c277b122d82a3df447881122f58604a20dbf3085691ad1e6d879c674003ac6f06023d3273b02fee88108101899046f0509cc0ff963e8f678b6204c585bc4d8099029f30e1e03f15e063a0506bc8454d45b90a700fe860c9e1242464a48817d4e2622c2f41e3a628371bd271c3c982c930d3c4d804c849198579477848f208bc88af885baa8506478405e80859e26dd5ff988b05e81d3a8242c1b880f8f6d85fe44cc1fa5ad0c2df13601321246615e5a841450e2479102dc28803076c03f4b5a1bd0a0c8f0811e1a2ff110ee969f422c17a074ea098ec6e744cc32c16f89b0099092330af415308be440b70a0500cb01b1350a0c8f089093f52e57f6622c17a074e2098ac6fa39a0223d85585004e327650c24e6b5889dc0472c86590db117a22ed8d6029492bb9175ebef8aa1141c38624271bc1448354f538b103fe49f13e70d3d94184094a4eeef622778045c4dae3219601b6317a83540514915d11765ca64a1b9aa82281c36828321b9429697e38990855e7f3795f0678fda2c47a3280c209e176e0e358d00b280116b087fc1787de73600c90e6a32482ba094b0afc75be986aa0228070e30a8f46f1908a08420493b4a795f3cd9834f89b004c807b4715e13be40a16a95c7945b95424190f0805e8042c11de2fe98afa7188b02f4078ea898c06f49c7089834e26c04c8923615ea3bc2472295f216e02bd0c193c205e810b52f23136eaffd88b0bd074e9890a26ec2a693985ff16c151ee1a7e48628b44f891fb0812d02bece5891ea28fd2d68790870a9ea2d1fc26a108b480deced5d8848295add4a82c81e3c8243a9b9c3545ded9caf6975362059e9e4fd29021401a7c30e4599cfb099a8c251718c7dff83fe484aa4604be000003d40f9f30ec321473e558befa0c01ed0b829f93a2af808a023c8f4bc788c295bedeef87fbd419cb87612c06f2115618166ef73ac6d3869e8207a316fd85fb28c0c703fe32c12f890a7453dd884b1606e22c4c3a85226225af387b95399c81281c38824311be8e68088f0509cc0ffcb1f47b372d88131616789b0099014f9870f715e063d02835f208a9945b88539e85064784484864a48817aa71188b05e81e3a828371bd2899eb0a1663859e26c0264248cc2bc2779090b54ae3cc5b885380779a8506478405e80859dde1c20b988b05e81d3a826301bc60824c60a892a7a9c58854f65061025293bbbd8871e5c4dae3057c0519601b6317a83540514915d117659c3dca9804971bec9541140e1b414190dd429697e713210abdfcde57c1889f6503084f0bb707358851f0578fda2c4750047f536ed90ff85e1f79cd80648e6a6490ae84a58abd0d0d78d5408a038714547e371a53cd8844f89b004c807b4715ec0b703ff366a9020913f35e1424190f0805e8042c11de2fc1101de311605e80f1c513180de98c1101c608a0e40478659)))))
  h (by decide +kernel)
end C1258
end ProximityPrize.SubmissionBinaryLower.ubX.IP
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
theorem uCwV {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hg:H≤G) (src:i+v≤e) (hw:w≤r) (edge:2*G-i≤r∨2*G+a≤w+r)
 (bin:4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w))
 (cost:Mode53.g.far H (k-r+w) G a k r w i xT yT) (mix:auxSpec.low*H+auxSpec.penalty*min 0 (4*(k-r+w))≤yW):
 0≤Line53.price ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ k r e w a G c b v i p T u z L xT yT e+(2677451)*yW:=by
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
 exact ubX.IP.C1243.test (tYrR G L T a b c e i k p r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨hrU h,⟨hrL h,hrQ h⟩⟩,⟨hrC h,⟨hrF h,hrB h⟩⟩⟩,⟨⟨hra h,⟨hrK h,hrG h⟩⟩,⟨⟨hrA h,hrO h⟩,⟨hrP h,hrH h⟩⟩⟩⟩,⟨⟨⟨hrM h,⟨hrZ h,
  apD h⟩⟩,⟨⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩,⟨apl r w hw,
  (show (-768)+(-1)*yW≤0 from (by clear * - mix;simp only[auxSpec] at mix;omega))⟩⟩⟩,⟨⟨hrN h,⟨hrW h,hrD h⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨apC h hw edge,
  (show 1+100000000*i+(-13163684)*b+(-100000000)*v+16607649*k+80931932*r+(-92618742)*u+2460419*e+11686810*w+30071599*c+4129480*p+5947348*T+(-72388342)*G+16387484*z+5109530*L+2249392*xT+649691*yT+2677451*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,⟨apz h,
  apAE h⟩⟩,⟨apO r w a G i edge,⟨(show ((-32)+k+(-1)*r+w≤0∨((64+(-1)*k+r+(-1)*w≤0∧(-1)*L≤0)∨96+(-1)*k+r+(-1)*w≤0)) from (by clear * - bin;omega)),
  (show (((k+(-1)*r+w≤0∧(-1536)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨(32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-1536)+(-1)*yT≤0)))∨((64+(-1)*k+r+(-1)*w≤0∧(-1920)+12*k+(-12)*r+12*w+(-1)*yT≤0)∨((160+(-1)*k+r+(-1)*w≤0∧(-512)+(-1)*yT≤0)∨(224+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.far,Far45,FarP45] at cost;rcases cost with ⟨cost,_⟩;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega)))⟩⟩⟩

theorem uCwa {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w)) (hi:High53 k r e w a H G b v i) (cost:Mode53.g.main H (k-r+w) G L xT yT) (ruleW:2*H≤G→auxSpec.rest*H≤yW) (mainW:G=H → Main auxSpec H (k-r+w) L xT yW):
 0≤Line53.price ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ k r e w a G c b v i p T u z L xT yT e+(2677451)*yW:=by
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
 exact ubX.IP.C1248.test (tYrI G L T a aux0 aux1 b c e i k mG p qT r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrL h,⟨hrQ h,hrI h⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,hrK h⟩⟩⟩,⟨⟨⟨hrG h,hrA h⟩,⟨hrO h,
  (show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩,⟨⟨(show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega)),hrP h⟩,⟨hrH h,hrM h⟩⟩⟩⟩,⟨⟨⟨⟨apD h,
  (show 128+(-1)*G≤0 from (by clear * - hg;omega))⟩,⟨aps k r e w a _ G b v i hi,
  aph k r e w a _ G b v i hi⟩⟩,⟨⟨ape k r e w a _ G b v i hi,
  apW k r e w a _ G b v i hi⟩,⟨apX k r e w a _ G b v i hi,
  apL k r e w a _ G b v i hi⟩⟩⟩,⟨⟨⟨hrN h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),
  (show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega))⟩⟩,⟨⟨hrJ h,hrE h⟩,⟨(show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega)),
  (show 1+100000000*i+(-13163684)*b+(-100000000)*v+16607649*k+80931932*r+(-92618742)*u+2460419*e+11686810*w+30071599*c+4129480*p+5947348*T+(-72388342)*G+16387484*z+5109530*L+2249392*xT+649691*yT+2677451*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩,
  apN h⟩,⟨(show ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*aux0+aux1+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) from (by have h_0:=h.pay.litH;clear * - h_0 hg hw hw1;simp only[uct.SH,uct.HighLimit] at h_0;omega)),
  (show ((-255)+G≤0∨(-384)+(-1)*yT≤0) from (by clear * - ruleT;simp only[Mode53.spec,ubL,ubM] at ruleT;omega))⟩⟩,⟨⟨(show ((((-127)+G≤0∨129+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨(((-32)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-1536)+(-1)*yT≤0))∨(((-64)+k+(-1)*r+w≤0∧64+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-1152)+(-1)*yT≤0)))))∨((((-96)+k+(-1)*r+w≤0∧(96+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yT≤0))∨(((-128)+k+(-1)*r+w≤0∧128+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-128)+(-1)*xT≤0∧(-384)+(-1)*yT≤0))))∨((((-160)+k+(-1)*r+w≤0∧160+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-1)*yT≤0))∨((224+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(((-192)+k+(-1)*r+w≤0∧192+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-512)+(-1)*yT≤0)))))) from (by clear * - mainT;by_cases hx0:G=128;(specialize mainT hx0;simp only[Main,Mode53.spec,ubL,ubM] at mainT;rcases mainT with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  (show ((-255)+G≤0∨(-512)+(-1)*yW≤0) from (by clear * - ruleW;simp only[auxSpec] at ruleW;omega))⟩,⟨(show ((((-127)+G≤0∨129+(-1)*G≤0)∨(((k+(-1)*r+w≤0∧(-1)*L≤0)∧((-128)+(-1)*xT≤0∧(-768)+(-1)*yW≤0))∨(((-32)+k+(-1)*r+w≤0∧((-1)*xT≤0∧(-768)+(-1)*yW≤0))∨(((-64)+k+(-1)*r+w≤0∧64+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-768)+(-1)*yW≤0)))))∨((((-96)+k+(-1)*r+w≤0∧(96+(-1)*k+r+(-1)*w≤0∧(-1)*yW≤0))∨(((-128)+k+(-1)*r+w≤0∧128+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-128)+(-1)*xT≤0∧384+(-1)*yW≤0))))∨((((-160)+k+(-1)*r+w≤0∧160+(-1)*k+r+(-1)*w≤0)∧((-1)*xT≤0∧(-256)+(-1)*yW≤0))∨((224+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yW≤0)∨(((-192)+k+(-1)*r+w≤0∧192+(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧(-768)+(-1)*yW≤0)))))) from (by clear * - mainW;by_cases hx0:G=128;(specialize mainW hx0;simp only[Main,auxSpec] at mainW;rcases mainW with et|et|et|et|et|et|et|et;(left;right;left;omega);(left;right;right;left;omega);(left;right;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;right;omega);(right;right;right;left;omega));left;left;omega)),
  apk r e w a v i⟩⟩⟩,⟨⟨⟨(show ((a≤0∧10+(-1)*aux1≤0)∨((2+(-1)*a≤0∧10+(-1)*aux1≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux1≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux1,aa] <;> omega)),sep85 mG 1⟩,⟨sep85 r 89,ubK i⟩⟩,⟨⟨ubK u,ubK qT⟩,⟨ubK v,⟨ubK e,ubK b⟩⟩⟩⟩⟩

theorem uCwg {k r e w a H G c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H G c b v i p T u z L xT) (lev:ubJ 128 H) (hg:H≤G) (src:i+v≤e) (eq:k=r-w) (gap:3*w≤2*r+3*i-4*v)
 (vv:v=1 → 2≤r) (hl:0≤L) (hx:-H≤xT) (cost:Near Mode53.g.spec G H a r w i L xT yT) (mix:Near auxSpec G H a r w i L xT yW):
 0≤Line53.price ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ k r e w a G c b v i p T u z L xT yT e+(2677451)*yW:=by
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
 exact ubX.IP.C1253.test (tYrE G L M_m T a b c e i k mG mG2 p r u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨hrC h,hrF h⟩,⟨hrB h,hrc h⟩⟩,⟨⟨hrG h,hrA h⟩,⟨hrO h,
  (show G+(-128)*mG≤0 from (by clear * - hg heq hc;omega))⟩⟩⟩,⟨⟨⟨(show (-1)*G+128*mG≤0 from (by clear * - hg heq hc;omega)),
  (show c+(-1)*G+128*mG+(-256)*mG2≤0 from (by clear * - hg heq hc;omega))⟩,⟨(show (-1)*c+G+(-128)*mG+256*mG2≤0 from (by clear * - hg heq hc;omega)),hrP h⟩⟩,⟨⟨hrH h,
  apD h⟩,⟨app h eq gap vv,⟨(show 128+(-1)*G≤0 from (by clear * - hg;omega)),
  apY e v i src⟩⟩⟩⟩⟩,⟨⟨⟨⟨apo k r w eq,
  apn k r w eq⟩,⟨apB h eq gap vv,
  (show (-128)+(-1)*xT≤0 from (by clear * - hx;omega))⟩⟩,⟨⟨(show (-128)+M_m+(-1)*L≤0 from (by clear * - ma0 ma1;omega)),
  (show (-256)+M_m+(-1)*xT≤0 from (by clear * - mb0 mb1;omega))⟩,⟨hrN h,hrW h⟩⟩⟩,⟨⟨⟨hrV h,hrD h⟩,⟨hrJ h,hrE h⟩⟩,⟨⟨hrX h,
  (show (-128)+G+(-1)*c≤0 from (by clear * - hg hc heq;omega))⟩,⟨apG h vv,⟨apE h eq gap vv,
  (show 1+100000000*i+(-13163684)*b+(-100000000)*v+16607649*k+80931932*r+(-92618742)*u+2460419*e+11686810*w+30071599*c+4129480*p+5947348*T+(-72388342)*G+16387484*z+5109530*L+2249392*xT+649691*yT+2677451*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,
  (show (4*a+8*G+(-4)*w+(-4)*r+(-1)*M_m≤0∨4*G+(-2)*r+(-2)*i+(-1)*M_m≤0) from (by clear * - fl0 fl1;omega))⟩,⟨(show (128+(-4)*G+M_m≤0∨(4*G+(-1)*L≤0∧4*G+(-1)*M_m≤0)) from (by clear * - mc0 mc1;omega)),
  (show ((-128)+G≤0∨(-384)+3*M_m+(-1)*yT≤0) from (by clear * - mv0;simp only[Mode53.spec,ubL,ubM] at mv0;omega))⟩⟩,⟨⟨(show (((-127)+G≤0∨(129+(-1)*G≤0∨((-128)+M_m≤0∧(-640)+(-1)*yT≤0)))∨(((-256)+M_m≤0∧(256+(-1)*L≤0∧256+(-1)*yT≤0))∨(((-384)+M_m≤0∧(256+(-1)*L≤0∧1152+(-1)*yT≤0))∨(512+(-1)*L≤0∧(384+(-1)*xT≤0∧1152+(-1)*yT≤0))))) from (by clear * - mx0;simp only[Mode53.spec,ubL,ubM] at mx0;by_cases hx0:G=128;(specialize mx0 hx0;rcases mx0 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),
  (show ((-128)+G≤0∨(-512)+2*M_m+(-1)*yW≤0) from (by clear * - mv1;simp only[auxSpec] at mv1;omega))⟩,⟨(show (((-127)+G≤0∨(129+(-1)*G≤0∨((-128)+M_m≤0∧(-256)+(-1)*yW≤0)))∨(((-256)+M_m≤0∧(256+(-1)*L≤0∧(-1)*yW≤0))∨(((-384)+M_m≤0∧(256+(-1)*L≤0∧384+(-1)*yW≤0))∨(512+(-1)*L≤0∧(384+(-1)*xT≤0∧1920+(-1)*yW≤0))))) from (by clear * - mx1;simp only[auxSpec] at mx1;by_cases hx0:G=128;(specialize mx1 hx0;rcases mx1 with et|et|et|et;(left;right;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega));omega)),⟨ubK mG2,sep85 mG 1⟩⟩⟩⟩

theorem uCwl {k r e w a H c b v i p T u z L xT yT yW:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (lev:ubJ 128 H) (hb:H∣4*(k-r+w))
 (hz:Zero53 k r e w v i) (cost:Mode53.g.zero H (k-r+w) z L xT yT) (mix:Zero auxSpec H (k-r+w) z L xT yW):
 0≤Line53.price ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ k r e w a 0 c b v i p T u z L xT yT 0+(2677451)*yW:=by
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
 exact ubX.IP.C1258.test (tYrS (0:ℤ) L T a aux4 aux5 aux6 aux7 aux8 aux9 b c e i k p q12 q6 qT r r_half u v w xT yT yW z)
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(show (-1)*c≤0 from (by clear * - c0;omega)),hrL h⟩,⟨hrQ h,⟨hrR h,hrI h⟩⟩⟩,⟨⟨hrC h,hrF h⟩,⟨hrB h,⟨hrc h,hrT h⟩⟩⟩⟩,⟨⟨⟨(show r+(-1)*e+(-2)*r_half≤0 from (by clear * - hp;omega)),
  (show (-1)*r+e+2*r_half≤0 from (by clear * - hp;omega))⟩,⟨hrK h,⟨hrG h,hrA h⟩⟩⟩,⟨⟨hrO h,⟨hrb h,hrP h⟩⟩,⟨hrH h,⟨hrM h,hrZ h⟩⟩⟩⟩⟩,⟨⟨⟨⟨apd h,
  apa⟩,⟨(show (-1)*r+(-1)*i+w≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨apj r e w a i,
  apg r e w a i⟩⟩⟩,⟨⟨apm r e w a,⟨apq r e w a,
  apu⟩⟩,⟨(show (-1)*w+(-1)*k≤0 from (by have h_0:=h.q.hK;have h_1:=h.q.hv;have h_2:=hz.src;have h_3:=hz.neg;clear * - h_0 h_1 h_2 h_3 hp hb;omega)),⟨hrN h,hrW h⟩⟩⟩⟩,⟨⟨⟨hrV h,hrD h⟩,⟨(show T+(-4)*qT+(-2)*u≤0 from (by clear * - ht;omega)),⟨(show (-1)*T+4*qT+2*u≤0 from (by clear * - ht;omega)),hrJ h⟩⟩⟩,⟨⟨hrE h,⟨hrX h,
  (show (-1)+e+i+v≤0 from (by clear * - ez;omega))⟩⟩,⟨(show w+(-1)*r+(-1)*i+e≤0 from (by have h_0:=h.q.hv.1;have h_2:=hz.hw;clear * - h_0 erz h_2;omega)),⟨(show (-1)*r+e+2*v≤0 from (by clear * - un ezr;omega)),
  (show 1+100000000*i+(-13163684)*b+(-100000000)*v+16607649*k+80931932*r+(-92618742)*u+(-97431989)*e+11686810*w+30071599*c+4129480*p+5947348*T+(-72388342)*(0:ℤ)+16387484*z+5109530*L+2249392*xT+649691*yT+2677451*yW≤0 from (by clear * - bad hp;omega))⟩⟩⟩⟩⟩⟩,hrf h⟩,⟨apFd h,⟨apU h,
  apV h⟩⟩⟩,⟨⟨apP h,⟨(show ((1+(-1)*T≤0∨1+T≤0)∨(k+(-1)*a+2*w≤0∨(-16)+40*k+(-20)*w+(-10)*a+(-10)*e+(-42)*i+(-20)*aux8+aux9+(-2)*p≤0)) from (by have h_0:=h.pay.litZ67;clear * - h_0;by_cases t0:T=0;(rcases h_0 rfl t0 with hh|hh;(right;left;omega);(right;right;change 5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*aux8+aux9≤2*p at hh;omega));(left;omega))),
  apS k r e w v i hz⟩⟩,⟨(show ((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yT≤0)))∨(32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-512)+(-1)*yT≤0)))∨((64+(-1)*k+r+(-1)*w≤0∧(-1024)+(-1)*yT≤0)∨((96+(-1)*k+r+(-1)*w≤0∧(-1536)+(-1)*yT≤0)∨(32+k+(-1)*r+w≤0∧12*k+(-12)*r+12*w+(-1)*yT≤0)))) from (by clear * - cost;simp only[Mode53.zero,Zero45,udL,Zero,Mode53.spec] at cost;rcases cost with et|et|et|et|et;(left;left;omega);(left;right;omega);(right;left;omega);(right;right;left;omega);(right;right;right;omega))),⟨(show (((((k+(-1)*r+w≤0∧(-1)*k+r+(-1)*w≤0)∧((-1)*L≤0∧((-1)*xT≤0∧(-1)*yW≤0)))∨((k+(-1)*r+w≤0∧((-1)*k+r+(-1)*w≤0∧(-1)*L≤0))∧((-1)*xT≤0∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))))∨((32+(-1)*k+r+(-1)*w≤0∧((-32)+k+(-1)*r+w≤0∧(-512)+(-1)*yW≤0))∨((32+(-1)*k+r+(-1)*w≤0∧(-32)+k+(-1)*r+w≤0)∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))))∨(((64+(-1)*k+r+(-1)*w≤0∧(-768)+(-1)*yW≤0)∨((32+k+(-1)*r+w≤0∧(-32)+(-1)*k+r+(-1)*w≤0)∧((-128)+(-1)*xT≤0∧(-512)+(-1)*yW≤0)))∨(((32+k+(-1)*r+w≤0∧(-32)+(-1)*k+r+(-1)*w≤0)∧(128+(-1)*z≤0∧(-768)+(-1)*yW≤0))∨(64+k+(-1)*r+w≤0∧(-768)+(-1)*yW≤0)))) from (by clear * - mix;simp only[Zero,auxSpec] at mix;rcases mix with et|et|et|et|et|et|et|et;(left;left;left;omega);(left;left;right;omega);(left;right;left;omega);(left;right;right;omega);(right;left;left;omega);(right;left;right;omega);(right;right;left;omega);(right;right;right;omega))),
  apI r e w a⟩⟩⟩⟩,⟨⟨⟨apr r e w a i,⟨apK r e w a i,
  apT r e w a i⟩⟩,⟨apQ r e w a v i,⟨(show ((a≤0∧10+(-1)*aux9≤0)∨((2+(-1)*a≤0∧10+(-1)*aux9≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*aux9≤0)))) from (by clear * - ;by_cases aa:a=1 <;> simp [aux9,aa] <;> omega)),ubK e⟩⟩⟩,⟨⟨sep85 q12 2,⟨ubK u,sep85 qT 66⟩⟩,⟨sep85 r_half 15,⟨sep85 qT 2,ubK i⟩⟩⟩⟩⟩

theorem uDCw : MixRules62 .aux 128 ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ (2677451):=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb hz cost mix
  exact uCwl h lev hb hz cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hg src hw edge bin cost mix
  exact uCwV h lev hb hg src hw edge bin cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg src eq gap vv hl hx cost mix
  exact uCwg h lev hg src eq gap vv hl hx cost mix
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb hi cost ruleW mainW pw
  exact uCwa h lev hb hi cost ruleW mainW
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

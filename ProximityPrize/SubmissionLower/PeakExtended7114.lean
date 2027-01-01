import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.PeakRowGroup0
import ProximityPrize.SubmissionLower.PeakRowGroup1
import ProximityPrize.SubmissionLower.PeakRowGroup2
import ProximityPrize.SubmissionLower.PeakRowGroup3
import ProximityPrize.SubmissionLower.PeakRowGroup4
import ProximityPrize.SubmissionLower.PeakRowGroup5
import ProximityPrize.SubmissionLower.PeakRowGroup6
import ProximityPrize.SubmissionLower.PeakRowGroup7
import ProximityPrize.SubmissionLower.PeakRowGroup8
import ProximityPrize.SubmissionLower.PeakRowGroup9
import ProximityPrize.SubmissionLower.PeakRowGroup10
import ProximityPrize.SubmissionLower.PeakRowGroup12
import ProximityPrize.SubmissionLower.PeakExtendedSet0
import ProximityPrize.SubmissionLower.PeakOrdinary0
import ProximityPrize.SubmissionLower.PeakOrdinary6
import ProximityPrize.SubmissionLower.PeakOrdinary12
import ProximityPrize.SubmissionLower.PeakSlopes8x17
import ProximityPrize.SubmissionLower.PeakRevised7x7
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
namespace Aster71.Bevel
open Swell
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
-- begin ordinary ext_11_29
private def nq7r:List Node:=unpackNodes 80 0 1 17 64 1 4340045 0x22b608a8b228e48b9de262a8ae3e232c8a1961fe2878921c4c8845e1850858c1c4625f0f572805b561681259c355d0855d61518253e95455650c1d38924d72d2b34491511d50466450eb641cf0ff963eb6cefc439eb0df6e366b4ce68316e8bcea2d89caac428e1498182417c84f21ed18717c1a35c5d8214dd049520ecd4000000000000000000000048be9203a (unpackNodes 80 71382 1 13 64 5139 6776642 0x1b666d01b1488edabe6a41a648605a04847d99e82d593463f98c67f4d85060517d47b657525c316c8770563657a159c721d4f66f754466c9d38e4cb92ca665d1f8463111a5f4d02a3eb8f2e573ce1a3638cf84dfcbbe48dca6c4344900210877a36e45d413c840a286c21a0450000 (unpackNodes 80 74930 1 11 64 10278 11510587 0x54453852cc835145084fac4f4de4d24c6c174a8bfb48abdd46c45c44eb9d42c41c40cb593e83d63c4b0f3a038c378ac1350a97326a6b2fa2e42cca1129e28626c9ad23a2202049431cc1b01948cd15888d11884d0d60b40927c3048024000 (unpackNodes 80 75616 1 11 64 15417 16349963 0x1d41d21ca9311c21bc1b691b1ac1a81a090519619018a8ed1808e11728d51661601588bb14c14613e8a113012a12488111410e1048650f68550e68430d60ce0c48230b40aa0a27ff09008607e7d90680600567b104079b02c78501600c000 (unpackNodes 80 75856 1 11 45 20556 21216025 0x80f0a080909a80309409008e7f50860840807e90780760747d906c0680647cb05c7c30567bb04e04a0467ab03e03803679b02c02802478b01a01801277700876d000 ([])))))
private theorem nij4:Card 29 11 30000 13140 64847 241 57382394137453524544:=by
 have hp:pageMix 29 11 30000 13140 64847 241 0 4339586 nq7r=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange0:=Coverage 29 11 30000 13140 13140 13140 11 11 64847 241 57382394137453524544
private theorem njL9:pageRange0 3801059 5264280 0 11:=
 agreeF (xs:=ticketRows 29971 241 56 0 0 8 0xadfde858c949b201b414e5eabd9f885273b2806ce0f24a80e933c63063502b2f2ac293bffd12143d100ac97725a1f753441fb1aa03d1c8e667a73bd81b11db80f44a40a9b7d1a4e8c7e400530891ea592fdb679107bc15be4b38) Kq
private theorem njM0:pageRange0 5264280 6397114 0 11:=
 agreeF (xs:=ticketRows 29971 241 56 0 0 8 0xc50f3bd7eefc610018672e70961bc0ae83c5c005fa211bfa534e0b0e43d001769da2f2a0853def0660005b704bb9b057efbeecab00164e4badae599e3790fc00057005bb3ec65205979a2015531e22c3aa475c5b045405528d90) Kq
private theorem njL8:pageRange0 3801059 6397114 0 11:=
 (njL9.join njM0)
private theorem njM2:pageRange0 6397114 7019844 0 11:=
 agreeF (xs:=ticketRows 29971 241 56 0 0 8 0xd253cb21813f7e001ac750f451bef2f3ab460006a5dd4d036921dc89053001a679933b35c9fcb5385000689cbecd612167ae39f60019e6c632e2353b3e26c0c006648d8c9afa634f8009900193da5f1d78ca675ea02c006349a8) Kq
private theorem njM3:pageRange0 7019844 7131801 0 11:=
 agreeF (xs:=ticketRows 29971 241 56 0 2 4 0xb532322ffaad7a4006cd298b516950e4438060006c84fd34f8f1a5cdbb2c0006c376134c6ea375b94c88006baa52) Kq
private theorem njM1:pageRange0 6397114 7131801 0 11:=
 (njM2.join njM3)
theorem nu2g:PlanB 29 11:=⟨30000,13140,64847,241,57382394137453524544,nij4,(njL8.join njM1)⟩
-- end ordinary ext_11_29
-- begin ordinary ord11_12
private def nq8L:List Node:=unpackNodes 1 0 4 13 64 1 1423297 0x497ae43171d1b8c55c50ae1f370b1b833dc072dfa56f87b79d5bbbadd436e53b702db6dadacf6d17b5dcd043418ed6c24b5e95aa3a81e40b2db56cdaa1ad2b740d604ee5a302927168e3b4465a0dacfbd6786b397d9b5accfd6625b2e5d95caca3164beb231d9026c75d605fb00058002c0016000b00058002c0016000baf65d752e7dd53d9a (unpackNodes 1 500 5 15 64 742 1590593 0x57f2c50d0bcfa7dcf43d264851f3c4aba18a4557a40d79cc5625f6525f2579871795914f7cb4f66b4f52b484ca7f8d2786b1cacddc34fc02f40a7f1d9261d556114fc903baac3674b3624b3104a56dd2515311856513904708b86a79769097631f616c0516a657f75d7d07d2ef8b2e90b4709146191148c5106645c7d75ac17000006fcdd6cf1d3e65139bb02a92c267cb63e7d60bbd0fd650c72449517 (unpackNodes 1 909 6 16 64 1837 2327790 0x1516d754555d51417ac1dbeb01efabefbea0c6e541b5d50597540f5d501d7ab88beadaafab4cbeacaef53c25d4ee5753b15d4e9d7aabfbeaa5ef7ef38dfb6a327e52c910ca413348f63511225143a18453315d4c8d7000f01a2f1d68a774f551139b240ad10c27a62da185d684974480450e69114a757528b5c0024052795d3b49615821847ac567bc75902dc27482c8ec4a403048f24d16736758e11c000001468974dfc5854fc611b314f0991 (unpackNodes 23 21617 5 15 64 3353 3732144 0x14a008b0108ac1ba379ba2d9ba239ba1b9089a1089610892108921b9ff9b9f39b9e99b27b808781087810874108701b9bd9b9af9b9a39b99790854108521084e1084a1b96d9b1fd8b9519b93f9082a10824108201081c1b90f9b8fd9b8e99b8d9907f2107ee107ea107e41b8999b1298b86f9b857907b2107aa107a61079e1b80b9b7f19b7d59b7b79075e1000000750107481b7579b7379b7139b6ed9 (unpackNodes 23 21801 5 15 43 5652 5901736 0xb98d9b9899079a1079810798107961b97d9b9799b9739b96f9078e1078a1078a1078a1b9619b1f38b9599b9539077c1077e1077a1077a1b9439b93d9b9379b9319076c1076c1076a100000b91f9b9179b9139b90b9075a1075610756107541b8f79b8ed9b8e79b8df9 ([])))))
private theorem nir2:Card 12 11 10280 3920 43947 83 404111125678109608:=by
 have hp:pageMix 12 11 10280 3920 43947 83 0 1422836 nq8L=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange6:=Coverage 12 11 10280 3920 3920 3920 11 11 43947 83 404111125678109608
private theorem nj33:pageRange6 1572852 2784771 0 11:=
 agreeF (xs:=ticketRows 10268 83 49 0 0 8 0xa6f85284340c01054fc054a1ac9979cf7020a556ea8d0827d2d530049416b95087da3f8964c0926d79f9ef57e81b3380144b0399382251bab8860288f106265db39c21ed40611033248aa7694bb3800c1d1ac6) Kq
private theorem nj34:pageRange6 2784771 3247561 0 11:=
 agreeF (xs:=ticketRows 10268 83 49 0 0 7 0x164cb0cceac42018c63722c0de0e89c68603581a4657649a72e6be406af54b3ad6435d6af4680e5ce9b357c5ba9e374501cb61fb6a98c68a2338803d64d80d45636c41093c07ab8c82) Kq
private theorem nj32:pageRange6 1572852 3247561 0 11:=
 (nj33.join nj34)
private theorem nj37:pageRange6 3247561 3637793 0 11:=
 agreeF (xs:=ticketRows 10268 83 49 0 0 8 0xbbfa630511a00086f044175a44928df91010db226ae679b71bd88c021b078a5c35ce395f0b004354dfcb72d7a2910880086919c96be0a5f1f129010cf2df2d31d78006f9e02d9850a59c783e83e88c05b24bee) Kq
private theorem nj38:pageRange6 3637793 3959587 0 11:=
 agreeF (xs:=ticketRows 10268 83 49 0 0 7 0x187d91771eb9f00af1ac8b09c030b51788019dc241e0ba14daf1a44033ae4c7c06c4930087c006748a157e97fa678a3400ce646fef8d1dcae875e021c6f3a5e8b86d56acfc0438304a) Kq
private theorem nj36:pageRange6 3247561 3959587 0 11:=
 (nj37.join nj38)
private theorem nj35:pageRange6 3959587 4100786 0 11:=
 agreeF (xs:=ticketRows 10268 83 49 0 0 3 0x18eb2c50fb474000fa4ac719fab2c8e556001f03a062d22f5f8cfb8023d7bcf) Kq
theorem nu25:PlanB 12 11:=⟨10280,3920,43947,83,404111125678109608,nir2,((nj32.join nj36).join nj35)⟩
-- end ordinary ord11_12
-- begin ordinary ext_10_34
private def nq7f:List Node:=unpackNodes 81 0 2 17 64 1 4360983 0x11fd863e9cc7afd90d351d89639ccbedb96bd94d3055a1cab3add663caca2b58f9eb158562a04c04c57b56aebe15d37cb555564d4abdb957394a92f54bf0a8aad509bc9bcb53084a5289495748d1a5127aa152940a127d264f1e89d2b938d6c6bd84ceac98b012f9bc594f4a90493e9125cbc45a7481328edf51b7ac310c45794899f10f71c0000400008000100002000052b00a4910 (unpackNodes 82 73947 1 12 64 5261 6740317 0x5efaf35776f54dcb2e0d6def04da32cc9636eadd772b5957ee4cd4629c54aede1d0f28093c69c54d226112c6ce2c8da3dd1a2c4ac40a15d058b9fbe91e88ee2adbb859b50d389fcb1297a0b4e8fba8f935c91a43f1f80e6c68c67994608a838a4e487581dc000 (unpackNodes 82 77019 1 11 64 10522 11613519 0x47e47246abc545444a43eb9742841e410b693fa3ec3e03d23c83b83acb01390382374ac7356348338a893163082f6a472d42c22b09ff28a27826625023e22821495b1e81d21ba8ff18c17215a89d12610c0f082f0ba09c07e7b7040022000 (unpackNodes 82 77604 1 11 64 15784 16578121 0x18e18a18418217c1781748d916c1661628c515815414e8b314414013a89d13012a12488911811410e1081040fc0f68590ea0e40dc8410d00c80c48230b60ae0a680909809008a7e907807206a06205a05004a7a503802e02478301200a000 (unpackNodes 82 77807 1 10 45 21045 21564421 0xfee22043084fd61f83e078fc21c83806efaa1a032062f921702c056f7a1402504a0881082003af4a0d01802ef2a0981201ef0e06009010eee02002000 ([])))))
private theorem nii2:Card 34 10 29906 14798 63686 262 77494029826037335576:=by
 have hp:pageMix 34 10 29906 14798 63686 262 0 4360523 nq7f=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange13:=Coverage 34 10 29906 14798 14798 14798 10 10 63686 262 77494029826037335576
private theorem njD4:pageRange13 4456414 7069079 0 10:=
 agreeF (xs:=ticketRows 29872 262 57 0 0 8 0x855e758b94cb43800d7bb2d03838d0e9b0843001a04b15f8aedc517c180e003223fa3cfcc64fa24ce0c005fc1c17616fd05b12bfc80cb6771ae36537be3f6a3d01959f33db8207303c6416209a8df08b3e15d70ce50608134b21d7) Kq
private theorem njD5:pageRange13 7069079 7844981 0 10:=
 agreeF (xs:=ticketRows 29872 262 57 0 2 6 0x291022665a49e6d800ef68e847cd949c587bb3c00765249239b1b8d9685658003a902b119234110600a0c001cd08dc8abc1a621241ed800e2c82e44058c67784065c006ea0d7) Kq
private theorem njD3:pageRange13 4456414 7844981 0 10:=
 (njD4.join njD5)
theorem nu14:PlanB 34 10:=⟨29906,14798,63686,262,77494029826037335576,nii2,njD3⟩
-- end ordinary ext_10_34
-- begin ordinary ord10_10
private def nq8j:List Node:=unpackNodes 1 0 5 14 64 1 1045568 0x16aedaa59aad50b51f54a1c293f25039a04e9549aea94cc5a588a49e54916a937d5a31aa44f94877a921e5a08ca459167cd28f4751de4a3fb1671f28de751b1ea3995666a28c795183ca333d65aea8bfa59530a28e544eca8a4f5921ca22b54424a889a58ef2a1c594358286d958bb6a17c16282a849e5086ea108561aea828950000a000160002800050000a00016a15a94105244a9 (unpackNodes 1 596 5 15 64 727 1252975 0x1f9c4769d0768d05246b4b00ac5fbbc5c9b26b451f764a16b6a147699eb599c552688526825759b06e52f5184b4a4aa516cb4a34a7521075070c37fbc32bbc9efcc26fb740706ccaf5056b492ea491ea4702a5de9157cb01bd251658476d36704d5746166de551a5e5152048f9dc8857b3224a31cca4ecf04df50184c51362468ef6629b5000007c63b79bbb46bd045b502f32b2a66a710bb6df9b137e5 (unpackNodes 1 930 6 16 64 1760 2054055 0x28a52ca28bb298d6da279b1450564d8e5544f164d89568976ca252b297dada23bb1448164d6d55446564d67568856ca207b29696da1e8b143cd64d425543ad64d395686d2ca1a1b1e4b61792184a190b24b728eadd03ab340497450eb21142ad64cfa559a5dc62e36cea5d036ea3ca114b249b2999a5c62b56c3a8c40ea21141896505859413d64ca05449005123f1589c1b62606c91b4a246a28e8f903a374188b5b621b6c000004fe15930cd5 (unpackNodes 22 20809 5 15 64 3363 3560660 0xab4d7ab4b7ab477ab437080e1080a1080a1009e0ab397ab337ab2f7ab2b7080010094007fc107fc1ab1d7ab197ab137ab0d707f210084007ee107ec1aafd7aaf97aaf17aaed707de10074007dc100700b2418aad17aacb7aac3707ca1005e007c61005a0b2138aaa37aa9b7aa91707ae10046007aa100420b1db8aa697aa5f7aa557078e100260078a100200b1958aa237aa157aa0970766100000075e1 (unpackNodes 22 20898 5 15 38 5530 5615436 0xb2518aae3707841001600784100160aadb7aadb7b2458aad57077e100120077c100100aacf7aacd7b2378aac7707781000a00776100080aac17aabd7b2278aab97076e100020076e100000aaaf7aaad7aaa97aaa77076410766107621 ([])))))
private theorem nio7:Card 10 10 10996 4064 33318 66 367127237561611253:=by
 have hp:pageMix 10 10 10996 4064 33318 66 0 1045105 nq8j=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange16:=Coverage 10 10 10996 4064 4064 4064 10 10 33318 66 367127237561611253
private theorem nj0H:pageRange16 1310710 2381383 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 8 0xb6b36e24c33b83248ac8d69b8dfa2a3a50648da06acc1f1247b3060c913cf758666b2b86b541921550faeaf0104ed4383640605f57a2ed1540bf06c7afcdea481edcaf5460e4ea71fd00e4b5cb3b281d98bac6) Kq
private theorem nj0I:pageRange16 2381383 2765283 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 8 0xc2112986223c82d5463c581bc9789dcbe05aa64d16fe8070370fd00b547a545f1f2e79a70cc16a840e6bce4ac34880382e4f1a4776c55b25a56705c9b25eae7ca33ee30be0c1302e85c28a115ed40018252e0b) Kq
private theorem nj0G:pageRange16 1310710 2765283 0 10:=
 (nj0H.join nj0I)
private theorem nj0N:pageRange16 2765283 3057704 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 8 0xcab6847d59c50295d504f9373403bb778052b89c1323017085f30a0a96d2f0e3d65eba77a20152d1945c699cebb9b5582a5919538af63b8c3fa8054afe14b1183688141c60b15b1fd619c4c556dae0162acaee) Kq
private theorem nj0O:pageRange16 3057704 3223839 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 5 0x67d20c01d438813b1311ecef02e301a4382761a2d19c5f7311878a04cc1c6c733f1d970ebbc0997e9a2e5d3a566fe840142f2476) Kq
private theorem nj0M:pageRange16 2765283 3223839 0 10:=
 (nj0N.join nj0O)
private theorem nj0K:pageRange16 3223839 3440451 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 8 0xd60d7750b2a402468fe85aa9015ce2cbe048d0673b520bc280860a0919da2ce9df1460fb3b012334decd2fa488d835c02665ceffa4545051719604cc9fddf459d79a8b5d209990bb7683f77642e1a01331a446) Kq
private theorem nj0L:pageRange16 3440451 3565901 0 10:=
 agreeF (xs:=ticketRows 10986 66 49 0 0 5 0x6ca70fd0a6fcc0036694cd90bd5e2e5c08246c0f1bb0a4d4bd519e048d6a3735e6515ba0f3e091aa515eb699acaee5bc1234e4b7) Kq
private theorem nj0J:pageRange16 3223839 3565901 0 10:=
 (nj0K.join nj0L)
theorem nu2G:PlanB 10 10:=⟨10996,4064,33318,66,367127237561611253,nio7,((nj0G.join nj0M).join nj0J)⟩
-- end ordinary ord10_10
-- begin ordinary ord9_5
private def nrg1:List Node:=unpackNodes 5 0 4 14 64 1 778555 0xb2c0b063e8fae54d154f2552b9546a5509551e544e79535554c2d50e3449e9522e54779518f544f94f3d44281504b53fd94e1243d394ef553a6d4e3e537894c2d434b94ccd531ad4ad942ebd4b4a52b954a7d5285548ba4253548e2521dd474141e9d473951b29465b517a944f14144d449f510b541c7400014000500014000500014000400015270541f910654 (unpackNodes 4 3358 5 15 64 637 985524 0x77b700a3e102f205326b531cb2ea46275459bcf5946540a2010a201772506fc6f76f1076d700a04102c205274b5264b2e24626e052e1462e0e65220b4ad4a9a13592a149997592234515eb5142b2d5e6262a52d4462d38650d6b4994a09641095e1740b06caef73850733b0091410202095fb58e6f42be262bcc64ea0b44cca00161000014ddf04762f644355cff42f28b2e40b15946107055a795532f4 (unpackNodes 4 3751 6 16 64 1568 1784334 0xde98f3b5840ed5d0819d8e0662381928e063233b4940ed2103b4640de48f81798e05c63851b92058a33b3340ddfcf3b2f40ddecf81488e04fa384e59204a633b1540dd8cf3b0f40dd74f84b69203e635c1d65705591625185890628882c935ca03bd040ef413ae340dcccf4d3b55261d428732ca1bcb161118499054d1d5525a1403b1040ec013ab240dc08f3aa640ea7d003aa04000004ce45524c1415ef1857b8628352c9220a4cb55524094 (unpackNodes 19 18008 5 15 64 2979 3114901 0x5e007c81005c094d5494d149c3b594cd407c410056007c01005609c31594c1494bf494bd407ba1004e007b81004c09c1f594b1494ab494a9407b010044007ae107ae1949d4949b4949549493407a4107a2107a210036094854948149be559475407961002a0079410028094654946149bc5594554078410018007821001609ba95943b494334942b4076e100040076c1000009b7b5940949403493f74 (unpackNodes 19 18057 5 15 35 4860 4900247 0x9c0f594a14077e100100077c1000e09c0b5949d49499494994077a1000a0077a1000a09c01594934949149491407741000600774107721948b4948949487494854076e1076e1076e100000947f4947f49be7594794 ([])))))
private theorem niA8:Card 5 9 10400 3920 29640 47 225455231049506245:=by
 have hp:pageMix 5 9 10400 3920 29640 47 0 778090 nrg1=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev na3n:=Coverage 5 9 10400 3920 3920 3920 9 9 29640 47 225455231049506245
private theorem nk0T:na3n 655355 1646496 0 9:=
 agreeF (xs:=ticketRows 10395 47 48 0 0 8 0xf8f2633e4c8a0a8647e7fd7b01793693c2a183767f2ea551355430a85d3cbfbdd05af21fac2a1643feec252823463e0b054e3339e850a1d97d42c13ddd3e37a7c1ebfaf0bc4a0b67557b8f7a6a542f8e4b40) Kq
private theorem nk0U:na3n 1646496 2021561 0 9:=
 agreeF (xs:=ticketRows 10395 47 49 0 0 8 0x85db9e027e6c04e3db17109a183c971b309c78eaf60f4568af7e8213cece60c152aabca36f4279cea7a8183a0aea0fe84f38706500904ba50c4709e6de9d1fc5c5029925e144d5e5abee1e12b55f442899ee2a) Kq
private theorem nk0S:na3n 655355 2021561 0 9:=
 (nk0T.join nk0U)
private theorem nk0W:na3n 2021561 2312945 0 9:=
 agreeF (xs:=ticketRows 10395 47 49 0 0 8 0x8d25ebd073c584a4695e118bd84ff16940948b4cee2e6069946bec12912dc345562270012dc2521ccc489c128aa73d484a427c05119ad57eb67409482a4f21f69df2240e613100a3b436adc7efdcc4261f7697) Kq
private theorem nk0X:na3n 2312945 2496131 0 9:=
 agreeF (xs:=ticketRows 10395 47 49 0 0 4 0x9105a89c07508014c2d0520add4b58ea008a9506023e2e19758a1e11d264414726838252d6424a3fe80) Kq
private theorem nk0V:na3n 2021561 2496131 0 9:=
 (nk0W.join nk0X)
theorem nu4j:PlanB 5 9:=⟨10400,3920,29640,47,225455231049506245,niA8,(nk0S.join nk0V)⟩
-- end ordinary ord9_5
-- begin ordinary ord11_9
private def nq8U:List Node:=unpackNodes 1 0 6 16 64 1 1383702 0x2b3d30a564b8a890b7e378d4fcd7504f5a037a4b2d6e80a5c099a2ed5fba23e0260e1cd65990906948a7382c1b012e1b202e1307b33b95d302a316dc298676f01ff01d37fb417888b5f9868bcec4a00a4e1abc95a97244b5c8ca1721ff5c834571f9e5c799971d295c6fa17198c580458019575c5c39600fa005ad17148058037001333584ac57114e5c3f9d70e7e5c344970ba35c28c5708be5c0c45700005c0001700005c000172bd75c9f615 (unpackNodes 1 914 7 17 64 1735 2200253 0x57002fafc2dfade05e56f4af56f22fafa55faf99df56e42f56e12fada8deaf745f56d02f56ccafaf56dfaf465f56b82f56b3afad4adeaf0e5f569aaf56952faee15faec85f549f2e566eafae905fae6fdf5646af563dafae275fac295e5609af55fdafad9edfad675f55b8af55a8aface65f8109c727f7964157a412298a55342f0006806ad13b3d7ea22b61986a7e3b120c0a54adaf00040052c0ae15938c681b3a276f9640732467a23a00000051ffae155b8c3c73a22a9a186881bb (unpackNodes 47 44539 6 16 26 5365 5601205 0x2d80b10401040ffc1b5f3c6d7af103f6040fcc1b225c2d74b103e8040f981b5bec6d6d7103d90400840b59fc6d64f103c8040f101b579c6d5b310000000ec01b54ec6d4ff1 ([])))
private theorem nis1:Card 9 11 10280 3920 43947 83 380034109090340260:=by
 have hp:pageMix 9 11 10280 3920 43947 83 0 1383240 nq8U=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange31:=Coverage 9 11 10280 3920 3920 3920 11 11 43947 83 380034109090340260
private theorem nj5q:pageRange31 1179639 2499833 0 11:=
 agreeF (xs:=ticketRows 10271 83 49 0 0 8 0x9fff0aec9a998124c49f13be83e74c668024939c0a702b780d3f0c0551d4864cdee6d4fa6dc0aa2408d977fc85e823c01741b01b290f7a04c0ab02e7c32f2478a70c58dac070ea0b5c4588bcb7b0dc0e97b265) Kq
private theorem nj5r:pageRange31 2499833 3007800 0 11:=
 agreeF (xs:=ticketRows 10271 83 49 0 0 8 0xac8c8ef9230780e5bca6f563066ea2f7f01cb40796a6c37a8a450003d60f49d41fcee488a0807ab3f13a6d1274c2a0300f54bf254a3fc6599baf01ea55b8a8e2f3d15f0500494271950df504339abc09273995) Kq
private theorem nj5p:pageRange31 1179639 3007800 0 11:=
 (nj5q.join nj5r)
private theorem nj5t:pageRange31 3007800 3415596 0 11:=
 agreeF (xs:=ticketRows 10271 83 49 0 0 8 0xb6915cc9c998809683c576aad0594dd1d012cd64ead0423dc2a7a802994a24596bd4b7357800531d399b1ad98493f5400c6225d560db54ba9f55018c14c5abcea365931f40317c9a156ecb0ba29c10062ebc3d) Kq
private theorem nj5u:pageRange31 3415596 3565901 0 11:=
 agreeF (xs:=ticketRows 10271 83 49 0 1 3 0xdd29e86e6d8f804b6694c5c7eda10c6e3404b59c355be694c20411c04b4dd30) Kq
private theorem nj5s:pageRange31 3007800 3565901 0 11:=
 (nj5t.join nj5u)
theorem nu3e:PlanB 9 11:=⟨10280,3920,43947,83,380034109090340260,nis1,(nj5p.join nj5s)⟩
-- end ordinary ord11_9
-- begin ordinary ext_10_28
private def nq69:List Node:=unpackNodes 1 0 8 18 64 1 4244125 0x2125a9522688998e277042cf12d07434a54d3dc5f330bb00a8401eb06bc47665bcbf6c4b2ebd929185f71167f4916c4a9758402585762256a666f0a4964a3d539c44e52244e372580209005de2ef0d5ca6f23c3d31511cbc0fe6090fb1a961e4912c74034a006180070654a1b8b92c69004a194ed2801530018569285ead4b165cd28556f4a0047400514e4a134b928010000123c52845974b10171283ccb4b0e12d2c33194a0bce52c2a114a097f92c20e44a072892c023a4a000012c00004a000012c00004a229bd2c859349 (unpackNodes 1 924 9 19 64 5440 6792359 0x45688968bb612e8b38d2d4560296455e2968b2a52d8b2252d45caa9745520968b10d2d8b0732d454629645436968b6852e8ae652d4534e9645318968acc92d8b3432e451fa96451b8968a9e12d8a8c12d45050964575c978a6372d8a4c92d44e349644dce968a8dd2e89fa92d44b789644aee9689b612d8a0352e447d4964471a968931d2d66df6e221a8a4a335e071105c224441da960000a005546cbc32c027021f644b550b0bc104542443bd09600000004332695111f226549d8bc20cf649332f87253d10bb4316e96108642531f9e70216b24b539aebc0ff9624 (unpackNodes 151 143151 8 18 26 16925 17566822 0x234b0980037c0000d9008c3465e30bb97011cc0400b7008c22e5e30719700260000090008cfc262301e97001b0000064008bf7e5e337298000e8000031008bdda5e2f4e97000000003aa018bbea5e2ecc97 ([])))
private theorem nih6:Card 28 10 30000 13601 79585 263 54121230020225052230:=by
 have hp:pageMix 28 10 30000 13601 79585 263 0 4243665 nq69=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange37:=Coverage 28 10 30000 13601 13601 13601 10 10 79585 263 54121230020225052230
private theorem njB1:pageRange37 3669988 5444117 0 10:=
 agreeF (xs:=ticketRows 29972 263 56 0 0 8 0xb8e994c58f78720074c4852d4c39e81fed95c05507475ae41f7c0f3851c0252e8822a97cc0a10d17b80948f98fa6b5790128849903f1944568ae82c116118540fc3a1889f30af8b0481f506103c7ea63565cdafd097818bcb001) Kq
private theorem njB2:pageRange37 5444117 6364856 0 10:=
 agreeF (xs:=ticketRows 29972 263 56 0 0 4 0xce0f367b73270e009847adf25d35f859b43a8005e42ccc3c3f6b3f08cd400169e7d6f30887c171733001d5afb3) Kq
private theorem njB0:pageRange37 3669988 6364856 0 10:=
 (njB1.join njB2)
private theorem njB3:pageRange37 6364856 6775211 0 10:=
 agreeF (xs:=ticketRows 29972 263 56 0 2 4 0xb5dfc97640ef64c006761aa358754d04ba6d180066859e34facc269073d1c00651b50346f70526b7d6180063b101) Kq
theorem nu1Y:PlanB 28 10:=⟨30000,13601,79585,263,54121230020225052230,nih6,(njB0.join njB3)⟩
-- end ordinary ext_10_28
-- begin ordinary ord7_21
private def nq88:List Node:=unpackNodes 5 0 5 15 64 1 708552 0x227e166eed44207a2f98216a1849137d592206a15b30c3fc673f4275de8d94bb8965395382c3a307398a75510d175c06e6f3671921a721814b92e2664a02d183e15ec936db18414cd2a50762138138a1486b2243072312721f0720c871d0661e8471d4e71c14718a6619ac718667171c71408614947133e711e47108670df060de070c7a70b10708e660856704c87000070000600007000072bf87245a5 (unpackNodes 5 3921 6 16 64 941 1138711 0x126e539f0baa7c1ea49b44d17f929efeaa7beea49ad4d17dd29ef1aa8a82b45f149269139ee0aa7b6aa45e749266d39eccaa7b12a49914d176d29eb4aa7aaea49834d17352a24aae7a2ea45bf4925b939e72aa7992a45aa49256539e43aa78c6a49414d163129e07aa8682b456e49245939db9aa7662a45404923913932da98259e16db1ca6fcd03a704e49124e91649638c15dc1d343d9000000e77d3364b48170c2477660514c722e53121dd9 (unpackNodes 23 21853 5 15 18 2919 2956162 0xb9b7900100077a1b2438b23d80008007741b2358b22f8076e100000b2258b21f80766107641b2138b20b8 ([])))
private theorem nit3:Card 21 7 6485 3028 22800 60 65066982574974092:=by
 have hp:pageMix 21 7 6485 3028 22800 60 0 708088 nq88=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange41:=Coverage 21 7 6485 3028 3028 3028 7 7 22800 60 65066982574974092
private theorem nj68:pageRange41 2752491 3760171 0 7:=
 agreeF (xs:=ticketRows 6464 60 47 0 0 8 0x99572958c426061cb0154b0749f82cda030de048a4b9c38cd22e81c6b44351f241b834bb80e33c3f58c5571c7e73a0798f2e84493e059807503cc05812180cce6e67d0205c8c7105235819783c112c4c5f) Kq
private theorem nj69:pageRange41 3760171 4781112 0 7:=
 agreeF (xs:=ticketRows 6464 60 47 0 0 8 0xb48d70b021b603e47a1bd87b8f3d957401f1bd422b650b02a06901189ebb35419a127393008c2fce3a6bb30c654e4052081f6519e04cdfbc3028fc49067fab31d081c0167a412d393465e539700b3b4060) Kq
private theorem nj67:pageRange41 2752491 4781112 0 7:=
 (nj68.join nj69)
private theorem nj7a:pageRange41 4781112 4992261 0 7:=
 agreeF (xs:=[⟨6815,72,4992260,102288490686187,0⟩]) Kq
theorem nu3r:PlanB 21 7:=⟨6485,3028,22800,60,65066982574974092,nit3,(nj67.join nj7a)⟩
-- end ordinary ord7_21
end Aster71.Bevel
end
section
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
end
section
end
section
namespace Peak7114Low
open Aster71.Tests Aster71.Swell Aster71.Bevel
/-- Possible degree and index pairs after the ordinary interpolation tests. -/
def Outstanding(b u:ℕ):Prop:=
 (u=5∧b=15) ∨
 (u=6∧2≤b∧b≤17) ∨
 (u=7∧9≤b∧b≤18)
theorem ordinary_split{b u:ℕ}(hc:core b u)(hex:¬ (b=8∧u=7)):
  FlexiblePlanB b u∨Outstanding b u:=by
 have hl:=(bounds hc).2.2.1
 have hr:=(bounds hc).2.2.2.1
 unfold core narrow at hc
 interval_cases u
 · have h₁:15≤b:=by omega
   have h₂:b≤20:=by omega
   interval_cases b
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inl nu3h
   · exact Or.inl (flexible_of_planB nu3i)
   · exact Or.inl (flexible_of_planB nu3j)
   · exact Or.inl (flexible_of_planB nu3k)
   · exact Or.inl (flexible_of_planB nu2B)
 · have h₁:2≤b:=by omega
   have h₂:b≤22:=by omega
   interval_cases b
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inl (flexible_of_planB nu3l)
   · exact Or.inl (flexible_of_planB nu3m)
   · exact Or.inl (flexible_of_planB nu3n)
   · exact Or.inl (flexible_of_planB nu3o)
   · exact Or.inl (flexible_of_planB nu2C)
 · have h₁:3≤b:=by omega
   have h₂:b≤24:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu3v)
   · exact Or.inl nu3w
   · exact Or.inl nu3x
   · exact Or.inl nu3y
   · exact Or.inl nu3z
   · exact(hex ⟨rfl,rfl⟩).elim
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inr (by unfold Outstanding;decide+kernel)
   · exact Or.inl (flexible_of_planB nu3p)
   · exact Or.inl nu3q
   · exact Or.inl (flexible_of_planB nu3r)
   · exact Or.inl (flexible_of_planB nu3s)
   · exact Or.inl (flexible_of_planB nu3t)
   · exact Or.inl (flexible_of_planB nu3u)
 · have h₁:3≤b:=by omega
   have h₂:b≤27:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu3R)
   · exact Or.inl (flexible_of_planB nu3S)
   · exact Or.inl (flexible_of_planB nu3T)
   · exact Or.inl (flexible_of_planB nu3U)
   · exact Or.inl nu3V
   · exact Or.inl (flexible_of_planB nu3W)
   · exact Or.inl nu3X
   · exact Or.inl (flexible_of_planB nu3A)
   · exact Or.inl (flexible_of_planB nu3B)
   · exact Or.inl nu3C
   · exact Or.inl nu3D
   · exact Or.inl nu3E
   · exact Or.inl nu3F
   · exact Or.inl nu3G
   · exact Or.inl (flexible_of_planB nu3H)
   · exact Or.inl nu3I
   · exact Or.inl (flexible_of_planB nu3J)
   · exact Or.inl (flexible_of_planB nu3K)
   · exact Or.inl nu3L
   · exact Or.inl nu3M
   · exact Or.inl (flexible_of_planB nu3N)
   · exact Or.inl (flexible_of_planB nu3O)
   · exact Or.inl (flexible_of_planB nu3P)
   · exact Or.inl (flexible_of_planB nu3Q)
   · exact Or.inl (flexible_of_planB nu2D)
 · have h₁:3≤b:=by omega
   have h₂:b≤29:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu4h)
   · exact Or.inl (flexible_of_planB nu4i)
   · exact Or.inl (flexible_of_planB nu4j)
   · exact Or.inl (flexible_of_planB nu4k)
   · exact Or.inl (flexible_of_planB nu4l)
   · exact Or.inl (flexible_of_planB nu4m)
   · exact Or.inl (flexible_of_planB nu4n)
   · exact Or.inl (flexible_of_planB nu3Y)
   · exact Or.inl (flexible_of_planB nu3Z)
   · exact Or.inl (flexible_of_planB nu30)
   · exact Or.inl (flexible_of_planB nu31)
   · exact Or.inl (flexible_of_planB nu32)
   · exact Or.inl nu33
   · exact Or.inl (flexible_of_planB nu34)
   · exact Or.inl (flexible_of_planB nu35)
   · exact Or.inl (flexible_of_planB nu36)
   · exact Or.inl nu37
   · exact Or.inl nu38
   · exact Or.inl nu39
   · exact Or.inl (flexible_of_planB nu4a)
   · exact Or.inl (flexible_of_planB nu4b)
   · exact Or.inl (flexible_of_planB nu4c)
   · exact Or.inl (flexible_of_planB nu4d)
   · exact Or.inl (flexible_of_planB nu4e)
   · exact Or.inl (flexible_of_planB nu4f)
   · exact Or.inl (flexible_of_planB nu4g)
   · exact Or.inl (flexible_of_planB nu2E)
 · have h₁:4≤b:=by omega
   have h₂:b≤35:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu2X)
   · exact Or.inl (flexible_of_planB nu2Y)
   · exact Or.inl (flexible_of_planB nu2Z)
   · exact Or.inl (flexible_of_planB nu20)
   · exact Or.inl (flexible_of_planB nu21)
   · exact Or.inl (flexible_of_planB nu22)
   · exact Or.inl (flexible_of_planB nu2G)
   · exact Or.inl (flexible_of_planB nu2H)
   · exact Or.inl (flexible_of_planB nu2I)
   · exact Or.inl (flexible_of_planB nu2J)
   · exact Or.inl (flexible_of_planB nu2K)
   · exact Or.inl (flexible_of_planB nu2L)
   · exact Or.inl (flexible_of_planB nu2M)
   · exact Or.inl (flexible_of_planB nu2N)
   · exact Or.inl (flexible_of_planB nu2O)
   · exact Or.inl (flexible_of_planB nu2P)
   · exact Or.inl (flexible_of_planB nu2Q)
   · exact Or.inl nu2R
   · exact Or.inl nu2S
   · exact Or.inl nu2T
   · exact Or.inl (flexible_of_planB nu2U)
   · exact Or.inl (flexible_of_planB nu2V)
   · exact Or.inl (flexible_of_planB nu2W)
   · exact Or.inl (flexible_of_planB nu1X)
   · exact Or.inl (flexible_of_planB nu1Y)
   · exact Or.inl (flexible_of_planB nu1Z)
   · exact Or.inl (flexible_of_planB nu10)
   · exact Or.inl (flexible_of_planB nu11)
   · exact Or.inl (flexible_of_planB nu12)
   · exact Or.inl (flexible_of_planB nu13)
   · exact Or.inl (flexible_of_planB nu14)
   · exact Or.inl (flexible_of_planB nu15)
 · have h₁:4≤b:=by omega
   have h₂:b≤31:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu2j)
   · exact Or.inl (flexible_of_planB nu2k)
   · exact Or.inl (flexible_of_planB nu2l)
   · exact Or.inl (flexible_of_planB nu3c)
   · exact Or.inl (flexible_of_planB nu3d)
   · exact Or.inl (flexible_of_planB nu3e)
   · exact Or.inl (flexible_of_planB nu23)
   · exact Or.inl (flexible_of_planB nu24)
   · exact Or.inl (flexible_of_planB nu25)
   · exact Or.inl (flexible_of_planB nu26)
   · exact Or.inl (flexible_of_planB nu27)
   · exact Or.inl (flexible_of_planB nu16)
   · exact Or.inl (flexible_of_planB nu17)
   · exact Or.inl (flexible_of_planB nu18)
   · exact Or.inl (flexible_of_planB nu28)
   · exact Or.inl (flexible_of_planB nu29)
   · exact Or.inl (flexible_of_planB nu3a)
   · exact Or.inl (flexible_of_planB nu3b)
   · exact Or.inl (flexible_of_planB nu19)
   · exact Or.inl (flexible_of_planB nu2a)
   · exact Or.inl (flexible_of_planB nu2b)
   · exact Or.inl (flexible_of_planB nu2c)
   · exact Or.inl (flexible_of_planB nu2d)
   · exact Or.inl (flexible_of_planB nu2e)
   · exact Or.inl (flexible_of_planB nu2f)
   · exact Or.inl (flexible_of_planB nu2g)
   · exact Or.inl (flexible_of_planB nu2h)
   · exact Or.inl (flexible_of_planB nu2i)
 · have h₁:12≤b:=by omega
   have h₂:b≤26:=by omega
   interval_cases b
   · exact Or.inl (flexible_of_planB nu2m)
   · exact Or.inl (flexible_of_planB nu2n)
   · exact Or.inl (flexible_of_planB nu3f)
   · exact Or.inl (flexible_of_planB nu3g)
   · exact Or.inl (flexible_of_planB nu2o)
   · exact Or.inl (flexible_of_planB nu2p)
   · exact Or.inl (flexible_of_planB nu2q)
   · exact Or.inl (flexible_of_planB nu2r)
   · exact Or.inl (flexible_of_planB nu2s)
   · exact Or.inl (flexible_of_planB nu2t)
   · exact Or.inl (flexible_of_planB nu2u)
   · exact Or.inl (flexible_of_planB nu2v)
   · exact Or.inl (flexible_of_planB nu2w)
   · exact Or.inl (flexible_of_planB nu2x)
   · exact Or.inl (flexible_of_planB nu2y)
end Peak7114Low
end
end
end

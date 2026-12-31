import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
set_option Elab.async false
set_option linter.all false
private def _x0(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x213e0c329ee2485281048bd816e2072719034470568333618074b20c9070e29a9cda82007105cf3c7093c3d515720114105022a65e1c12bc8587c70085f375f72081d188b2370140c80
private def _h1:=0x372652489c620472cd570b4d2d2dc9c92d0666c600e9641921c32bf9f42488004669ea6ca022787aa2ae80680120454cbc7045790b0f9c0f85a6a4c704fa39ae9808aeedfc6189e8cd82060012b286ba9814547910a4202
private def _h2:=0x78792c518787a49451cf11e1621e1d311421296f55604e7881d9822009e1cb414123420882d334580
private def _h3:=0xecefd8607149bb85c9811166be0601156c0e01c0619287b1708c26cb451200199b198bf80353ee99b1c035971b7e6800ba41a1b8200313a894a7012808127f5f0a070463d0b101c0125a93f928084e0ed2f5c1
private def _h4:=0xfe96ed4c8808b4a5beb5204397838e54807b1866dc1c01325360fa090fb57329cd5240809c29adfc90b3e20f5846241348206a5af4b6c20172ede84588015454b9bd12488cde192f349019757e215c0
private def _h5:=0xfe96ed4c880840dd613960423197bfaf805d8c336e1c09929b07d080ddab994e6aa40404e14d6fe9099f107ac232411a420552d7a5b62013976f422c800abc1b4c09e4838e8a195f09019757e215c0
private def _h6:=0xc0f89bce481faa584e61c121c4cd10700af0b12d8203242e9a7804900497dceac92421da5bfa028905e0411833f98d080441ac84ba200c8ed30f288214f7166a52006b7c94b17010c5b30cdc0
private def _h7:=0x9211cd5116e92094166758e50bced4894280b4f405e198c01dfdd850c5c3869d804949ee5047406d65801422c566048011147c2506b29d10085fb0950848082f760d402488b500
private def _h8:=0xcf832251c552ab6d86d56ac92615420814b3e0a5008bd6d1423633390604a30e32981a0c7dc46044fdb42e9c16005761691401de7e8c60a56d6829822224ec5007473b141
private def _ha:=0xedb342b7748b4199b1803a590648700fbdc9e39c25a605e99c8016d278ff9c22787aa2ae80680120454cbc7045790b0f9c0f85a6a4c70b25f52d981
private def _hc:=0x154d38282a065b45db40580e7df84bd9c25f2cc1d60845cc857ea012e021807a801b2ec5e63602101c886e30904c0c80cfa384b07108ed6540dc0
private def _he:=0x803600880810054071000801
private def _hf:=0x205b241b4815b365878020428b4cc7d8804d9b2c195c21756cf500811f1b3eccb200b0fdf5168807f3f76ab02014010b3a214601c012028f8070529fca5496008c1ab4c070053416f50201
private def _hg:=0x248f8d04c09013eb9b844902809668e43300908923e341302422db4ea22700a189d5f79bb3e4160cdc3500801f5ca69380241485fa9e12cfa185600c14561cb6100900bc43e2e20240b541b8f480904a9fa8eeb90280
private def _hh:=0xccf1fe7e71d25f73ab260d25d00c4e7021c4cd11851f6e8c7b7052b1311dea041e105833f98d1c041ac84ba702bc2c4b61c0323b4c3ca80bfd459e20202ac9ff4ffe80c5733325b2e402ba4d839703348afc95c089f4639e3800e4c80
private def _hi:=0x4ad987d74ae0b176eafa1cc6782c163f06cd2c840b15591591c2c62ac6ef973231ee8a04c553ce03902803fedd0ab6980b08790c40f7cfc2c09685dcb1e524b0063a4a4f2313bb06af4e04048d6e1d3f5502c017fc3c6c94a0b036f87c62a992ec144b2c21494b90c0338de316e5a283
private def _hj:=0xd3a23945230b40500f763131874b3fc4004afa9c18015c1ab560843c3bf11c0700920b605d8a105980c95bb5c6045041accd94501afa22140450b410605167bc541
private def _hk:=0x26dc87c6005447ff21c5216a9f98700a6ad151822e85a67470ac8368542a8b3df0610db556ee1c028136190705c50e58f1c1b410984ce8d1802a53dc50484d1c35dc03cb2cc8602699740981
private def _hl:=0x1030ed528090127de1682602831030ed528090858c7072f00286ea3d2161d804536bac40200531f062400900561e42802002ea999c861da1962c01012fe4602b0090077a061f802407bf712b6809046f9cbc0b20280
private def _hm:=0x2d309051c6daddd986cceb1c51464a5101f0cc3146e084fd81180fab460608f2514240048a3e11401594e8500efeec14010bf6126095647611821dc3b0560c491a69411120255602c5ffd940
private def _hr:=0x70a4f631c12b432c40c8005c305e5b2004b18d2c278086b5e6c89e24011f681f6ed900e149ec6002405099fa7da29008c305016f24013c4300e1daa449200118b8ff27c907c13dbcedc1
private def _hs:=0x6e1b937f0028614a06e27800a19b86e4dfdc2b143e75c009079878101fe0344c7c073400a0b0008016287cbd600a068d408abc0240
private def _ht:=0x13d2e4ad813c3e3c508d2d16518664f17cf601696ed9407cb60a66098082b87c156005a5ae1180
private def _hu:=0x224c8f0185787a480618dca8f781c6a7529e508adff90181267c5c0600c5a69981c15db258060d004315a8ed4f7054ea53d41
private def _hv:=0x73112754715a1e829c1c63024c9d6581a34c4f158229a1506c7047dae8db9c02a4cef8df80525bf5ba1c337820e50038f21c017752c4870632bae5580
private def _hw:=0xaaaa2001c011264780717c3d2401866e547bc071853a94f18256ffc8060533e2e018062d34cc0706ed92c01838010ebf92d3d81
private def _hx:=0xd4fbf118b1f3a4eb271c63e8905a435cc660c522839b1c020029173c1d801f580400e6de6a980
private def _hy:=0x719bd62ba0618790594f80d62f02549c221f2b626097442c7f9c1e99ce08070090f974cbe00476b2a06705669febc620110120114da0641c4
private def _hz:=0x2a7000500818acf15fe02062a700056122c37f401c22b10b8dd28008e480c01c22f396775c80460080676a580070b6e5fff5dc023821acdc80459a97f35e00
private def _hA:=0x86e83818049d6b0e071486e8381803165eaa0702c4702818512fc947604cc9900182166e12e77016ce4f981c460100ddbdb818076a71e0600be08f4181
private def _hB:=0xfb10e304047238fa6310a4c64980e31c235084d395318020007cb231401914ae502e9cf10027dfcf86110a4bb0980
private def _hC:=0x1c639254513eff08600ccce9f9891914ae502e9cf1023830785009048294241bf8626048001f2c8c501d0a0914012eaaec60663903940
open ProximityPrize.SubmissionBinaryLower.ZCert76 ProximityPrize.SubmissionBinaryLower.ZCert76.ZTree
private def zc0:=L 0x4078f8e51a4174f14c02a809f23944a9a0292e2da2d70625abac980223b29f8880f8b73a03a200fa5dc27f18085bedbe9a0a4124863044ee45af1a01c50f245c70263aceaf6e062bff04d7701eb811241c0
private def zc1:=L 0x637a855175427994039d2fa06306a8561180e13c4400d5095a181134e54c6008001f2c8c5006452b940ba73c404a00ec91821aa12b4600d5095a181
private def zc2:=L _h0
private def zc3:=L 0x166afff642a28119c6b7fb765a30e5db66d81a4112698e24a49005f711f0646282182db34a8aaa012059d1f205e80b30a1859a35a1905b8c1d3256d12149023cefb5e6aa401befbc960cea086995fba61582c05455e151064a04db584c788a43
private def zc4:=L 0x8b703b511f28220bbb726a825711ba3d24a41f3078d68c8004ebc3b204228026df241b5a9086897715fb4cac0615e18d298fa0b5579e2d27fa8135fa306b8be9ff17241762966010e901663355c6ffa824ccaacf2599011b5d9b77afe82
private def zc5:=L 0x6ac2da3f7110afedbd9c14ad7deba708f4fcdca9c25e01d356055fca094015e86cc870c436351ef6003579275a701d3142ab1c01533cd3c3803ad598b49c117620727daad9817e1e2bc6018778e84dc26acc57f60ad6c53fd80
private def zc6:=L _h1
private def zc7:=L (_x0 _h1 138 0x3)
private def zc8:=L 0x107fa7850a2412df06512f09148f7bbbd060135fb7bb07035c9e2030203897bb3624c9018968e3c062402e31cd51b890641cdc3bcc241e590305efdd1ce42014d695d2a0800ead44c3246411ae38bba48016ccfc44b1241
private def zc9:=L 0x1ac2755a350a08603c6e55c43a3f43c3e3906197c6a94200ae21aebee090eab4fcdc9a4a80491bd198ff4a09d7e37f5fd22811dd8305813b440442414154f40908900c7db463face821cd81d824690fa4a2659ba00
private def zc10:=L 0x16bb48d88208368e204a0891d1b7557ad201a33734787034e0adb14203b9ad6a23889014c7a1e143a4125ec8242609023d2f236db241244205d3ecd8a62014f5b2060c800f2c945cfb242917b0ce2714e8c46d25c0
private def zc11:=L 0x48be1def208122f62b4e891c7f114a9d201492a66f87017b42a8d42034dd384b2de9009aaf5dec4a41198b4ccfda90100f1d216b241104204d1c272c62012392c7e4c8006cd5cfd8b2421d18ae38714e8c46d25c0
private def zc12:=L 0x2d767cb892081598413ff491ca62a4de12015fad9a58701eff4b5642037b8ad8b174900a2c34cdb0a419e2c0b6c48015001266c7241154205124d0c3e2012e84de03c8008e52ad567242917b0ce270c74622c8dc0
private def zc13:=L 0xd7e031a571b8a1f9fd1c5fffab20604428c61180424f3b9070c863dbcb6a0010d1c9dcd800837d6ab92002b63bb644800b213818920146c20498d29bb1c117db9c78700499bec172021406507d7004b17add4e02
private def zc14:=L 0x602377e1b891f79619b89e01256d52360800c2019b49024337be0c855d4a005173f843862804e29522ba8904836fe29b5c2818502046b4cd2578241123277f9f0903715c54c21e416e0333ebc8031d19e23af241
private def zc15:=L _h2
private def zc16:=L 0xc83f24e2201a9a5e47e480862dec8dfb242c33d5e7e7071d678d18031a8ae05080f76dbee4e20016b348240a904a2bb405882402157128e54904d3f0c11c9cb057c8044777db46200dcb92400a818501941f5c0
private def zc17:=L _h3
private def zc18:=L (_x0 _h3 42 0x3)
private def zc19:=L 0x23c54a734202142a836d8090a31d26531c1a822710600a787f490203c0719e9588004c95266922412453b5f104900707a3a8642412cb03046086d5ac201f11b8fe0702e2963f4f2023c12f17770e30b0cdadc0
private def zc20:=L 0x917ba0612087f4ba280881c446bc5b7201276599e8700cc3795fc2032d0dcb879a9004ca5b7189a41af4f1394e8008a5ad39612418c10470f28c922011327a6b64803a9a839c12021d18ae3870c74622c8dc0
private def zc21:=L 0x9d2010874624098080922f619c5c42a5ef850f805b03d7401c08c08dbe0080db208cc7902403acb0948c090519bc288c6a405edf320080904600814d731e900804d2280f2020027e6b2aa0f920ba36cdc1c0
private def zc22:=L 0xc83f24e22015472e40a080b1d079af42026680b4bc7058cf04818018b83908080db4af4fb2200b4cc9b2108044502c31642401098a8ae209046980c1e3e24e6070639376701c06e34a199c818501941f5c0
private def zc24:=L 0x99f710355bd6eb6cc9107f4b71f37247446bc295280676599e81c0cc3795fc080c538985b941e82235fbe7b25902296b4e584241230205c3ca32482014c9e9ad90800ea6a0da7ca41a06200cbabed47e03
private def zc25:=L 0x837bcae1c112691f847088507a729c21720832604568951405639cd060c65a57169c0276a7b9a701bd728f98026a43ac6700e78fddd1c15c104c6b9371811f060d8600604c6e79c25b7c0250c6d9e9d40
private def zc26:=L 0x383fda9ce810975154fb201d8aece7c70046331b8ea243c65afe5346901d791ee289e42be3ce2ee56904c08819b4d8148c805a56853a9a004d10774cc89084c607a63e059170313892900cbabf10a200
private def zc27:=L _h4
private def zc28:=L (_x2 _h4 92 0xf 42 0x1)
private def zc29:=L (_x2 _h0 259 0x109f0618bdf6945e81041630427b53b31dfaa0e46ba57a90a8b453d62e545e8d86e0ff0e10cc842fb442b03e2d8bde1 6 0x2934aa1d5c48e205)
private def zc30:=L 0x739630cbdf6dba6204245eca1ca81d38c81a21c1b4199b0603a5906481c3e831169e4800c9fd55b7a01be1e946c4802787aa2ae201281060454cbc1c15790b0f87010be6ebee202503214e8c46d25c0
private def zc31:=L 0x596133c2b891cc86030bca017360674c702561080622037780cd7f92900fb188222ee42654ba40dde9046688152b194a1c804e062c57ba002ae7fbc91e90bc6a8b45dc525c28f04ca90058b3577d200
private def zc32:=L 0x20bc30c5efb614ba04122f6ce3081c9c640d11c15a0ccd8601d2c83241c37418850b680064febda72015f0f43f268013c3d515720114105022a65e1c12bc8587c70085f375f720250321474622c8dc0
private def zc33:=L 0x1fd8a643120942bd22d9c2908bae55ed2a01ea214986004bda21c42002bd36582180d8c8801dc43a9c7d900afe4f569aa40cd8e41abc804d041a7cec238705c756cb71c07f7053da2804af4d9608600
private def zc34:=L _h5
private def zc35:=L (_x2 _h5 92 0xf 42 0x1)
private def zc36:=L 0x89434e59c0b4199b0603a5906481c3c4d4b75f480187f44e432029e1ea8ab8804a041811532f07055e42c3e1c03bf18d59a8045a024819c0187045437138dc538122005a94af133815946345a5a02
private def zc37:=L 0x1663787f1812f49a971dc14ecb33d0701986f2bf82034a15028532900ab7ae23d5242452d69cb0890446081387946490804993d35b22001be70a4617909e8cfdc19c4368c4f13409044748fac3a00
private def zc38:=L 0x2809e8e1818012f1860845027251c2a0e22c50659fe100257d4e060ea84b9898011232a9c7004490441801432c6de70064addae1c1281045666ca181d7d1105029de72d18212541a50c6d9e9d40
private def zc39:=L _h6
private def zc40:=L (_x0 _h6 84 0x3c00000000001)
private def zc41:=L 0x13a40c81d1890260808e8c571d845a328ba9707607ae818011811b7c080f641198f2200759612918805c744f90ba00bdbe64010804c0419ae63d20705a4501e41c05024af049822e8db37180
private def zc42:=L 0x40e86ebd722d7669d88a079c640d107045a0ccd81c01d2c8324080c660bc25c6240bfeba035b8084f0f5455c24150104408a9978201af2161f070217cdd7dc2023a31254f714e8c46d25c0
private def zc44:=L 0x82f0cba00731e61074624099c15a0ccd8601d2c83241c354aa4e11b800c3fa1ef2a01442f60cc58013c3d515720114105022a65e1c12bc8587c7008373592fa028ba91a56145177fa05c0
private def zc45:=L (_x2 _h0 259 0x465bd8841630427b53b31dfaa0e46ba57a90a8b453d62e545c011f9d0f0e042c132724425dfcf0edde1 65 0x7)
private def zc46:=L 0x20dabab9812cd36e2608f96dd6d82384f29504d2b2900d1f0e850d13c8fb1805ff821d60055a882d801579c3460233cd96981e005e3d939414b892c500ea774fd82248f7450c6d9e9d40
private def zc47:=L 0x6da9c50e681cea961399c18713344602bc2c4b61c397f66a08e80125f73ab26027696fe80a804784160cfe63470506b212e9c0323b4c3ca80857e0ca95c41b7635e8a80456b29651c0
private def zc48:=L _h7
private def zc49:=L (_x0 (_x0 (_x0 (_xR _h7 4 514 0x2200000031) 445 0x31) 245 0x2200000005c000000073) 4 0x3484ad8aed9426c2be5)
private def zc50:=L _h8
private def zc51:=L 0x2b453ea609dfb98a9812cd36e2614e137a54134aca40347c3a1432ccdc9060252a6f0d801aab4d260633cd96981e005e3d939414b892c500ea76ffd8140100ffdaed43
private def zc53:=L 0x15c6469871c414afc81c6148fb840718c744904aa397786047621b101c11ccdb468704e66d7461c1c0035994614027e9334602820888d821c60e62c70cc74480181
private def zc54:=L 0x219bf3efa81cc98e2412e0dd9a192511aa03368a203dabb56de280461c5fff54a4157039f99880180158a1f3ae70165ee68f1c52e5ead896801931c4825a01
private def zc55:=L _ha
private def zc56:=L (_x0 _ha 38 0x3)
private def zc58:=L _hc
private def zc59:=L 0xdf0bb9d571951d12b09c58b12c660bcaf1a0054744a377084f0f5455e015004408a9979c1af2161f6005a0ccd9801d2c8324703d360d0d1c1
private def zc60:=L 0x39a5caa01c61cd2e0f608b967fc01c3239203007038954ee01c01cd2e0f00804483485e02008010089e32001c23b72eb8f700e6974601c3
private def zc61:=L 0x24b3dbd5081d65ee68f020b16287cbd6806c50faebdc02ce4b72e88005a45bd7a2028c9007280808c042b143e5eb70c58a1f2f5a00
private def zc63:=L 0x7d974350c4c1c11402033c353155fab94070cb7c50a8458ad41100628f85015653a400f0ccc0efeec400bc981941
private def zc64:=L 0x100c400
private def zc65:=L _he
private def zc66:=L (_x0 _he 29 0x6000000007)
private def zc67:=L (_x0 _he 28 0xc000000001)
private def zc68:=L 0x231286440106c19262172cff9435aeaeba600712a92982241a42f60040044f19050f9a5c7941
private def zc69:=L 0x170f854c7185a5ae2e1c687020a5a473a180870200484164f17cf606e1cee9981
private def zc70:=L 0x40d20084002004400
private def zc71:=L 0x1008400
private def zc72:=L 0x1004400
private def zc73:=L 0x1000400
private def zc74:=L 0x1010400
private def zc75:=L 0x27ef3d318137f84c2c7076e686498960005238413dc1
private def zc76:=L 0x8032b10880310150061004400
private def zc77:=L 0x8032b10840310150071004400
private def zc79:=L (_x0 _he 28 0xd)
private def zc80:=B3 2 0 zc33 zc56 (B7 0 zc55 zc14 zc24 (B7 1 zc73 zc72 zc29 zc45 zc9 zc20 zc12) zc4 (B2 42 0 (B2 41 0 (B7 1 zc71 zc64 zc30 zc2 zc42 zc11 zc10) (B7 1 zc64 zc74 zc31 zc39 zc26 zc34 zc27)) zc36) (B2 41 0 (B2 42 0 (B7 1 zc71 zc64 zc32 zc2 zc44 zc41 zc21) zc7) (B2 42 0 (B7 1 zc64 zc74 zc47 zc40 zc37 zc35 zc28) zc6)))
private def zc81:=B3 2 0 zc77 zc18 (B7 0 zc17 zc8 zc5 zc51 zc13 (B7 1 zc73 zc72 zc49 zc0 zc46 zc38 zc25) (B7 1 zc73 zc72 zc48 zc0 zc19 zc22 zc16))
private def zc82:=B2 30 0 zc70 zc15
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private abbrev T0(g:ℤ)(z:Site74)(d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCIk(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 16 d C->0<=T0 16 z d+C*z.mix):F456 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwT(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 256 d C->0<=T0 256 z d+C*z.mix):F457 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAfe(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=T0 256 z d):F458 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIl(z:Site74)(pay:∀ (d:Line53)(C E:ℤ),ule .e .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwU(z:Site74)(pay:∀ (d:Line53),ub6 .a 512 d->0<=T0 512 z d):F460 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwV(z:Site74)(pay:∀ (d:Line53),ub6 .f 64 d->0<=T0 64 z d):F461 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAff(z:Site74)(pay:∀ (d:Line53),ub6 .p 128 d->0<=T0 128 z d):F462 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAfg(z:Site74)(pay:∀ (d:Line53),ub6 .p 16 d->0<=T0 16 z d):F463 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIm(z:Site74)(pay:∀ (d:Line53),ub6 .even 128 d->0<=T0 128 z d):F464 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uATo(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 16 d C->0<=T0 16 z d+C*z.mix):F465 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwW(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 256 d C->0<=T0 256 z d+C*z.mix):F466 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwX(z:Site74)(pay:∀ (d:Line53),ub6 .p 512 d->0<=T0 512 z d):F467 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIn(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):F468 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIo(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 512 d C->0<=T0 512 z d+C*z.mix):F469 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIp(z:Site74)(pay:∀ (d:Line53),ub6 .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F470 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIq(z:Site74)(pay:∀ (d:Line53),ub6 .even 64 d->0<=T0 64 z d):F471 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwY(z:Site74)(pay:∀ (d:Line53),ub6 .even 128 d->0<=T0 128 z d):F472 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAfh(z:Site74)(pay:∀ (d:Line53),ub6 .even 128 d->0<=T0 128 z d):F473 z:=by
 have h:=pay ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩
 dsimp only[F473,holds,coords,R473,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwZ(z:Site74)(pay:∀ (d:Line53),ub6 .f 32 d->0<=T0 32 z d):F474 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIr(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):F475 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIs(z:Site74)(pay:∀ (d:Line53),ub6 .p 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F476 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIt(z:Site74)(pay:∀ (d:Line53),ub6 .p 64 d->0<=T0 64 z d):F477 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIu(z:Site74)(pay:∀ (d:Line53),ub6 .p 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F478 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIv(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):F479 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIw(z:Site74)(pay:∀ (d:Line53),ub6 .a 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F480 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAfi(z:Site74)(pay:∀ (d:Line53),ub6 .a 32 d->0<=T0 32 z d):F481 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 dsimp only[F481,holds,coords,R481,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfj(z:Site74)(pay:∀ (d:Line53),ub6 .p 32 d->0<=T0 32 z d):F482 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIx(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F483 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIy(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=T0 128 z d):F484 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCIz(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 32 d C->0<=T0 32 z d+C*z.mix):F485 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI0(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):F486 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI1(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):F487 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI2(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 2048 d C->0<=T0 2048 z d+C*z.mix):F488 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI3(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .f 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23)(ha:z.x20=z.x8-z.x27):F489 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI4(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):F490 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI5(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 2048 d C->0<=T0 2048 z d+C*z.mix):F491 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI6(z:Site74)(pay:∀ (d:Line53),ub6 .a 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F492 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwa(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=T0 128 z d):F493 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI7(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .a 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23)(ha:z.x20=z.x8-z.x27):F494 z:=by
 have h:=pay ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136) (by decide) (by decide) (by decide) uDFV
 change 29520783076160+((-2031914)*z.cr+(173245150*z.db+((-172407270)*z.dt+(100209470*z.du+(200000000*z.joint+((-27117085)*z.x10+((-18801510)*z.x14+(54024700*z.x15+((-45975300)*z.x17+(27245696*z.x18+((-181270396)*z.x19+((-6807778)*z.x20+((-97394272)*z.x23+((-200000000)*z.x4+((-130760898)*z.x5+(200000000*z.x6+((-1821040)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI8(z:Site74)(pay:∀ (d:Line53),ub6 .even 1024 d->0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):F495 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwb(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 1024 d C->0<=T0 1024 z d+C*z.mix):F496 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCI9(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F497 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJA(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=T0 128 z d):F498 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAfk(z:Site74)(pay:∀ (d:Line53),ub6 .p 1024 d->0<=T0 1024 z d):F499 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwc(z:Site74)(pay:∀ (d:Line53),ub6 .f 512 d->0<=T0 512 z d):F500 z:=by
 have h:=pay ⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩ ⟨by decide,by decide,by decide,uDEM⟩
 dsimp only[F500,holds,coords,R500,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJB(z:Site74)(pay:∀ (d:Line53),ub6 .even 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):F501 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJC(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 16 d C->0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):F502 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJD(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F503 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwd(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 256 d C->0<=T0 256 z d+C*z.mix):F504 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJE(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F505 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJF(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=T0 256 z d):F506 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJG(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 32 d C->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):F507 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJH(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 32 d C->0<=T0 32 z d+C*z.mix):F508 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJI(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):F509 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uCJJ(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=T0 256 z d):F510 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5072j(z:Site74)(J:ℚ)(b:J+128<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:Line53)(C E:ℤ),ule .d .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5072 z:=by change (0:ℚ)<=0;exact le_rfl
theorem LF5072(z:Site74)(pay:∀ (d:Line53)(C E:ℤ),ule .d .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5072 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5185j(z:Site74)(J:ℚ)(b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:Line53)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5185 z:=by change (0:ℚ)<=0;exact le_rfl
theorem LF5185(z:Site74)(pay:∀ (d:Line53)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5185 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5058(z:Site74)(pay:∀ (d:Line53)(C E:ℤ),ule .z .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5058 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5057(z:Site74)(pay:∀ (d:Line53)(C E:ℤ),ule .z .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5057 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp486k1:Rules53 .p 512 ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩:=rC [L 0xe288624ae09d614e04b61f5e9a60092b81958238bd8be6008005b69b250118299940255016500d3524f181,L 0x420036d0083069a943802044209b8b61895b860002006b22a4900802104dc580201717b17c0080100080b6d364007010826e2d808c14cc007012a80b001c2,B3 2 0 (L 0x8032b10840310150031004400) (L _hr) (B7 0 (L (_x0 _hr 42 0x3)) (L 0x9209f45c102873fda3b09780506424f8d624022edabd81890d2098a22e93280225611e18e8a00d0039d5728281351d4f03bb8a0077d210055923ce4089006ab0cb7edde816078c8fb4800a8a64376f3281) (L 0x1d9f9f55920432108c81a810a837f97c20218b8260f707890e5e09c07889b71270f480711a8600c84a3004f9a1c632a40196d7342e9902dd314b72a0067620049d39c81a005cbb462378094069e9a5c3) (L 0x10af8cb4e6049631a584e81c62e0983dc1e2439782701e226dc49c3d854948ba800cf015c1d6001045556e86906dd314b72a0067620049d39c81a005cbb462378094069e9a5c3) (L 0x16432de9c893115db93e1c12a828fa848005a95ed692031fb33ee24d9009685100439634ea7c900dfaaf643e64022700ac5149004db0c0377b4668c800459cf70d2242f04f6f3b7038529e11d602) (L 0x15fc84c4869109a28b295c21bb21ac270713f4fb81c068f13de070eeb782011c07661451008005272def64e419f9519660801680801011944a0801447a6910a011436301196d18fdc3) (L 0x326a59d70e0441b5b86a2291d4e2e325dc12a40e5e8a8005a0a0116a03158c6d6a6e902618da368e004396351f9290488eb6447ca40134e300dc964d47a00115adbed5f90bc13dbcedc3)),L 0x21ed6d508e288624ae09d614e046460a665009540594361f5e9a60092b819582369eb516008005b69b25074d493d41,L 0x6a6e1a42721bae93519200803875d94804c5fda381c61b6e3b16929096decaaa1c120446a5da80044c2548aa00317f68e070e1dc94b7d2004644897e46901200830f83a401a23d2a082903af8802a1d0170e802a83e4a5b600,L 0x477fe324a24899f2239ca8045625a2dae041c17be1f7085384413e204b96747b74800e0bdf0f802411fc010851890047a0c0705f37db1800cc9b936a200273151938804cf09be7ba00,L 0x3d490a1ca80574252f6d604164d2c877049cc5464e20014e1104f880e1bee18db200148670e008900b269643802411fc010851890047a0c05934f17b1800cc9b936a200605b1e507055b78b7b9c0,L 0xf673296aa02596612d7716f71b5b59c650c1c5560515f944d1c0250575d470530b7db1ea03a1838aa00804e13043212001fc200878035b5c05ab2de9c700566bebd9a00] [B2 44 0 (L 0x3773190c0024065ca1d6008004673c8ed8028365ca1d60080ae0afe0100246f90e51117047cc285b00240109da9cc00904510d98a3446831dbb0ddcc00a079000c028b5114400907288d09380240) (L 0x92b88a81c72f2c9270721a43e6418037f82106051033a541c1bfe5be2604aa374fe1c130102247a2c180133d1d1600aa38a3a1c0),L 0x1a8454801c01041a82be00a0da8454801c275fc63a60091a24619f45c1f9850b60080213b53980201ad4471a5d1903288d0938024211d01f0c00905c800c0145a88a200902c72bc800201,L 0x1ac004004926c55851053aa761b5841230533508628c1c9801c5ec5f6089f8f439811000b6d3654012a80b50463d04140,L 0x3f7b2c6a70041d5e65fb2433f7b2c6a7271c7aafd81106ca03b38022ffbea2dc18e6a1706a803538cad37e005fed5b9c78007dc9a2d46008b27ca338805e0480156fa105980261aa7dd1c0] [B2 45 0 (L 0x8061793071d027cec69c1250776bf7205beda5e1c0c3e473860dd2e3cf01c2fbe8b2f8706a0401dfeae687006f031981c0cdf09a28704fbe9dc41c0) (L 0xba00300dc14b880205279f795008197443690f9900700dfe08401c21201ae96180256e18001c253f849d3e804c0080891e8b007007faf4f07e0052d4ebb7c804a7f13d87e00),B2 45 0 (L 0x370533f071cc86c6e49c14aa0d33622765d961842537c000709162b9661c14810336b74218153f4318601e258ba180b6c4f48604458b6501c0) (L 0x7c0030092b87b002051a6a50e00818f843460a660070c4340c93860063d04000708b972d58fa012002016da6c801c1255016007004b374287e0023fc5027c8045cb9dc07e00),B2 45 0 (L 0x92b88a81c723a0055a7047fee7ed88690f990600dfe084183178ae8f8708aa374fe1c130102247a2c182930e9a50aa8e28e980) (L 0xf800c012570f6008174d4a1c01c61f10c8c14cc01c012a80b0070b39e8cb01c031e8200070b8bd1aa01c1100200b6d36401c23bcdd9c0709c5ec5f01c0),L 0xa4dfcfe8024538a004028d801006293f2a400908e28010246fdc782009190514c2847bf411adf008a8024010c3fac0009115800c0f5ac0e600802f0efc8802006446b6a41805bd15cfc00240,B2 45 0 (L 0x495c4541c7a3a5a5660532ac4a58a3487cc86006ff042181101af940708891de121c118101123d161805ed32bc602247a2c180) (L 0x1b2004020185ae802055c741b10081b6443ac61c61f7020a613401c048c29ee17054435c61860015d58e000809d76bdfcfa017002004ffc7bc0200252012b7c800ebb77c47e00)] [zc65,zc67,L 0x5bb35691c7327d7d6c72106a6fe983c8a208ee876639c23ba1ca16704784055b316e6008bec52981cdce8cd6010848c889c1,L 0x80617931c74576835a7216fb69798030f91ce6084142f05824fd0abdc7094b7e1335c12a101dfeae698111657c9a70164f2fc99c1,B2 30 204 (L 0x495c45461f278d06186a0a4ba06204df1f229c2137c71ec7058001123d16603487cc9406ff042504f5489dd801c556eda707265e00180) (B2 0 307 (L 0xb80bb29857c105b829711851254a80a71ceeef1f1877c108927f3709c16000448f45980d21f32501bfc109402779989609f0d69e1802015f40e700927f5f91c0) (L 0x1257115071c4bc1814742e78f3471c551c51d1c28b5105207046040448f458600d21f321801bfc10860770d29bd82c89fb686017a1b0931c0)),B2 30 179 (B2 2 0 (L 0x2019c0860098051003001a0004040) (L 0x495c45461e8647061871601bb505bfc10945bed348a60afb4a7b1816000448f45980d21f32504a4a59dd80d36deda608b00dd801c0)) (B2 31 0 (L 0x73074f960049418321c413620444c679a9c5933a54361ce177deedc1117d8a561849417e49c13de9d0b4707c002ad98b760083537f5801971853608e0248ef1c05037a4dd70049418321c0) (B2 0 333 (L 0x5c05d95853e104dc14b898592a7af761a85cf0d4237f821514f84212505bb7704c00891e8b501a43e654013bd681608f86b4f180100b20f970449418321c0) (L 0x551c4a11c31f02046e0a5c41c512549851d1a43dfb5c11bfc108614551c51d1c29daa83a07046040448f458600d21f32181dc3716160b2257e8180154712847017a225691c0))),L 0x208dd1aab4914cf9da1fba24448d71351f825c81399f1c194aa5240480ff229f0d0e0024a061f4f19013db3a0266e43f31b8305629050fb0c0c2077830c8013ccb72c92002523971ef890aad01a7826240,B5 0 (L 0x1ae4a38ff0aa1486cea3bb70a8e328a7e2bd805eb4136e1ca40416d3c8382909a952f1b43640328a7e2bd00a0150f89c6ab0a83b91cc34730da04e071901a04a0638d6900cac1206ebae82f82e2adf13ca00b03047b87e41) (B2 30 170 (L 0xe60e9f21c55bb3569073a46c41ad9c1106a6fe87022fb14a184a3d57678705c90b807dc12aba0740705e041156cc5b8701b0a35871c217fc8e4fe801773cc3181143c81e218076a0f2a2dc0) (B2 12 4239 (L 0xf564ee51c92b88a98d3170ef560118299940255016519e6ca32581d29a7546048015b69b2500a92d83d8211ccc562700ba27d1415c9c541600f8406bcc285600ac2f3940) (L 0xf564ee51c92b88a98d6b657df60118299940255016510df8990130df0e260746ebaf18120056da6c940d3528750a2c956518230df0e2600f8407a03710600c8206940))) (L 0x5c05d94618ba080dc14b886318868c11a43e646037f8211421f45104602d3cc2a980f5dfe7260cc4fd98ddc1c004891e8b180ad0e236608d3c8d5e1c096184e504500e435dc1) (L 0xd707a29feea8555b5eee4834a3bb8c3499be01f57ef471e29020b222e31ca42a4d9e6f80a90189e6dc37cb6804a957ec6735a0c792b286c38bac170296404501a082a49a8065a4f8c7c89a087c73d01d69f2c056cd4c3f38900709cbecba03) (L 0x534459748aca14adc11ed4d3a8185fba297ccfa304dbc0e5d2a4117c421048dca032a4d3642f2422a4bfeeba6ea02cac1849a1e28097fdb204f4ca0ca5148dfd96eac1adbb44047c1294b2e52809d4e14a1906a08c0967c339d22c086ab1b3c3c90092965feb203),L 0x88146612b491763dc113ba24415c25db11f924845839c020126d7082c0490052c3dc4c924241118cdf439027de2b8f3c64014ceaf7299ba0d1ab61b3d58a8111bec400cac43a6c3240a0b4410af8904ba3db89426280,L 0x1257115071c42d2ae91c118d8882618d21f321801bfc10860a77ebf6581e09490060c767b944dc118101123d16180b80bb286061c5469181,L 0x495c45461d3c4152981174f041b487cc9406ff042508a20f8a581382524060de62bf75816000448f45980f564ee5005a0e11981,L 0x33fe7256717a75872f1c7ae11b9627049d0dd7f9c629dc36f670059337499c27aa585ce706cbd98b01c316fee73f08044c88036a22b627010b48142dc1] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5148(z:Site74)(pay:∀ (d:Line53),ub6 .p 512 d->0<=T0 512 z d):F5148 z:=by
 have h:=pay ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩ ⟨by decide,by decide,by decide,cast75xp486k1⟩
 dsimp only[F5148,holds,coords,R5148,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs671k0:RulesSp73 .f 1024 ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ 3893361439:=spC [L 0xf004c84ba5036fe3701259edfadc2762d43f27008021d8b513a701dd3ddda9c1,L 0x9119a553478493b16a27470c5281b887a0092cf6d7e70baf25b8fdc04004ee9ef065c0,L 0x3671df857f2465ae482f92491a6a0f36e9c257f0afc6a490b69fad884b2415b9d4d047006411ee348128115fc2bc3e54a017d0804d41e79709906d252ff55600] [L 0x4285fe72181f373e4b0aa095052c4d5b81465a897e5ae40104fa81f98055c40a8cd5c6cc805000c72d8a00,L _hs,L 0xb021b20800919d66ce9e1e6462c086c82708ec1f732d8e413b33e537e5903b07dc5081e4019669f973804686c72bdee2811d76f68fd5900ffc82] [B2 45 0 (L 0x100eb02d381c9c984de920bb143e5eb70613cbbbd9c0a6886d57702ee157249c24893418038085442b143e5eb706c50f97adc0) (L (_x0 (_xL _hs 104 381 0x3) 6 0x3f4896f88bd6717c03dfec02a6d1fb8ecdeaa65530289b0e397e93dc903b3b55d4d5241ec7f3bbfd59)),B2 45 0 zc61 (L 0xdc3726fe002862940dc4f000a1b70dc9bf9c733efe97d902a05be786780024121afadeb5fca086000c216287ceb800a0058bd7921dfe801b862c5fc80458bd7921dfe80),B2 45 0 zc61 (L (_x0 (_xL _hs 108 385 0x3) 7 0x1ed4bb1b17d4eaf76617880061fe9a49ef1f1c7f401010970efc23f80058d8ff4e3f9408b17af243bfd)),L 0xb143e5eb2035dc20f70dc8489c514a06e2788345c480302752a98804df3c33c1c4c00ac50f97adc2,L 0xb143e5eb2032ee20db86e4245c5a503713c7356287ceb9c01813a954c8046f9e19e1c4600458a1f2f5a00] [L (_x0 _he 28 0xf),L (_x0 _he 66 0x3),L 0x5bc1a594a07434581f8683b7d033881c03d1158a2e8098cc9182fa021e1046eca7099a015ac20c97702d61064b9c1,L 0x17ecca04281c565fd17360913636d4e1804b612f983e03457188651809cbd915f7a01179a4d84d8005442dfb4fa1c700f55570cd601,L 0xecbb3c69c7b3d0d60a73ecaba86b1c212a2e70568047af3f7e9c04008ec5a89d1c11e40aedd701e40aedd1c1,L 0x5142c8d3ce90270dc43a00246ee52d448d8189c3710e9c215fc2bf1a9907f17c1c016e4314da1cfd429a086b72711e1ca811595fbd3769a005f4836f6ff1609290090d4bc262f681,B5 0 (L 0x219bf3efa81db86e4dfdcdd9a192514b7377325c010a0503c780c5b9bb81b20260056287ceb9c0597b9a3c71078444032600) (B2 30 341 (L 0x3a5c19c36838deaff330a05ee34488d707b5630125c15bd29b3f70c4d86f5b7a004004ec5a89d1c03ba7bc28704853458f4a02136f75dce8094e3e552d600) (L 0x17e06de7681d587bc1e5cdcb0fa9fe7220fb33509c12f4cd7a088058b58a521c02004762d44e9c01dd3de14711cd85ebc1c0108b52527044c0aab8d200)) (B2 33 0 (L 0xc9a7b79de051f2ec399c83c519c96d84375cbecc580ddd405bf960348e71f25780240184f2ed8570218e59d69c528ce4b6008046cd612b43240) (L 0x80910384071000c01)) zc54 zc54,L 0x866fcfbea076e1b937f7313f08258a1f3ae7096e1f2649c09f80040371047bf9c1112975cb6804895f9ce4202600965ee68f1c3,L 0x77044798178a18b55da11f4240231b3fbff74a1459091c9180a86e2b528860875998c51de2835aaf0ec188017ea3b0de34a861fd83044a35c6b0dbe82,L 0x24b3dbd5000287109df164d800b1ca5770470a01b143e75c000a05703d4a8a002821409f32ff000b03bb7b07da00281a5770470800a0f0000c113fdf588c71fb0562351335c7e81,L 0x1259edea881c84ef8b26e0916287ceb8806e07a9515c22813e65fe800776f60fb60114aee08e180c604112268b633801d8b513a1c1,L 0xe75213bf20524b3dbd5081d65ee68f02092c50f9d70811409f32ff2003bb7b07da804a5770470a033010466257ec6e01] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5178(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .f 1024 d E->0<=T0 1024 z d+E*z.x23):F5178 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ (3893361439) (by decide) (by decide) (by decide) cast75xs671k0
 dsimp only[F5178,holds,coords,R5178,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp628k7:EvenRules53 32 ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (B7 0 (L 0x15555a54114147a5091913794624b4e5d603c3d2500c8cbca508400d4152750e1e215140) (B2 30 0 (L 0xf0f49415184b3c3c8a26104001cf115561169695140) (L 0x1696951461e1e925147f0fc2d845a5c485184e1edcd81343c6626088035a5a545047f0f9fd80)) (B2 30 1 (B2 30 0 (L 0x40d20084002008400) (B2 31 1 (L (_x0 _h2 0 0x4000000001)) (L _ht))) (L 0x865ade16054b5709425f871ba61aa0f4965809698da5031c4456982a01d269831580)) zc82 zc82 (B2 30 0 zc70 (B2 31 1 (L (_x0 _h2 0 0x1)) (L (_x0 _ht 76 0xf)))) zc82) (L 0x1cf117d604c84921a5d4560046971ed832010e788b7188)) (L 0x485abdb370473c497a9c490b5726612f4404ccdc02ef162f9700485ab9302029a10242d5c9980) (L 0x485abd1d70473c48fd9c490b5726611c7118e75c036007477700485ab9302028610242d5c9980)) (B2 40 (-1) (L 0x16969d418350f1b3b0718f0f25d01c35a55230608ad2e0bd8430100434ba8a1c0) (B2 40 0 (B2 0 1 (B2 33 0 (L 0x16800c1aa42096800c159cf64506d2a9194378792e8618b40832d020180121a5d45606b4a1af180) (L 0x10058022000804)) (B2 30 0 (L 0x1786ac19863c4c6d510f0b151417810de040100770d64d4030ee42d6007838b540) (B2 0 2 zc69 zc69))) (L 0x334b7180708696988983b0f282b6186696e318113878bd7705a4080e00466953f180))) (B2 33 0 (B2 40 2 (B2 30 12 (L 0x25a636861ce001b865c32786ef407084f0dde9821e1de51c70a1854c0207848847085c3b4fe1c040f0ad28700f0402fd03007f68eb5dc1) (B2 30 13 (B2 0 19 (B2 40 1 (L 0x100cc005005406300d8045004400) (L 0x5879cce1c7330025a3781eb8aa38c9c42f8bd22b70105aab3a1c21743725088020b5988c1c02342066201e0c5c01b69192f48044cb41816201)) (L 0x61e35a861ead301a45c7302c73967048b4b9871c29e3186d600a3c46f11c24bc2ed38701478a02a1c09c101da552841c041077a1f700ed299b81c2)) (L 0x2d2ddb14715d2ead471e6b47239843002118602d2ddb1428f0dd526005a5dd21801210378702998058b49eb606c3bf04180))) (B2 30 10 (L 0x100018a614e30811e19405299e1efa98146d341960dd55dd003c57a950190f7f098115fcd950c8011cf11e1601af1119580) (B4 0 (B3 1 0 (B2 31 0 (L 0x100018a601e1a5221861e1e92536682f7f586786948860c800da5b97460073c478580e58a6bc607837c8598032e0301c386d7180) (B2 30 11 (B2 11 0 (B2 2 0 (L 0x3049003102d00230018003001400) (L 0x50007b261e5a63694d2fbd35560d4b46f59808147316800443a9a2870242d6595803ff6dc260464775f49c025a5d376009697771814b4a8b26034b1dfa180)) (L 0x14001ec9879698da534bef30f58378777476022894c311e124267068003259528a70242d6595803ff631e604647742e9c125a5ddc6044784d789c0)) (B2 31 1 (L 0xb0010ee6014b0c9a98614b50466373195d6d83a5a9f3d6094b0c9a981243b156e704584071e3e28e7004f9712adc23d77946e7014b4cde5801027a4004871b939c1) (L 0x100018a601dddac9461e1e925344a0cf2583f12633509dddac941349e786604800a5bd1ee60073c47858259567e2601e1e42d411a3d76e600409e900)))) (L 0x8000c51873c3d245350d14ba9825a7487505b4b72e98183c491660d00139e23c26018763f8181d0ebb1c601cb3ae0580) (B2 30 11 (L 0x14001ec87025a5ddc18625a63686305f4ceb41c37ffa89960074b3ab11c04b6e44c60c5ffacb6dc1281039860e415c0242d659470902d35c91c02168713b700969854b9c0) (B3 1 1 (L 0x300049e6005a5ae11865a5bb6534dee8b25832d2f15c6085a3a91d819e13f3d6058001f0fed1f7015b4d68d8210c33f1470204f4c04f0116f6005a5ac8580) (L 0xc001279801696b84619696ed94d64e790b60cf0f8dc9823c3477e607ffd933181600063c71e41c056d35a36084e585559c192c52d26009676fe980) (L 0x2c0043b98052d34e461852d41198db3632750afa9a4140fd7d56e600e709349831dd7ba12704584069d6aaa27004f9712adc23164a03a709da4a25180)))) (L _hu) (B2 40 7 (L _hv) (L 0x1c380419696ed94556d35a361b87083fe3d18504d4a741d812fc7ac86052620b94160016a1661982100018a6012d082)) (L _hw)))) (B4 0 (B2 40 2 (L 0x25a636861ce001b535c32786f2707084f0e449821e1de84c70a0864c020784bb47085c3b5ca1c13c11cbf40c040f0b3887047f68f4edc0) (L 0x14001ec98025a5ddc61a5a63694ab47fcc5094628a5433c56dd5005cdc31b5c1d411fca60e805ae6c1ee600627e49c1c216738ea670242d659580)) (B2 40 5 (L (_x2 _hu 76 0xb 0 0x3)) (L 0x39f041811c5ca5d64f0719723b3c1660611a5b6aa7091f08aef1c1414c35267014cba12c6e019ffeda4870dae0882452b62e880cbc3cf1d80)) (B2 40 7 (L (_x0 _hv 122 0xb)) (L 0x1c3c6651861c3ca8e6145ae5dd25c4de47e25051a30c225c2ba66049a2a15401a17d4847052cbb7b9831e108831a5018550007b26005e10c2)) (L (_x0 _hw 38 0xb)))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5167(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=T0 32 z d):F5167 z:=by
 have h:=pay ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp628k7⟩⟩
 dsimp only[F5167,holds,coords,R5167,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5052(z:Site74)(pay:∀ (d:Line53),ub6 .even 256 d->0<=T0 256 z d):F5052 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t1063k2:uAos .skip 256 ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ 0 4518288:=aC [L 0x7d10d1840106c1656316bab8cd801c4aa7760890690bd80100113c641445cb3fe500e69707981,L 0x9f48a24620041afd958540196baa0cd801c4aa7760100081241a42f60040044f190506278c91425cb3fe500e69607981,zc68,zc68,L 0x4cdd24fe72933744a11c0b67fcee61666e7d9421f24775470c4085e508a00981143fa70266e7d801c1c20d27ca7015840172926607089c20fc15c1,L 0x207f2f1b7260d83c401c38360d58071841b0595822e59ff0070c534d4080200e2553b8070041b0594020110052e86580200402278c800708c66caa01c0,L 0xb537798871a87231491c62d40b37608b39cbc21c2db4277007044c166581c021ed3bd7880445f2e1b12007c10085940701c35a817603708600f1ef1c0,zc60,zc60,L 0xd3b94f67206acf143760b993cac21c24314b179880492fc7cf6200acf14370080566c4f93120027c202ad208701c2159e2d483809db975c79c0,L 0xb5d5e0a02065aeae3360a2c37f401c42a6ffb2808016bab8cc020136276468080060080676a580070618a58bcdc0b5d5f54070847240601c0,L 0x158cde627206e69705560850c0ca422023a3030b9880515f01c36200e69705500805f72e04f120037c203c0e6c701c11cd2e7783805db975c79c0] [L (_x0 (_x0 (_xR _hc 4 300 0x171b81c00003e4923d) 216 0x5caefd) 2 0x3be4fbb74e252331230d66f3eddf618ecc5347),L 0x1c4aaae1871dc034e0725161bfa18534bcded87005e7d97580c000ced4b018115106a647065547c2d80,L 0x5534e0a0a24616d176d01490e97dd3c362021facad19709173215fa20139f095ce880ce242944f0241c0c200cfa384b0201d9762f31a805d6a1f366600,zc58,zc58,L (_x0 (_x0 (_x0 (_x0 _hc 304 0x2aed86c000007ada09) 220 0x1aaf609) 124 0x9bb619) 0 0x180000000001),L _hy,L (_x0 _hy 0 0x7)] [B2 45 0 (L 0x3182ab098725d4ccf972de6b0f59821502373d70348065998236b3f02470454405a7d0d060b1f485d4013b2378d70618a57b580) (L _hz),B2 45 0 (L 0x389555c1872b3c57f872cf5f9a19822ac4a4cc702cfec3b1822801f7887046040676a58060d363e529802ed0607609b13b23580) (L 0x54e000a0081959e2bfc020654e000a61d97ab1d7da0047240600708fb808e852013002033b52c001c31161bfa0080093c0532160027718a51480493c05321600),B2 45 0 (L 0x235d5599871b05b6fb72d262d26582184ab74f701e1293a9821bee40bc707c0040a277060f575d25412ed0607605262d26580) (L (_x0 _hz 11 0x19688ad56b010d591983bc97475a2c29084c110c239fb00ec18c325829780fc35e8e9000194d25829)),L 0x21d89ec170dd4c83d42f8c66146c16dbedc916b210dbbd8fe1c0163b41e613c0040a277060d5ba29dd82,B2 45 0 (L 0x6a1800c9c7511124f172fc9e09e981124212c600ff1b7025c0185fca527097ad79eb1c12d103079d9418213b2378d703c9e09e980) (L 0x1e3306c18630c00400a95e815855678aff618c30841161bfa60a341dc6d8047240650915583e98130033b52c142520450b6004586fe980)] [L (_x0 _he 29 0x7),L (_x0 _he 28 0xc00000000f),L 0x46baab31c72334aefa72c76971ab9c2173d9318700bd51c5e9c24cfa1adc70478408144ee060ab745f118156783d96006bde95c9c1,L 0x3182ab09871563f4f6725e6b0f598121c48791708609cc02e2532537093fa69589c11510169f4341838a9d7c7600b39fb32dc1,L 0x1c4aaae187d89543a62f82b8d51826911b9e60054763831c2232865a870700033b52c060d161bfa1812fb05c9603c9da79181,B2 30 89 (L 0x389555c61c4d2f2a41c6f44c4096088b0dfd181daf80050c6970b649c2543ceec60580019da9606112af592580272e820a70457d66201c0) (B4 1 (L 0x3383328185712aab861c644713c1c716afdc57705161bfa1816c81240dc65cb2982475b7e5070700033b52c06106f4c20d82201da796707605031180) (L 0x284409061f89555d456e9fdb502608741467b2a15460572cff946462cf746074b0cc0181100113c64143af473d50a20c0a1d80af8e97160118b3dd180) (L 0x3c59e406346b3e5851a44117071cafacc54139f07ec61457e57879c22beeecda7068002b16fa0611080843d801562526671057d66201c1) (L 0x2b5255a7081eac1b5277a0761ead176046a76b5b42011b4c61c808096487dc33a00a88988df08112608013cb5ad8081083d4d1fce00ab3a6e3f880d87ab45c0202)),L 0,L 0x10ac2bba02062edbab0308184368a5daa00a58e2bce714ebda68582998a1cb070d835de1a1c045c34c00280c63fdd401c11a8201c8c05a01c3f71912af7084542b83e200,L 0xff79389d881444f361f4200113c5b0008013c898fc02058aab6dc8a81844f16c1822e8858ff081052da5a496a40113cd87d081202080229b40c80808b9a4a7c3e02,L 0xe2555700081c8f7307780247e72351a6062c37f40020175f961a00808aa8a04d002401584eb8a009079c8d468020218003019da9600020215e569a173906b1f7135ce01,L 0x712aab861c5678aff1c94586fe861055450269c0ac275c5605ce46a3582c000ced4b01824949191600e6971e181,L 0x2c76355185e25557061c8f730779c98b0dfd0605d7e5869822aa281347005613ae29c1e72351a6086040676a58060a0bbb82581] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6019(z:Site74)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:Line53)(C E:ℤ),u9u .skip 256 d C E->0<=T0 256 z d+C*z.mix+E*J):F6019 z:=by
 have h:=pay ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ (0) (4518288) ⟨by decide,by decide,by decide,jet76t1063k2⟩
 dsimp only[F6019,holds,coords,R6019,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h+(4518288:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb30k4:Rules53 .a 64 ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩:=rC [L 0x30f1ca14a4610284fb614c18b2e836023fa1902f3435150040093d3d402219810013c68550049c820181,L 0xc3c8a852841880a13e1850c60081601862cb10d808fdc640bcd0d454010024f4f500376f74502219810013c68550049c7c0181,L 0x30f17f14a1410284fc2947886604004f1a154318b2f196023fc7102f3435150040093d3d4012720e541,L 0xc3c7285291840a13ed851e219810013c68550c62cba0d808fe8640bcd0d454010024f4f500127a9350127208141,L 0x286e71598a24de8e260127f35a18349bcbc060449bcbd415dc620503661edd43a114e01603fb201142a73e47b602c0065a19f50081299c180,L 0x2f39af144bce6bc502bee6c140bb0b81c61456725a99c04d7c44660c50d815a1c1b296db508cfa47498446529366005c0c43b1c127e90b4a700a840cb3f4206006103009801660bc06005323ead81,L 0x6ae20101c53165eaa0702c470281833191e20070462cba0d813326400601da9c78184d5c4980600c4e6fb01c15b393e6070180401c34ea08700ddbdb8180ae76b6b600be08f4181,L 0x42cd6f81c210b35028714653a5011c0c7c370460c5067e4a1c1167579b6047fdfa01804a2872c6045a160ea1c345bbed98704e40f1bf1c03c1032c754bd8022a5a4c6014aa48c180] [B2 44 0 (L 0xbe08f40607b5fdd0186c81c920601e986a81853b5fdd504443300180278d0a0606f0ed8f5831a4ee3007048040127a7a0607cd0d44180) (L 0x35710d061da818b5988664c80503b538f1414532064604458a36183c001bb7b714065e2b35016ce4f9980),L 0x6bf191441afc6450056f1071801aaeff8614c597aa980b11c0a51576c0901332640501da9c794122f6b346016ce4f9982348649c605800376f6e504be08f540,L _hA,L (_x2 _hA 56 0x260c90ce1747d4fcc45dc1d383ebdcca01c041c87 0 0x1)] [B2 45 0 (L 0x176175b187c1adafe60047d49e189b305e050067d23a5832ec81016105440c2060150361f6e140561de63604cab320580) (L 0x294b7c1439b785e51462cbd5580588e05524664c81403b538f5084bf251d815f047a50cc001bb7b7502e575f14015f46b960443910ad80),B2 45 0 (L 0x6ae21a1873756324601485e4149332640512c264e9446000ddbdb94176a71e50262401d40aa1e525072ed91d40) (L 0x313b6c0608c1a2c651c1313b6c0605a830f3f9c5c40c7b2b700afb9d1edc5c4edb40f2bff38183952afed9704bc8ce219c317d2037008f25811d6e73f17022bb5398dc0f469fd7f7065e752d0dc0),B2 45 0 (L 0x6ae21a061f7563241801485e40627326401401da9c7860c943ed71841810376f6e14232947b508b6727cd80) (L 0x689203982a30b6650468920398013b5df72700678af0f9c52fdabb4b702ae4ca6d8555609e50cc6343818072f1e5160868752f65c1b818ac660d744035b3f2960895dc78e5c0669cc13b704befc35a9c0),L 0xae7396b60d90cfe19897b7eca96006eb1865871622157bbb98d811db166260fc008a9693501ff78f940128a1cb604d66e15180,B2 45 0 (L 0x3219fc318719f0678e70099ec2e18a2c50f026005fe7b8180b4d65f5054f5f175842d10067f0ee580561de6360181259d180) (L 0x22e3ba960c50299398918b2f5560162381549199320500ed4e3d4212fc9476057c11e94330006ededd40185ca2a60231587540)] [zc65,zc67,L 0x2166a821876ba3b3f623fefd0142e06095f600893420582ff141e461078401152d266009450e59811baaa75602fcf893981,L 0x176175b071c431fee05c82cc17806019f48e918123714297702812984d811c493aa60073131839c454100c206011811e6e91060047283751c1,L 0x35710d0187996d8dc620664c801803b538f060441c367c9c06fecd9a605349efa9808d0b464610c0401bb7b7060b46cca543,B2 36 0 (B2 30 22 (B2 11 0 (L 0x35710d147933f3190709461823b538f504e1a59fd835f3ef3b610c001bb7b7500664c8141e63c16502438520d825fa6480600d57969980) (L 0x42cd50461eea5b0d9875fa6485044a2872d85bd47ea760941bc10d81f0022a5a4d407fdfa0504607e8b9809680b8f60c5fa64801c0)) (L 0x17429ca6022717106d5c4345144125869803de8225187b797ed81278d0a51a27171011a08784604800127a7a5004433014011457950a0e564140474188500abd668980)) (B2 30 22 (L 0x6ae21a187358368661953070a58276a71e504b8163d1839669270611800376f6e500cc990141161962b60346643e9821ab8804601f1fd3d980) (L 0x1ec231a9804d819451140a64e187ad4ce8a60206864946b84bb2360458fd569854b517a4608bd02fb18112102993929409972c0504e94a3d43502980c603f42024980)),L 0x22e3eaf6025f00c4474188507571009461e3bd5a61497c8119932050c4144ed5811d8fca8604b22455d81e11bba504c001bb7b7500ed4e3d40dd58c95088a17c7980,L 0xd6cb1e5588146daadb50201523feac508166f5c1498026ad8252e8169c8c6f5819d71bd007005b4e9a16201496b80e488008672f4f620014e4637a08020674a5faa051278306aa8bfa61c03026fd61b80bc7eba701c0,L 0xf2cb53b2c815afba229e2013fa9da634814fe42bc8920673a0cf060447f6506020029bbb22d4806297187daa005218f8df68039d067801c09beeee76a8148710c0137f7bfb4800daf95b61602,L 0x35710d061c996d8dd88664c80503b538f141485101160067300d581cbc566500c17810984c001bb7b7140a317ca5046eac55981,L 0x35710d061d91a5ca188664c80503b538f141a42f2050067300d581cbc566500c17810984c001bb7b71407c3ac40049c839181,L 0xd5c434187337696062199320140ed4e3c504ecd73a180156d9d26072f159940305e0426130006ededc5037562ad41] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6032(z:Site74)(pay:∀ (d:Line53),ub6 .a 64 d->0<=T0 64 z d):F6032 z:=by
 have h:=pay ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩ ⟨by decide,by decide,by decide,cast76xb30k4⟩
 dsimp only[F6032,holds,coords,R6032,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb719k65:Rules53 .f 256 ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩:=rC [L 0x7d10d18401b6a46a63126856f1802b874f9608bb3609d801000477709413536ef500d602b5581,L 0x9c10d744036d4903621a9b779439342c056015c3a70d825d9b04e60080023bb84501a9b77940,B2 41 0 (B2 30 31 (L 0x404400d0051005000) (B2 43 (-2) (L 0x9859a281c52ffa034071ad12b11425d2022460505a3e8d1c012edd29c70ad12b1001c151e7a444700704062f1d5e6007d104e181220164d4704ae5f1540) (L 0x30ab0c0570890a615b6a4b018613874950b536ef1425d163046084e1a1951c1bb3609c601000270e99d6011ddc21417f8c10c6046221a6180))) (L 0x414afc81c5c470284602122d6f1853a95db5089fa4cd1812c4c1b860d33e78871c1231a21d47030002b9290f6035994614131a721ec70049901c71c0)] [L 0x19409db587b043f476244284aad81489ef1960c5b613005c01bc1b68601400a0a4d0f60165532941,L 0x418c477c824693d61491c8004530acc120252bde3ee0808563bc079c214088e39a805e9157f7b2031db1f0509c90581880a14575c0f801ae76fa31c1,L 0x20c623be4091849eb0a48e24022985660880a95ef1f702022b1de03c708a04471cd201f48abfbd88008cf4efd752423b63e0a13890703080d73b7d187035323f01dc0] [B2 45 0 (L 0x261668a071d18e3bbd5c01be15eb62a2ec0cd98221c4306c7005cc16a9dc287d1c16c704a8402ee61d46034081cb180330cdcaa70456f42989c0) (L 0x20a57e401c649a168e0702275e081858295f95127e933418257f01bda7074fd41c18165f8642c704c0403599460600c0a558cdc05c2604bc704e88e8c0dc0),B2 45 0 (L 0x1052bf2071c786199a5c0bf2df75345e6742c1c081cb81f608bd02ea11c1121005065e91813bddcce601fc9c59d80aec587a605fc9c59d80) (L 0x414afc802069342d1c070044ebc101c51052bf261e646dabb9c11a7ea0e0707e5e98791c160101acca3018113f499a0701fea6b1a5c0e5d5a304705fea6b1a5c0),B2 45 0 (L 0x1b3493e071cc8a2aabdc013ea1f16298f1c009822c01e7a4703257d315824925c2447047840217fcbc60993b79b180c991ede60722d39b980) (L 0x96730640206c147b34c7005a756d51c5259cc1961068c42689c2482eaae6048b18cc99c11cd505870805f8408cb257c60bbe58c5f5c02b68a894a8044271cec7e00),L 0x1b37d83e70dd4c83146767957145c09c319c02b1358a623cc443fd1474370508f248d83f00042ff9798131e370e60442a3482dc0,B2 45 0 (L 0x519dbba071e59e80035c03bbe5d3629076157181e97caaa60248669411c022f1151770b2a323df1c15a10191fd8d18014e6a54a7008e155181c0) (B2 46 0 (L 0x57191a6071a0a57e401c649a168e0702275e081858295f95127e933418281c984ee7074fd41c18112459204704c0403599460600d6657741c02536ee797029f2ef2580) (L 0xae31e6c61e0a57e41859342d1c60044ebc118d1986e94e70469fa839836001acca31406b326da6005dc80217fb456004fd266980))] [zc65,zc67,L 0x8295f90071e83e687e9c73d40aa50d401b47e1c2d388c9027034a732be1c13d40aa00702a086f141c190102832f481801deee6707047a815542,B2 30 115 (L 0x3a09c4061dd8f8a21869d070ab60b536ef141455836860c430f5e61c280e2608605000477708504a129e5d8015d44e94706bb1d20180) (L 0x3a09c4061dd8f8a21872799265607536ef14119a664860e24a00e18212fa9a8870500047770850449c641d805719fd4604aec748180),L 0x732b60f0081e13ba0475a0711dd10c60d1a50f2f2202b185a550e802e6fe76b220111dd10c008037264f38c2017f02023740cf81c11a66409108011a8296b5c3,B2 30 89 (L 0x3a09c4061dd8f8a2186b6fd0cd60b536ef141570616860c5051c661c23a2ae08605000477708508c485a5d801c75829470441cb2a01c0) (B4 1 (L 0x8daf081851d04e2061cead8469873dfa0c2605a9b7794112bf740c745e85d82cc7aaa060480023bb84508a903614257a8343604af8edc980) (L 0x742178861d5c3a9818532088401b5dc8e186216c2b1f707536ef146125ef8a0704ea1f5fa1c140011ddc21413567b1d608a4bce951c02fa2e688700497be281c0) (B2 30 90 (L 0x3231a10056aa42c617a87cda184ad220b860446fedbc5c2d4dbbc51465f60001c440011ddc21423f8ee536009d1e7d91c4197d800070465dcdf61c0) (L 0x9f9adb0071c406abe7ba07e2776beb70492571141c161cf726870baa2819401016a4d68808f814313c201b0103121d581821e9b417f71c4fa2f620200)) (L 0x1637bd08081cd5fe973ca07240e3e760545f077e1c16eb4caa870882f75ef2a00413148228810620801b5b911070a6e8ce2adc03ab7e089880c9038f9c0202)),B5 0 (L 0x261afb8a1c51f1ae5207050e6b88c1c68fee09c0718572df944a5e4c6060092d47e11c0cb05c90470c60be565e201541017730ea1801176066c70118e3bbd5c2c6a64b34704be6b7a11c0) (B2 30 85 (L 0x15c6469871472621e181da4726c618523ee101c57149d3e6187f550a1802b7ce168717000d665185009fa4cd180a0822236085524af71c21c98878606a8e5de180) (L 0x742178861d5c3a981866da92c061a17881946cdf28e8604b1262a181717b668605000477708503536ef1403580b6160a7e9e991822c498a86071d120140)) (L 0x57191a61c71052bf20718523ee101c631d12414f0d0af1802468c0fc70c8daf5791c1c0035994614027e9334602820888d821c60e62c7095472ef181) zc53 zc53,L 0x1ecfb136e2053548c9680800f77bca402064d38ffd16800d757d5dea053ddef2960843c3f45a20144b3c5f870af055fda7a00399405c78811460805b0194307046d7f26ffe03,L 0x1aef51d332052819fc3e8800a066f600200731db884714f12eb49320031cb28074814a066f6182d5b097bc7126b8c77cf2002819fc3e88110108047be7f087005e4180cee02,L 0x74138800081e8714cc802076e472aa6046a6dde00201343da520080b866c5800200a8512d200805b91caa802028002023bb84001c04dacf46ab8049f8cecaae01,L 0x2b875301871390d04c7249fa4cd1817f73fa508549a2841c0fc79c3b60695aaffd82c0035994614030647a5600a0697b181,L 0x9726e5185741388061e8714cc9891a9b778604d0f694982e19b160602a144b49816e472aa60a0008eee1050075fe76d81] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6042(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=T0 256 z d):F6042 z:=by
 have h:=pay ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩ ⟨by decide,by decide,by decide,cast76xb719k65⟩
 dsimp only[F6042,holds,coords,R6042,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb1340k0:Rules53 .p 256 ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩:=rC [B2 42 0 (B7 0 (L 0x58c269d831630d5e600c3cb0a18cb1c2038c5ff5402c621f06044d395318020007cb231401914ae502e9cf101481cac50858c43e180) (B2 11 0 (L _hB) (B2 0 (-1) (L (_x2 _hB 226 0x1c63925457c56cc270038a6dfdaf049f1d44d7bd4a4cc3 11 0xda000e3dba3b)) (L 0x3e8402391bc9635c63d0d40214981560669ca99401003e591900c8a5740174e7901d5999950085251298221498156008525ab580))) zc1 zc1 zc1 zc1 zc1) (L 0x3ec43c2a1a7500ebe5f7d8c6c361e5008886a7d801f175846044d395318020007cb231401914ae502e9cf1048c8774509f1758545),L 0x162ff7f60c58c25398030f3038614b189906174c3038c4795402c626006044d395318020007cb231402c6264006452b940ba73c40520523140,L 0x3855963771462c8c0234aa70c8808420dc31fe022106e5f6071c50949805c7f6c460c5e38edb3e011083752818025e319b95c0993dc0b4703f840f7719746013c80d88dc1,L 0xe15658ddc5604be2b27007517a9b22021779937f7086c08a5581c71425260171fdb1183e87207cf704662a406060071ab7e560264f702d1c0fe103ddc65d1801604cda6007be9448dc1,L 0xd31fe8a603563ddca1c2491d3fb370b1c09b9414ff1eaa60094943d1836cef26387005a7d622dc07de52e4d700fec047b1c03d89ae247019840635dfe460064b5a01dc0,L 0xb02577ee2006121446308162943a5d82171fdb1070489f70b4a202e15658dc7022943a5c0201264f702d0800fe0801f81cd59700f7719741c031c50948706b703c4d9c0,L 0x2c095dfb88018485118c205804e457604c7142521c0171fdb107051d75b4a1c2e15658dc702013915c0201264f702d0800fe080478c5d59700f7719741c05813368604d68504d9c0,L 0x2d6e597f716c095dfb9c018485118c8149d8cc6981c71425260171fdb1181115e8b50c80ab9cf2e180276331a0080664f702d1c0fe100b298c0f771974600fbd63529c0] [B2 44 0 (L 0x4ed52a007048ae47c01c697417b007006876d20020522b91f5072295c01805d39e00605f242a47dc328c8fc20080440080f96460060534e54c01c0) (L 0x2a955b661facd8fe9801950a1bc71f86e8794068e11c50593431f1831d66a4cc7009cab991801210046243b180a5a56d501a9d7c2180),L 0x718e490071ac6222401c0187943a00815c6392541c8a570060174e78018185e400c970269ca9801c21d49e600080440080f9646006024120a0181,L 0x6a8010070b94951458c44498030f28746146a8811914ae508445216180134e54c60922abd498120007cb23140ba73c40448241540,L 0x1c6392401c63741bab870069897b64a05718e495072295c01805d39e00605a849e1b9c09a72a6007016ed46ad9c124ee52e4880440080f9646006019115d2580] [B2 45 0 (L 0x31ae3ff61f455d751802199e62b72441d648d807a5bf650d44056f582295b03db704544014753be6004b93499808d4aa5a604ac008fd80) (L _hC),B2 45 0 (L 0x718e4951c779fa31804ccd7bd624967c15448ae927509576cac5813000bb0b4941117ada50067ee35402d7c9e504fe6a4940) (L (_xR _hC 4 2 0x3ebaca658e9c563d407fa90def027e196adac50122ec0401208520035417aa5966bb64b5)),B2 45 0 (L 0x718e49187779fa306004ccd7bd1c9967c1450117ada14320d5188608546f4621c1c002ec2d2142b447d40b9eafe540) (L (_x0 (_xR _hC 38 127 0x5df5a5800000000003cfad47) 3 0x4b8aa9a012fe9fecb)),L 0x5676a3987237c76d6158ebeca1801000247671fd845415669e602d168c942e92f15e6068009bdebc501f599c1403a442c5052ba7fb980,B2 45 0 (L 0x38c7249473bcfd18602666bde98b4b3e0a5008bd6d1411659a7e60aeaaf7c9816001761691408324a9502ec2d2140) (L 0xc6b8ffd858b8f938600599a65c9c97cdcfa501464a914032b3c8504cd2c19180fc7e4650865b441d9c1e00368df51401993804600a0b7d1980)] [zc65,zc67,L 0x8df1db585262f7936018cc6cc5877d6766509b4a19b580429209b49e7c982126af4f37068009bdebc500e910b14117d416c601e72283181,L 0xc6b8ffd85346803d60238207dd87af90c2501464a914197c483b6007071bd42927f2ee60867672b95c1e00368df5141204e7a06029384a1181,B2 30 102 (B2 11 0 (L 0x38c7249471cbe4d261a08bc1f9845c563e060e8e101d1846001761691404b3e0a5008bd6d1411ea25cd60043474411c1a35e280603c8a16b180) (L 0x237c76d61498be8498063313b461b674b9036d288ec60db4a23b182200820747068009bdebc501f59d99403a442c5045f50fad8079c975c60b674b80180)) (L 0x114aed945c9fc305c17d3d451635466600c3b9481861d369d661f27f0c248a82066048001f2c8c5006452b940ba73c40448aabd41ee259e500913740180),B2 30 89 (L 0x38c724947e99ed25196408f3d8222f5b45058da1b81838e4d77460b900feb1816001761691404b3e0a5046c6513580e2aff04606000ce0180) (B4 1 (L 0x208032260475461c185b7591f8600601998f9c6772ab4760600be51416b6404660e2f90da182245779847045840156ea0460044f8de98123b6e736010dab23181a7185b46075b288e180) (L 0x114aed947718e4951461d8900470b2246199c06e2581ba73c419092744181a1280126048001f2c8c5006452b9409ebbd350a4e3ced98092dde14601092744180) (B2 30 90 (L 0x718e4951484f57a98025e639c6173fdd4d42ba73c4148493a2182427a7ec6048001f2c8c5006452b9416a6b71500bbedf11842124e886044b6aa5180) (L 0x635c7fe61c6756e6c1c033732ff27184441b75dc1f4b7ec50602b9cb983e40af2c609193288b1c12a100a3a9df18020eb246604f6b6a6d8032a8f1c61860026a01c0)) (L 0x11f7028c9c590427d387004bfdab08206601531e1705d7f4fe18188079eba70e5da714c9c2211cd72248045108013ba3098703f7c58718127365c71701ad69c131c18890cc6a707d8899e182)),L 0x24646f51281ceefa3020e05132767df48007c1bc0914a455db01026074c8452e9c229a11cc5e8037817bb29c02ed8081008023f6dace720321d43ab7a69044358c01066bfe8480188631851c0358624703808407fa62a2a40,B5 0 (L (_xR _h8 72 3 0x2580718400b602ce1004e2852d40039f9d356708c0e5d36b12d28d7bc54c99a997963)) (L (_xR _h8 42 4 0x19a317f28001ca2e6e00322d8a880073f3a6ace1181cba6d625a51af78a9979db5e0ab0cb2023)) (B2 33 0 (L (_xR _h8 34 6 0x12c038c2005b016708023360282001cfce9ab3846072e9b5896946bde2a68cd4cbcb1975c78563)) (L 0x80910344071000c01)) zc50 zc50,L 0x92a21961281fc2e54180e054ef6bbbf4801f0b587bd4a451733b3dc704d4ac1a6ea0018b414014806b62eed17a0039d93e6ca802e6767b8020023c7b4019c90e20c5eefa9a4143d63010856fc21200d3dc65a03804fed04f3e2a40,B3 4 0 (L 0x3e19cfed85beeec14601275fed19c736dd3ca60065f74d18122eb7afc702a92918181810590e600bf637718285b28b96705184044317246025d3e78981fc74db660467b11f180) (L 0xc6b8ffd85262fc04603af20c7987af90c2509c0027118021f8c38604662e8f980a1651c5086af53c79c1e00368df51401e431fa604ccb9ff9815192a450554192140) (L 0x1d94c0a43817a219f3d1c0cfedd51d281472dc5f5816889313a700c2481c51c125058f95e80315cbf729c0e5b8be80700cc1f95a7203106f21ad269061588081eeab8470048134be4a0246841870a803f163000dc0),B3 5 0 (L 0x2542aff585728f40c6009096e3e9c720eb246603d2dfb1411908057c70141ab26181c2468a5027cffed1825037ed5a704a84028ea77c600790c7e98012744680704c0c1bc180) (L 0x154aadb6144073251806b458626178b8842d043ce603c05a69407170040387d5f143b79c1566058005d85a450114aed9408fa5f05052cf8294022f5b4506a269500) (L 0x1df81d2418144697d73f200bcb8b56468144b6bd458169e852be700c4d4b171c12f03519ca803eaf177b9c096d7a880700a001640d20310778963629061c88083a31b2c70185721a09c12c6105b3080270dce405c0),L 0xd84ceb00207169f588b00914432922b002407472212e009148607031814ff1eaa0080094943d002012ec285ec00903e58b290020010c0e0600800414a07700243c36a23de009059800c0635dfe400801c1f99d80e01] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ZCert76 ZCert76.ZTree
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
open ube.ubf
theorem boost77x152936(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F152936 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x153823(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F153823 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x157390(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F157390 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x153243(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F153243 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
end

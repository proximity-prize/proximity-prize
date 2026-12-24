import ProximityPrize.SubmissionLower.Tarn7101
import ArkLib.Data.CodingTheory.HiddenDerivative.NormalizedSubstitution

/- The small scalar jet at 178460 agreements. Adapted from the Pivot, ThirdTable,
   and GlenPacket arguments of Estuary001,002,005,006,025 at 39db4b51.
   B=89, W=35, order=66, surplus=41012192. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- ThirdTable71 -/
section
/- Three-jet certificate adapted from the partition tables and degree
   filtration of FilterNums73, FilterTrail73, and FilterCheck73. -/
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 50000
namespace Koala73.Filtration.Third7101
def U (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x62fca62c46628c362541621c061e4061ac161743613c66104a60ccf60955605dc602645feed5fb775f8025f48e5f11b5eda95ea385e6c85e3595dfeb5dc7e5d9125d5a75d23d5ced45cb6c5c8055c49f5c13a5bdd65ba735b7115b3b05b0505acf15a9935a6365a2da59f7f59c25598cc595745921d58ec758b725881e584cb5817957e2857ad8577895743b570ee56da256a575670d563c45607c55d35559ef556aa553665502354ce1549a0546605432153fe353ca65396a5362f532f552fbc52c845294d52617522e251fae51c7b5194951618512e850fb950c8b5095e50632503074ffdd4fcb44f98c4f6654f33f4f01a4ecf64e9d34e6b14e3904e0704dd514da334d7164d3fa4d0df4cdc54caac4c7944c47d4c1674be524bb3e4b82b4b5194b2084aef84abe94a8db4a5ce4a2c249fb749cad499a44969c493954908f48d8a48a8648783484814818047e8047b8147883475864728a46f8f46c954699c466a4463ad460b745dc245ace457db454e9451f844f0844c194492b4463e443524406743d7d43a94437ac434c5431df42efa42c164293342651423704209041db141ad3417f64151a4123f40f6540c8c409b4406dd40407401323fe5e3fb8b3f8b93f5e83f3183f0493ed7b3eaae3e7e23e5173e24d3df843dcbc3d9f53d72f3d46a3d1a63cee33cc213c9603c6a03c3e13c1233be663bbaa3b8ef3b6353b37c3b0c43ae0d3ab573a8a23a5ee3a33b3a08939dd839b2839879395cb3931e3907238dc738b1d38874385cc383253807f37dda37b3637893375f137350370b036e1136b73368d63663a3639f3610535e6c35bd43593d356a7354123517e34eeb34c59349c834738344a93421b33f8e33d0233a77337ed33564332dc3305532dcf32b4a328c632643323c13214031ec031c41319c331746314ca3124f30fd530d5c30ae43086d305f7303823010e2fe9b2fc292f9b82f7482f4d92f26b2effe2ed922eb272e8bd2e6542e3ec2e1852df1f2dcba2da562d7f32d5912d3302d0d02ce712cc132c9b62c75a2c4ff2c2a52c04c2bdf42bb9d2b9472b6f22b49e2b24b2aff92ada82ab582a9092a6bb2a46e2a22229fd729d8d29b44298fc296b52946f2922a28fe628da328b6128920286e0284a1282632802627dea27baf279752773c27504272cd2709726e6226c2e269fb267c926598263682613925f0b25cde25ab2258872565d254342520c24fe524dbf24b9a24976247532453124310240f023ed123cb323a962387a2365f234452322c2301422dfd22be7229d2227be225ab223992218821f7821d6921b5b2194e21742215372132d2112420f1c20d1520b0f2090a207062050320301201001ff001fd011fb031f9061f70a1f50f1f3151f11c1ef241ed2d1eb371e9421e74e1e55b1e3691e1781df881dd991dbab1d9be1d7d21d5e71d3fd1d2141d02c1ce451cc5f1ca7a1c8961c6b31c4d11c2f01c1101bf311bd531bb761b99a1b7bf1b5e51b40c1b2341b05d1ae871acb21aade1a90b1a7391a5681a3981a1c919ffb19e2e19c6219a97198cd197041953c19375191af18fea18e2618c6318aa1188e01872018561183a3181e61802a17e6f17cb517afc179441778d175d7174221726e170bb16f0916d5816ba8169f91684b1669e164f2163471619d15ff415e4c15ca515aff1595a157b61561315471152d01513014f9114df314c5614aba1491f14785145ec14454142bd1412713f9213dfe13c6b13ad913948137b8136291349b1330e1318212ff712e6d12ce412b5c129d51284f126ca12546123c312241120c011f4011dc111c4311ac61194a117cf11655114dc11364111ed1107710f0210d8e10c1b10aa910938107c810659104eb1037e10212100a70ff3d0fdd40fc6c0fb050f99f0f83a0f6d60f5730f4110f2b00f1500eff10ee930ed360ebda0ea7f0e9250e7cc0e6740e51d0e3c70e2720e11e0dfcb0de790dd280dbd80da890d93b0d7ee0d6a20d5570d40d0d2c40d17c0d0350ceef0cdaa0cc660cb230c9e10c8a00c7600c6210c4e30c3a60c26a0c12f0bff50bebc0bd840bc4d0bb170b9e20b8ae0b77b0b6490b5180b3e80b2b90b18b0b05e0af320ae070acdd0abb40aa8c0a9650a83f0a71a0a5f60a4d30a3b10a2900a1700a05109f3309e1609cfa09bdf09ac5099ac098940977d09667095520943e0932b092190910808ff808ee908ddb08cce08bc208ab7089ad088a40879c086950858f0848a0838608283081810808007f8007e8107d8307c8607b8a07a8f079950789c077a4076ad075b7074c2073ce072db071e9070f80700806f1906e2b06d3e06c5206b6706a7d06994068ac067c5066df065fa0651606433063510627006190060b105fd305ef605e1a05d3f05c6505b8c05ab4059dd05907058320575e0568b055b9054e805418053490527b051ae050e20501704f4d04e8404dbc04cf504c2f04b6a04aa6049e30492104860047a0046e10462304566044aa043ef043350427c041c40410d0405703fa203eee03e3b03d8903cd803c2803b7903acb03a1e03972038c70381d03774036cc036250357f034da0343603393032f103250031b0031110307302fd602f3a02e9f02e0502d6c02cd402c3d02ba702b1202a7e029eb02959028c802838027a90271b0268e0260202577024ed02464023dc02355022cf0224a021c602143020c10204001fc001f4101ec301e4601dca01d4f01cd501c5c01be401b6d01af701a8201a0e0199b01929018b801848017d90176b016fe0169201627015bd01554014ec014850141f013ba01356012f30129101230011d00117101113010b60105a00fff00fa500f4c00ef400e9d00e4700df200d9e00d4b00cf900ca800c5800c0900bbb00b6e00b2200ad700a8d00a44009fc009b50096f0092a008e6008a30086100820007e0007a10076300726006ea006af006750063c00604005cd00597005620052e004fb004c90049800468004390040b003de003b2003870035d003340030c002e5002bf0029a00276002530023100210001f0001d1001b3001960017a0015f001450012c00114000fd000e7000d2000be000ab000990008800078000690005b0004e00042000370002d000240001c000150000f0000a00006000030000100000 >>> (20 * v)) % 1048576
  | 2 => (0x3a39cad3a083e739d6ce339a57a139744203943260391226038e142038b079f387fcdd384f3d9381ec9337ee70a37be33e378e12e375e0da372e24136fe56336cea3f369f0d5366f924364032c3610eec35e1c6435b2b933583c793554f15352636734f796e34c912a349aa9a346c5be343e295341011f33e215b33b434933866e83358c38332b33832fdbe832d064732a325532760113248f7b321c09231ef35631c27c63195de231695a9313cf1b3110a3730e46fd30b856c308c58430607443034aac3008fbb2fdd6712fb1ecd2f868cf2f5b4762f301c22f050b22eda1462eaf37d2e847572e59cd32e2f3f12e04cb02dda7102db03102d860b02d5bfef2d320cd2d083492cde7632cb4d1a2c8b46e2c61d5e2c387ea2c0f4112be61d32bbd12f2b942252b6b4b42b428dc2b19e9c2af15f42ac8ee32aa09692a785852a503372a2827e2a0035a29d85ca29b09ce2988f65296168f2939f4b291299928eb57828c42e8289d1e82876278284f49728288452801d8127db44b27b4ca2278e68627681f62741ef2271bd7926f5d8b26cff2726aa24d26846fc265ed3426394f42613e3c25ee90b25c956125a433d257f29f255a38625355f225109e224ebf5624c764d24a2ec7247e8c3245a44124361402411fc023edfc023ca14023a643f23828bd235eeb9233b6332317f2a22f499e22d158e22ae2fa228b1e12268243224541f222277521ffc4421dd28c21baa4c21983842175e332153a5921317f5210f70720ed78e20cb98a20a9cfa20881de20668352044fff202393b20023e91fe10081fbfd981f9ec981f7dd081f5cee71f3c2351f1b6f11efad1b1eda4b21eb9db61e998261e794021e591491e38ffb1e190171df919d1dd948c1db98e41d99ea41d7a5cc1d5ae5b1d3b8511d1c3ad1cfd06f1cdde961cbee221c9ff121c811661c6251d1c43a371c250b31c068911be81d01bc9c701bab8701b8d5d01b6f48f1b514ad1b336291b159031af7d3a1ada2ce1abc9be1a9f20a1a81bb11a646b31a4730f1a2a0c51a0cfd419f003c19d31fc19b65141999983197cf4919606651943ed7192789e190b3ba18ef02a18d2dee18b6d05189ad6f187ef2b18632391847698182bc48181034817f4b9817d953717be02517a2c6117879eb176c8c217518e61736a56171bd12170111916e666b16cbd0716b14ed1696e1c167c8941662454164815c162dfab1613f4115fa01d15e023f15c65a615aca5215930421579776155ffed15469a7152d4a315140e114fae6014e1d2014c8d2014afe6014970df147e49d1465999144cfd3143474a141bffe14039ee13eb51a13d318113baf2313a2dff138ae151372f64135b1ec13435ac132baa413140d312fc83912e50d512cdaa712b65ae129f1ea1287f5a1270dfe1259dd51242edf122c11b121548911fe92811e7ef811d15f811bae2811a4787118e2151177dd11161abb114b8d21135816111f8861109a2210f3ce910de0db10c85f710b2c3d109d3ac1087c441072604105d0ec1047cfb1032a31101d88d100880f0ff38b60fdea820fc9d720fb51860fa06bd0f8bd170f774930f62d310f4e6f00f3a1d00f25dd00f11af00efd92f0ee988d0ed59090ec1aa30eadd5a0e9a12e0e8661e0e72c2a0e5f3510e4bb930e384ef0e24f650e11af40dfe79c0deb55c0dd84340dc54230db25290d9f7450d8ca770d79ebe0d6741a0d54a8a0d4220e0d2faa50d1d44f0d0af0b0cf8ad90ce67b80cd45a80cc24a80cb04b80c9e5d70c8c8050c7ab410c68f8b0c574e20c45b460c342b60c22b320c114b90bfff4b0beeae70bdd78d0bcc53c0bbb3f40baa3b40b9947c0b8864b0b779210b66cfd0b561df0b457c60b34eb20b246a20b13f960b0398d0af34870ae30830ad2d810ac2b800ab2a800aa2a800a92b800a82d7f0a7307d0a634790a539730a43f6a0a3465e0a24e4e0a1573a0a0612109f6c0309e77df09d84b509c928409ba14c09ab10c099c1c4098d373097e619096f9b50960e4709523ce0943a4a09351ba0926a1e09183750909dbf08fb8fb08ed52908df24808d105808c2f5808b4f4808a702708991f5088b4b1087d85b086fcf2086227608548e608470420839889082c1bb081ebd708116dd08042cc07f6fa407e9d6407dcc0c07cfb9b07c2c1107b5d6d07a8faf079c2d6078f6e20782bd207761a6076985d075cff7075087307441d10737c10072b730071f33007130100706dcf06fac6d06eebe906e2c4306d6d7a06caf8e06bf27e06b364a06a7af1069c07306906cf0684e050679614066defc06628bc0657354064bec30640b090635825062a617061f4de061447a06094ea05fe62e05f384505e8b2f05ddeeb05d337905c88d805bdf0805b360805a8dd8059e6770593fe50589a21057f52b0575102056ada60560b160556952054c859054282b05388c7052ea2d0524c5c051af540511314050779c04fdceb04f430104ea9dd04e117f04d79e604ce31204c4d0204bb7b604b232d04a8f67049fc630496a21048d8a004847e0047b7e004728a00469a1f0460c5d0457f59044f313044678a043dcbe04352ae042c95a04240c1041b8e304131bf040ab5504025a403fa0ac03f1c6c03e98e403e161303d93f903d129503c91e703c11ee03b92aa03b141a03a963e03a19150399c9f03920db038a5c90382b68037b1b803738b8036c06803648c7035d1d50355b91034e5fb0347112033fcd603389460331662032a429032329b031c1b7031517d030e1ec030730403004c402f972c02f2a3b02ebdf102e524d02de74f02d7cf602d134202caa3202c41c602bd9fd02b72d702b0c5302aa67102a4130029dc9002978900291530028b26f028504d027eec90278de30272d9a026cdee0266ede026106a025b2910255553024f8af0249ca50244134023e65c0238c1c0233274022d96302280e90222905021d1b70217afe02124da020cf4a0207a4e02025e501fd20f01f7ecb01f2c1901ed9f801e886801e376801de6f801d971701d47c501cf90101caacb01c5d2201c100601bc37601b777201b2bf901ae10b01a96a701a4ccd01a037c019bab401972740192abc018e38b0189ce101856bd018111f017cc0601787720174362016ffd6016bccd0167a470163843015f6c1015b5c001575400153540014f5c0014b6bf014783d0143a39013fcb3013bfaa013831e013470e0130b7a012d06101295c30125b9f01221f5011e8c4011b00c01177cc011400401108b3010d1d90109b750106587010300e00ffb0a00fc67a00f925e00f5eb500f2b7f00ef8bb00ec66900e948800e631800e321800e018800dd16700da1b500d727100d439b00d153200ce73600cb9a600c8c8200c5fc900c337b00c079700bdc1d00bb10c00b866400b5c2400b324c00b08db00adfd100ab72d00a8eef00a671600a3fa200a1892009f1e6009cb9d009a5b700980330095b11009365000911f0008edf0008ca50008a70f008842d00861a90083f830081dba007fc4e007db3e007ba8a0079a310077a330075a8f0073b450071c54006fdbc006df7c006c194006a40300686c900669e50064d57006311e006153a005f9aa005de6e005c385005a8ef0058eab00574b90055b1800541c800528c80051018004f7b7004dfa5004c7e1004b06b004994200482660046bd600455920043f9900429eb0041487003ff6d003ea9c003d614003c1d4003addc0039a2b00386c1003739d00360bf0034e260033bd200329c200317f6003066d002f527002e423002d361002c2e0002b2a0002a2a000292e0002835f002741d0026519002565300247ca002397e0022b6e0021d9a002100100202a3001f57f001e895001dbe4001cf6c001c32c001b724001ab530019fb9001945500189270017e2e001736a00168da0015e7e00154550014a5f001409b00137090012da800124780011b7800112a80010a070010195000f951000f13b000e952000e196000da06000d2a2000cb69000c45b000bd77000b6bd000b02c000a9c4000a3840009d6c000977b00091b10008c0d000868f00081360007c0200076f200072060006d3d000689700064130005fb10005b70000575000053500004f700004baf000480d000448900041230003dda0003aae000379e00034aa00031d10002f130002c6f00029e50002774000251c00022dc00020b40001ea30001ca90001ac500018f7000173e000159a000140a000128e00011250000fcf0000e8b0000d590000c380000b280000a2800009380000857000078500006c1000060b000056200004c6000043600003b2000033900002cb0000267000020d00001bc0000174000013400000fc00000cb00000a1000007d000005f0000046000003200000220000016000000d0000007000000300000010000000 >>> (28 * v)) % 268435456
  | 3 => (0x11335c875111fe3640110c7ace310f922bc810e5db25910d2a400010bf7d42710ac66e39109960da010866b1c7107385a191060b0601104deb4ea103b3664010289196e1015fcde01003783020ff1038400fde9ed060fcc4a0c10fba052dd0fa7d02c70f95aafec0f83959b90f718ff9b0f5f9a1000f4db3d550f3bdd4080f2a164870f185ee400f06b70a10ef51eb190ee395d160ed21c6070ec0b255b0eaf57a810e9e0c4e80e8cd04000e7ba37380e6a85e000e59777c80e48784000e37882180e26a71810e15d51ab0e05122070df45e2060de3b91190dd322eb10dc29ba400db2233370da1b99080d915eb250d81129000d70d520b0d60a65b90d508637c0d4074ac70d3071b0d0d207d3c10d10974560d00bfc400cf0f6af20ce13bfe00cd18fa7e0cc1f1a400cb261e9a0ca2e07010c936d2e90c84081c70c74b13100c65686390c562dab70c47010000c37e25890c28d1ac80c19cef330c0ada2400bfbf33650bed1a2190bde4edd20bcf916070bc0e1a2f0bb23f9c10ba3ab4340b95249000b86ab79c0b783ff800b69e20240b5b919000b4d4e98c0b3f191410b30f0f970b22d64070b14c8e0a0b06c8d190af8d60ad0aeaf08400add1834b0acf4d1480ac18f1b10ab3de4000aa63a7af0a98a3c390a8b1a1180a7d9d5c70a702d9c10a62cac810a5574d820a482bc400a3aef8360a2dc00e00a209d5ba0a13876400a067e1ee09f98184109ec918b509dfae2c709d2d75f409c60d1b909b94f59309ac9e100099ff937d099360c880986d4b9f097a55040096de19e909617a81909551fa4e0948d1007093c8e8c309305840109242e140091810000090bfdfc008fff800008f3fe04008e81000008dc2dec008d057c0108c48d74308b8cf00708ad1c5ce08a1758190895da669088a4b040087ec751f08734f4880867e2dfd085c8210008512cd130845e31b9083aa4e74082f722c708244ae3508192f041080e1e86e08031964007f81f93a07ed310e007e24dcb607d775c4007cca8f0207c1e748107b730c4107ac855c707a1e509807974fc39078cc582f0782464000777d1f31076d6894807630a1cb0758b6840074e6dc2d07442fd190739fca8a072fd44070725b6917071ba394107119b40c07079d90006fdaa7a406f3c1f8006e9e401c06e01090006d6479b406cc891c106c2d50af06b92b60706af8c15206a5f7219069c6c7e50692ec2400689760b306800a2c80676a8809066d51000066403a37065ac06390651873900648581c7063f33069063617f01062d06d1a0623ffa40061b025fe06120efe0060925772060045c4005f76fdd605eea3bc105e5e158d05dd28ac705d479afc05cbd45b905c338a8b05baa690005b21e0a505a99f10805a1299b70598bda4005905b231058802119057fb268605776c207056f2f32b0566fb981055ed14980556b0400054e98748054689e00053e847b8053688400052e952680526ab281051eca3db0516f2607050f2389605075db1904ffa0d2104f7ece4004f041e0704e89fc0804e1067d504d97610004d1ee71b04ca6f9b904c2f986c04bb8c2c704b42785d04accb8c104a578386049e2d8400496eb682048fb1de0048880dee048158640047a3866a047320e01046c11c9904650b1c7045e0cd20045716e390450294a7044944000044266fd9043b923c80434c5b63042e016400427453f50420914190419e5642041341a07040ca5eff0406124c103ff86ae403f90310003f2876ac03ec13b8003e5a7f1403df4410003d8e80dc03d293e4103cc478c703c60300703bfc639a03b99131903b363e1d03ad3e44003a72051b03a10a048039afb5610394f4400038ef4bbf0388fcc3903830c508037d235c7037741e11037167d81036b953b20365ca0400360062c6035a49ae003549482a034ee6a400349400be0343a0b41033e08965033877ac70332edf04032d6b5b90327efe8303227b900031d0e4cd0317a8188031248ecf030cf0c4003079f97903025561902fd121be02f7d5c0702f2a049302ed71b0102e849ef002e32900002de0edd002d8fb80002d3eee3002cee900002c9e9d1002c4f150102bfff77302bb1440702b62fa5e02b151a1902ac7a2d902a7a944002a2dedef029e1af8802995d8ad0294a6900028ff6023028b4bdb90286a816402820aac7027d739850278e2d4102745859e026fd4240026b562ca0266de6e002626ce26025e0184002599c4d202553d3810250e43f1024c915c70248448a80243fdc39023fbd01f023b8240002374d78102331ea48022ef5bfb022ad2c400226b5abd02229e719021e8d0fa021a8180702167bbe702127bc41020e818bc020a8d10002069e4b40202b538001fed1d0c01faf410001f71bf0401f3496c101ef7c7df01ebb520701e7f34e201e43701901e08035501dccee4001d92308301d57c9c801d1db9b901ce4000001caa9c4701c718e3901c38d58001c0071c701bc862b901b90a80101b59414a01b222e4001aeb6e8e01ab501e001a7ee7e201a49204001a13aaa6019de86c1019a9b43d0197532c701941020c0190d21b9018d9917b018a65100018735ff501840be080180e6ae7017dc6640017aaafc1017794719017482bf6017175e07016e6dcfb016b6a88101686c04801657240001627d358015f8ce00015ca13a80159ba4000156d7eb80153fa38101512120b014e4ca07014b7cb260148b15190145ea79101432824001406a4d7013db0f08013afc08501384b90001359f82b0132f7db901305495c012db5ac7012b1b1ad012884dc10125f2eb60123654400120dbe12011e56be0011bd5d5e0119592400116e0a3a01146c5010111fc249010f901c7010d28330010ac4639010864a970106090000103b162901015dcc800ff0e39300fcc2a4000fa7b08500f83761900f5f7ab200f3bbe0700f183fcf00ef4ffc100ed1fd9400eaf390000e8cb1bc00e6a678000e485a0400e26890000e04f42c00de39b4100dc27df700da19c0700d80f52a00d60891900d40578d00d20604000d00a2eb00ce11f4800cc1d51100ca2c40000c83ebcf00c654c3900c46e4f800c28b5c700c0abe6100becfe8100bcf75e200bb2244000b95095600b7824e000b5b769a00b3efe4000b22bb8e00b06ae4100aead61500acf32c700ab3c41400a9889b900a7d837300a62b10000a48121d00a2da68800a136dff009f96840009df9509009c5f419009ac852e0099348070097a3c6300961620100948b8a000930400000917f7e0008ffe000008e7f820008d04000008b8b760008a15e010088a33a30087338070085c6aee00845cc190082f5b490081918400080302bf007ed1a88007d75f5d007c1d100007ac6f330079739b90078230540076d52c700758a0d5007441a410072fbece0071b8e4000707885a006f3ace0006dffb96006cc7440006b916a2006a5e28100692d7a10067ff5c70066d3cb80065aac3900648440f00636040000623ebd100611fb4800600322b005ee9040005dd154d005cbc119005ba936a005a98c0700598aab700587ef4100577596c00566e900005569dc40054677800053675fc00526990000516e054005074bc1004f7db0f004e88e07004d96472004ca5e19004bb7ac5004acba400049e1c530048fa0c800481476900473100000464fa570045706390044933700043b81c70042df10900420810100413317a004060240003f8f31e003ec03e0003df3452003d28440003c5f376003b981c1003ad2eed003a0fac700394e51c00388edb90037d146b00371590000365bb450035a3b080034ed8170034392400033869510032d5d19003226d66003179a070030ce2cb003024781002f7c7f8002ed6400002e31b68002d8ee00002cedb98002c4e400002bb0708002b14481002a79c3b0029e0e070029499b60028b3f1900281fe0100278d6400026fc7a700266d2080025df5350025531000024c853b00243f1b90023b764c0023312c70022ac6fd0022292c10021a75e60021270400020a81a200202a9e0001fae8ce001f33e40001ebaa0a001e42c01001dcc3f9001d571c7001ce3540001c70e39001bffc87001b90000001b21879001ab45c8001a487c30019dde4000197491500190c8190018a5b220018402070017dbc9f001778ac1001716c440016b61000016568cc0015f838000159b0f400153f1000014e437c00148a841001431f270013da8070013842ba00132ef190012dacfd001287c40001235cbb0011e4e480011950c10011464000010f87df0010abc390010600e80010155c7000fcbab1000f82f81000f3b412000ef4840000eaebe6000e69ee0000e2610a000de3240000da125e000d60141000d1fec5000ce0ac7000ca2524000c64db9000c28463000bec900000bb1b6d000b77b88000b3e92f000b06440000acec99000a98219000a6249e000a2d4070009f90330009c5901000992e5000096100000092fdf00008ff8000008cfe100008a1000000872db0000845701000818bd30007ecc070007c177e000796e1900076cfb9000743c4000071b38f0006f35880006cc20d0006a590000067fa4300065a5b9000635b44000611ac70005ee4250005cb7410005a93fe000587a400005669ea0005462e00005265060005070400004e84720004ca1810004ac75100048f5c7000472cc8000456c3900043b3ff000420400000405c210003ebc480003d245b0003b94400003a0bdd000388b190003711da00035a00700034358700032d24100031761c0003021000002ed2d40002d8b800002c4aec0002b110000029dda400028b0c1000278a3f000266a07000255002000243c19000232e350002226400002124230002027c80001f31190001e40000001d54670001c6e390001b8d600001ab1c700019db59000190a01000183daa00017764000016b3ae00015f5e0000153cc200014884000013d846000132cc100012859d00011e2c700011442c00010a9b900010135b0000f81000000ef2950000e68080000de1470000d5e400000cdee10000c63190000bead60000b76070000b049b0000a96810000a2ba800009c400000095f7800008fe00000089f8800008440000007eb5800007958100007426b00006f20700006a44600006591900006107100005ca400000586770000545080000505e500004c900000048e4b0000455b9000041f3c00003eac700003b84d0000387c1000035916000032c4000003013200002d7e000002b03e000028a400000265da0000243010000221a90000201c700001e35000001c63900001aa770000190000000176c9000015ec80000147f3000013240000011da5000010a1900000f79200000e60700000d56f00000c5c100000b6f400000a900000009bdc000008f800000083e4000007900000006ecc000006541000005c57000005407000004c4a000004519000003e6d00000384000000328b000002d48000002871000002400000001fef000001c390000018d80000015c7000001301000001081000000e42000000c40000000a760000008e000000077a00000064000000052e0000004410000003750000002c70000002340000001b90000001530000001000000000bd00000008800000005f00000004000000002900000001900000000e000000007000000003000000001000000000 >>> (36 * v)) % 68719476736
  | _ => 0
theorem valid : TableOK U 3 900 := tableOK_of_check (by decide +kernel)
end Koala73.Filtration.Third7101
end
/- Outside71 -/
section
/- The finite avoidance step is adapted from VaultAvoid73 for four variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration.Third7101
open Geometry MvPolynomial Finset Koala73.Slices
open scoped Polynomial Classical
abbrev Forms := Form Generic 3
variable {P Q R h : Forms}
variable {S : Set (Fin (3+1) → Generic)}
def vanishes71 (S : Set (Fin (3+1) → Generic)) (P : Forms) : Prop :=
  ∀ z ∈ S, aeval z P = 0
end Koala73.Filtration.Third7101
end
end
/- PivotCount71 -/
section
set_option autoImplicit false
namespace Koala73.Pivot7101
open Finset
def gap (W b c d : ℕ) : ℕ :=
  let s := W-(b+2*c+3*d)
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def count (W m a b c d : ℕ) : ℕ :=
  m-(a+min (3*a) (gap W b c d))
def bill (W m : ℕ) : ℕ :=
  ∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1),
    if b+2*c+3*d ≤ W then ∑ a ∈ range m, count W m a b c d else 0
end Koala73.Pivot7101
end

/- PivotUnit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
structure Jet (R : Type*) where
  t : R
  u : R
  v : R
  w : R
  z : R
namespace Jet
variable (J : Jet R)
def raw (h a b c d : ℕ) : R := J.t^h * J.u^a * J.v^b * J.w^c * J.z^d
def L := J.u-J.t*J.v
def M := J.L + J.t^2*J.w
def N := J.M - J.t^3*J.z
structure Hit (J : Jet R) : Prop where
  first : J.t ∣ J.u
  next : J.t^2 ∣ J.L
  third : J.t^3 ∣ J.M
  fourth : J.t^4 ∣ J.N
inductive Window (l r e : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) : Window l r e (J.raw h a b c d)
  | zero : Window l r e 0
  | add {x y : R} : Window l r e x → Window l r e y → Window l r e (x+y)
  | sub {x y : R} : Window l r e x → Window l r e y → Window l r e (x-y)
theorem raw_mul (h a b c d k e f g l : ℕ) :
    J.raw h a b c d * J.raw k e f g l = J.raw (h+k) (a+e) (b+f) (c+g) (d+l) := by
  simp only [raw,pow_add]
  ring
variable {J} {l r e l' r' e' : ℕ} {x y : R}
theorem Window.mul (hx : J.Window l r e x) (hy : J.Window l' r' e' y) :
    J.Window (l+l') (r+r') (e+e') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega)
theorem Window.expand (hx : J.Window l r e x) (hr : r ≤ r') (he : e' ≤ e) :
    J.Window l r' e' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h))
def Cert (J : Jet R) (a b c s k : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.Window (b+2*c) (b+2*c+s) (c+1) (x-J.raw 0 a b c 0)
theorem Cert.mul {p q v w f : ℕ} (hu : J.Cert a b c s k) (hv : J.Cert p q v w f) :
    J.Cert (a+p) (b+q) (c+v) (s+w) (k+f) := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.Window (b+2*c) (b+2*c+s) c (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hq : J.Window (q+2*v) (q+2*v+w) v y := by
    have ht : J.Window (q+2*v) (q+2*v+w) v (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _)).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
  exact h₃
theorem Cert.spare (hu : J.Cert a b c s k) (hs : s ≤ i) : J.Cert a b c i k := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl⟩
end Jet
end Koala73.Pivot7101
end
end

/- PivotSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.one (hp : J.Hit) : J.Cert 1 0 0 1 1 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))
theorem Hit.two (hp : J.Hit) : J.Cert 1 0 0 2 2 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.three (hp : J.Hit) : J.Cert 1 0 0 3 3 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.cross (hp : J.Hit) : J.Cert 1 1 0 1 2 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.tall (hp : J.Hit) : J.Cert 1 1 0 2 3 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.high (hp : J.Hit) : J.Cert 1 0 1 2 3 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide))
theorem Hit.cubic (hp : J.Hit) : J.Cert 1 2 0 1 3 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide))
end Jet
end Koala73.Pivot7101
end
end

/- PivotPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.plain (hp : J.Hit) (a b c s : ℕ) : J.Cert a b c s 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp.first _) _) _
theorem Cert.join {p q v w x y z i j : ℕ}
    (h₁ : J.Cert 1 p q v w) (h₂ : J.Cert a b c s k)
    (hb : b+p=x) (hc : c+q=y) (hs : s+v ≤ z) (hk : k+w=i) (ha : a+1=j) :
    J.Cert j x y z i := by
  subst x y i j
  exact (h₂.mul h₁).spare hs
theorem Hit.pack (hp : J.Hit) (ha : k ≤ 3*a) (hs : k ≤ 3*s)
    (hb : k ≤ s+b+c) (hc : 4*k ≤ 6*s+3*b) : J.Cert a b c s k := by
  induction a generalizing b c s k with
  | zero =>
    rw [show k=0 by omega]
    exact hp.plain _ _ _ _
  | succ a ih =>
    by_cases h : k < 3
    · interval_cases k
      · exact hp.plain _ _ _ _
      · exact hp.one.join (hp.plain a b c 0) rfl rfl (by omega) rfl rfl
      · by_cases h₂ : 2 ≤ s
        · exact hp.two.join (hp.plain a b c 0) rfl rfl h₂ rfl rfl
        exact hp.cross.join (hp.plain a (b-1) c 0) (by omega) rfl (by omega) rfl rfl
    by_cases h₂ : 2 ≤ b
    · exact hp.cubic.join (ih (b:=b-2) (c:=c) (k:=k-3) (s:=s-1)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    by_cases h₁ : 1 ≤ c
    · exact hp.high.join (ih (b:=b) (c:=c-1) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        rfl (by omega) (by omega) (by omega) rfl
    by_cases h₀ : 1 ≤ b
    · exact hp.tall.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    exact hp.three.join (ih (b:=b) (c:=c) (k:=k-3) (s:=s-3)
      (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) (by omega) rfl
end Jet
end Koala73.Pivot7101
end
end

/- PivotExchange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R} {F : Type*} [Field F] [Algebra F R]
variable (S : Submodule F R)
theorem Window.mem {l r e : ℕ} {x : R} (hx : J.Window l r e x)
    (hs : ∀ h a b c d, l ≤ b+2*c+3*d → b+2*c+3*d ≤ r →
      (l = b+2*c+3*d → e ≤ c) → J.raw h a b c d ∈ S) : x ∈ S := by
  induction hx with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ => exact hs h a b c d h₁ h₂ h₃
theorem Hit.exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ W)
    (hh : count W m a b c d ≤ h)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ W →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let k := min (3*a) (gap W b c d)
  let s := W-(b+2*c+3*d)
  have hk : k ≤ 3*a ∧ k ≤ 3*s ∧ k ≤ s+b+c ∧ 4*k ≤ 6*s+3*b := by
    simp only [k,gap,s]
    omega
  obtain ⟨x,hx,he⟩ := hp.pack hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  have ht : J.Window (3*d) (3*d) 0 (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hm := he.mul ht
  rw [sub_mul,raw_mul,zero_add,zero_add] at hm
  have hd : x*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+k+h := by
      unfold count at hh
      unfold k
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,raw]
    exact mul_dvd_mul hx (by simp)
  have hn := hm.mem S (fun _ _ _ _ _ h₁ h₂ h₃ => hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃)
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hd hn
theorem Hit.reduce (hp : J.Hit)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ W → h < count W m a b c d → J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ W) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ W → W-(b+2*c+3*d) < i → W-c < j →
      J.raw h a b c d ∈ S from this (W+1) (W+1) _ _ _ _ _ hw (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃
      by_cases hh : h < count W m a b c d
      · exact hs _ _ _ _ _ h₁ hh
      apply hp.exchange S h₁ (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₄ h₅ h₆
      by_cases h₇ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₅ (by omega) (by omega)
      exact ih (W+1) _ _ _ _ _ h₅ (by omega) (by omega)
end Jet
end Koala73.Pivot7101
end
end

/- PivotPull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def shift (e : OutExp 3) : OutExp 3 :=
  e + Finsupp.single (localT 3) (3*e (localE 3))
theorem shift_inj : Function.Injective shift := by
  intro e f he
  have ha := congrArg (fun a : OutExp 3 => a (localE 3)) he
  simp [shift, localE, localT, localAux] at ha
  unfold shift at he
  rw [show e (localE 3) = f (localE 3) from ha] at he
  exact add_right_cancel he
theorem shift_monomial (e : OutExp 3) (x : F) :
    normalizeError 3 (monomial e x) = monomial (shift e) x := by
  conv_rhs => rw [shift,show x=x*1 by simp,← monomial_mul_monomial,← X_pow_eq_monomial]
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,map_mul,algHom_C,map_pow,map_prod]
  change C x * (normalizeError 3 (MvPolynomial.X (localT 3)) ^ e (localT 3) *
    (normalizeError 3 (MvPolynomial.X (localE 3)) ^ e (localE 3) *
      ∏ j : Fin 3, normalizeError 3 (MvPolynomial.X (localY j)) ^ e (localY j))) =
    C x * (MvPolynomial.X (localT 3) ^ e (localT 3) * (MvPolynomial.X (localE 3) ^ e (localE 3) *
      ∏ j : Fin 3, MvPolynomial.X (localY j) ^ e (localY j))) * MvPolynomial.X (localT 3) ^ (3*e (localE 3))
  simp only [normalizeError_T,normalizeError_E,normalizeError_Y,mul_pow,pow_mul]
  ring
def pull (F : Type*) [Field F] (m : ℕ) :
    LocalPolynomial F 3 →ₗ[F] (LowContactIndex 3 m → F) :=
  LinearMap.pi fun e => lcoeff F (shift e.val)
theorem pull_normalize (Q : LocalPolynomial F 3) (m : ℕ) :
    pull F m (normalizeError 3 Q) = lowContactCoefficients m Q := by
  classical
  rw [as_sum Q,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [shift_monomial]
  ext i
  change (monomial (shift e) (Q.coeff e)).coeff (shift i.val) = (monomial e (Q.coeff e)).coeff i.val
  simp only [coeff_monomial,shift_inj.eq_iff]
theorem pull_eq (x y : F) (P : DifferentialPolynomial F 3) (m : ℕ) :
    pull F m (normalizedLocalSubstitution 3 x y P) = localConstraintCoordinatesAt m x y P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled,AlgHom.comp_apply,pull_normalize]
  rfl
theorem pull_kill {P : LocalPolynomial F 3} (h : MvPolynomial.X (localT 3) ^ m ∣ P) :
    pull F m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  ext i
  change (MvPolynomial.X (localT 3)^m*Q).coeff (shift i.val) = 0
  rw [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
  intro he
  have hz := Finsupp.single_le_iff.mp he
  have ht := i.property
  rw [localContactOrder_eq] at ht
  simp [shift] at hz
  omega
end Koala73.Pivot7101
end
end

/- PivotHit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def here (F : Type*) [Field F] : Jet (LocalPolynomial F 3) :=
  ⟨MvPolynomial.X (localT 3),localCorrection 3 + MvPolynomial.X (localT 3) ^ 4 * MvPolynomial.X (localE 3),
   MvPolynomial.X (localY (0 : Fin 3)),MvPolynomial.X (localY (1 : Fin 3)),MvPolynomial.X (localY (2 : Fin 3))⟩
theorem here_hit (F : Type*) [Field F] : (here F).Hit := by
  have hu : (here F).u = (here F).t * (here F).v - (here F).t^2 * (here F).w +
      (here F).t^3 * (here F).z + (here F).t^4 * MvPolynomial.X (localE 3) := by
    simp [here,localCorrection,Fin.sum_univ_succ]
    ring
  constructor
  · refine ⟨(here F).v-(here F).t*(here F).w+(here F).t^2*(here F).z+
      (here F).t^3*MvPolynomial.X (localE 3),?_⟩
    rw [hu];ring
  · refine ⟨-(here F).w+(here F).t*(here F).z+(here F).t^2*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.L,hu];ring
  · refine ⟨(here F).z+(here F).t*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.M,Jet.L,hu];ring
  · refine ⟨MvPolynomial.X (localE 3),?_⟩
    rw [Jet.N,Jet.M,Jet.L,hu];ring
theorem weight_eq (e : InExp 3) : fullDerivativeJetWeight e =
    e (some 1)+2*e (some 2)+3*e (some 3) := by
  rw [← weight_in]
  simp [wt,inJet,Fin.sum_univ_succ]
  omega
theorem normalized (e : InExp 3) (c : F) :
    normalizedLocalSubstitution 3 0 0 (monomial e c) =
      c • (here F).raw (e none) (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3)) := by
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,Fin.prod_univ_succ,
    map_mul,algHom_C,map_pow,normalizedLocalSubstitution_X,normalizedLocalSubstitution_Y_zero,
    map_zero,zero_add,normalizedLocalSubstitution_Y_succ,Algebra.smul_def,algebraMap_eq,Jet.raw]
  simp [here,mul_assoc]
end Koala73.Pivot7101
end
end

/- PivotRows71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Classical
variable {F : Type*} [Field F]
abbrev Row := Σ _d : ℕ, Σ _c : ℕ, Σ _b : ℕ, Σ _a : ℕ, ℕ
def keys (W m : ℕ) : Finset Row :=
  (range (W+1)).sigma fun d => (range (W+1)).sigma fun c =>
    (range (W+1)).sigma fun b => if b+2*c+3*d ≤ W then
      (range m).sigma fun a => range (count W m a b c d) else ∅
theorem card_keys (W m : ℕ) : (keys W m).card = bill W m := by
  simp [keys,bill,card_sigma,apply_ite Finset.card]
theorem key (hw : b+2*c+3*d ≤ W) (hh : h < count W m a b c d) :
    (⟨d,c,b,a,h⟩ : Row) ∈ keys W m := by
  simp only [keys,mem_sigma,mem_range,ite_eq_left hw]
  unfold count at *
  omega
def rowValue (F : Type*) [Field F] (m : ℕ) (i : Row) : LowContactIndex 3 m → F :=
  pull F m ((here F).raw i.2.2.2.2 i.2.2.2.1 i.2.2.1 i.2.1 i.1)
def hull (F : Type*) [Field F] (W m : ℕ) :=
  Submodule.span F (Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
instance (F : Type*) [Field F] (W m : ℕ) : Module.Finite F (hull F W m) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
theorem reach (hw : b+2*c+3*d ≤ W) :
    pull F m ((here F).raw h a b c d) ∈ hull F W m := by
  let S := (hull F W m).comap (pull F m)
  change (here F).raw h a b c d ∈ S
  refine (here_hit F).reduce (m:=m) S ?_ ?_ hw
  · intro r hr
    change pull F m r ∈ hull F W m
    rw [pull_kill hr]
    exact Submodule.zero_mem _
  intro h a b c d hw hh
  exact Submodule.subset_span (s:=Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
    ⟨⟨_,key hw hh⟩,rfl⟩
end Koala73.Pivot7101
end
end

/- PivotRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m B W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F] {ι κ : Type*} [Fintype κ]
theorem at_zero (Q : DifferentialPolynomial F 3)
    (hw : ∀ u ∈ Q.support, fullDerivativeJetWeight u ≤ W) :
    localConstraintCoordinatesAt m 0 0 Q ∈ hull F W m := by
  rw [←pull_eq,as_sum Q,map_sum,map_sum]
  apply Submodule.sum_mem
  intro e he
  rw [normalized,map_smul]
  apply Submodule.smul_mem
  apply reach
  rw [← weight_eq]
  exact hw _ he
theorem translate (x y : F) (Q : DifferentialPolynomial F 3) :
    localConstraintCoordinatesAt m x y Q =
      localConstraintCoordinatesAt m 0 0 (globalPointTranslation x y Q) := by
  have hc (a b : F) (P : DifferentialPolynomial F 3) :
      localConstraintCoordinatesAt m a b P =
      lowContactCoefficients m (localConstraintAt m a b P) := by
    ext r
    change (unscaledLocalSubstitution 3 a b P).coeff r.val =
      (projectLowContact m (unscaledLocalSubstitution 3 a b P)).coeff r.val
    simp [coeff_projectLowContact,r.property]
  rw [hc,localConstraintAt_eq_zero_globalPointTranslation,hc]
open Filtration
variable {x : ι ↪ F} {y : ι → F} {a : F} {g D : ℕ}
end Koala73.Pivot7101
end
end

/- PivotFeeClosed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Koala73.Pivot7101.Fee
open Finset
def ramp (t : ℕ) : ℕ := (t*t+3*t+4)/6
def wedge (t : ℕ) : ℕ := (2*t^3+15*t^2+30*t+25)/72
theorem ramp_step (t : ℕ) : ramp (t+3) = ramp t + (t+3) := by
  unfold ramp
  ring_nf
  omega
theorem wedge_step (t : ℕ) : wedge (t+2) = wedge t + ramp (t+2) := by
  obtain ⟨n,i,hi,rfl⟩ : ∃ n i, i < 6 ∧ t = 6*n+i :=
    ⟨t/6,t%6,by omega, by omega⟩
  interval_cases i <;> unfold wedge ramp <;> ring_nf <;> omega
theorem ramp_sum (N t : ℕ) (ht : t ≤ N) :
    ∑ d ∈ range N, (t - 3*d) = ramp t := by
  induction N generalizing t with
  | zero => simp [show t = 0 by omega, ramp]
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    by_cases he : 3 ≤ t
    · obtain ⟨q,rfl⟩ : ∃ q, t = q+3 := ⟨t-3, by omega⟩
      rw [ramp_step, ← ih q (by omega)]
      congr 1
      exact sum_congr rfl fun i _ => by omega
    · have hz : ∑ d ∈ range N, (t - 3*(d+1)) = 0 :=
        sum_eq_zero fun d _ => by omega
      rw [hz, zero_add]
      interval_cases t <;> decide
theorem ramp_wedge (N t : ℕ) (ht : t ≤ N) :
    ∑ c ∈ range N, ramp (t - 2*c) = wedge t := by
  induction N generalizing t with
  | zero => simp [show t = 0 by omega, wedge]
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    by_cases he : 2 ≤ t
    · obtain ⟨q,rfl⟩ : ∃ q, t = q+2 := ⟨t-2, by omega⟩
      rw [wedge_step, ← ih q (by omega)]
      congr 1
      exact sum_congr rfl fun i _ => congrArg ramp (by omega)
    · have hz : ∑ c ∈ range N, ramp (t - 2*(c+1)) = 0 := by
        apply sum_eq_zero
        intro c _
        rw [show t - 2*(c+1) = 0 by omega]
        rfl
      rw [hz, zero_add]
      interval_cases t <;> decide
theorem wedge_sum (N t : ℕ) (ht : t ≤ N) :
    ∑ d ∈ range N, ∑ c ∈ range N, (t - 2*c - 3*d) = wedge t := by
  rw [sum_comm, ← ramp_wedge N t ht]
  exact sum_congr rfl fun _ _ => ramp_sum _ _ (by omega)
end Koala73.Pivot7101.Fee
end

/- PivotFeeNumber71 -/
section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
namespace Koala73.Pivot7101.Fee
open Finset
def levels (W h : ℕ) : ℕ :=
  let y := W-h
  let r := (2*h)/3
  (r+1) * ramp (y+1) + wedge (y-(r+1)/2) + wedge (y-(r+2)/2) - wedge y
def payout (m h : ℕ) : ℕ := if h = 0 then 0 else m+1-h-(h+2)/3
end Koala73.Pivot7101.Fee
end

/- PivotFeeRow71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Koala73.Pivot7101.Fee
open Finset
def admitted (W h b c d : ℕ) : ℕ :=
  if b+2*c+3*d ≤ W ∧ h ≤ gap W b c d then 1 else 0
def extent (y r c d : ℕ) : ℕ :=
  if c < y+1-3*d then min (y+r+1-2*c-3*d) (2*y+r+1-4*c-6*d) else 0
theorem restrict_range {«Y» N : ℕ} (hy : «Y» ≤ N) (f : ℕ → ℕ)
    (hf : ∀ a, «Y» ≤ a → f a = 0) :
    ∑ i ∈ range N, f i = ∑ i ∈ range «Y», f i := by
  symm
  apply sum_subset (range_mono hy)
  exact fun a _ ha => hf a (Nat.le_of_not_lt (mt mem_range.mpr ha))
theorem tally {n m : ℕ} (h : n ≤ m) :
    ∑ i ∈ range m, (if i < n then 1 else (0 : ℕ)) = n := by
  rw [restrict_range h _ (by intro i hi; simp only [ite_eq_right (Nat.not_lt_of_ge hi)])]
  calc
    _ = ∑ _i ∈ range n, (1 : ℕ) := sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
    _ = n := by simp
theorem admitted_sum (W h c d : ℕ) (hh : h ≤ W) :
    ∑ b ∈ range (W+1), admitted W h b c d = extent (W-h) (2*h/3) c d := by
  have hw : extent (W-h) (2*h/3) c d ≤ W+1 := by
    unfold extent
    split <;> omega
  rw [← tally hw]
  refine sum_congr rfl ?_
  intro b _
  apply if_congr _ rfl rfl
  unfold gap extent
  dsimp only
  split <;> omega
theorem extent_identity (y r c d «Y» : ℕ) (hy : «Y» = y+1-3*d) (hc : c < «Y») :
    extent y r c d + (y - 2*(«Y»-1-c) - 3*d) + c*2 =
      (r+«Y») + (y-(r+1)/2 - 2*(«Y»-1-c) - 3*d) + (y-(r+2)/2 - 2*(«Y»-1-c) - 3*d) := by
  unfold extent
  rw [ite_eq_left (by omega)]
  omega
theorem extent_row (y r d «Y» : ℕ) (hy : «Y» = y+1-3*d) :
    (∑ c ∈ range «Y», extent y r c d) + (∑ c ∈ range «Y», (y - 2*c - 3*d)) =
      (r+1)*«Y» + (∑ c ∈ range «Y», (y-(r+1)/2 - 2*c - 3*d)) +
      (∑ c ∈ range «Y», (y-(r+2)/2 - 2*c - 3*d)) := by
  have hs := sum_congr (s₁:=range «Y») rfl (fun c hc =>
    extent_identity y r c d «Y» hy (mem_range.mp hc))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_range_reflect (fun c => y-2*c-3*d),
    sum_range_reflect (fun c => y-(r+1)/2-2*c-3*d),
    sum_range_reflect (fun c => y-(r+2)/2-2*c-3*d),
    ← sum_mul, sum_range_id_mul_two, sum_const, card_range, Nat.nsmul_eq_mul] at hs
  have he : «Y»*(r+«Y») = (r+1)*«Y» + «Y»*(«Y»-1) := by
    cases «Y» with
    | zero => simp
    | succ «Y» => rw [Nat.add_sub_cancel]; ring
  omega
theorem wide_row (W h d : ℕ) (hh : h ≤ W) :
    let y := W-h
    let r := 2*h/3
    (∑ c ∈ range (W+1), ∑ b ∈ range (W+1), admitted W h b c d) +
      (∑ c ∈ range (W+1), (y - 2*c - 3*d)) =
      (r+1)*(y+1-3*d) + (∑ c ∈ range (W+1), (y-(r+1)/2 - 2*c - 3*d)) +
      (∑ c ∈ range (W+1), (y-(r+2)/2 - 2*c - 3*d)) := by
  dsimp only
  simp_rw [admitted_sum W h _ d hh]
  have hy : W-h+1-3*d ≤ W+1 := by omega
  rw [restrict_range hy _ (by intro i hi; exact ite_eq_right (Nat.not_lt_of_ge hi)),
      restrict_range hy _ (by intro i hi; omega),
      restrict_range hy _ (by intro i hi; omega),
      restrict_range hy _ (by intro i hi; omega)]
  exact extent_row _ _ _ _ rfl
theorem layers (W h : ℕ) (hh : h ≤ W) :
    (∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1), admitted W h b c d)
      = levels W h := by
  have hs := sum_congr (s₁:=range (W+1)) rfl (fun d _ => wide_row W h d hh)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ramp_sum (W+1) _ (by omega), wedge_sum (W+1) _ (by omega),
    wedge_sum (W+1) _ (by omega), wedge_sum (W+1) _ (by omega)] at hs
  unfold levels
  dsimp only
  omega
end Koala73.Pivot7101.Fee
end

/- PivotFeeAge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Koala73.Pivot7101.Fee
open Finset
def charged (m g : ℕ) : ℕ := ∑ a ∈ range m, (m-(a+min (3*a) g))
theorem charged_base (m : ℕ) : charged m 0 = m*(m+1)/2 := by
  have ht : charged m 0 + (∑ a ∈ range m, a) = m*m := by
    unfold charged
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a ∈ range m, m := by
        refine sum_congr rfl ?_
        intro a ha
        have := mem_range.mp ha
        omega
      _ = m*m := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
  have hx := sum_range_id_mul_two m
  have hy : m*(m+1) + m*(m-1) = 2*(m*m) := by
    cases m with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel]; ring
  omega
theorem charged_step (m h : ℕ) (hh : 4*(h+1) ≤ 3*m) :
    charged m (h+1) + payout m (h+1) = charged m h := by
  have hx : charged m h + ((h+3)/3) = charged m (h+1) + (m-h) := by
    unfold charged
    rw [← tally (m:=m) (show (h+3)/3 ≤ m by omega), ← tally (m:=m) (Nat.sub_le m h),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    split_ifs <;> omega
  unfold payout
  rw [ite_eq_right (by omega)]
  omega
theorem amortize (m g : ℕ) (hg : 4*g ≤ 3*m) :
    charged m g + (∑ h ∈ range (g+1), payout m h) = m*(m+1)/2 := by
  induction g with
  | zero => simp [payout, charged_base]
  | succ g ih =>
    rw [sum_range_succ, add_comm _ (payout m (g+1)), ← add_assoc, charged_step m g hg]
    exact ih (by omega)
theorem parcel (W m b c d : ℕ) (hw : 4*W ≤ 3*m) :
    (if b+2*c+3*d ≤ W then ∑ a ∈ range m, count W m a b c d else 0) +
      (∑ h ∈ range (W+1), admitted W h b c d * payout m h) =
      admitted W 0 b c d * (m*(m+1)/2) := by
  by_cases ha : b+2*c+3*d ≤ W
  · have hg : gap W b c d ≤ W := by unfold gap; dsimp only; omega
    rw [ite_eq_left ha, restrict_range (Nat.succ_le_succ hg) _ (by
      intro h hh
      simp [admitted, show ¬ h ≤ gap W b c d by omega])]
    have he : (∑ h ∈ range (gap W b c d + 1), admitted W h b c d * payout m h) =
        ∑ h ∈ range (gap W b c d + 1), payout m h := by
      refine sum_congr rfl ?_
      intro h hh
      simp [admitted, ha, Nat.lt_succ_iff.mp (mem_range.mp hh)]
    rw [he, show admitted W 0 b c d = 1 by simp [admitted, ha], one_mul]
    exact amortize m _ (by omega)
  · simp [ha, admitted]
theorem total (W m : ℕ) (hw : 4*W ≤ 3*m) :
    bill W m + (∑ h ∈ range (W+1), levels W h * payout m h) =
      levels W 0 * (m*(m+1)/2) := by
  have he : (∑ h ∈ range (W+1), levels W h * payout m h) =
      ∑ h ∈ range (W+1), ∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1),
        admitted W h b c d * payout m h := by
    refine sum_congr rfl ?_
    intro h hh
    rw [← layers W h (Nat.lt_succ_iff.mp (mem_range.mp hh))]
    simp_rw [sum_mul]
  unfold bill
  rw [he, ← layers W 0 (Nat.zero_le _), sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro c _
  rw [sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun b _ => parcel W m b c d hw)
end Koala73.Pivot7101.Fee
end
/- PivotTailNumber71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
abbrev Pair := Σ _ : ℕ, ℕ
abbrev Triple := Σ _ : ℕ, Pair
abbrev Four := Σ _ : ℕ, Triple
theorem step (f : ℕ → ℕ) (k v : ℕ) (hk : 1 ≤ k) (h : f 0 = 0) :
    (∑ i ∈ range (v+k), f (v+k-k*i)) = f (v+k) + ∑ i ∈ range v, f (v-k*i) := by
  rw [show v+k=v+(k-1)+1 by omega,sum_range_succ',Nat.mul_zero,Nat.sub_zero,add_comm]
  congr 1
  rw [sum_range_add]
  have hu : ∀ i, f (v+(k-1)+1-k*(i+1)) = f (v-k*i) := by
    intro i
    rw [Nat.mul_succ]
    congr 1
    omega
  simp_rw [hu]
  rw [show (∑ i ∈ range (k-1), f (v-k*(v+i))) = 0 by
    apply sum_eq_zero
    intro i _
    rw [Nat.sub_eq_zero_of_le ((Nat.le_add_right v i).trans (Nat.le_mul_of_pos_left _ hk)),h]]
  rw [add_zero]

open scoped Classical
def pairs (v : ℕ) : Finset Pair := (range v).sigma fun b => range (v-b)
def triples (v : ℕ) : Finset Triple := (range v).sigma fun a => Tail.pairs (v-a)
def fours (v : ℕ) : Finset Four := (range v).sigma fun e => Tail.triples (v-2*e)
def shape (v : ℕ) : Finset Row := (range v).sigma fun s => fours (v-4*s)
theorem mem {v : ℕ} {x : Row} : x ∈ Tail.shape v ↔
    4*x.1 + 2*x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 < v := by
  simp only [Tail.shape,fours,Tail.triples,Tail.pairs,mem_sigma,mem_range]
  omega
theorem pair_cost (v : ℕ) : 2*(Tail.pairs v).card = v*(v+1) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [Tail.pairs,card_sigma,card_range] at ih ⊢
    have he := step (fun t => t) 1 n (by decide) rfl
    simp only [one_mul] at he
    rw [he]
    nlinarith
theorem triple_cost (v : ℕ) : 6*(Tail.triples v).card = v*(v+1)*(v+2) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [Tail.triples,card_sigma] at ih ⊢
    have he := step (fun t => (Tail.pairs t).card) 1 n (by decide) (by decide)
    simp only [one_mul] at he
    rw [he]
    nlinarith [pair_cost (n+1)]
theorem four_even (v : ℕ) : 3*(fours (2*v)).card = v*(v+1)^2*(v+2) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [fours,card_sigma] at ih ⊢
    rw [Nat.mul_succ,step (fun t => (Tail.triples t).card) 2 (2*n) (by decide) (by decide)]
    nlinarith [triple_cost (2*n+2)]
theorem four_odd (v : ℕ) : 6*(fours (2*v+1)).card = (v+1)*(v+2)*(2*v^2+6*v+3) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [fours,card_sigma] at ih ⊢
    rw [show 2*(n+1)+1=2*n+1+2 by omega,
      step (fun t => (Tail.triples t).card) 2 (2*n+1) (by decide) (by decide)]
    nlinarith [triple_cost (2*n+1+2)]
def f (v : ℕ) :=
  let n := v/2
  if v%2 = 0 then n*(n+1)^2*(n+2)/3 else (n+1)*(n+2)*(2*n^2+6*n+3)/6
theorem four_cost (v : ℕ) : (fours v).card = f v := by
  unfold f
  dsimp only
  split
  · have he := four_even (v/2)
    rw [show 2*(v/2)=v by omega] at he
    omega
  have he := four_odd (v/2)
  rw [show 2*(v/2)+1=v by omega] at he
  omega
end Koala73.Pivot7101.Tail
end
end

/- PivotTailKeys71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
def degree (x : Row) := x.2.2.2.1+x.2.2.1+x.2.1+x.1
def low (W m B : ℕ) := (keys W m).filter fun x => degree x ≤ B
def spare (W B : ℕ) (p : Row) : Row :=
  let s := p.1
  let d := p.2.1
  let c := p.2.2.1
  let b := W-(2*c+3*d+s)
  ⟨d,c,b,B+1-(b+c+d)+p.2.2.2.1,p.2.2.2.2⟩
theorem spare_inj (hw : 2*n ≤ W) (B : ℕ) :
    Set.InjOn (spare W B) (↑(shape n) : Set Row) := by
  rintro ⟨s,d,c,j,h⟩ hp ⟨s',d',c',j',h'⟩ hq he
  have hp' := mem.mp hp
  have hq' := mem.mp hq
  simp only at hp' hq'
  simp [spare] at he
  simp only [Sigma.mk.injEq,heq_eq_eq]
  omega
theorem spare_ok (hw : 2*n ≤ W) (hb : W ≤ B) (ht : B+1+n ≤ W+m)
    (p : Row) (hp : p ∈ shape n) :
    spare W B p ∈ keys W m ∧ ¬degree (spare W B p) ≤ B := by
  rcases p with ⟨s,d,c,j,h⟩
  have hz := mem.mp hp
  simp only at hz
  dsimp only [spare,degree]
  refine ⟨key (by omega) ?_,by omega⟩
  let b := W-(2*c+3*d+s)
  have hg : gap W b c d ≤ 3*s := by
    simp only [gap,b]
    omega
  unfold count
  unfold b at hg
  omega
theorem bound (hw : 2*n ≤ W) (hb : W ≤ B) (ht : B+1+n ≤ W+m) :
    (low W m B).card + (shape n).card ≤ bill W m := by
  rw [←card_keys,← card_filter_add_card_filter_not (s:=keys W m) (fun x => degree x ≤ B)]
  apply Nat.add_le_add_left
  rw [← card_image_iff.mpr (spare_inj hw B)]
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr (spare_ok hw hb ht p hp)
end Koala73.Pivot7101.Tail
end
end

/- PivotTailProject71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F]
abbrev Coords (F : Type*) (m : ℕ) := LowContactIndex 3 m → F
def sieve (F : Type*) [Field F] (m B : ℕ) : Coords F m →ₗ[F] Coords F m where
  toFun v i := if deg (outJet i.val) ≤ B then v i else 0
  map_add' v w := by ext i; simp only [Pi.add_apply];split <;> simp
  map_smul' a v := by ext i; simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp
theorem project (e : InExp 3) (x : F) (m B : ℕ) :
    sieve F m B (localConstraintCoordinatesAt m 0 0 (monomial e x)) =
      if totalJetDegree e ≤ B then localConstraintCoordinatesAt m 0 0 (monomial e x) else 0 := by
  ext i
  have hc : localConstraintCoordinatesAt m 0 0 (monomial e x) i =
      (localConstraintAt m 0 0 (monomial e x)).coeff i.val := by
    change (unscaledLocalSubstitution 3 0 0 (monomial e x)).coeff i.val =
      (projectLowContact m (unscaledLocalSubstitution 3 0 0 (monomial e x))).coeff i.val
    simp [coeff_projectLowContact,i.property]
  by_cases he : deg (outJet i.val) = totalJetDegree e
  · simp [sieve,he,ite_apply]
  rw [degree_out] at he
  rw [coeff_localConstraintAt_eq_zero_of_weight_ne 0
      (isWeightedHomogeneous_monomial jetDegreeWeight e x rfl) i.val he] at hc
  simp [sieve,hc,ite_apply]
def input (r : Row) : InExp 3 :=
  expOf ⟨degree r,![r.2.2.2.1,r.2.2.1,r.2.1,r.1],r.2.2.2.2⟩
theorem project_row (r : Row) : sieve F m B (rowValue F m r) =
    if degree r ≤ B then rowValue F m r else 0 := by
  have he : rowValue F m r = localConstraintCoordinatesAt m 0 0 (monomial (input r) 1) := by
    rw [←pull_eq,normalized,one_smul]
    rfl
  have hd : totalJetDegree (input r) = degree r := by
    rw [←degree_in,input,inJet_exp]
    simp [degree,deg,Fin.sum_univ_succ,add_assoc]
  rw [he,project,hd]
end Koala73.Pivot7101.Tail
end
end

/- PivotTailRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype κ]
def span (F : Type*) [Field F] (W m B : ℕ) : Submodule F (Coords F m) :=
  Submodule.span F (Set.range (fun i : ↥(low W m B) => rowValue F m i.val))
instance (F : Type*) [Field F] (W m B : ℕ) : Module.Finite F (Tail.span F W m B) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
theorem dim (F : Type*) [Field F] (W m B : ℕ) :
    finrank F (Tail.span F W m B) ≤ (low W m B).card := by
  unfold Tail.span
  rw [←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
theorem send : hull F W m ≤ (Tail.span F W m B).comap (sieve F m B) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,project_row]
  split
  · next hi =>
      apply Submodule.subset_span
      exact ⟨⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩,rfl⟩
  exact Submodule.zero_mem _
theorem small (Q : DifferentialPolynomial F 3)
    (hb : ∀ u ∈ Q.support, totalJetDegree u ≤ B)
    (hw : ∀ u ∈ Q.support, fullDerivativeJetWeight u ≤ W) :
    localConstraintCoordinatesAt m 0 0 Q ∈ Tail.span F W m B := by
  have hp := send (B:=B) (at_zero (m:=m) Q hw)
  rw [Submodule.mem_comap] at hp
  suffices sieve F m B (localConstraintCoordinatesAt m 0 0 Q) =
      localConstraintCoordinatesAt m 0 0 Q by rwa [this] at hp
  rw [as_sum Q,map_sum,map_sum]
  refine sum_congr rfl fun e he => ?_
  rw [project,ite_eq_left (hb _ he)]
theorem local_bound (a y : F) (P : κ → DifferentialPolynomial F 3)
    (hb : ∀ j u, u ∈ (P j).support → totalJetDegree u ≤ B)
    (hw : ∀ j u, u ∈ (P j).support → fullDerivativeJetWeight u ≤ W) :
    Matrix.rank (fun r j => localConstraintCoordinatesAt m a y (P j) r :
      Matrix (LowContactIndex 3 m) κ F) ≤ (low W m B).card := by
  classical
  let M : Matrix (LowContactIndex 3 m) κ F := fun r j => localConstraintCoordinatesAt m a y (P j) r
  change M.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans (Tail.dim F W m B)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change localConstraintCoordinatesAt m a y (P j) ∈ Tail.span F W m B
  rw [translate]
  apply small
  · exact fun _ h => totalJetDegree_le_of_mem_globalPointTranslation_support a y (hb j) h
  intro u hu
  exact mem_restrictWeightAtMost.mp
    (globalPointTranslation_mem_restrictWeightAtMost (w := jetDerivativeWeight)
      (by simp) (by simp) a y (mem_restrictWeightAtMost.mpr (hw j))) u hu
open Filtration
theorem rank_floor [Fintype ι] (x : ι ↪ F) (y : ι → F)
    (W B L D m : ℕ) :
    srcCost 3 W B L D ≤ Fintype.card ι * (low W m B).card +
      finrank F (layer x y 3 m W B D L) := by
  let V := domain F 3 W B D L
  let f := record x y 3 m
  let b := Module.finBasis F V
  let M : Matrix (ι × LowContactIndex 3 m) (Fin (finrank F V)) F :=
    fun i j => f (b j).val i
  have he : V.map f = Submodule.span F (Set.range M.col) := by
    rw [←LinearMap.range_domRestrict,LinearMap.range_eq_map,←b.span_eq,
        Submodule.map_span,←Set.range_comp]
    rfl
  rw [←domain_dim F,splitting V f,he,←Matrix.rank_eq_finrank_span_cols]
  refine Nat.add_le_add_right ((Matrix.rank_prod_rows_le_sum _).trans ?_) _
  rw [←Finset.card_univ,←smul_eq_mul,←Finset.sum_const]
  apply sum_le_sum
  intro i _
  have hs : ∀ j u, u ∈ (b j).val.support → u ∈ source 3 W B L D :=
    fun j _ h => (mem_restrictSupport_iff F).mp (b j).property h
  exact Tail.local_bound (m:=m) (x i) (y i) (fun j => (b j).val)
    (fun j u h => (source_bounds (hs j u h)).1)
    (fun j u h => (source_bounds (hs j u h)).2.1)
variable {x : ι ↪ F} {y : ι → F} {a : F} {g D : ℕ}
theorem budget [Fintype ι] (ha : ∀ i, x i≠a) {E M : ℕ} (fee : ℕ → ℕ)
    (h : ∀ t ≤ M, ∀ i < E-g*t, finrank F
      ((layer x y 3 m W B D (i+1)).map (face 3 a).toLinearMap) ≤ fee t)
    (hlast : fee M=0 ∨ E ≤ g*M) :
    srcCost 3 W B E D ≤ Fintype.card ι * (low W m B).card +
      g * ∑ j ∈ range M, fee j := by
  refine (Tail.rank_floor x y W B E D m).trans (Nat.add_le_add_left ?_ _)
  apply bill_layers (fun l => finrank F (layer x y 3 m W B D l)) fee g E M
    (layer_zero x y 3 m W B D) _ hlast
  exact fun t ht i hi => (advance ha).trans (Nat.add_le_add_right (h t ht i hi) _)
end Koala73.Pivot7101.Tail
end
end

/- PivotTailRange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot7101.Tail
open MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Filtration Module Geometry
open scoped Classical
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W B m D L g t E A : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F}
variable {S : Set (Fin (3+1) → F)} {M : ℕ}
theorem deep_form [Infinite F]
    (ha : ∀ i, x i≠a) (hz : realized x y a D A S) (hd : A≤D+g)
    (hm : Fintype.card ι * (low W m B).card + g*(M*srcCost 3 W B 1 0) <
        srcCost 3 W B (m*A) D) :
    ∃ p : Form F 3, p≠0 ∧ cap W B p ∧ ∀ z ∈ S, p ∈ thick z (M+1) := by
  by_contra! hn
  let fee : ℕ → ℕ := fun t => if t < M then srcCost 3 W B 1 0 else 0
  have he : ∑ j ∈ range M, fee j = M*srcCost 3 W B 1 0 := by
    rw [sum_congr rfl (g:=fun _ => srcCost 3 W B 1 0) (fun j hj => ite_eq_left (mem_range.mp hj)),
      sum_const,card_range,smul_eq_mul]
  apply hm.not_ge
  rw [←he]
  apply Tail.budget (y:=y) ha fee _ (Or.inl (ite_eq_right (lt_irrefl M)))
  intro t ht i hi
  by_cases hv : t<M
  · rw [show fee t=srcCost 3 W B 1 0 from ite_eq_left hv,←domain_dim F]
    refine le_trans (Submodule.finrank_mono
      (t:=(domain F 3 W B 0 1).map (face 3 a).toLinearMap) ?_) (Submodule.finrank_map_le _ _)
    intro p hp
    have hs := projected ha hz hd (by omega : i+1+g*t≤m*A) hp
    exact ⟨_,embed_cap hs.1,face_embed _ _⟩
  have ht' : t=M := by omega
  subst t
  have hbot : (layer x y 3 m W B D (i+1)).map (face 3 a).toLinearMap=⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    have h := projected ha hz hd (by omega : i+1+g*M≤m*A) hp
    have h₀ : p=0 := by
      by_contra h₀
      obtain ⟨z,hz,hne⟩ := hn p h₀ h.1
      exact hne (h.2 z hz)
    rw [h₀];exact Submodule.zero_mem _
  rw [hbot,finrank_bot]
  exact Nat.zero_le _
attribute [local irreducible] srcCost low
end Koala73.Pivot7101.Tail
end
end
/- ShortJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot7101.Tail.Short
open Finset Filtration
attribute [local irreducible] bill srcCost
def net (h : ℕ) := Fee.levels 35 h * Fee.payout 66 h
def partialSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => partialSum n a + net (a+n)
theorem net_prefix (n a : ℕ) :
    ∑ h ∈ range (a+n), net h = (∑ h ∈ range a, net h) + partialSum n a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [← Nat.add_assoc, sum_range_succ, ih, partialSum, Nat.add_assoc]
theorem gross : ∑ h ∈ range 36, net h = 1302575 := by
  change ∑ h ∈ range (0+36), net h = _
  rw [net_prefix, sum_range_zero, zero_add]
  decide +kernel
theorem initial : Fee.levels 35 0 = 1581 := by decide +kernel
private theorem compress (v x t : ℕ) (h : v+x=t*(66*(66+1)/2))
    (hx : x=1302575) (ht : t=1581) : v=2193016 := by omega
theorem small_bill : Pivot7101.bill 35 66 = 2193016 :=
  compress _ _ _ (Fee.total 35 66 (by decide)) gross initial
theorem extra : (Tail.shape 11).card = 722 := by
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
theorem reduced : (low 35 66 89).card ≤ 2192294 := by
  have h := bound (W:=35) (m:=66) (B:=89) (n:=11) (by decide) (by decide) (by decide)
  exact (show ∀ k x y : ℕ, k + x ≤ y → x = 722 → y = 2193016 → k ≤ 2192294 by intros;omega)
    _ _ _ h extra small_bill
theorem small_source : srcCost 3 35 89 11778360 131072 = 574737730528 := by
  rw [← fastSource_eq Filtration.Third7101.valid (by decide)]
  decide +kernel
end Koala73.Pivot7101.Tail.Short
end
/- GlenPacket71 -/
section
set_option autoImplicit false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a : ℕ}
theorem Sprig7101.strand_inj (hg : Sprig7101 r g t a) (d : ℕ) :
    Set.InjOn (strand d g) (t:Set K) := by
  intro x hx y hy he
  have hu := congrFun he 0
  simp only [strand,Fin.val_zero,Polynomial.hasseDeriv_zero,LinearMap.id_apply] at hu
  exact hg.inj hx hy (injGeneric hu)
theorem Sprig7101.sample71 (hg : Sprig7101 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) 131072 178460
      (strand 3 g '' (t : Set K)) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := hv
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (hm z hz)
  refine ⟨(g z).map pin,s,strand_eq _ _ _,Polynomial.natDegree_map_le.trans
    ((hg.degree z hz).trans hd),he,?_⟩
  intro i hi
  change ((g z).map pin).eval (pin (P1.node i)) = _
  rw [Polynomial.eval_map_apply,(mem_filter.mp (hs hi)).2]
theorem Sprig7101.exactSample71 (hg : Sprig7101 r g t a)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) a 178460
      (strand 3 g '' (t : Set K)) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := hv
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (hm z hz)
  refine ⟨(g z).map pin,s,strand_eq _ _ _,Polynomial.natDegree_map_le.trans
    (hg.degree z hz),he,?_⟩
  intro i hi
  change ((g z).map pin).eval (pin (P1.node i)) = _
  rw [Polynomial.eval_map_apply,(mem_filter.mp (hs hi)).2]
attribute [local irreducible] Pivot7101.bill srcCost
open Pivot7101.Tail
private theorem glen_credit (x y z w : ℕ) (hn : x=262144) (hc : y≤2192294) (hs : z=574737730528) :
    x*y+47388*(0*w)<z := by
  rw [hn,hs,zero_mul,mul_zero,Nat.add_zero]
  omega
theorem Sprig7101.short_jet71 (hg : Sprig7101 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    ∃ f : Forms, f ≠ 0 ∧ cap 35 89 f ∧ vanishes71 (strand 3 g '' (t:Set K)) f := by
  have h : Fintype.card I * (low 35 66 89).card + 47388*(0*srcCost 3 35 89 1 0) <
      srcCost 3 35 89 (66*178460) 131072 :=
    glen_credit _ _ _ _ (show Fintype.card I = 262144 from IRSProfile.card_index)
      Short.reduced Short.small_source
  obtain ⟨p,hp,hc,hv⟩ := Pivot7101.Tail.deep_form (m:=66) (B:=89) (W:=35) (M:=0) pins_away (hg.sample71 hd hm)
    (by decide : 178460 ≤ 131072+47388) h
  exact ⟨_,hp,hc,fun x hx => thick_one.mp (hv x hx)⟩
end Koala73.Slices.Orbit
end
end

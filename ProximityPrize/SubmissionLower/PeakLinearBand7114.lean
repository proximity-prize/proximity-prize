import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.LinearGraph
set_option Elab.async false
set_option linter.all false
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_slope5_15_0 : List Node := unpackNodes 1 192 7 17 32 1 10173917 0x490ff946887943f9f94165793e48780021803c28f939817936d3f93420f93168f92e4af80000002be7f92920f92605f823897920b4f91ddc791afff9181ff9153df91257f90f6f790c85790998f906aa7903bb7900ca79825bf9734af7 (unpackNodes 1 580 10 20 76 3658 10866903 0x2b53dadbad0d5b6eb31d6dbac7d2b6eafc8adaabdaab6eae062dbab228b6eaa066daaa512b6ea775adba9617b6ea2862daa84dfb6e9ed16dba70edb6e9888adaa59b8b6e932a6dba3e7db6e8ae2edaa1e5cb6e83052db9f81ab6e77b1eda9ca3fb6e6bf6edb992c7b6e5cab2db94becb6a49f6edb8fc28b6d1ac356d3a4694c02de443c2e1473cce457d3021b4b2d45a6847a37c864c0db9f52f0009d000d96c130359744c053d2c781fb192dccf2292f28e843cc281f03c322964c0c4cdd300972d0ec9a6ccf42f2544c06e388b5125981e8b397d302b8e94bc00000002a7244c0a40712f0ffeb1e45e960b6265d54c075efcf2074370f48d6c53021c364c01957c3b19a283d0799c930113f12d42cfd07a1acf74c0636752f ([]))
private theorem card_slope5_15_0 : Card 15 5 177000 87813 1238002 2387 12629690145435498799233 := by
  have hp : pageMix 15 5 177000 87813 1238002 2387 0 10173425 ns_slope5_15_0=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope5_15_0_0 : Coverage 15 5 177000 87813 87813 87813 5 5 1238002 2387 12629690145435498799233 1966065 2044000 0 0 :=
  agree (xs:=[⟨173152,3672,2043999,32136685065038241415,31283⟩]) (by decide +kernel)
theorem slope_5_15_0 : FlexibleCoverage 15 5 1966065 2044000 0 0 :=
  .of_card card_slope5_15_0 cvslope5_15_0_0
private def ns_slope5_15_1 : List Node := unpackNodes 119 425 2 17 26 1 10562775 0x1d299385046b8c8cb309854a2e10c56314a35f13192233e241c1878bf0da1118c942c1d84ca8884be0dd6415f74214b02c5e02be20000a317538ec0 (unpackNodes 60 25456 10 20 78 3137 11086420 0x293d8299a4725a62909be98a3d6fa628e08a98a327fa628b20a98a2620a6287d4a98a180fa628413298a07fea627fc5a989f588a627ad0e989e036a627512e989c76da626e60a989aa70a6266852989884ca625d3ba9895fcda62522d698932c9a6644e8a988f525a6234e42988ae88a622167a988585aa60f9fe92e327b13c813ea00026b022d8c44acf11ab871e43eacc3d2febe3c8bc218f12e7733c8b6c00f20e2f50f0613a8792c0733c884fb8b503ae5004a83a4f1294093c80c634001eee82d89c2bcf1147a61e42d9e83d24f443c88e80cf12286e3c884f24f2091780f041dc4791e81f3c858398b500cab0046dd2cf11a0513c800000001233a2d85aac0f10a5711e4120503d134d43c845ad8f102c4f0f409e003d0218e0f00771c3d ([]))
private theorem card_slope5_15_1 : Card 15 5 177000 86885 1346110 3517 12411476819544786034502 := by
  have hp : pageMix 15 5 177000 86885 1346110 3517 0 10562283 ns_slope5_15_1=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope5_15_1_0 : Coverage 15 5 177000 86885 86885 86885 5 5 1346110 3517 12411476819544786034502 1966065 2044000 1 1 :=
  agree (xs:=[⟨172917,3652,2043999,31436661687164734873,31764⟩]) (by decide +kernel)
theorem slope_5_15_1 : FlexibleCoverage 15 5 1966065 2044000 1 1 :=
  .of_card card_slope5_15_1 cvslope5_15_1_0
private def ns_slope5_15_2 : List Node := unpackNodes 118 279 2 17 26 1 10855026 0x1be8d35e0466044c2569712d2c0d4526649ad89241621ad23e4b4735f0d0491779a29cd449df07dad0d1ca152e81f8282a1902a8c000065316b8924 (unpackNodes 59 24607 10 20 78 3101 11360841 0x28a0ea91a2382a4687a1291a193aa4684e7691a0da6a4680e6690a0094a467e58e919f1b8a467a61a919e0c4a4674eea909cd53a4670a0e919b6e3a466a9729199cdaa4662ada9097e7aa465b56e9195ac3a4651a2e9193083a4645472908fe3ca46385da918c1e6a4627cee9187914a4613c2a9181da8a40f35b12b312e03c0133e800259182d0bf034ef19f831e03d2c03d2e66d3bcb6bb8ef2cef23bcb1474f00dcbd0f05e204782a7c63bc80fc8b40358a000a3550f027b693bc0bb54001dc712d096adcef13b5a1e02c0983d237403bc891f8ef213123c07f2d4ef08b950f03f014781d1fb3bc549dcb400aa900469074ef18c113bc0000001113212cc56c78f009b361dc10fc03d1243a3bc421e8ef029180f408d683c01ebd0f006c543d ([]))
private theorem card_slope5_15_2 : Card 15 5 177000 85901 1435001 3249 12135328995178767420640 := by
  have hp : pageMix 15 5 177000 85901 1435001 3249 0 10854534 ns_slope5_15_2=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope5_15_2_0 : Coverage 15 5 177000 85901 85901 85901 5 5 1435001 3249 12135328995178767420640 1966065 2044000 2 2 :=
  agree (xs:=[⟨172624,3627,2043999,30705501491707099503,31541⟩]) (by decide +kernel)
theorem slope_5_15_2 : FlexibleCoverage 15 5 1966065 2044000 2 2 :=
  .of_card card_slope5_15_2 cvslope5_15_2_0
private def ns_slope5_15_5 : List Node := unpackNodes 1 177 7 17 32 1 10597331 0x41bf753f6e753d17753abbf537e2f4001f8035f575338af5311b752ea7f52c8df62955f4000000272e7524aa752222f51f97751d09751a787517e3f5154cf512da761012f50d75750ad67508357505937502eff5004bf58fa5f57063f4 (unpackNodes 1 551 10 20 76 3543 11235471 0x29bbdac4a6a67b1299656c4a6079b1295d3ec3a554cb1293caec4a48a6b12906cec4a3697b0e8c97ac4a29e3b128833ec4a136cb0e83272c4a015ab127d4dec49e81fb12759b2c39caabb126e83ec49a802b12643b6c397effb1259e82c494e0fb124c832c491009b0e3c622c48cc4db1228ceec4872dab0d0af956336d7549c29890382b8a73b4d5c0d261f8552bc5541077341ca498cceed250009f000cb5d92731e644984df54741d7952c4c10c12625cbc3a8267943c2e7a1498b61cd2608ba70e48f4eced2b81b49865938af10e7d1d8a5d35272804b494000000026f2149896c41260e8291d057780b2230914986b890ea069e60ec812f9271eb0149816fb039174333b06e8f1270f9972bc28abc761836c49859ec126 ([]))
private theorem card_slope5_15_5 : Card 15 5 177000 85055 1379129 2587 11691528546398903080591 := by
  have hp : pageMix 15 5 177000 85055 1379129 2587 0 10596840 ns_slope5_15_5=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope5_15_5_0 : Coverage 15 5 177000 85055 85055 85055 5 5 1379129 2587 11691528546398903080591 1966065 2044000 5 5 :=
  agree (xs:=[⟨171944,3569,2043999,30094312601660311648,42523⟩]) (by decide +kernel)
theorem slope_5_15_5 : FlexibleCoverage 15 5 1966065 2044000 5 5 :=
  .of_card card_slope5_15_5 cvslope5_15_5_0
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_slope6_17_0 : List Node := unpackNodes 277 924 2 18 24 1 14699445 0x65fc561c715d7cd596fa54a89502314b8a946e05425fe3d53538771338b92e92129b06247491f5711a301150050fd660a8750545900001b13a8 (unpackNodes 1 402 11 21 81 6676 16204195 0xcd316e85cd117684cd10f684cd2fde85cd0fd684cd0f3684cd0e8684cd2d4685c9b0de84c896ce84c85d3684c83dde85c7dc5684c7943684c7463684c7102e85c695c684c631e684c5c4de84c56be685c4caee84c43b4e84c39cee84c30bbe85c22b9e84c1539684c07fd685bf53de84be23be84bccc3684bb631e85b98a2e845c12b3424c553ab70f0cc0893cbbb22c4b8682b72ce9a99f1e03a1164a9d4ab74a0212b649951ab748e8fab61cf7b9152b6491a147a8f2b638d2e22b0e32f88b463b4ab6458a92b70da6688936e5422c43c8c2b7282121a01a88d11541c312b7408b62b63f6de2b73e0a92b618671915244869a13b2622b62e28022b0b6a808b37cef2b636074ab70a84208a2964922b31e4fab71cc979a012b3b1152d29b2b72a7f62b6104351160fc051150f49b9150ed071150e5471150dd5b91500000000 ([]))
private theorem card_slope6_17_0 : Card 17 6 177000 83463 1295150 3035 26604252706201488185184 := by
  have hp : pageMix 17 6 177000 83463 1295150 3035 0 14698954 ns_slope6_17_0=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope6_17_0_0 : Coverage 17 6 177000 83463 83463 83463 6 6 1295150 3035 26604252706201488185184 2228207 2348000 0 0 :=
  agree (xs:=[⟨171946,3133,2335164,33625039485643196068,27843⟩,⟨170856,3035,2347999,33705262213511532829,29178⟩]) (by decide +kernel)
theorem slope_6_17_0 : FlexibleCoverage 17 6 2228207 2348000 0 0 :=
  .of_card card_slope6_17_0 cvslope6_17_0_0
private def ns_slope6_17_6 : List Node := unpackNodes 271 637 2 18 24 1 14883445 0x60fb95d48a58d3554f3e5061d4c11147f12433913eb753a5c23583d30d7d2c4762756d22a6e1dab518ca113f2a0eedd09f950503600001b3c8c (unpackNodes 1 390 11 21 82 6536 16318409 0xc8e0b662c8c0a661c8bff661c8deae62c8be7661c8bda661c8bcbe61c8db3662c8bac661c8b99e61c8d7e662c8b72661c59fae61c3082661c2d55e62c25ece61c1ff2e61c1b57e62c125ae61c0a9b661c021d661bfaa8e62bee80e61be324e61bd68e661bca66e62bb8ef661ba773661b959b662b7d9c661b647d661b47e7e6159959b314a2832a80eb960873afbba2049543aa82bb2d9971d21591048656aa847c7aaa7000ec00047577aa846c34aa81c10990f2a089998457ceaa836ff3a1f0dbdc088440912a8433bcaa80d30a88635235221415cb2a726bb619719b239103f6c1aa83e4b0aa83d1522a83bc8c2a81777610f22e0c99838e622a82c4c6a1f0af3e08835958aa833bf92a80a10c08727abfa202fafeaa81b7d099711e9e1102b1142a8287aa2a70f7a99100efbd90f0e96d9100e13f90f0d9c890f0d22a10f00000000 ([]))
private theorem card_slope6_17_6 : Card 17 6 177000 81714 1350854 2689 25024243499918339127058 := by
  have hp : pageMix 17 6 177000 81714 1350854 2689 0 14882954 ns_slope6_17_6=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope6_17_6_0 : Coverage 17 6 177000 81714 81714 81714 6 6 1350854 2689 25024243499918339127058 2228207 2348000 6 6 :=
  agree (xs:=[⟨170383,3016,2335164,32188256642769699110,40854⟩,⟨169620,2943,2347999,32275040289168297827,40854⟩]) (by decide +kernel)
theorem slope_6_17_6 : FlexibleCoverage 17 6 2228207 2348000 6 6 :=
  .of_card card_slope6_17_6 cvslope6_17_6_0
private def ns_slope7_16_7 : List Node := unpackNodes 292 848 2 18 26 1 15744646 0x728c56eb266a00d65f46612015ce2657ed5537fe4e6c949d1a44a293fdca3a95935a7e304c92b3a625cf5209ca1b26515d82105ad0af5a0577500002bdbb4 (unpackNodes 1 749 11 21 80 7631 17552720 0xd865bee1d84516e0d843e6e0d8428ee0d84126e0d83fa6e0d85d76e1d83c4ee0d83a66e0d83866e0d83636e0d833dee0d850c6e1d82e86e0d82b7ee0d82836e0d82496e0d8209ee0d83ba6e1d81766e0d81206e0d80c16e0d80566e0d2aafee0cc847ee0cbb816e1ca9556e0c970bee0c827c6e0c6b43ee0c50f0ee0c34b8ee160d0cb7050359add0fd4e8913fdd224b4f56b2dd2f3081b61f94e9264e4002dc4db69adc0003a8004d3ef2dd4ca2a2dd1e40d9232da3a1b94b2fc2dc3b8f42490ee5689349c0d2dd48e762dd0e5258913994d24b46ec8adc2a0aa9b71bd8112544db5add43903adc00000000425d42dd40e42adc1979892425ed51b83de562dd302c1a490beaf0933a577add384b2adc0ae478912b46724b33ff92dd1dfc79b7138161252f01f2dd2c356adc10df19251056b1240fe849250f5b3124 ([]))
private theorem card_slope7_16_7 : Card 16 7 174000 75479 951848 2094 23823900582673737649528 := by
  have hp : pageMix 16 7 174000 75479 951848 2094 0 15744156 ns_slope7_16_7=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope7_16_7_0 : Coverage 16 7 174000 75479 75479 75479 7 7 951848 2094 23823900582673737649528 2097136 2316000 7 7 :=
  agree (xs:=[⟨161361,2635,2218248,27547098875372073310,37735⟩,⟨162806,2635,2315999,28159838767064812397,37559⟩]) (by decide +kernel)
theorem slope_7_16_7 : FlexibleCoverage 16 7 2097136 2316000 7 7 :=
  .of_card card_slope7_16_7 cvslope7_16_7_0
private def ns_slope7_17_0 : List Node := unpackNodes 293 363 2 18 26 1 16764309 0x6d67d69a7e6573e60da15cd765821153f3e4f66a4a895461f64162e3c64d37c3632dde2dc6928f4223cfd1ee1a19c92149990f87e0a5d2052b500002ca9d8 (unpackNodes 147 87094 11 21 78 7660 18496180 0xce890655ce872e55ce854655ce833655ce80fe55ce7ea655ce7c1e55ce59fe54ce767e55ce735e55ce6ff655ce6c4655ce684e55ce63fe55ce3fde54ce5a2655ce548655ce4e5655ce478e55ce400655ce37be55ce0f1e54ce242e55ce189e55ce0ba655cdfce655cd787e55be035e55bc7b6e54baff2e55b9303655b722565555647ae144f2b24e052fd80034ab51bb43e4b24d2447b9271492509442d45a4d425a3a4e41bbb24e40f8ea4d13604093225df1283f87324d3025b9ba040e18013dfc5a4e3cfbfa4d038f00002ded01bb3afd824d1ea7d92710b2209438cdea4e37748a4d3632c24e34ac1a4d0e50d8941a4551273192324e2438b9ba00e128002def124e2bdb124d000000001f2999bb2784fa4e123b0926082d4894228aba4e1fc5ea4d05924894051a58940492e89304237894 ([]))
private theorem card_slope7_17_0 : Card 17 7 174000 75766 945798 1871 25096306123527820242556 := by
  have hp : pageMix 17 7 174000 75766 945798 1871 0 16763819 ns_slope7_17_0=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope7_17_0_0 : Coverage 17 7 174000 75766 75766 75766 7 7 945798 1871 25096306123527820242556 2228207 2390000 0 0 :=
  agree (xs:=[⟨163023,2672,2297826,28265432090571485695,24041⟩,⟨163130,2591,2378477,28766863742900965694,23397⟩,⟨163311,2592,2389999,28839241786857897214,23441⟩]) (by decide +kernel)
theorem slope_7_17_0 : FlexibleCoverage 17 7 2228207 2390000 0 0 :=
  .of_card card_slope7_17_0 cvslope7_17_0_0
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_slope7_17_1 : List Node := unpackNodes 569 0 2 19 24 1 34658480 0x2e3d8562bb4a95265094d26391921074880863f9e09db278dc0ac652ae2e1db14ce389448c40ffa1bda68ba3b84a8541bec20946b02398800005a445c (unpackNodes 1 353 12 22 83 13700 37429735 0xd27037587497d1d60d25df758349b12d61d25b0f5834965dd60d2677b58749578d60d253eb58349470d60d25f2b5874933bd60d24a33583495bdd61d244075834901ed60cbd8af587250b6d60c8b367583205b5d60c77a5f5871abdfd60c5e0cb583142e0d61c4009f5830ba3bd60c1c02f5870158dd60bed113582f46e8d60bb3c0f586e3fcad605b9ab9ac12f6cb5930f030c46cf122f4764acde9648b26b63571da2808e926be95924913a1648001e3000486e196491efa85921c719c8e4aa34f358463e7d648de7c74750dd40447512324592439ec9648357c611c353d351d50652059226cc24d5c66be823b3f4455648f7d0d591000580000f29425923b347d6485d03923a227004d60e02a55922b90391d02ae4911d347781648ca0d059209d3a84709a8144762e3f496486a84b35711477c8e8a5f2659226ea496483b3ce23a0e5e788e837ae823a0d76bc8e833ff223a0c814c8e400000000 ([]))
private theorem card_slope7_17_1 : Card 17 7 339000 146799 2082122 5135 358616150383715726934457 := by
  have hp : pageMix 17 7 339000 146799 2082122 5135 0 34657991 ns_slope7_17_1=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope7_17_1_0 : Coverage 17 7 339000 146799 146799 146799 7 7 2082122 5135 358616150383715726934457 2228207 2390000 1 1 :=
  agree (xs:=[⟨316728,5182,2278138,400930061248879473501,48051⟩,⟨316824,5135,2302748,403146115533963711117,47894⟩,⟨317799,5135,2336586,406224098799413077274,47279⟩,⟨318760,5135,2369969,409259679165917618580,47006⟩,⟨319337,5135,2389999,411076163765310625969,47221⟩]) (by decide +kernel)
theorem slope_7_17_1 : FlexibleCoverage 17 7 2228207 2390000 1 1 :=
  .of_card card_slope7_17_1 cvslope7_17_1_0
private def ns_slope7_17_6 : List Node := unpackNodes 569 267 2 19 26 1 33431611 0xceebd63b7d2fdcb96e072af186535c7277d352b4148ce6241eb29ec888e42dc68c652fde7159b4899d1a4397e1d08d0c1a244dbdc1d31e09ba88270a800005950ac (unpackNodes 1 718 12 22 80 14837 36710654 0x349753d60d24c7357f492d0d5fd249fb57f49228d5fd2472b57f49165d5fd243ef57f49474d60d2402757f48f83d5fd23bc357f48e51d5fd2369757f48ce8d5fd2306f57f48f28d60caf2cb57f25058d5fc8ae5f57f2035bd5fc75cc357f1a694d5fc5c3c357f13590d5fc3dd275830aa30d5fc1608357effc16d5fbe51fb57ef1f6ed5fba6a9b57d717ec6b04c76b56483c83411b3cd40d1d92e0a05922cfa4cd5877aa123a4a70856492736c5910001fc00124bbe591489371648731472392b0fc0d611c525591384c291d037fbf11d457e19649125ec5920d80ec46cd8278475429c496489d7f53561a19cc8ed013cc5913f1161644000000003dc8e9648f14ea59117abc08e48c935358393f29648b22244740af374474d6a4559133c0156482839a11c27941d1d4bdc985911b5ab8d5c4701b23a2aaf09648a036a5910f40948e83b37d23a0e52c08e43788d23a ([]))
private theorem card_slope7_17_6 : Card 17 7 339000 146748 1938733 4993 355222867770460404347518 := by
  have hp : pageMix 17 7 339000 146748 1938733 4993 0 33431122 ns_slope7_17_6=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope7_17_6_0 : Coverage 17 7 339000 146748 146748 146748 7 7 1938733 4993 355222867770460404347518 2228207 2390000 6 6 :=
  agree (xs:=[⟨316122,5064,2310951,403506100392900684952,73270⟩,⟨317120,4993,2380118,409549744680852564944,73318⟩,⟨317533,5003,2389999,410678097295547886365,62685⟩]) (by decide +kernel)
theorem slope_7_17_6 : FlexibleCoverage 17 7 2228207 2390000 6 6 :=
  .of_card card_slope7_17_6 cvslope7_17_6_0
private def ns_slope7_17_7 : List Node := unpackNodes 291 321 2 18 26 1 16714516 0x6c38d6881a640095fca95bd1a5726152bbd4e84649b314518d40a763bb5936f1d324b62d4112859d238661e6a91968d146f60f4c10a3790522200001ca0e4 (unpackNodes 1 726 11 21 80 7600 18426225 0xd77b06dad759c6d9d757d6d9d755ced9d7539ed9d7513ed9d76e2edad74c06d9d7491ed9d745fed9d7429ed9d73eeed9d75a66dad736aed9d731f6d9d72cded9d72736d9d72116d9d739b6dad712d6d9d70a86d9d70156d9d6f706d9d6eb86d9d6de8ed9d6ef3edad36926d9c6d2ded9c567ded9c3ceeed9c20066d9c00ef6da5f127b6c4ec122da0f9aa8913e9a2a484dcee2da2e5719b51edd01244cbea2da4c0f3ad90003e8004b8bbada4ae3a2da1d9121222c88f9b74958b2d93a17ca470e79389247cf6ada46e8a2da0dfa709137e1424844eb62da28bd09b51afeb12442a632da414e9ad900000000400e3ada3e89bad9188a4923247701b63b750ada2e3b8a470b63689237d7fada35daa2da0a5d189029482a49317a9ada1c7901b51285b1242c8b32da29cd4ad90ff031240f6bc9230ef329230e84a924 ([]))
private theorem card_slope7_17_7 : Card 17 7 174000 75179 945798 1871 24509805797929360714060 := by
  have hp : pageMix 17 7 174000 75179 945798 1871 0 16714026 ns_slope7_17_7=true := by decide +kernel
  refine quickCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvslope7_17_7_0 : Coverage 17 7 174000 75179 75179 75179 7 7 945798 1871 24509805797929360714060 2228207 2390000 7 7 :=
  agree (xs:=[⟨162533,2577,2350326,28149317584138363590,37585⟩,⟨162819,2556,2389999,28387347514757575450,37586⟩]) (by decide +kernel)
theorem slope_7_17_7 : FlexibleCoverage 17 7 2228207 2390000 7 7 :=
  .of_card card_slope7_17_7 cvslope7_17_7_0
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure NarrowFour (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 3≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 4 q) t (r t)

def narrowFourCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w u (min 4 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 3 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 4 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 4 q) hv).trans hh


def LinearBand (b u j : ℕ) :=
  ∃ a w l d c, NarrowFour b u a w l d c ∧
    Bevel.Coverage b u a w w w u u l d c (131071*b) j 0 u
end Aster71.Swell
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectRegularFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrowFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 4 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47263*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47263:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47263:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
set_option linter.all false
set_option Elab.async false
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltFlexibleNarrowFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₇ : Raw.index H=6 ∨ Raw.index H=7)
    (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (h1007 : D.natDegree ≤ 1007)
    (hp : LinearBand H.totalDegree (Raw.index H) j)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  have hm := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans (by decide)) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end SeventhHalt
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_thin7_10 : List Node := unpackNodes 348 2500 2 18 26 1 16330807 0x9908e933958e2228878a824c97cc1e765b17084e69e5d63c725d37a564c94fc7e48b0541ee63ab1533b822c7c6251451dd72165d90efce077a900002c3570 (unpackNodes 1 794 12 22 80 9088 18738912 0x2037d783180cf5a0c2037b083180ceb20c20339383080ddaa0c60335f83080dcca0c60332383080cc060c2036cc83180cada0c20367983180c9760c20322983080d7860c6031b583080d5860c5fd9948307cf60a0c1f30e78317c6c1a0c1f0add8317bc3ea0c1ed86c8307b03260c5e9e5e83079fe8a0c5e550483078a3be0c1dfa5e83176f4da0c0ec6a641831064cda4270340ae2704a0ae8c26813691d024482c4d3f615d301f14da4bf356368000194000be4ba3692f456cda44b07b15c1c2410830ba2ef36824fde4ae824be40ae2dd31cda4b592136908fed42b88f88b2ba2c6ce8da4696f120b117a0c574ad3143692a9dc0da00000000029faa4da4a4c1d368104330574607b920b278ed8da47bcc02ba079cc42b896535369247714da41c7b30ae1c15f0ae887c4c36913a80882c3344315d1efc40da4752e73680b39305742bb7515d0a98a45702943815d ([]))
private theorem card_thin7_10 : RegionCard 10 7 5 238000 89889 1495913 2886 41055784520203508335723 := by
  have hp : pageMix 10 7 238000 89889 1495913 2886 0 16330316 ns_thin7_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_10_0_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1751864 0 0 :=
  agree (xs:=[⟨205851,3744,1425780,60882504674533736296,20931⟩,⟨206633,3675,1491406,61855837853851359453,21380⟩,⟨207862,3680,1548828,62733506752344144370,20915⟩,⟨208482,3683,1577539,63170488305519596684,21996⟩,⟨208127,3573,1609838,63644340092292610409,22023⟩,⟨208884,3576,1646174,64194166566431903109,21435⟩,⟨209550,3579,1677968,64679287037395855305,20318⟩,⟨210218,3582,1709762,65163694505703259392,20369⟩,⟨210710,3585,1732726,65514388954930088190,20731⟩,⟨211104,3586,1751863,65806942615553877685,20921⟩]) (by decide +kernel)
private theorem cvthin7_10_0_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1751864 1771000 0 0 :=
  agree (xs:=[⟨210398,3479,1770999,66085222355553118588,21000⟩]) (by decide +kernel)
private theorem cvthin7_10_1_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1742758 1 1 :=
  agree (xs:=[⟨205851,3744,1425780,60880289496345613257,22543⟩,⟨206633,3675,1491406,61853313696800845301,23036⟩,⟨207684,3679,1540625,62607824255545946989,21920⟩,⟨208346,3682,1571387,63078437142368566527,22283⟩,⟨207877,3571,1598303,63473037941114612292,22457⟩,⟨208579,3574,1631948,63981580305044911550,21573⟩,⟨209312,3580,1665593,64490148821799528044,22022⟩,⟨209903,3580,1695032,64941451915066085429,20600⟩,⟨210450,3583,1720791,65333750827115802466,20927⟩,⟨210911,3585,1742757,65670282758293201253,20910⟩]) (by decide +kernel)
private theorem cvthin7_10_1_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1742758 1771000 1 1 :=
  agree (xs:=[⟨210171,3477,1760408,65929698184001756750,21074⟩,⟨210378,3477,1770999,66093008840031548739,19669⟩]) (by decide +kernel)
private theorem cvthin7_10_2_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1738098 2 2 :=
  agree (xs:=[⟨205851,3744,1425780,60876274373207064673,24824⟩,⟨206625,3674,1491406,61855733466919795029,23606⟩,⟨207675,3678,1540625,62609784188130642924,22364⟩,⟨208337,3681,1571387,63080275880819270394,22831⟩,⟨207868,3570,1598303,63475477657575894587,22869⟩,⟨208503,3573,1628583,63932122443645562661,22419⟩,⟨209214,3576,1662648,64448499188633835761,21790⟩,⟨209841,3579,1692455,64903892736912078818,20908⟩,⟨210394,3582,1718536,65300622597973844235,21293⟩,⟨210808,3584,1738097,65601691642124195867,21129⟩]) (by decide +kernel)
private theorem cvthin7_10_2_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1738098 1771000 2 2 :=
  agree (xs:=[⟨210037,3475,1754548,65845298311281729874,21203⟩,⟨210388,3478,1770999,66091135428017243813,21198⟩]) (by decide +kernel)
private theorem cvthin7_10_3_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1727027 3 3 :=
  agree (xs:=[⟨205826,3741,1425780,60872255477361898625,27105⟩,⟨206616,3673,1491406,61855440395159427315,24887⟩,⟨207666,3677,1540625,62609855674422302123,23534⟩,⟨208264,3680,1568311,63032960669754619405,23947⟩,⟨207674,3569,1589075,63338338160431790275,23802⟩,⟨208264,3571,1617625,63767425805306342474,23375⟩,⟨208936,3574,1649743,64255121573572236418,22250⟩,⟨209529,3577,1677846,64681750606825017750,22136⟩,⟨210122,3580,1705949,65110056576513192005,21956⟩,⟨210565,3582,1727026,65433667442222727823,21478⟩]) (by decide +kernel)
private theorem cvthin7_10_3_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1727027 1771000 3 3 :=
  agree (xs:=[⟨210893,3583,1742834,65676623761063680061,21430⟩,⟨210117,3475,1758677,65909389765139987088,21354⟩,⟨210388,3478,1770999,66096223598130395031,20580⟩]) (by decide +kernel)
private theorem cvthin7_10_4_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1721333 4 4 :=
  agree (xs:=[⟨205793,3737,1425780,60868806245868786873,29456⟩,⟨206608,3672,1491406,61851751162590667752,27549⟩,⟨207657,3676,1540625,62607044688567770361,25786⟩,⟨208246,3678,1568311,63032674418775936987,25433⟩,⟨207656,3567,1589075,63338954142900752593,25024⟩,⟨208203,3570,1615030,63731074767823749491,23967⟩,⟨208816,3573,1644229,64170708646425493357,23970⟩,⟨209430,3576,1673428,64614827100419883123,23245⟩,⟨209962,3578,1698977,65005996403118786749,22273⟩,⟨210431,3580,1721332,65348669424307722319,21991⟩]) (by decide +kernel)
private theorem cvthin7_10_4_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1721333 1771000 4 4 :=
  agree (xs:=[⟨210787,3582,1738098,65605533507935607343,21838⟩,⟨209937,3473,1750436,65789268744282247707,21746⟩,⟨210278,3477,1765858,66020835551395920346,21331⟩,⟨210358,3475,1770999,66097719898581541778,21261⟩]) (by decide +kernel)
private theorem cvthin7_10_5_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1718140 5 5 :=
  agree (xs:=[⟨205694,3725,1425780,60849294262572220336,35531⟩,⟨206599,3671,1491406,61846362844774878763,30719⟩,⟨207639,3674,1540625,62601537226951162458,28973⟩,⟨208237,3677,1568311,63028331130867637635,28318⟩,⟨207692,3571,1589075,63334920070319094670,27836⟩,⟨208194,3569,1615030,63726697901842028615,26990⟩,⟨208797,3571,1644229,64170112472532082499,25644⟩,⟨209411,3574,1673428,64614097692981637709,25011⟩,⟨209953,3577,1698977,65005642450668740807,24072⟩,⟨210357,3579,1718139,65299999083056935877,23350⟩]) (by decide +kernel)
private theorem cvthin7_10_5_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1718140 1771000 5 5 :=
  agree (xs:=[⟨210703,3580,1734905,65557838177856672061,22790⟩,⟨210955,3582,1746431,65736078673049408678,22424⟩,⟨210139,3473,1760838,65946801894150999515,22018⟩,⟨210347,3474,1770999,66099081692291251746,21852⟩]) (by decide +kernel)
private theorem cvthin7_10_6_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1722191 6 6 :=
  agree (xs:=[⟨205330,3681,1425780,60811133947059612361,43820⟩,⟨207148,3672,1517656,62212933407323216560,39948⟩,⟨207994,3674,1557851,62856392624949956207,33235⟩,⟨208344,3667,1577949,63170430726598726700,31496⟩,⟨207927,3566,1603071,63544730471266364363,29556⟩,⟨208520,3569,1631333,63967028580586281718,30050⟩,⟨209115,3572,1659595,64398101676013994531,28923⟩,⟨209620,3573,1684324,64777099781864522915,27571⟩,⟨210073,3575,1705962,65107723421508162607,27122⟩,⟨210418,3577,1722190,65356544615601440686,26759⟩]) (by decide +kernel)
private theorem cvthin7_10_6_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1722191 1771000 6 6 :=
  agree (xs:=[⟨210723,3579,1736389,65577381967029069394,25690⟩,⟨210534,3539,1747038,65742133280805703615,24427⟩,⟨210094,3472,1759018,65920556288619042235,23463⟩,⟨210358,3475,1770999,66099141821400271450,23816⟩]) (by decide +kernel)
private theorem cvthin7_10_7_0 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1310710 1757793 7 7 :=
  agree (xs:=[⟨205157,3660,1425780,60819124107826203563,44940⟩,⟨208454,3667,1583281,63215773615137293512,42188⟩,⟨208244,3567,1618478,63755376535719372286,37042⟩,⟨208879,3569,1649275,64228387869289357037,34584⟩,⟨209515,3571,1680072,64700797193209058386,32896⟩,⟨209997,3573,1703170,65058980680402678091,30836⟩,⟨210354,3574,1720493,65326436564641438961,29889⟩,⟨210678,3576,1735650,65560365495389820722,29309⟩,⟨210897,3577,1746070,65721812594603333769,28792⟩,⟨210060,3471,1757792,65893333680275070409,28543⟩]) (by decide +kernel)
private theorem cvthin7_10_7_10 : Coverage 10 7 238000 89889 89889 89889 7 7 1495913 2886 41055784520203508335723 1757793 1771000 7 7 :=
  agree (xs:=[⟨210317,3471,1770999,66094857867902511824,27111⟩]) (by decide +kernel)
theorem thin_7_10 : RegionPlan 10 7 5 1310710 1771000 :=
  ⟨_,_,_,_,_,card_thin7_10,((((cvthin7_10_0_0.join cvthin7_10_0_10).stack (cvthin7_10_1_0.join cvthin7_10_1_10)).stack ((cvthin7_10_2_0.join cvthin7_10_2_10).stack (cvthin7_10_3_0.join cvthin7_10_3_10))).stack (((cvthin7_10_4_0.join cvthin7_10_4_10).stack (cvthin7_10_5_0.join cvthin7_10_5_10)).stack ((cvthin7_10_6_0.join cvthin7_10_6_10).stack (cvthin7_10_7_0.join cvthin7_10_7_10))))⟩
private theorem linear_thin7_10 : NarrowFour 10 7 238000 89889 1495913 2886 41055784520203508335723 := by
  have hp : pageMix 10 7 238000 89889 1495913 2886 0 16330316 ns_thin7_10=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_10 : LinearBand 10 7 1771000 :=
  ⟨_,_,_,_,_,linear_thin7_10,((((cvthin7_10_0_0.join cvthin7_10_0_10).stack (cvthin7_10_1_0.join cvthin7_10_1_10)).stack ((cvthin7_10_2_0.join cvthin7_10_2_10).stack (cvthin7_10_3_0.join cvthin7_10_3_10))).stack (((cvthin7_10_4_0.join cvthin7_10_4_10).stack (cvthin7_10_5_0.join cvthin7_10_5_10)).stack ((cvthin7_10_6_0.join cvthin7_10_6_10).stack (cvthin7_10_7_0.join cvthin7_10_7_10))))⟩
private def ns_thin6_16 : List Node := unpackNodes 356 789 2 18 26 1 19648935 0x89742845867f23679d56741d96ef566960663b465df2e581be5230a4c322462123ffee39a45338f22d3f626e36207be1a0ae139160d106068a600002ed944 (unpackNodes 1 861 12 22 79 9305 21816328 0x83e70218e0f5a286283e57a18e0f53a86283e3be18e0f4c486283e1c218e0f43c86283df7618e0f39e86283dcce18e0f2e586283d9b218e0f20d86283d5fe18e0f10b86283d19e18e0efd686283cc4a18e0ee6086283c5d218e0ec9386283bdca18df75958627c59da189ef5128637b200e189e9d5a8637996a6189e2e8c86377a1ce189da0528633abb250c4c2a2b37e099aa42c49af212cc301c70df872996217131c14598bdc3e37d2f1ab4df4000000002ecc28df8b9a8f37e125ecc5906e2212182d92b4df89042b2ca08fdd42ccb274737e2c0900df422d530b222c200b2caba6837e195eec85c435cb1662991a4df8a31da37d2806e8df89caf637e0f57445905b714219253ac8df4743532cb071d202c88c5c137e21e1d8df81a2e60b119f518b2c7cdac37e1201ec8602ebbf1651c2dd4df869f4a37d0a16d0594273471650981c859424d36165 ([]))
private theorem card_thin6_16 : RegionCard 16 6 3 238000 107374 1448706 2591 53788632619684037870990 := by
  have hp : pageMix 16 6 238000 107374 1448706 2591 0 19648444 ns_thin6_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin6_16_0_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 0 0 :=
  agree (xs:=[⟨226985,4098,2218248,97331930623605680348,33973⟩,⟨229319,4115,2309999,99603792472178575512,32188⟩]) (by decide +kernel)
private theorem cvthin6_16_1_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 1 1 :=
  agree (xs:=[⟨226934,4094,2218248,97346998416253951700,34580⟩,⟨229279,4112,2309999,99619507253165988058,32536⟩]) (by decide +kernel)
private theorem cvthin6_16_2_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 2 2 :=
  agree (xs:=[⟨226557,4088,2205123,97040006171516494448,35933⟩,⟨229253,4110,2309999,99637489712404968183,32873⟩]) (by decide +kernel)
private theorem cvthin6_16_3_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 3 3 :=
  agree (xs:=[⟨225843,4079,2178873,96412967694198892724,38451⟩,⟨228796,4104,2293608,99239361936595346708,34674⟩,⟨227072,3945,2309999,99609513614563070968,34335⟩]) (by decide +kernel)
private theorem cvthin6_16_4_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 4 4 :=
  agree (xs:=[⟨225419,4069,2165748,96097732752244556778,42793⟩,⟨228140,4094,2270750,98681684625823301074,37505⟩,⟨229054,4095,2309999,99663915232543637624,34943⟩]) (by decide +kernel)
private theorem cvthin6_16_5_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 5 5 :=
  agree (xs:=[⟨226579,4066,2218248,97320111821572240388,53684⟩,⟨229041,4094,2309999,99644770427927160178,42862⟩]) (by decide +kernel)
private theorem cvthin6_16_6_0 : Coverage 16 6 238000 107374 107374 107374 6 6 1448706 2591 53788632619684037870990 2097136 2310000 6 6 :=
  agree (xs:=[⟨226401,4052,2218248,97376911172989531360,53684⟩,⟨228724,4070,2309999,99609800120123566289,53684⟩]) (by decide +kernel)
theorem thin_6_16 : RegionPlan 16 6 3 2097136 2310000 :=
  ⟨_,_,_,_,_,card_thin6_16,((cvthin6_16_0_0.stack (cvthin6_16_1_0.stack cvthin6_16_2_0)).stack ((cvthin6_16_3_0.stack cvthin6_16_4_0).stack (cvthin6_16_5_0.stack cvthin6_16_6_0)))⟩
private def ns_thin6_17 : List Node := unpackNodes 365 1131 2 18 24 1 19509637 0x855597fd197a33174cae6ea4168b8d62b515c9a556a42501dd49c29435413cd35366662f9cd28ed9223291b6c114a920dc0106e2100001eb7d8 (unpackNodes 1 399 12 22 83 8788 21477845 0x87069a2561bd9789486f5da2521c14189586f4b22521bd028948703162561bca789486f1d22521bc3c89486ffbe2561bbc189486edea2521bf1d89586eb6e2521ba8089486f83225613b3489482193a252072668948181622560449489480a892252010a68957fb202251fc8728947e8f7e255f73158947d0172251f07158947b26ce255e7c1b8943c8011128c89c239309ea282d49fcf62dd318f84e487659122413b5a85b8c3d1e392309f84e48001d50003044f4e48bfc7939312fab45b071f292252f1ce4e4c954322db0943502d8b8a6e3932d9678e482420a0b62404d0b70b1b1a3921a566489045dad16e2b21a0e4ca92d6391000584000a658c39328aedce484004616d17c69c8949b14f3921e3fe8b6c1de530b724907ce488d82939306db182d46c9462dc20a774e4c4b6222240c3e945b4762af3931bccf4e482a87616e0a4e3c5b42801a16d09b0d45b4257de16d090c605b400000000 ([]))
private theorem card_thin6_17 : RegionCard 17 6 4 238000 109865 1726753 3144 67932270883579418138405 := by
  have hp : pageMix 17 6 238000 109865 1726753 3144 0 19509146 ns_thin6_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin6_17_0_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 0 0 :=
  agree (xs:=[⟨230907,4168,2347999,105496817336244676186,35211⟩]) (by decide +kernel)
private theorem cvthin6_17_1_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 1 1 :=
  agree (xs:=[⟨230867,4165,2347999,105516813271143254862,35814⟩]) (by decide +kernel)
private theorem cvthin6_17_2_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 2 2 :=
  agree (xs:=[⟨230813,4161,2347999,105535546592477007119,36650⟩]) (by decide +kernel)
private theorem cvthin6_17_3_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 3 3 :=
  agree (xs:=[⟨230773,4158,2347999,105552417456761811822,38216⟩]) (by decide +kernel)
private theorem cvthin6_17_4_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 4 4 :=
  agree (xs:=[⟨230665,4150,2347999,105554817197934315307,42056⟩]) (by decide +kernel)
private theorem cvthin6_17_5_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 5 5 :=
  agree (xs:=[⟨230101,4108,2347999,105519861756631203291,50807⟩]) (by decide +kernel)
private theorem cvthin6_17_6_0 : Coverage 17 6 238000 109865 109865 109865 6 6 1726753 3144 67932270883579418138405 2228207 2348000 6 6 :=
  agree (xs:=[⟨230101,4108,2347999,105622370680639047849,41195⟩]) (by decide +kernel)
theorem thin_6_17 : RegionPlan 17 6 4 2228207 2348000 :=
  ⟨_,_,_,_,_,card_thin6_17,((cvthin6_17_0_0.stack (cvthin6_17_1_0.stack cvthin6_17_2_0)).stack ((cvthin6_17_3_0.stack cvthin6_17_4_0).stack (cvthin6_17_5_0.stack cvthin6_17_6_0)))⟩
private theorem linear_thin6_17 : NarrowFour 17 6 238000 109865 1726753 3144 67932270883579418138405 := by
  have hp : pageMix 17 6 238000 109865 1726753 3144 0 19509146 ns_thin6_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_6_17 : LinearBand 17 6 2348000 :=
  ⟨_,_,_,_,_,linear_thin6_17,((cvthin6_17_0_0.stack (cvthin6_17_1_0.stack cvthin6_17_2_0)).stack ((cvthin6_17_3_0.stack cvthin6_17_4_0).stack (cvthin6_17_5_0.stack cvthin6_17_6_0)))⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_thin7_9 : List Node := unpackNodes 1 199 11 20 54 1 27856563 0x4abd3b0b630fa411e9429453c0cc28980113800ebd29a29cdd9f4516b48103c366230cdc04fa29570f903ca981c8267b95d14c8781a284e49a40e67316085c7e55146ad286168b2028229d3d68a4ecca5143c39d41074d8681ce3391041b7742073521540e6694a81c003180018b44a072f9514105b12881cae2fd0394ccb2082774f40e4add28208ceb9039088fa071eefd410394f881c69a1103800000001820e40e2ba8c81c4e2b90408947a070ed2e41018d3c81c281390383cfe2080530640e05880820014d103aa397206 (unpackNodes 1 867 12 22 54 36428 45943760 0x2ff637c32bfd8570caff202c31bfd72f0caff1b2c31bfd5d70caff157c31bfd44b0caff0edc31bfd2870caff071c31bb1bc70caeb2fbc31ba961b0cae8f03c31b9fa4f0cae64c6c31b942970cae32bfc31b867f70cadf6eec31b761430cadaeabc31b6221b0cad565bc31b4999b0cacecb7c32b2a1bb0c6c636cc32b037070c6bb455c32ad1b4f0c5578da619473279454384e810238a3cd045197eb51429eac0c286fef42094581c545113ea6513000000001121a951443fca94506bb9d206286d74c350b31851434eae903c34b0510441711d45102c485140cbe04408cc600411 ([]))
private theorem card_thin7_9 : RegionCard 9 7 6 355000 133823 2368721 5318 218026245800478829652912 := by
  have hp : pageMix 9 7 355000 133823 2368721 5318 0 27856072 ns_thin7_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_9_0_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1528913 0 0 :=
  agree (xs:=[⟨302887,5693,1267452,288418192826560319126,35112⟩,⟨304598,5630,1336359,293546805737177301171,31043⟩,⟨305870,5636,1375119,296443000764295551511,32807⟩,⟨306354,5639,1389654,297524877736640776016,34179⟩,⟨305445,5464,1406005,298729692191812901558,32058⟩,⟨306175,5469,1428487,300361190642024671000,33986⟩,⟨306968,5471,1453779,302260128238625747569,32052⟩,⟨307875,5475,1482232,304379084298471835034,31817⟩,⟨308666,5478,1507128,306249962273924797123,31111⟩,⟨309361,5481,1528912,307879674005185836697,31405⟩]) (by decide +kernel)
private theorem cvthin7_9_0_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1528913 1633000 0 0 :=
  agree (xs:=[⟨309890,5484,1545250,309105314140391671223,31769⟩,⟨310285,5486,1557503,310027304278294809789,32036⟩,⟨310577,5487,1566693,310720248081496160078,32235⟩,⟨309390,5318,1578180,311554885729713315805,31265⟩,⟨309846,5321,1592538,312600636626808801858,32146⟩,⟨310347,5323,1608690,313803920307012283037,31350⟩,⟨310910,5325,1626922,315171806648388302029,29853⟩,⟨311110,5327,1632999,315617625852491155530,30269⟩]) (by decide +kernel)
private theorem cvthin7_9_1_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1511518 1 1 :=
  agree (xs:=[⟨302858,5689,1267452,288424924037952907590,36076⟩,⟨304591,5629,1336359,293549826550335395618,32279⟩,⟨305726,5635,1370813,296111411405658570741,34766⟩,⟨306218,5637,1385886,297248276879435849271,34845⟩,⟨305158,5462,1397191,298079948692251165484,33457⟩,⟨305711,5466,1414148,299312526256572914375,34816⟩,⟨306377,5468,1435344,300911750645141354581,31952⟩,⟨307223,5472,1461839,302846053350953325746,34270⟩,⟨308071,5476,1488334,304845792421112631585,32384⟩,⟨308800,5478,1511517,306579586084554723048,32187⟩]) (by decide +kernel)
private theorem cvthin7_9_1_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1511518 1633000 1 1 :=
  agree (xs:=[⟨309450,5481,1531802,308104351312864398951,32138⟩,⟨309936,5483,1547016,309251114039516830303,32182⟩,⟨310266,5484,1557475,310036419550406107112,32425⟩,⟨310526,5486,1565319,310629686171927024297,32557⟩,⟨309299,5318,1575124,311331621481408248918,32506⟩,⟨309665,5318,1587380,312251220683130390540,31026⟩,⟨310104,5321,1601168,313251588429469978216,32388⟩,⟨310585,5323,1616679,314407129240241926319,31506⟩,⟨311110,5327,1632999,315630964721991827403,30456⟩]) (by decide +kernel)
private theorem cvthin7_9_2_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1477855 2 2 :=
  agree (xs:=[⟨302835,5686,1267452,288416072536034950316,38235⟩,⟨304264,5627,1326515,292807231227569923386,34139⟩,⟨305469,5632,1363429,295571192935793123274,35044⟩,⟨305995,5634,1379579,296779319259495135223,35912⟩,⟨306226,5635,1386644,297308344921977799248,36275⟩,⟨305160,5462,1397241,298072515546490782067,36069⟩,⟨305566,5462,1410487,299081209336608254180,33111⟩,⟨306208,5466,1430356,300521384403698340668,35376⟩,⟨306926,5470,1452708,302175017666304171203,35351⟩,⟨307715,5472,1477854,304069026041774836508,33299⟩]) (by decide +kernel)
private theorem cvthin7_9_2_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1477855 1603632 2 2 :=
  agree (xs:=[⟨308416,5475,1499856,305718317280404043520,32667⟩,⟨309034,5478,1519107,307161072925645521152,32803⟩,⟨309569,5480,1535951,308428334063380207984,32644⟩,⟨309975,5482,1548584,309378527408792628457,32790⟩,⟨310227,5483,1556480,309973430707239090521,32963⟩,⟨310418,5484,1562402,310420065272553114223,33029⟩,⟨309140,5318,1569804,310952190612032150926,32963⟩,⟨309416,5318,1579056,311632944733355665959,32866⟩,⟨309761,5318,1590621,312484921308394181290,32747⟩,⟨310168,5320,1603631,313446445769655738254,32658⟩]) (by decide +kernel)
private theorem cvthin7_9_2_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1603632 1633000 2 2 :=
  agree (xs:=[⟨310623,5322,1618267,314534293848755115748,32061⟩,⟨311101,5326,1632999,315641962873013046917,30906⟩]) (by decide +kernel)
private theorem cvthin7_9_3_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1450417 3 3 :=
  agree (xs:=[⟨302806,5682,1267452,288397037625595582566,41631⟩,⟨304264,5627,1326515,292767466728240122661,39432⟩,⟨305461,5631,1363429,295562127309752526404,37647⟩,⟨305906,5632,1377272,296603307402942347082,37877⟩,⟨306105,5633,1383328,297057985529075096186,38056⟩,⟨304903,5460,1389384,297494901079720456136,37951⟩,⟨305181,5460,1398468,298169959346456243214,37203⟩,⟨305615,5462,1412094,299171938850470674177,37291⟩,⟨306153,5464,1429126,300435538510383901957,36610⟩,⟨306839,5468,1450416,302011754724580693193,36576⟩]) (by decide +kernel)
private theorem cvthin7_9_3_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1450417 1572952 3 3 :=
  agree (xs:=[⟨307526,5472,1471706,303612644106577079461,35041⟩,⟨308197,5474,1492996,305201792621469032096,34887⟩,⟨308778,5475,1511624,306607890965599519323,33718⟩,⟨309296,5477,1527923,307832175921446142307,33630⟩,⟨309689,5479,1540147,308751155971285110264,33647⟩,⟨309980,5480,1549315,309443140191566051558,33659⟩,⟨310200,5481,1556191,309961428725922565975,33666⟩,⟨310349,5480,1561348,310349806965997023784,33672⟩,⟨309042,5318,1566505,310721760903897299696,33625⟩,⟨309234,5318,1572951,311195499132471321647,33521⟩]) (by decide +kernel)
private theorem cvthin7_9_3_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1572952 1633000 3 3 :=
  agree (xs:=[⟨309475,5318,1581008,311790658906542381444,33390⟩,⟨309775,5318,1591079,312532310174080723783,33228⟩,⟨310150,5318,1603667,313479189432905044261,31149⟩,⟨310601,5321,1617828,314511364905126853238,32847⟩,⟨311091,5325,1632999,315652283722027174797,31275⟩]) (by decide +kernel)
private theorem cvthin7_9_4_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1440123 4 4 :=
  agree (xs:=[⟨303157,5673,1280577,289359136976498299386,44867⟩,⟨304808,5627,1343741,294065141772833721850,41215⟩,⟨305704,5630,1371375,296146227176080377779,41005⟩,⟨305985,5631,1380011,296800476364420629122,40864⟩,⟨306087,5631,1383249,297044325184411642985,40878⟩,⟨304848,5458,1388106,297392696177678884525,40773⟩,⟨305071,5458,1395391,297943663847529367241,39387⟩,⟨305422,5460,1406318,298735114161367695343,40389⟩,⟨305898,5462,1421342,299847588001695426989,39791⟩,⟨306490,5464,1440122,301247749954333872881,38677⟩]) (by decide +kernel)
private theorem cvthin7_9_4_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1440123 1561247 4 4 :=
  agree (xs:=[⟨307163,5467,1461249,302817839802930076799,38384⟩,⟨307845,5471,1482376,304402456054976884657,37399⟩,⟨308421,5472,1500862,305796630188015680429,36026⟩,⟨308935,5474,1517037,307012839101100596417,35626⟩,⟨309387,5476,1531190,308078799036266964459,35296⟩,⟨309731,5478,1541805,308880194449305148706,35100⟩,⟨309964,5479,1549102,309431226952036189260,34988⟩,⟨310141,5480,1554575,309844924948188206261,34894⟩,⟨310267,5480,1558680,310155375535978897448,34824⟩,⟨309038,5335,1561246,310342536008876309664,34799⟩]) (by decide +kernel)
private theorem cvthin7_9_4_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1561247 1633000 4 4 :=
  agree (xs:=[⟨308990,5318,1564774,310601874886690198576,34697⟩,⟨309122,5318,1569184,310927999991032896238,34574⟩,⟨309286,5318,1574696,311333402023165121507,34423⟩,⟨309492,5318,1581586,311842958328174859717,34237⟩,⟨309749,5318,1590198,312479211265502176697,34008⟩,⟨310070,5318,1600963,313274735455103593796,33729⟩,⟨310440,5319,1613073,314180922307498835446,32280⟩,⟨310868,5321,1626771,315188887760676639658,33128⟩,⟨311063,5322,1632999,315660819619681472288,31952⟩]) (by decide +kernel)
private theorem cvthin7_9_5_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1465329 5 5 :=
  agree (xs:=[⟨303424,5653,1293702,290275762789741979461,50706⟩,⟨305308,5628,1359328,295189325409005560506,47576⟩,⟨305890,5628,1377785,296608202854636894208,45099⟩,⟨306072,5628,1383553,297048955388019760636,44667⟩,⟨304869,5456,1389321,297481602847552697922,43162⟩,⟨305150,5458,1397973,298103542166049936765,44224⟩,⟨305514,5458,1409869,299011659146397983282,41351⟩,⟨306040,5461,1426226,300195091442585369857,43304⟩,⟨306620,5463,1444627,301563159692623340299,42600⟩,⟨307280,5466,1465328,303100184458653579049,42510⟩]) (by decide +kernel)
private theorem cvthin7_9_5_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1465329 1558424 5 5 :=
  agree (xs:=[⟨307852,5468,1483441,304476280878249755501,40046⟩,⟨308425,5470,1501554,305835324837278766181,39452⟩,⟨308929,5472,1517403,307025960691296654780,39196⟩,⟨309311,5474,1529290,307919405492977117817,38996⟩,⟨309594,5475,1538205,308596334119727260506,38526⟩,⟨309808,5476,1544891,309104225517658657060,38079⟩,⟨309971,5477,1549905,309485868498357172370,37753⟩,⟨310086,5477,1553665,309770893260832731327,37518⟩,⟨310182,5478,1556485,309986540780534272338,37345⟩,⟨310242,5478,1558423,310135325464894252155,37223⟩]) (by decide +kernel)
private theorem cvthin7_9_5_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1558424 1604985 5 5 :=
  agree (xs:=[⟨310286,5478,1559876,310244397190661522140,37139⟩,⟨308893,5318,1561510,310360895672107262039,37052⟩,⟨308960,5318,1563756,310526989279931981423,36929⟩,⟨309044,5318,1566563,310735256692351743835,36777⟩,⟨309148,5318,1570071,310993151993452142751,36593⟩,⟨309279,5318,1574456,311318142074454871368,36360⟩,⟨309443,5318,1579937,311725148587267855882,36074⟩,⟨309647,5318,1586788,312231651148909295763,35728⟩,⟨309902,5318,1595351,312865192227713559958,35305⟩,⟨310190,5318,1604984,313581271154397306380,34841⟩]) (by decide +kernel)
private theorem cvthin7_9_5_30 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1604985 1633000 5 5 :=
  agree (xs:=[⟨310513,5318,1615821,314385079213670738436,34338⟩,⟨310916,5320,1628704,315343756230903070757,33812⟩,⟨311044,5320,1632999,315661670239037874618,33787⟩]) (by decide +kernel)
private theorem cvthin7_9_6_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1530560 6 6 :=
  agree (xs:=[⟨303154,5617,1293702,290103893736308211381,62415⟩,⟨306112,5625,1385578,297082652410363137393,56015⟩,⟨305202,5457,1399934,298195269225162233493,51087⟩,⟨305768,5459,1417879,299529541755612542443,50037⟩,⟨306471,5461,1440310,301202638242551186026,48590⟩,⟨307192,5465,1462741,302892029663849973281,46560⟩,⟨307897,5467,1485172,304571311451690371099,45706⟩,⟨308507,5468,1504799,306058162199422102912,43710⟩,⟨308976,5470,1519519,307166655006619815261,43223⟩,⟨309324,5471,1530559,308004757223288345097,42476⟩]) (by decide +kernel)
private theorem cvthin7_9_6_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1530560 1560730 6 6 :=
  agree (xs:=[⟨309587,5472,1538839,308631469448546623549,42126⟩,⟨309786,5473,1545049,309100576232626643984,41876⟩,⟨309929,5473,1549706,309453808761836460138,41695⟩,⟨310045,5474,1553199,309718205567304244973,41564⟩,⟨310119,5474,1555600,309901233912745739916,41464⟩,⟨310165,5474,1557101,310015101909282273909,41396⟩,⟨310209,5475,1558227,310101635902217171858,41355⟩,⟨310160,5467,1559009,310158553155164724153,41324⟩,⟨308842,5318,1559791,310215342540361343197,41305⟩,⟨308870,5318,1560729,310284427846251096666,41287⟩]) (by decide +kernel)
private theorem cvthin7_9_6_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1560730 1599168 6 6 :=
  agree (xs:=[⟨308907,5318,1561980,310375700646939431577,41266⟩,⟨308954,5318,1563543,310491688123414594962,41237⟩,⟨309012,5318,1565496,310634833314282291426,41203⟩,⟨309085,5318,1567937,310815050735037311325,41160⟩,⟨309176,5318,1570988,311039798371792265493,41105⟩,⟨309289,5318,1574801,311318963373670181328,41040⟩,⟨309432,5318,1579567,311672396299214052677,40961⟩,⟨309592,5318,1584928,312068272450962114777,40857⟩,⟨309791,5318,1591629,312560740216093714849,40752⟩,⟨310016,5318,1599167,313129183927778239941,39605⟩]) (by decide +kernel)
private theorem cvthin7_9_6_30 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1599168 1633000 6 6 :=
  agree (xs:=[⟨310269,5318,1607647,313767127703330013175,38398⟩,⟨310554,5318,1617187,314484565447281362143,37135⟩,⟨310878,5318,1628057,315299065725599939474,35815⟩,⟨311025,5318,1632999,315665713966623657299,35584⟩]) (by decide +kernel)
private theorem cvthin7_9_7_0 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1179639 1557454 7 7 :=
  agree (xs:=[⟨303086,5608,1293702,290103132482623694465,66908⟩,⟨306801,5558,1424953,299942559698675117233,64208⟩,⟨307204,5462,1463962,302815191236437952057,61178⟩,⟨308126,5465,1493219,305084634455544526953,55171⟩,⟨308816,5467,1515162,306773630613615786057,51560⟩,⟨309330,5468,1531619,308037407916446439650,49361⟩,⟨309654,5469,1541905,308826716417072481777,47974⟩,⟨309899,5470,1549619,309415016484771875609,47224⟩,⟨310056,5471,1554440,309785197243550862848,46668⟩,⟨310149,5471,1557453,310017726097565221771,46333⟩]) (by decide +kernel)
private theorem cvthin7_9_7_10 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1557454 1599386 7 7 :=
  agree (xs:=[⟨310212,5471,1559524,310174983649350916441,46132⟩,⟨308888,5318,1561336,310306797494703226570,46007⟩,⟨308955,5318,1563601,310472582139572818870,45926⟩,⟨309040,5318,1566432,310682929966080199181,45827⟩,⟨309145,5318,1569970,310942906663057342781,45702⟩,⟨309264,5318,1573950,311237954387259630697,45537⟩,⟨309412,5318,1578925,311604705381705614832,45367⟩,⟨309579,5318,1584521,312019171533894104738,45144⟩,⟨309788,5318,1591516,312537549440778802690,44929⟩,⟨310023,5318,1599385,313121477865835157599,44642⟩]) (by decide +kernel)
private theorem cvthin7_9_7_20 : Coverage 9 7 355000 133823 133823 133823 7 7 2368721 5318 218026245800478829652912 1599386 1633000 7 7 :=
  agree (xs:=[⟨310287,5318,1608237,313777987648302209761,44334⟩,⟨310584,5318,1618195,314517276488455456402,44001⟩,⟨310915,5318,1629298,315342076287775797246,43648⟩,⟨311025,5318,1632999,315622202703884245045,43020⟩]) (by decide +kernel)
theorem thin_7_9 : RegionPlan 9 7 6 1179639 1633000 :=
  ⟨_,_,_,_,_,card_thin7_9,((((cvthin7_9_0_0.join cvthin7_9_0_10).stack (cvthin7_9_1_0.join cvthin7_9_1_10)).stack ((cvthin7_9_2_0.join (cvthin7_9_2_10.join cvthin7_9_2_20)).stack (cvthin7_9_3_0.join (cvthin7_9_3_10.join cvthin7_9_3_20)))).stack (((cvthin7_9_4_0.join (cvthin7_9_4_10.join cvthin7_9_4_20)).stack ((cvthin7_9_5_0.join cvthin7_9_5_10).join (cvthin7_9_5_20.join cvthin7_9_5_30))).stack (((cvthin7_9_6_0.join cvthin7_9_6_10).join (cvthin7_9_6_20.join cvthin7_9_6_30)).stack (cvthin7_9_7_0.join (cvthin7_9_7_10.join cvthin7_9_7_20)))))⟩
private theorem linear_thin7_9 : NarrowFour 9 7 355000 133823 2368721 5318 218026245800478829652912 := by
  have hp : pageMix 9 7 355000 133823 2368721 5318 0 27856072 ns_thin7_9=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_9 : LinearBand 9 7 1633000 :=
  ⟨_,_,_,_,_,linear_thin7_9,((((cvthin7_9_0_0.join cvthin7_9_0_10).stack (cvthin7_9_1_0.join cvthin7_9_1_10)).stack ((cvthin7_9_2_0.join (cvthin7_9_2_10.join cvthin7_9_2_20)).stack (cvthin7_9_3_0.join (cvthin7_9_3_10.join cvthin7_9_3_20)))).stack (((cvthin7_9_4_0.join (cvthin7_9_4_10.join cvthin7_9_4_20)).stack ((cvthin7_9_5_0.join cvthin7_9_5_10).join (cvthin7_9_5_20.join cvthin7_9_5_30))).stack (((cvthin7_9_6_0.join cvthin7_9_6_10).join (cvthin7_9_6_20.join cvthin7_9_6_30)).stack (cvthin7_9_7_0.join (cvthin7_9_7_10.join cvthin7_9_7_20)))))⟩
private def ns_thin7_17 : List Node := unpackNodes 399 588 2 19 26 1 22584919 0x95f654859f22a7650998a7f3163c6d49cc1c8d9112667ee2fedc9659e4a625c4c40122df10fb454704d43124d151e688d788388ea154ca0717681c798000031105c (unpackNodes 1 732 12 22 80 10411 24955399 0x24e58a96293957658a4e13f9619393ea58a4e0d596193922658a4e44b9629380625864e3bf962937e0a5864e31c962938b0258a4de6f9619387c658a4dd8d9619383ea58a4e06e962922fb258636b179628d3cda586338909628c6e3258a2f7df9618b614658a2ad889618a172e58a2555b962886e2a5861e2559628668ae5861502496283dfb2589053e74b036296cfa42abd10c62b11c8c84d5e2d3e81fde3095c54d8f19034c190fa0d14033e70001ec000cfcbc3e83381b4fa051b3718f1e90d8960ca22d3e8280b7cc8027a380c7316dbcfa0c34763e809a45031c99ee53202f7968fa0708712581299dc640b7be33e82d0a7cf9c000000002c2d0cfa0accf83e810f32063c64aae258290c18fa07feeb32007d41431c9a5573e8253974fa01cec80c71c7fdcc8088ecd3e813c090960332ba18f1ed8c8fa0740143e80b0cc86402ad0c18f0a67a46402830318f ([]))
private theorem card_thin7_17 : RegionCard 17 7 5 238000 102969 1261391 3431 74906113403172321992322 := by
  have hp : pageMix 17 7 238000 102969 1261391 3431 0 22584429 ns_thin7_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_17_0_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 0 0 :=
  agree (xs:=[⟨223943,3646,2350326,98833832856643696301,30978⟩,⟨223197,3532,2389999,99621807197914307996,32266⟩]) (by decide +kernel)
private theorem cvthin7_17_1_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 1 1 :=
  agree (xs:=[⟨223903,3643,2350326,98841082745057784647,31793⟩,⟨223169,3530,2389999,99633510206801224693,32692⟩]) (by decide +kernel)
private theorem cvthin7_17_2_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 2 2 :=
  agree (xs:=[⟨223822,3637,2350326,98850856068536732239,32275⟩,⟨223169,3530,2389999,99650331013239403373,32916⟩]) (by decide +kernel)
private theorem cvthin7_17_3_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 3 3 :=
  agree (xs:=[⟨223755,3632,2350326,98855346306256012067,33743⟩,⟨223115,3526,2389999,99661867654226228962,33608⟩]) (by decide +kernel)
private theorem cvthin7_17_4_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 4 4 :=
  agree (xs:=[⟨223648,3624,2350326,98858430169089017542,35717⟩,⟨223074,3523,2389999,99673227821560365327,34584⟩]) (by decide +kernel)
private theorem cvthin7_17_5_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 5 5 :=
  agree (xs:=[⟨223406,3606,2350326,98826657153143396776,42511⟩,⟨223019,3519,2389999,99673111330592221556,37684⟩]) (by decide +kernel)
private theorem cvthin7_17_6_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 6 6 :=
  agree (xs:=[⟨222922,3570,2350326,98802462334788214094,48243⟩,⟨222869,3508,2389999,99645595142453919258,45664⟩]) (by decide +kernel)
private theorem cvthin7_17_7_0 : Coverage 17 7 238000 102969 102969 102969 7 7 1261391 3431 74906113403172321992322 2228207 2390000 7 7 :=
  agree (xs:=[⟨222357,3528,2350326,98804658533633359918,51480⟩,⟨222746,3499,2389999,99641612033861468201,51480⟩]) (by decide +kernel)
theorem thin_7_17 : RegionPlan 17 7 5 2228207 2390000 :=
  ⟨_,_,_,_,_,card_thin7_17,(((cvthin7_17_0_0.stack cvthin7_17_1_0).stack (cvthin7_17_2_0.stack cvthin7_17_3_0)).stack ((cvthin7_17_4_0.stack cvthin7_17_5_0).stack (cvthin7_17_6_0.stack cvthin7_17_7_0)))⟩
private theorem linear_thin7_17 : NarrowFour 17 7 238000 102969 1261391 3431 74906113403172321992322 := by
  have hp : pageMix 17 7 238000 102969 1261391 3431 0 22584429 ns_thin7_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_17 : LinearBand 17 7 2390000 :=
  ⟨_,_,_,_,_,linear_thin7_17,(((cvthin7_17_0_0.stack cvthin7_17_1_0).stack (cvthin7_17_2_0.stack cvthin7_17_3_0)).stack ((cvthin7_17_4_0.stack cvthin7_17_5_0).stack (cvthin7_17_6_0.stack cvthin7_17_7_0)))⟩
private def ns_thin7_16 : List Node := unpackNodes 388 392 2 19 26 1 22342770 0x8fb4d45260a14838fe5ca797d939dae9b87a8cfc0261d752ddd0956ff89e84a48edd215930f03f46b19a2efcd143cd086d84360c2144e506cb501b1e4000030e554 (unpackNodes 193 114257 12 22 78 10120 24615528 0x22228a85f88897217e21e3f85e8887ea17e221c385f88766e17a2214a85f88841e17e21cd085e8881c217e2201c85f886f4a17a21f5d85f887bc617e21a8d85e8877ea17e21d6e85f83018617a0a63685f82381a17e06fcc85e8159de17e0367285f803d9a179febf785f7f01f217df8c6285e7d677217df1d0b85f7b53ea179e8b1885f78cc8217ce15a53cf2d80ecc340d8e200022c79c92cb344630c17e4dc618366a80c52c1b10c30aede630c2b5b1cc34ab75f30c0cc59830c5a9c818829e6c0c307ee8824902abd8008a33b230c28410cc34096e30011e3b549289b82830c1426cc6182c1450c5255ce0c30921b530c23ad30c348ab5830c09657831045259187209108c305f3bc249009ed000878a4130c1cdf34c340000000114734092867b2030c0c033c61c1560d0c416a490c30536e530c03a89c3140d4b80c40302a03100adc20c5 ([]))
private theorem card_thin7_16 : RegionCard 16 7 5 238000 100100 1433332 3412 67594686546599239332069 := by
  have hp : pageMix 16 7 238000 100100 1433332 3412 0 22342280 ns_thin7_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_16_0_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 0 0 :=
  agree (xs:=[⟨220227,3566,2218248,90573143987568541621,29248⟩,⟨222341,3578,2315999,92578133260636747413,28016⟩]) (by decide +kernel)
private theorem cvthin7_16_1_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 1 1 :=
  agree (xs:=[⟨220201,3564,2218248,90580238271531001008,29727⟩,⟨222314,3576,2315999,92588293096651878858,27985⟩]) (by decide +kernel)
private theorem cvthin7_16_2_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 2 2 :=
  agree (xs:=[⟨220189,3563,2218248,90587158180729488853,30635⟩,⟨222301,3575,2315999,92595245326868087384,28582⟩]) (by decide +kernel)
private theorem cvthin7_16_3_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 3 3 :=
  agree (xs:=[⟨220163,3561,2218248,90590907952090433509,31981⟩,⟨222275,3573,2315999,92601186830259490996,29514⟩]) (by decide +kernel)
private theorem cvthin7_16_4_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 4 4 :=
  agree (xs:=[⟨220138,3559,2218248,90590676890975606222,34566⟩,⟨222248,3571,2315999,92603443021945729933,31207⟩]) (by decide +kernel)
private theorem cvthin7_16_5_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 5 5 :=
  agree (xs:=[⟨220074,3554,2218248,90570672976980519920,40548⟩,⟨222222,3569,2315999,92600503438862593007,34607⟩]) (by decide +kernel)
private theorem cvthin7_16_6_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 6 6 :=
  agree (xs:=[⟨219935,3543,2218248,90529811245221797787,50047⟩,⟨222116,3561,2315999,92568009209517147727,43012⟩]) (by decide +kernel)
private theorem cvthin7_16_7_0 : Coverage 16 7 238000 100100 100100 100100 7 7 1433332 3412 67594686546599239332069 2097136 2316000 7 7 :=
  agree (xs:=[⟨219808,3533,2218248,90569280557471173664,49891⟩,⟨221745,3533,2315999,92547102086681660265,49533⟩]) (by decide +kernel)
theorem thin_7_16 : RegionPlan 16 7 5 2097136 2316000 :=
  ⟨_,_,_,_,_,card_thin7_16,(((cvthin7_16_0_0.stack cvthin7_16_1_0).stack (cvthin7_16_2_0.stack cvthin7_16_3_0)).stack ((cvthin7_16_4_0.stack cvthin7_16_5_0).stack (cvthin7_16_6_0.stack cvthin7_16_7_0)))⟩
private theorem linear_thin7_16 : NarrowFour 16 7 238000 100100 1433332 3412 67594686546599239332069 := by
  have hp : pageMix 16 7 238000 100100 1433332 3412 0 22342280 ns_thin7_16=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_16 : LinearBand 16 7 2316000 :=
  ⟨_,_,_,_,_,linear_thin7_16,(((cvthin7_16_0_0.stack cvthin7_16_1_0).stack (cvthin7_16_2_0.stack cvthin7_16_3_0)).stack ((cvthin7_16_4_0.stack cvthin7_16_5_0).stack (cvthin7_16_6_0.stack cvthin7_16_7_0)))⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_thin7_12 : List Node := unpackNodes 357 1430 2 18 26 1 18525705 0x906358b83685bd9809ca7aa617545a6f2096982a633215d59256e0d50d064a34943f0e3d36d36c462ff1529566227091bb2a14c0d0de6a06ef900002df054 (unpackNodes 1 761 12 22 80 9321 20802535 0x210ba2867841e6219a1077b866841d6e19a10739866841c5619a106ee866841b1619a106978668419a219a10a218678417ee19a105bd8668415ea19a1053186684138a19a1048a8668184b2199fe81f8667f56be199fc53c8677eacda199f92b08667dde4a199f59798667cdfe6199f128b8667ba24a199eb9538667a0fa6199e4adb867780846198ee4494333165b0e0026f230b1275098b34c35a837f1d1ee88604dcc81673044e8dfcbf9d137e0001c8000be7ee37f2f5244e004ace21641c2430868b9ef537f24d368b2c24b600b32da2ece00b459b37f08db882c48e9982cd2bfb28dfc6831c2181151a459caad0a37f29f234df8000000002945e0e00a19c637f0fdef05945e64f219268fa0dfc787212cc076aa42cc91b3c37f233c44dfc1b6820b21b0ee8b308279838012cf30860310371661d888cdfc6f67237f0aa264598293e61650a09cc59826cf3165 ([]))
private theorem card_thin7_12 : RegionCard 12 7 4 238000 92190 1405533 3087 42555220765279173771119 := by
  have hp : pageMix 12 7 238000 92190 1405533 3087 0 18525215 ns_thin7_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_12_0_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 0 0 :=
  agree (xs:=[⟨210481,3650,1689936,68120979573410331105,23515⟩,⟨212164,3657,1768687,69416340651523448890,22596⟩,⟨212251,3550,1827750,70348576956042170849,22934⟩,⟨213492,3556,1886813,71313741747978163258,21800⟩,⟨214477,3561,1933406,72076972635974414510,22144⟩,⟨214078,3454,1974175,72726782391327178606,20580⟩,⟨214214,3456,1979999,72813412080913733752,22308⟩]) (by decide +kernel)
private theorem cvthin7_12_1_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 1 1 :=
  agree (xs:=[⟨210481,3650,1689936,68122778333153331904,24307⟩,⟨212154,3656,1768687,69418677636165111908,23110⟩,⟨212240,3549,1827750,70355851288737329845,22179⟩,⟨213481,3555,1886813,71317056279665336976,21930⟩,⟨214466,3560,1933406,72080388630084531124,22327⟩,⟨214090,3455,1974175,72727347463437862067,21558⟩,⟨214202,3455,1979999,72816157382583724135,22510⟩]) (by decide +kernel)
private theorem cvthin7_12_2_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 2 2 :=
  agree (xs:=[⟨210549,3657,1689936,68129465511271211927,25063⟩,⟨212154,3656,1768687,69419089308664289477,24225⟩,⟨212132,3548,1822828,70272389742079665840,24373⟩,⟨213274,3554,1876969,71152713475344508640,23991⟩,⟨214217,3558,1922044,71896326749562067706,22651⟩,⟨213736,3451,1958266,72474679407720200375,21588⟩,⟨214191,3454,1979999,72819102252784058359,22956⟩]) (by decide +kernel)
private theorem cvthin7_12_3_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 3 3 :=
  agree (xs:=[⟨210549,3657,1689936,68129050349815376849,26793⟩,⟨211855,3653,1755562,69203217899771126206,25541⟩,⟨211742,3545,1804781,69982986261226240191,25381⟩,⟨212907,3551,1860152,70885445826536788938,23613⟩,⟨213927,3556,1908601,71678386339153874922,23143⟩,⟨214683,3560,1944300,72265356697925703608,23127⟩,⟨214180,3453,1979999,72825711676534102959,22371⟩]) (by decide +kernel)
private theorem cvthin7_12_4_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 4 4 :=
  agree (xs:=[⟨210461,3648,1689936,68119578627446232162,29745⟩,⟨211845,3652,1755562,69200412894988468335,27959⟩,⟨211568,3544,1796578,69850348096527999382,27128⟩,⟨212651,3550,1847848,70683199492843103948,25934⟩,⟨213577,3553,1892709,71418282577931916356,24446⟩,⟨214382,3557,1930898,72046614036368433990,23835⟩,⟨213919,3451,1967724,72629379535554760630,23291⟩,⟨214180,3453,1979999,72827677879113995739,23219⟩]) (by decide +kernel)
private theorem cvthin7_12_5_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 5 5 :=
  agree (xs:=[⟨210432,3645,1689936,68096540653156964092,36876⟩,⟨212103,3651,1768687,69407566780044659567,31985⟩,⟨212003,3545,1817906,70191530288229873380,29775⟩,⟨213024,3549,1867125,70997046478879405368,27312⟩,⟨213936,3554,1910191,71705457855263507474,25860⟩,⟨214567,3556,1940732,72210583658164319382,24837⟩,⟨214062,3451,1975090,72751634013754097055,23722⟩,⟨214157,3451,1979999,72830315431046006548,23767⟩]) (by decide +kernel)
private theorem cvthin7_12_6_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 6 6 :=
  agree (xs:=[⟨210422,3644,1689936,68076357583595146208,43789⟩,⟨212269,3641,1781812,69601330977619833268,38826⟩,⟨212416,3544,1839234,70526456936188714991,34093⟩,⟨213458,3548,1889478,71353672973480031532,31402⟩,⟨214178,3552,1923424,71915654314444835886,29886⟩,⟨213553,3446,1951712,72371311958503942354,27317⟩,⟨214225,3457,1979999,72835612168826187891,24437⟩]) (by decide +kernel)
private theorem cvthin7_12_7_0 : Coverage 12 7 238000 92190 92190 92190 7 7 1405533 3087 42555220765279173771119 1572852 1980000 7 7 :=
  agree (xs:=[⟨210305,3632,1689936,68081383992295731901,45949⟩,⟨212728,3608,1821187,70235884269735690364,42492⟩,⟨213241,3544,1880741,71183960981470901725,40115⟩,⟨214160,3549,1924166,71916945890650835743,35067⟩,⟨213617,3445,1955572,72422319216776881828,32785⟩,⟨214112,3447,1979999,72819635507635726479,31363⟩]) (by decide +kernel)
theorem thin_7_12 : RegionPlan 12 7 4 1572852 1980000 :=
  ⟨_,_,_,_,_,card_thin7_12,(((cvthin7_12_0_0.stack cvthin7_12_1_0).stack (cvthin7_12_2_0.stack cvthin7_12_3_0)).stack ((cvthin7_12_4_0.stack cvthin7_12_5_0).stack (cvthin7_12_6_0.stack cvthin7_12_7_0)))⟩
private theorem linear_thin7_12 : NarrowFour 12 7 238000 92190 1405533 3087 42555220765279173771119 := by
  have hp : pageMix 12 7 238000 92190 1405533 3087 0 18525215 ns_thin7_12=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_12 : LinearBand 12 7 1980000 :=
  ⟨_,_,_,_,_,linear_thin7_12,(((cvthin7_12_0_0.stack cvthin7_12_1_0).stack (cvthin7_12_2_0.stack cvthin7_12_3_0)).stack ((cvthin7_12_4_0.stack cvthin7_12_5_0).stack (cvthin7_12_6_0.stack cvthin7_12_7_0)))⟩
private def ns_thin7_13 : List Node := unpackNodes 365 1405 2 18 26 1 19038971 0x938228e1e2889ce82fea7cee17771e718066b73e654de5f0e658b6e524864bc42452ae3e53d37c4630f522a16e232b21c332153160e26e0715e00002e53d0 (unpackNodes 183 115234 11 22 78 9539 21360868 0x10086efe380333ff140213bf8e00c8bfc50082a7e38030fbf1402001f8e00be4fc5005d97e2803dabf1c01683f8a00ef1fc70055f7e280398bf1c01447f8a00db8fc7004b47e28023fbf13f5edbf8ded18cfc4f603d7e37a971bf13d2081f8de7088fc4f28c27e278cad3f1bc10d5f89de0d6fc6ed63c7e275e447f1ba6debf89cf348fc66bb903952b86a96f81820800084ae344e55e792de16cfe8b78670442e4a97715bc5416eade29b3bd6f14b1d2b7c30a8b16e2b7ee9702887696f0f5bd089c095440004f4fdadf2717d96f010dbe000759d744e4be95ade13b2b8b80551ea2e09292b5bc47d352de232c256f9123e4b7824fff170222c896f2063fd6f0be23089c024f00023c66d2de1cfb256f000000000528c944e34997adf0c3878b782c0322e05c9295bc2ad80ade03d90c5c01c6082e00cf4e17005d900b8 ([]))
private theorem card_thin7_13 : RegionCard 13 7 4 238000 94348 1392504 3043 46540555553042688677420 := by
  have hp : pageMix 13 7 238000 94348 1392504 3043 0 19038481 ns_thin7_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_13_0_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 0 0 :=
  agree (xs:=[⟨213540,3684,1822014,73552488142858453664,24690⟩,⟨214735,3620,1913890,75119891669512869039,23628⟩,⟨214746,3518,1971312,76092741875472794394,24534⟩,⟨216198,3521,2043089,77335139047205254733,22967⟩,⟨217485,3528,2103999,78394310237505560444,23072⟩]) (by decide +kernel)
private theorem cvthin7_13_1_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 1 1 :=
  agree (xs:=[⟨213509,3681,1822014,73554664805335185157,25363⟩,⟨214724,3619,1913890,75123894360694226234,23915⟩,⟨214701,3514,1971312,76096497455133586615,24835⟩,⟨216021,3518,2035911,77215941698248974768,22841⟩,⟨217293,3526,2095488,78249957451298698782,23265⟩,⟨216134,3416,2103999,78387116288464881638,24302⟩]) (by decide +kernel)
private theorem cvthin7_13_2_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 2 2 :=
  agree (xs:=[⟨213509,3681,1822014,73549230801093879320,27855⟩,⟨214713,3618,1913890,75126534748586592739,24586⟩,⟨214565,3512,1965570,76001355811920453784,25428⟩,⟨215896,3517,2030170,77118642418520459125,23558⟩,⟨217267,3525,2094770,78242436243786951400,23357⟩,⟨216122,3415,2103999,78392831159467127260,24316⟩]) (by decide +kernel)
private theorem cvthin7_13_3_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 3 3 :=
  agree (xs:=[⟨213457,3676,1822014,73554420882051095985,28225⟩,⟨214702,3617,1913890,75127360672210963580,25857⟩,⟨214723,3526,1965570,76008615106088531425,26105⟩,⟨215896,3517,2030170,77117853428842965363,25204⟩,⟨217060,3523,2085542,78083818411648513031,23932⟩,⟨217449,3525,2103999,78405294245538495484,24197⟩]) (by decide +kernel)
private theorem cvthin7_13_4_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 4 4 :=
  agree (xs:=[⟨213394,3670,1822014,73546419931370776071,31471⟩,⟨214403,3614,1900765,74893763868007421196,28744⟩,⟨215568,3620,1954906,75846602417245438810,27512⟩,⟨215567,3513,2015814,76872927598797832905,26142⟩,⟨216736,3520,2070930,77831630358947965888,24894⟩,⟨217437,3524,2103999,78410997091236670952,24203⟩]) (by decide +kernel)
private theorem cvthin7_13_5_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 5 5 :=
  agree (xs:=[⟨213247,3656,1822014,73518978997941076998,38178⟩,⟨214658,3613,1913890,75111722600754628345,33173⟩,⟨215555,3610,1959828,75927722242689916268,30305⟩,⟨215595,3513,2017250,76898095229591794403,28066⟩,⟨216842,3519,2076890,77938034389942386349,26018⟩,⟨217413,3522,2103999,78415209638569569309,24714⟩]) (by decide +kernel)
private theorem cvthin7_13_6_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 6 6 :=
  agree (xs:=[⟨212870,3620,1822014,73487313196136429416,44518⟩,⟨214891,3610,1927015,75314390707855363706,40715⟩,⟨214696,3504,1976791,76184785070566722246,34784⟩,⟨215866,3510,2032789,77155711657134472084,32592⟩,⟨217001,3517,2086196,78091414238762506711,30365⟩,⟨217401,3521,2103999,78418982648954000816,25587⟩]) (by decide +kernel)
private theorem cvthin7_13_7_0 : Coverage 13 7 238000 94348 94348 94348 7 7 1392504 3043 46540555553042688677420 1703923 2104000 7 7 :=
  agree (xs:=[⟨212576,3592,1822014,73485448204662944841,47170⟩,⟨215749,3592,1979515,76217582612785474701,45559⟩,⟨216008,3507,2041757,77288857276324996475,39847⟩,⟨217163,3514,2096218,78255386513515726977,35347⟩,⟨216026,3407,2103999,78400094586190678726,31965⟩]) (by decide +kernel)
theorem thin_7_13 : RegionPlan 13 7 4 1703923 2104000 :=
  ⟨_,_,_,_,_,card_thin7_13,(((cvthin7_13_0_0.stack cvthin7_13_1_0).stack (cvthin7_13_2_0.stack cvthin7_13_3_0)).stack ((cvthin7_13_4_0.stack cvthin7_13_5_0).stack (cvthin7_13_6_0.stack cvthin7_13_7_0)))⟩
private theorem linear_thin7_13 : NarrowFour 13 7 238000 94348 1392504 3043 46540555553042688677420 := by
  have hp : pageMix 13 7 238000 94348 1392504 3043 0 19038481 ns_thin7_13=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_13 : LinearBand 13 7 2104000 :=
  ⟨_,_,_,_,_,linear_thin7_13,(((cvthin7_13_0_0.stack cvthin7_13_1_0).stack (cvthin7_13_2_0.stack cvthin7_13_3_0)).stack ((cvthin7_13_4_0.stack cvthin7_13_5_0).stack (cvthin7_13_6_0.stack cvthin7_13_7_0)))⟩
private def ns_thin7_14 : List Node := unpackNodes 375 1117 2 18 26 1 20145693 0x93bd28de8588ba682b5d7d49a77171716e66b109652de5ea89588ea521ba4b62144fd23e2693795a30a7929efa22f011c16e150c10e1820708900002f2f10 (unpackNodes 187 116068 12 22 78 9789 22470505 0x20f0ab81983b24a0620ec6481883b0ce0620efee81983af220620eb8c81883ad2e0620eef581983aaf20620ea6b81883a8560620eda481983a53e0620e8df81883a1920620ebcd819839d320620e6a98188397de0620e91d819835b3e061f4bba8187cb5d6061f0be58187ba8fa065ebcd78187a388e061e599a81878878e065ddafd81876397e060dc6233af2c78c0bcc0c79900021f1bc8dcaf71d2f2175c205e834aae0be2b3be8bc8ab8fe2f22a93c0bcca889a2f20c77b02f458aad17a29536cbcc7ce37235027e64008a12c22f227ccd0bcc08d130011de16c8d89a2fd2f213ff005e82b62d0be2529acbc89193f2f2239d54bcc8abb72f20957c02f44538117a20c080bcc5fe3f236008e2c00479bd92f21d35e8bcc0000000114bc048d8697be2f20c44345e81606b0be172c20bc855aa32f203d1302f80e0b20be032bb82f40b8350be ([]))
private theorem card_thin7_14 : RegionCard 14 7 4 238000 96825 1381020 2827 51766916618332442982940 := by
  have hp : pageMix 14 7 238000 96825 1381020 2827 0 20145202 ns_thin7_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_14_0_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 0 0 :=
  agree (xs:=[⟨216370,3693,1954092,79817220767889925819,27798⟩,⟨217443,3587,2066540,81886445596250446034,24714⟩,⟨219350,3599,2153999,83521007152476278695,25775⟩]) (by decide +kernel)
private theorem cvthin7_14_1_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 1 1 :=
  agree (xs:=[⟨216370,3693,1954092,79814502270824819435,29575⟩,⟨217180,3586,2054046,81649447338505018948,26755⟩,⟨219049,3595,2141505,83295743947839237707,25206⟩,⟨217906,3482,2153999,83484297195693155983,26911⟩]) (by decide +kernel)
private theorem cvthin7_14_2_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 2 2 :=
  agree (xs:=[⟨216370,3693,1954092,79813125575692817323,31465⟩,⟨217156,3584,2054046,81654017609220386884,27239⟩,⟨219037,3594,2141505,83300983985153316435,25610⟩,⟨217882,3480,2153999,83494789124692360624,26673⟩]) (by decide +kernel)
private theorem cvthin7_14_3_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 3 3 :=
  agree (xs:=[⟨216235,3681,1954092,79823706729408730964,31237⟩,⟨217144,3583,2054046,81657501497135905110,28238⟩,⟨218761,3592,2129011,83066109506419474043,27064⟩,⟨217869,3479,2153999,83500580981145104523,26956⟩]) (by decide +kernel)
private theorem cvthin7_14_4_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 4 4 :=
  agree (xs:=[⟨216168,3675,1954092,79824747132204904606,33130⟩,⟨216858,3580,2041551,81425549122300366577,30289⟩,⟨218673,3590,2125887,83011915357710243479,27759⟩,⟨217857,3478,2153999,83506718499846919174,27514⟩]) (by decide +kernel)
private theorem cvthin7_14_5_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 5 5 :=
  agree (xs:=[⟨216022,3662,1954092,79817734906119015244,36571⟩,⟨216835,3578,2041551,81417848286461419578,34304⟩,⟨218495,3587,2118859,82876567799030432007,30613⟩,⟨217832,3476,2153999,83511269084330349383,28469⟩]) (by decide +kernel)
private theorem cvthin7_14_6_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 6 6 :=
  agree (xs:=[⟨215551,3620,1954092,79773022491012784050,45915⟩,⟨217289,3574,2066540,81839165596046514202,43732⟩,⟨218714,3583,2132134,83111682066641104079,36074⟩,⟨217783,3472,2153999,83501372411459892982,33346⟩]) (by decide +kernel)
private theorem cvthin7_14_7_0 : Coverage 14 7 238000 96825 96825 96825 7 7 1381020 2827 51766916618332442982940 1834994 2154000 7 7 :=
  agree (xs:=[⟨215124,3582,1954092,79777961698380826489,48409⟩,⟨218529,3573,2129010,82994590664330381815,48409⟩,⟨217733,3468,2153999,83485119561559700528,39405⟩]) (by decide +kernel)
theorem thin_7_14 : RegionPlan 14 7 4 1834994 2154000 :=
  ⟨_,_,_,_,_,card_thin7_14,(((cvthin7_14_0_0.stack cvthin7_14_1_0).stack (cvthin7_14_2_0.stack cvthin7_14_3_0)).stack ((cvthin7_14_4_0.stack cvthin7_14_5_0).stack (cvthin7_14_6_0.stack cvthin7_14_7_0)))⟩
private theorem linear_thin7_14 : NarrowFour 14 7 238000 96825 1381020 2827 51766916618332442982940 := by
  have hp : pageMix 14 7 238000 96825 1381020 2827 0 20145202 ns_thin7_14=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_14 : LinearBand 14 7 2154000 :=
  ⟨_,_,_,_,_,linear_thin7_14,(((cvthin7_14_0_0.stack cvthin7_14_1_0).stack (cvthin7_14_2_0.stack cvthin7_14_3_0)).stack ((cvthin7_14_4_0.stack cvthin7_14_5_0).stack (cvthin7_14_6_0.stack cvthin7_14_7_0)))⟩
private def ns_thin7_15 : List Node := unpackNodes 379 557 2 19 26 1 21459288 0x8e73144bc320eae4fc48a78d563965a9b3f74cebcc611d52d87c9549589d6a2486e92120d0eead46a6a22ecf2140ea8860b435dcc142d506bce81b0f80000303768 (unpackNodes 189 113227 12 22 78 9888 23710429 0x21568182e8549aa0b61524082d85484a0b6151e182d8546b20b61517582d8544e60b6150f782d8542ca0b61506582d8540520b614fbb82d853d6e0b614ef182d8539fa0b60d8eb82e7ffe660b5feaa082d7f4eda0b5fba9c82d7e7c2e0b5f80ae82d7d7ca20b5f3a0382d7c42fa0b5ee2ba82d7abd020b5e757182d78d1220b5dea8c82d765b0e0b4dceaa3b92c8844be80d1d2000220cac8f4afb5f2fa1767405f4352270c02b3f68be8ab4b62f92a7b20be8a83df2fa0c88942fc58ac917e2922d0be87c7d623b029830008a02532f92781e0be8092930011db0288f098ea12fa13cf1c5f42b35f0c024c46cbe88fa8b2f9231890be888af22fa093b502fc4427f17e201f78be85de4d23b009b6000876f9b2f91c7decbe8000000011434308f0669762fa0bdcb85f4154270c0166e98be85299e2f903a0f83000d31c0bf02fd7c2fc0accf0c0 ([]))
private theorem card_thin7_15 : RegionCard 15 7 5 238000 97803 1549595 3367 61399328194015891959669 := by
  have hp : pageMix 15 7 238000 97803 1549595 3367 0 21458798 ns_thin7_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvthin7_15_0_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 0 0 :=
  agree (xs:=[⟨218148,3613,2086170,83923139286916179597,27205⟩,⟨219566,3621,2151283,85179020781847231842,27337⟩,⟨219910,3515,2234999,86735388257376435998,26366⟩]) (by decide +kernel)
private theorem cvthin7_15_1_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 1 1 :=
  agree (xs:=[⟨218136,3612,2086170,83923318176416607501,28538⟩,⟨219340,3618,2141981,85002673381612385018,28011⟩,⟨219655,3513,2223371,86516601560269775287,27199⟩,⟨219897,3514,2234999,86737596495140666869,27268⟩]) (by decide +kernel)
private theorem cvthin7_15_2_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 2 2 :=
  agree (xs:=[⟨218148,3613,2086170,83940082511420838933,27814⟩,⟨219328,3617,2141981,85008972904324453751,28607⟩,⟨219426,3513,2211744,86302189524398340311,27865⟩,⟨219884,3513,2234999,86740064925221969724,28296⟩]) (by decide +kernel)
private theorem cvthin7_15_3_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 3 3 :=
  agree (xs:=[⟨217834,3609,2073045,83680526962455476348,30743⟩,⟨218908,3613,2123656,84657687876149996807,29909⟩,⟨218837,3505,2186919,85833884886628255277,28854⟩,⟨219859,3511,2234999,86754850397639050470,27451⟩]) (by decide +kernel)
private theorem cvthin7_15_4_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 4 4 :=
  agree (xs:=[⟨217787,3605,2073045,83676110867344637795,33660⟩,⟨218883,3611,2123656,84658268255620571960,31840⟩,⟨218812,3503,2186919,85839124440585813395,29868⟩,⟨219846,3510,2234999,86758362659874917252,28684⟩]) (by decide +kernel)
private theorem cvthin7_15_5_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 5 5 :=
  agree (xs:=[⟨218076,3607,2086170,83913290130817280543,39427⟩,⟨218935,3608,2128028,84735481695283548214,35736⟩,⟨218760,3501,2185582,85811839146051717509,32643⟩,⟨219807,3507,2234999,86759183446402314993,30655⟩]) (by decide +kernel)
private theorem cvthin7_15_6_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 6 6 :=
  agree (xs:=[⟨217921,3594,2086170,83906499283154040436,43400⟩,⟨219070,3596,2141981,84986356008484849605,41705⟩,⟨219249,3499,2211744,86292564775403061326,38304⟩,⟨219756,3503,2234999,86750189601652345065,35325⟩]) (by decide +kernel)
private theorem cvthin7_15_7_0 : Coverage 15 7 238000 97803 97803 97803 7 7 1549595 3367 61399328194015891959669 1966065 2235000 7 7 :=
  agree (xs:=[⟨217813,3585,2086170,83900406090408108811,48898⟩,⟨219848,3539,2216395,86369707076219052239,48898⟩,⟨219667,3496,2234999,86733368943528545259,42056⟩]) (by decide +kernel)
theorem thin_7_15 : RegionPlan 15 7 5 1966065 2235000 :=
  ⟨_,_,_,_,_,card_thin7_15,(((cvthin7_15_0_0.stack cvthin7_15_1_0).stack (cvthin7_15_2_0.stack cvthin7_15_3_0)).stack ((cvthin7_15_4_0.stack cvthin7_15_5_0).stack (cvthin7_15_6_0.stack cvthin7_15_7_0)))⟩
private theorem linear_thin7_15 : NarrowFour 15 7 238000 97803 1549595 3367 61399328194015891959669 := by
  have hp : pageMix 15 7 238000 97803 1549595 3367 0 21458798 ns_thin7_15=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_15 : LinearBand 15 7 2235000 :=
  ⟨_,_,_,_,_,linear_thin7_15,(((cvthin7_15_0_0.stack cvthin7_15_1_0).stack (cvthin7_15_2_0.stack cvthin7_15_3_0)).stack ((cvthin7_15_4_0.stack cvthin7_15_5_0).stack (cvthin7_15_6_0.stack cvthin7_15_7_0)))⟩
private def ns_lin7_11 : List Node := unpackNodes 225 1027 2 18 26 1 11493463 0x5c84d5990655bc5529a64ea914b5a6474d543d2a3fabd3c07637c9133fca2faa12bb82275492340a1ecfd1a9ce1623511d5e0d57508f3e04755000028a0fc (unpackNodes 113 72171 11 21 78 5889 12953180 0x9e4eacdf9e2e8cde9e2ddcde9e2d0cde9e2c44de9e2b64de9e2a74de9e2974de9e285cde9e2734de9e25ecde9e2494de9e2314de9e217cde9e1fbcde9e1dccde9e1bbcde9e1964de9e16e4de9e140cde9e10f4de9e0d7cde9a4cdcde968fbcde95fc6cde957604df94a0c4de93d304de92eb44de91e524de90bb5cde8f6774de42af223635ebb9c603a81000290b01543530c1c51c45b8e30fe0a072347d39c5341ab9c533b1a1c5335c91c60f0b68711aeea8e3324941c5261a815402d63800314719c6308f11c50290e000248599542f3001c51876e8e30d3f08722d99c9c52cb759c52bdaf9c62abc11c50b7788711559d0e3286f29c51dae315400bda00125c211c5244391c50000000019d8615420ff59c60f4dc8e206f340721d1269c51af0d9c504e5b8720476e0710423a87203b0e871 ([]))
private theorem cvlin7_11_0 : Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 6736812882673904186010 1441781 1859750 0 7 :=
  agree (xs:=[⟨133924,2368,1569733,10939145738997383956,0⟩,⟨133739,2306,1598952,11014329495492028298,0⟩,⟨134300,2309,1640083,11122419158959873454,0⟩,⟨134902,2311,1685070,11241300060994252122,0⟩,⟨135365,2313,1719232,11332322684268344003,0⟩,⟨135723,2315,1745328,11402017231554685861,0⟩,⟨135318,2246,1768162,11460948480817211873,0⟩,⟨135684,2248,1795634,11532695666576939296,0⟩,⟨136123,2250,1828726,11619876913652902542,0⟩,⟨136536,2252,1859749,11701942819490742218,0⟩]) (by decide +kernel)
private theorem cvlin7_11_10 : Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 6736812882673904186010 1859750 1928000 0 7 :=
  agree (xs:=[⟨136935,2254,1889608,11781368428193981178,0⟩,⟨137249,2255,1913602,11845411912305344448,0⟩,⟨137442,2256,1927999,11883961602359737477,0⟩]) (by decide +kernel)
private theorem linear_lin7_11 : NarrowFour 11 7 153000 58245 925562 1665 6736812882673904186010 := by
  have hp : pageMix 11 7 153000 58245 925562 1665 0 11492973 ns_lin7_11=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel
theorem linear_band_7_11 : LinearBand 11 7 1928000 :=
  ⟨_,_,_,_,_,linear_lin7_11,(cvlin7_11_0.join cvlin7_11_10)⟩
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltSlope {v : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : FlexibleCoverage H.totalDegree (Raw.index H) (131071*H.totalDegree) j v v)
    (hv : topSlope H-H.totalDegree = v)
    (ht : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  have hm := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short hm
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) ht hv.ge hv.le
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

def excludedSlope (b u g : ℕ) : Prop :=
  (b = 15 ∧ u = 5 ∧ g = 0) ∨
  (b = 15 ∧ u = 5 ∧ g = 1) ∨
  (b = 15 ∧ u = 5 ∧ g = 2) ∨
  (b = 15 ∧ u = 5 ∧ g = 5) ∨
  (b = 17 ∧ u = 6 ∧ g = 0) ∨
  (b = 17 ∧ u = 6 ∧ g = 6) ∨
  (b = 16 ∧ u = 7 ∧ g = 7) ∨
  (b = 17 ∧ u = 7 ∧ g = 0) ∨
  (b = 17 ∧ u = 7 ∧ g = 1) ∨
  (b = 17 ∧ u = 7 ∧ g = 6) ∨
  (b = 17 ∧ u = 7 ∧ g = 7)

theorem slope_plan {b u v : ℕ} (h : excludedSlope b u v) :
    FlexibleCoverage b u (131071*b) (altEnd b u) v v := by
  rcases h with
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact slope_5_15_0
  · exact slope_5_15_1
  · exact slope_5_15_2
  · exact slope_5_15_5
  · exact slope_6_17_0
  · exact slope_6_17_6
  · exact slope_7_16_7
  · exact slope_7_17_0
  · exact slope_7_17_1
  · exact slope_7_17_6
  · exact slope_7_17_7

theorem slope_bound {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) (hi : Inside H D.natDegree) :
    ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  intro he
  exact τ.haltSlope g hh hu (slope_plan he) rfl hi.2.2.1

def newFloor (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 16 then 3 else
  if u = 6 ∧ b = 17 then 4 else
  if u = 7 ∧ b = 10 then 5 else
  if u = 7 ∧ b = 12 then 4 else
  if u = 7 ∧ b = 13 then 4 else
  if u = 7 ∧ b = 14 then 4 else
  if u = 7 ∧ b = 15 then 5 else
  if u = 7 ∧ b = 16 then 5 else
  if u = 7 ∧ b = 17 then 5 else
  if u = 7 ∧ b = 9 then 6 else
  widthFloor b u

theorem width_union {b u h : ℕ} (hp : Pending b u h) :
    newFloor b u = widthFloor b u ∨ RegionPlan b u (newFloor b u) (131071*b) (altEnd b u) := by
  rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact .inl rfl
  · interval_cases b
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr thin_6_16
    · exact .inr thin_6_17
  · interval_cases b
    · exact .inr thin_7_9
    · exact .inr thin_7_10
    · exact .inl rfl
    · exact .inr thin_7_12
    · exact .inr thin_7_13
    · exact .inr thin_7_14
    · exact .inr thin_7_15
    · exact .inr thin_7_16
    · exact .inr thin_7_17

def linearCase (b u : ℕ) : Prop :=
  (u = 6 ∧ b = 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17)

theorem linear_plan {b u : ℕ} (h : linearCase b u) :
    LinearBand b u (altEnd b u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
  · exact linear_band_6_17
  interval_cases b
  · exact linear_band_7_9
  · exact linear_band_7_10
  · exact linear_band_7_11
  · exact linear_band_7_12
  · exact linear_band_7_13
  · exact linear_band_7_14
  · exact linear_band_7_15
  · exact linear_band_7_16
  · exact linear_band_7_17

open MvPolynomial in
def linearMixed (H : Form baseK) : Prop :=
  let P := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  Clipped.endWeight P ≤ 1 ∧ pderiv 2 (pderiv 3 P) ≠ 0

/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted (H : Form baseK) (h : ℕ) : Prop :=
  Inside H h ∧
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
  newFloor H.totalDegree (Raw.index H) < measuredWidth H ∧
  (linearCase H.totalDegree (Raw.index H) → ¬ linearMixed H)

def Residual : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Restricted H D.natDegree → False

theorem restricted_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) : Restricted H D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  have hi := inside_of_trace τ g hh
  refine ⟨hi,slope_bound τ g hh hi,?_,?_⟩
  · rcases width_union hi.1 with he | hp
    · rw [he]
      exact hi.2.2.2
    by_contra! hw
    have hm := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
    exact τ.haltRegion g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
      hi.2.2.1
  · intro hc hm
    have h₇ : Raw.index H = 6 ∨ Raw.index H = 7 := hc.imp And.left And.left
    exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1

theorem interior_of_residual (done : Residual) : Interior := by
  intro f D S R H τ g hh _
  exact done τ g hh (restricted_of_trace τ g hh)

end Peak7114Low
end

namespace Aster71.Bevel
open Swell
/- An additional local plan for the unique pair with cutoff below 705. -/
private def ns_lift6_10 : List Node := unpackNodes 1 195 13 22 53 1 121464701 0x8f34562a6bd5902e37a6ca5e70f298afce00004d0001c0e59f3876d689e70ab1b52b8c7fb03a2a9a03947386882f6b8d13eef05c6c354df9c3789f1f384931ab2e348070571aace8c39c2c772b454d030845c6cdcac5ce1922b8f9c26f6fe2e34d86435c69a36aab8c32c26d71a620cfae30bd2b65c696c16cb8d2baf2571853b652e349fe105c6130a5eb8d24234d71800000000088b7e5c6101a4cb8d1e2f0d7183850bae346863a5c68c00dab8c15e93d71a278fe2e30469585c687be56b8d0d4f0971816406ae3423b1a5c6035bc4b8d047fa171a048bdae30002d85c6ae83dcb8b (unpackNodes 1 591 15 24 54 207032 189601179 0x5f6caa4551bed8d68aa37734791546eba5562a85d6012c551ba91638aa374b9a51542e8a8e62a8dcf89ac551b9b1748aa172e52f1546e4b0962a8dc7026c551b88bdb8aa1706c511546df59fe2a8dbb60d4550b6fdfb8aa36d064b1546d7e9a62a85ab5234551b4c93e8aa36830371546cd48862a8593e474551b18cb18aa360fe491542bd5dea2a8d7049f4551ac8ecd8aa155d1a31546a41eb22a8a9dcf822a845581339c41b9b001714dc6a80b8da23c7a1ce128d7ec22a4364d1a2e390e05bce70a17c089ce0000000000084d61c7385074b68e708d12700b8c2709f022a8810a487384cc5dacb8c865a3785c73f0b5a39c27c77b073843152ec2e29883d4971b ([]))
private theorem card_lift6_10 : LocalCard 705 10 6 2288229 887285 16689487 25844 237788868490515032482840543 := by
  have hp : localPageMix 705 10 6 2288229 887285 16689487 25844 0 121464355 ns_lift6_10=true := by decide +kernel
  refine localPlainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvlift6_10_0 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1712222 0 0 :=
  shortAgree (xs:=[⟨2019293,41688,1396510,493690547919629064368798,245148⟩,⟨2016961,40435,1430964,498384306306613870984480,231266⟩,⟨2028259,40500,1478338,504941100644421302334647,226992⟩,⟨2039636,40570,1525712,511560142517852883883484,224213⟩,⟨2047378,40607,1558281,516161835951801488326614,217453⟩,⟨2038793,39157,1578637,518913797977418857407939,222552⟩,⟨2045907,39201,1609171,523104784563717700683550,220076⟩,⟨2053941,39252,1643521,527855004353561742799694,216304⟩,⟨2062160,39320,1677871,532646085779495378686216,212500⟩,⟨2070049,39352,1712221,537478019942385790818542,202672⟩]) (by decide +kernel)
private theorem cvlift6_10_1 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1712222 1993812 0 0 :=
  shortAgree (xs:=[⟨2076155,39394,1737983,541098827143927047694615,204603⟩,⟨2066952,37995,1760524,544154720193428262571948,206579⟩,⟨2073326,38031,1788700,548081420454588253549707,186016⟩,⟨2080694,38089,1820398,552424480017972966906896,195574⟩,⟨2088167,38155,1852096,556805275589831904928110,202566⟩,⟨2095349,38192,1883794,561276910227987391791017,188383⟩,⟨2101828,38241,1911529,565170685295191410389739,190597⟩,⟨2107476,38281,1935797,568594801163641186839862,192489⟩,⟨2098242,36942,1963098,572224798761089591191724,192360⟩,⟨2105154,36990,1993811,576496464834294486838474,179369⟩]) (by decide +kernel)
private theorem cvlift6_10_2 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1993812 2290444 0 0 :=
  shortAgree (xs:=[⟨2112315,37058,2024524,580723734014770740941786,191045⟩,⟨2119428,37120,2055237,585006004282285516566516,193432⟩,⟨2126228,37154,2085950,589360392751363654640793,178096⟩,⟨2132420,37203,2112824,593151310422956846912706,180084⟩,⟨2122859,35911,2143057,597216488389871929692774,170893⟩,⟨2129719,35973,2173290,601354383616006730197522,181448⟩,⟨2136601,36035,2203523,605558346080377699935800,179272⟩,⟨2143413,36090,2233756,609765556629644894629520,183089⟩,⟨2150245,36145,2263989,614007764224663805039528,184305⟩,⟨2156091,36182,2290443,617783849365871078221237,169905⟩]) (by decide +kernel)
private theorem cvlift6_10_3 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2290444 2603677 0 0 :=
  shortAgree (xs:=[⟨2145655,34941,2320203,621800839623716211776305,155321⟩,⟨2152306,35002,2349963,625861211388906173042359,171464⟩,⟨2159654,35059,2383443,630516247634994965961146,166948⟩,⟨2167065,35119,2416923,635217203238857531929252,157253⟩,⟨2173617,35175,2446218,639329999126668151640776,159305⟩,⟨2162547,33984,2475513,643338379455531543483356,160576⟩,⟨2168817,34032,2504808,647355918986847854203512,160986⟩,⟨2175976,34092,2537764,651937956300987219304036,147268⟩,⟨2183201,34155,2570720,656515561873150967565047,148422⟩,⟨2190480,34220,2603676,661123669061595287806686,149968⟩]) (by decide +kernel)
private theorem cvlift6_10_4 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2603677 2853345 0 0 :=
  shortAgree (xs:=[⟨2196854,34276,2632512,665179027082796959473508,151536⟩,⟨2184854,33121,2661348,669091774868683625695461,152734⟩,⟨2191832,33183,2693788,673579358590235021510520,140192⟩,⟨2198771,33241,2726228,678051312134936364721494,147615⟩,⟨2205825,33305,2758668,682581219317572746452409,141703⟩,⟨2212902,33369,2791108,687125125176487064050109,143169⟩,⟨2219706,33430,2822226,691512230834560370320195,144100⟩,⟨2102153,25844,2853344,694393417434306104960589,145995⟩]) (by decide +kernel)
private theorem cvlift6_10_5 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1667315 1 1 :=
  shortAgree (xs:=[⟨2015920,41650,1383385,491862168384022666292632,254360⟩,⟨2009488,40385,1399792,494100090637557339917421,248781⟩,⟨2017500,40455,1432606,498617556344349180635750,243229⟩,⟨2027992,40485,1477725,504887385296588113212131,230010⟩,⟨2038869,40557,1522844,511180067020537658715928,230085⟩,⟨2046906,40595,1556683,515955730964981465963198,223116⟩,⟨2051439,40617,1575717,518637880209799063055286,225272⟩,⟨2044038,39172,1601888,522161622872097965033791,214089⟩,⟨2051704,39223,1634601,526670880664036554132798,212057⟩,⟨2059553,39291,1667314,531193024295102454368634,217599⟩]) (by decide +kernel)
private theorem cvlift6_10_6 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1667315 1947851 1 1 :=
  shortAgree (xs:=[⟨2067064,39322,1700027,535801012035216467392739,202053⟩,⟨2073834,39368,1728651,539816725802970006718921,203790⟩,⟨2078926,39403,1750119,542841733220412525129586,205854⟩,⟨2069963,38003,1774270,546090920165723618265936,199015⟩,⟨2076957,38057,1804458,550226536930546366003538,203987⟩,⟨2084096,38123,1834646,554423995425104910080453,198968⟩,⟨2091085,38173,1864834,558623195199863194023208,200367⟩,⟨2097896,38205,1895022,562876684619025812254131,189619⟩,⟨2104029,38248,1921436,566600718551219180072891,188671⟩,⟨2094748,36912,1947850,570170668418805413808152,189305⟩]) (by decide +kernel)
private theorem cvlift6_10_7 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1947851 2238909 1 1 :=
  shortAgree (xs:=[⟨2101398,36956,1977565,574266372495227982577070,183598⟩,⟨2108201,37012,2007280,578358213090922597365806,189145⟩,⟨2115117,37076,2036995,582494175191853675185141,189667⟩,⟨2121864,37124,2066710,586648849563408455802600,190027⟩,⟨2127684,37158,2092710,590343076461958220969704,175218⟩,⟨2117470,35871,2118710,593887809295142257611189,175882⟩,⟨2123859,35912,2147960,597929869972459037096019,162695⟩,⟨2130560,35977,2177210,601936979047350207205468,175842⟩,⟨2137882,36031,2210116,606504756501564092622305,175610⟩,⟨2144328,36080,2238908,610560063083034275736292,162469⟩]) (by decide +kernel)
private theorem cvlift6_10_8 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2238909 2535454 1 1 :=
  shortAgree (xs:=[⟨2150854,36134,2267700,614606924611303047769804,162869⟩,⟨2156575,36181,2292893,618163915861888671876295,164505⟩,⟨2145804,34937,2321235,621967821492214423302077,150572⟩,⟨2152844,34996,2353119,626334344286785691860486,163974⟩,⟨2159920,35056,2385003,630762467036913180928506,162814⟩,⟨2167017,35116,2416887,635220889262160817028217,160898⟩,⟨2173237,35168,2444785,639157128680331342455192,154018⟩,⟨2179473,35220,2472683,643100751291410207246615,153483⟩,⟨2168704,34034,2504068,647310777309537475068924,142673⟩,⟨2175447,34086,2535453,651617477551070478758682,154165⟩]) (by decide +kernel)
private theorem cvlift6_10_9 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2535454 2853345 1 1 :=
  shortAgree (xs:=[⟨2182311,34145,2566838,655986943517514115621294,149194⟩,⟨2189196,34204,2598223,660386912634493891271098,142629⟩,⟨2196131,34265,2629608,664800291008677680470897,143381⟩,⟨2184196,33130,2657070,668551221561772940436190,138703⟩,⟨2190580,33172,2687964,672798650046003996225851,135181⟩,⟨2198055,33237,2722719,677602892277517396563904,135357⟩,⟨2205492,33298,2757474,682441042830570148904297,133598⟩,⟨2212124,33358,2787884,686698684961685200890781,135347⟩,⟨2218760,33417,2818294,690984042207189483480579,135928⟩,⟨2102153,25844,2853344,694424754781538058900324,136911⟩]) (by decide +kernel)
private theorem cvlift6_10_10 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1627550 2 2 :=
  shortAgree (xs:=[⟨2015543,41603,1383385,491876917823346166846686,265774⟩,⟨2008140,40362,1394664,493415833665015288209207,259630⟩,⟨2013533,40397,1417222,496507081681928324782898,256852⟩,⟨2022839,40440,1456698,502004202629097981597998,235030⟩,⟨2033482,40506,1501108,508140788603647735486806,243539⟩,⟨2041429,40549,1534415,512848334478160351714154,227558⟩,⟨2047443,40586,1559395,516360401342821749500640,229163⟩,⟨2038030,39123,1576568,518703852256067625727794,224601⟩,⟨2043062,39158,1598034,521634330299310135523664,226332⟩,⟨2049937,39200,1627549,525727870243047329468548,213687⟩]) (by decide +kernel)
private theorem cvlift6_10_11 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1627550 1912562 2 2 :=
  shortAgree (xs:=[⟨2057734,39252,1660753,530310863052214310150043,218696⟩,⟨2065716,39321,1693957,534941756902640043029746,219493⟩,⟨2072410,39350,1723010,539050364987431972576639,205499⟩,⟨2077550,39383,1744800,542123774596079412483288,205160⟩,⟨2068133,37984,1766590,545054622131849939765275,204735⟩,⟨2074450,38034,1793827,548831633330312709249187,189160⟩,⟨2081468,38080,1824468,553031292307393203758376,200884⟩,⟨2088715,38146,1855109,557304062744085127158998,197276⟩,⟨2095801,38195,1885750,561584556290540008041188,198791⟩,⟨2101862,38224,1912561,565382957616861940900460,184810⟩]) (by decide +kernel)
private theorem cvlift6_10_12 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1912562 2191574 2 2 :=
  shortAgree (xs:=[⟨2107268,38258,1936020,568698079454619097235523,185272⟩,⟨2097909,36925,1962411,572235561512428595479081,170509⟩,⟨2104593,36972,1992100,576319008423187929613381,173121⟩,⟨2111503,37037,2021789,580420936659864983026874,181505⟩,⟨2118234,37085,2051478,584557808898084288665977,182558⟩,⟨2125076,37141,2081167,588729155511454488777231,181350⟩,⟨2130922,37177,2107145,592415397636398762336355,170280⟩,⟨2120504,35882,2133123,595897444597423408004409,168952⟩,⟨2127054,35936,2162348,599943521664242147934541,155872⟩,⟨2133721,35998,2191573,603968183085667626684906,167584⟩]) (by decide +kernel)
private theorem cvlift6_10_13 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2191574 2487317 2 2 :=
  shortAgree (xs:=[⟨2140218,36045,2220798,608033742530055939097419,167946⟩,⟨2146512,36075,2250023,612131792339673347983557,166190⟩,⟨2153376,36148,2279248,616269054961069653733342,154970⟩,⟨2142074,34898,2304820,619725139866184133668869,153182⟩,⟨2148718,34974,2333588,623690093853499732015301,148636⟩,⟨2155688,35020,2365952,628169205709403783541945,144119⟩,⟨2162770,35073,2398316,632672154908620187246184,142610⟩,⟨2169983,35134,2430680,637205750678008794808751,142841⟩,⟨2176321,35188,2458998,641195706637864540840978,143800⟩,⟨2164882,33990,2487316,645018734545778934152499,144026⟩]) (by decide +kernel)
private theorem cvlift6_10_14 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2487317 2799415 2 2 :=
  shortAgree (xs:=[⟨2171789,34048,2519173,649413287845116996632454,135676⟩,⟨2178745,34108,2551030,653823043873863354964533,136186⟩,⟨2185768,34171,2582887,658266954631195916957985,133169⟩,⟨2192783,34232,2614744,662734347354079861081156,133278⟩,⟨2198948,34286,2642619,666665909161310049513225,134158⟩,⟨2187719,33155,2673978,670894772231032545717465,130260⟩,⟨2194120,33192,2705337,675217793116552024989994,125762⟩,⟨2200909,33253,2736696,679567503674464922225921,124357⟩,⟨2207751,33316,2768055,683942684082331335099656,124770⟩,⟨2214584,33377,2799414,688346328268692911365145,124833⟩]) (by decide +kernel)
private theorem cvlift6_10_15 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2799415 2853345 2 2 :=
  shortAgree (xs:=[⟨2221116,33430,2829749,692630639609397655665075,125340⟩,⟨2102153,25844,2853344,694450749341969095220616,127034⟩]) (by decide +kernel)
private theorem cvlift6_10_16 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1493722 3 3 :=
  shortAgree (xs:=[⟨2016040,41857,1376822,490943637001180700953402,287818⟩,⟨2016766,41853,1380052,491400764478154356839386,287206⟩,⟨2014391,41543,1380506,491464299391447993042270,287063⟩,⟨2004963,40330,1381757,491636869226920691817766,285021⟩,⟨2005528,40330,1384259,492001746943185358865624,277201⟩,⟨2006942,40365,1389263,492658671921859836872451,284821⟩,⟨2009118,40354,1399271,494030616716140783550788,281972⟩,⟨2013935,40389,1419287,496787547665361184116676,275729⟩,⟨2022256,40435,1454315,501661482946387255525486,257360⟩,⟨2031727,40497,1493721,507139687714793029114062,252960⟩]) (by decide +kernel)
private theorem cvlift6_10_17 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1493722 1748717 3 3 :=
  shortAgree (xs:=[⟨2039822,40527,1528201,511983697866274619107097,240753⟩,⟨2046022,40563,1554061,515625575708793175510236,238264⟩,⟨2049907,40586,1570223,517909319590921059794321,237597⟩,⟨2041134,39130,1590425,520641360479347132699997,222816⟩,⟨2047048,39170,1615677,524118387392069255284880,217898⟩,⟨2054466,39221,1647242,528459786822301512837841,224377⟩,⟨2062066,39289,1678807,532863970002640050352682,220242⟩,⟨2068377,39312,1706426,536749144887830044862687,207017⟩,⟨2074073,39349,1730592,540150368539365705355635,205123⟩,⟨2078364,39378,1748716,542710572102505353111817,204586⟩]) (by decide +kernel)
private theorem cvlift6_10_18 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1748717 2013635 3 3 :=
  shortAgree (xs:=[⟨2069090,37978,1771371,545771569443752429093067,189968⟩,⟨2075200,38044,1796857,549266687613025320569436,194847⟩,⟨2081789,38089,1825528,553234565413301547987374,191488⟩,⟨2088084,38105,1854199,557210302376199374234137,193907⟩,⟨2094740,38154,1882870,561220020798639996028732,191806⟩,⟨2100700,38208,1907957,564768028027587326076192,179949⟩,⟨2105813,38245,1929908,567869846750663757142275,178990⟩,⟨2096067,36905,1954602,571189439922489589875987,166856⟩,⟨2102317,36949,1982382,574995094688165105385982,175179⟩,⟨2109439,37005,2013634,579323187741139439343702,173007⟩]) (by decide +kernel)
private theorem cvlift6_10_19 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2013635 2294256 3 3 :=
  shortAgree (xs:=[⟨2116675,37069,2044886,583682951285680078952355,171246⟩,⟨2122835,37109,2072231,587527625361657364369421,161207⟩,⟨2129103,37157,2099576,591379954631673333557320,161374⟩,⟨2118422,35870,2123503,594627848426815265091860,151157⟩,⟨2124280,35906,2150420,598326716891762645543145,146997⟩,⟨2131152,35968,2180701,602508739190665363082391,148139⟩,⟨2137956,36023,2210982,606706504935416729727061,154903⟩,⟨2144778,36078,2241263,610940767592725679020625,154042⟩,⟨2150723,36123,2267759,614677627122067629713669,145094⟩,⟨2156418,36148,2294255,618423226744832369322553,143289⟩]) (by decide +kernel)
private theorem cvlift6_10_20 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2294256 2594080 3 3 :=
  shortAgree (xs:=[⟨2146278,34931,2324063,622407677965316548025373,132657⟩,⟨2152925,34991,2353871,626510300933978555581877,141742⟩,⟨2159496,35044,2383679,630647039339481779233273,141054⟩,⟨2166140,35101,2413487,634810445883452998451436,140377⟩,⟨2172748,35154,2443295,639008626442381263252907,130584⟩,⟨2178566,35202,2469377,642692617076793033428059,130820⟩,⟨2167355,34011,2498719,646622724294989819918770,122197⟩,⟨2173702,34063,2528061,650658756131962765763079,129684⟩,⟨2181017,34132,2561070,655248448211220083924173,122449⟩,⟨2188208,34191,2594079,659857401660359645812535,120772⟩]) (by decide +kernel)
private theorem cvlift6_10_21 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2594080 2853345 3 3 :=
  shortAgree (xs:=[⟨2194540,34244,2622962,663916073549491544316917,119954⟩,⟨2182620,33090,2651845,667877867905772269371859,120085⟩,⟨2188806,33144,2680728,671839534900651197881112,119806⟩,⟨2195851,33209,2713221,676331456692088086498940,111553⟩,⟨2202763,33264,2745714,680845804079249519075283,110185⟩,⟨2209902,33332,2778207,685387760376727455778585,110436⟩,⟨2217001,33396,2810700,689960368031204568888779,110387⟩,⟨2102153,25844,2853344,694476573308004702082018,110295⟩]) (by decide +kernel)
private theorem cvlift6_10_22 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1604808 4 4 :=
  shortAgree (xs:=[⟨2014179,41433,1383385,491819819671412728419625,323097⟩,⟨2008130,40332,1395690,493489930074230777783077,319842⟩,⟨2013984,40367,1420300,496877953036400977907420,311870⟩,⟨2022888,40432,1457215,502017380098525610337931,293619⟩,⟨2032581,40464,1498744,507806298989502266987998,281265⟩,⟨2040056,40510,1529891,512188608022279386932382,271212⟩,⟨2045667,40544,1553251,515502457551670870200554,260107⟩,⟨2049168,40564,1567851,517577897900022433882554,254460⟩,⟨2039565,39106,1584276,519780743963446098897173,248672⟩,⟨2044373,39139,1604807,522609499001881757175551,241720⟩]) (by decide +kernel)
private theorem cvlift6_10_23 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1604808 1854585 4 4 :=
  shortAgree (xs:=[⟨2050993,39184,1633036,526516565962027790077257,232817⟩,⟨2057684,39235,1661265,530445258350509106576701,224990⟩,⟨2064333,39280,1689494,534397830288562896244350,215801⟩,⟨2070099,39313,1714194,537867464133532479139517,209425⟩,⟨2075194,39346,1735806,540919367909019602053677,204368⟩,⟨2064816,37963,1752015,543134308723478661265275,201421⟩,⟨2069232,37973,1772276,545910819277457586923237,197044⟩,⟨2075038,38013,1797602,549397731701106108418271,191778⟩,⟨2081647,38064,1826093,553342040725711367243088,186692⟩,⟨2088219,38110,1854584,557307349703153768283702,182202⟩]) (by decide +kernel)
private theorem cvlift6_10_24 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1854585 2116542 4 4 :=
  shortAgree (xs:=[⟨2094665,38143,1883075,561302168827913734880466,175077⟩,⟨2100622,38200,1908004,564812184351980217435162,169460⟩,⟨2105705,38237,1929817,567896590008115631988023,166964⟩,⟨2096196,36921,1954356,571182287453351311689633,163681⟩,⟨2102366,36961,1981962,574982980038538834050426,160380⟩,⟨2108411,36989,2009568,578801851121441961148361,156237⟩,⟨2114534,37023,2037174,582650062965385539970375,151507⟩,⟨2120834,37071,2064780,586513469244110031355045,149082⟩,⟨2127377,37138,2092386,590401868526895040385032,143543⟩,⟨2116719,35845,2116541,593699006472195324961275,142123⟩]) (by decide +kernel)
private theorem cvlift6_10_25 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2116542 2405943 4 4 :=
  shortAgree (xs:=[⟨2122869,35901,2143715,597432327999452239934339,134685⟩,⟨2129696,35955,2174285,601649791790797392773621,133128⟩,⟨2136541,36009,2204855,605889766510352772260489,135213⟩,⟨2143316,36056,2235425,610158433892906230212815,132520⟩,⟨2149384,36107,2262173,613920529778830080735725,125511⟩,⟨2155455,36157,2288921,617699480558925156818798,124150⟩,⟨2144409,34914,2315669,621273021338970687322982,122979⟩,⟨2151132,34976,2345760,625422987455298920210106,117087⟩,⟨2157659,35022,2375851,629588812640466949141670,119346⟩,⟨2164407,35083,2405942,633784999269181202219840,118582⟩]) (by decide +kernel)
private theorem cvlift6_10_26 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2405943 2708515 4 4 :=
  shortAgree (xs:=[⟨2171079,35137,2436033,638009949334277466003982,110934⟩,⟨2176985,35188,2462362,641724552192622816475077,111875⟩,⟨2166113,34014,2491982,645718169271523652862441,108307⟩,⟨2172195,34044,2521602,649793521606630830061610,107258⟩,⟨2179621,34117,2554924,654413436034986737644596,103076⟩,⟨2186883,34177,2588246,659061151041259713458114,100744⟩,⟨2193278,34231,2617402,663153396548127752995180,99505⟩,⟨2199735,34288,2646558,667269985203169873636501,98917⟩,⟨2187721,33134,2675714,671171469045755439867182,98365⟩,⟨2194882,33203,2708514,675697934747703210122830,93922⟩]) (by decide +kernel)
private theorem cvlift6_10_27 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2708515 2853345 4 4 :=
  shortAgree (xs:=[⟨2201896,33261,2741314,680249632200150576786597,90636⟩,⟨2208978,33322,2774114,684830201770394650199939,90221⟩,⟨2216148,33387,2806914,689443160322959588200265,89779⟩,⟨2100471,25844,2841736,693223174363374056262774,89943⟩,⟨2102153,25844,2853344,694493500584565624204861,90841⟩]) (by decide +kernel)
private theorem cvlift6_10_28 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1672822 5 5 :=
  shortAgree (xs:=[⟨2021044,41156,1422760,497197755849960509418137,377008⟩,⟨2026758,40406,1475261,504354337215938561878688,362576⟩,⟨2036118,40456,1514637,509944970106450781600664,329312⟩,⟨2043147,40493,1544169,514148809794994300539258,307871⟩,⟨2047573,40519,1562626,516778565243203323468791,297540⟩,⟨2037571,39075,1576469,518658657621974768904322,290849⟩,⟨2041990,39102,1595502,521273559824020875019028,285914⟩,⟨2047627,39147,1619293,524585256269028241184047,269724⟩,⟨2053768,39175,1646057,528335349746765201268501,246486⟩,⟨2060381,39251,1672821,532072556757431706353119,238873⟩]) (by decide +kernel)
private theorem cvlift6_10_29 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1672822 1912443 5 5 :=
  shortAgree (xs:=[⟨2066605,39285,1699585,535851908610912692661680,212531⟩,⟨2072051,39314,1723003,539137329885672865661898,210751⟩,⟨2076214,39343,1740566,541631480580251997246860,198252⟩,⟨2065916,37943,1758129,544015024659687129544407,189144⟩,⟨2070976,37981,1780082,547011751186953677785096,196259⟩,⟨2076714,38027,1804779,550430145479065640322625,180495⟩,⟨2083250,38085,1832563,554294869331990968299192,163709⟩,⟨2089355,38101,1860347,558164053591846355039782,155400⟩,⟨2095736,38142,1888131,562056881032308897974953,148824⟩,⟨2101606,38203,1912442,565480013359507023368952,143174⟩]) (by decide +kernel)
private theorem cvlift6_10_30 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1912443 2173399 5 5 :=
  shortAgree (xs:=[⟨2106540,38237,1933714,568490073712507200287760,137868⟩,⟨2096573,36894,1957645,571670272807597590642052,132654⟩,⟨2102735,36946,1984567,575378088764018024638137,129004⟩,⟨2108821,36990,2011489,579105537137758399163202,124115⟩,⟨2115712,37042,2041776,583324995059297828988196,117691⟩,⟨2121798,37091,2068277,587037332734586237193641,113716⟩,⟨2127887,37139,2094778,590770359566983247874636,110071⟩,⟨2116944,35840,2117966,593923902361980003330835,107072⟩,⟨2122765,35887,2144052,597502000704681295403578,103839⟩,⟨2129343,35941,2173398,601549683758459307812705,100490⟩]) (by decide +kernel)
private theorem cvlift6_10_31 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2173399 2459927 5 5 :=
  shortAgree (xs:=[⟨2135938,35995,2202744,605621259503301252643126,97433⟩,⟨2142552,36049,2232090,609718511015399993955407,93406⟩,⟨2149170,36102,2261436,613839507339987399180038,90561⟩,⟨2155010,36151,2287113,617465862955153929673477,88620⟩,⟨2143686,34902,2312790,620899485575980337701284,85739⟩,⟨2150076,34957,2341676,624874717158165273552920,83827⟩,⟨2156471,35011,2370562,628874472635925926528792,82200⟩,⟨2163703,35073,2403058,633402229521937959789382,78165⟩,⟨2170046,35127,2431492,637388361258569451549531,76726⟩,⟨2176377,35179,2459926,641396744671990296286538,75231⟩]) (by decide +kernel)
private theorem cvlift6_10_32 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2459927 2770250 5 5 :=
  shortAgree (xs:=[⟨2164967,33982,2488360,645232736623690029500838,73933⟩,⟨2171970,34045,2520348,649635198822578284079339,72255⟩,⟨2178995,34108,2552336,654066536210555968199162,68720⟩,⟨2185969,34166,2584324,658524212581444823772038,66926⟩,⟨2193024,34228,2616312,663012517448725752656528,65761⟩,⟨2199211,34282,2644301,666963188383822680412540,65005⟩,⟨2187704,33132,2675788,671193610327104624377203,63858⟩,⟨2194543,33196,2707275,675535953977559274385117,60314⟩,⟨2201295,33253,2738762,679902868640820939250475,59358⟩,⟨2208130,33314,2770249,684298637452702279106570,58454⟩]) (by decide +kernel)
private theorem cvlift6_10_33 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2770250 2853345 5 5 :=
  shortAgree (xs:=[⟨2215002,33376,2801736,688721852704714199678430,57730⟩,⟨2099348,25844,2833991,692384970420478760711800,57510⟩,⟨2102153,25844,2853344,694503644685132886166126,57205⟩]) (by decide +kernel)
private theorem cvlift6_10_34 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1310710 1733821 6 6 :=
  shortAgree (xs:=[⟨2015884,40530,1422760,496995723975893880094162,443639⟩,⟨2041707,40415,1540886,513271260518694597972646,443638⟩,⟨2048070,40471,1566726,517210042887582824643584,369201⟩,⟨2039609,39067,1586106,519886593949028734650752,345354⟩,⟨2045223,39100,1610331,523240045917593997663874,333473⟩,⟨2051576,39140,1637584,527037568668709636957379,318398⟩,⟨2057846,39170,1664837,530851952769095589015760,304281⟩,⟨2064261,39214,1692090,534674838713477920939544,293728⟩,⟨2069900,39254,1715936,538038344434554991323974,284396⟩,⟨2074646,39335,1733820,540757197831656413041807,17⟩]) (by decide +kernel)
private theorem cvlift6_10_35 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1733821 1960530 6 6 :=
  shortAgree (xs:=[⟨2078349,39360,1749468,542968121108205080077048,17⟩,⟨2067645,37926,1767072,545187878710578594702027,245232⟩,⟨2072995,37991,1789077,548324446361093396504220,10965⟩,⟨2078728,38035,1813832,551736861461315126030995,7⟩,⟨2085165,38082,1841681,555597118118928374257713,7⟩,⟨2091617,38129,1869530,559480117667873073916850,7⟩,⟨2097285,38171,1893898,562896680451370234400534,7⟩,⟨2102245,38207,1915220,565899888794247659470497,7⟩,⟨2091796,36857,1936542,568802953765335331172315,7⟩,⟨2097226,36899,1960529,572088363599763045675272,7⟩]) (by decide +kernel)
private theorem cvlift6_10_36 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 1960530 2231906 6 6 :=
  shortAgree (xs:=[⟨2103357,36947,1987514,575804271272878623283857,7⟩,⟨2109503,36995,2014499,579541347884010022442102,7⟩,⟨2115664,37043,2041484,583299732614445211228265,7⟩,⟨2121838,37091,2068469,587078044177121530885751,7⟩,⟨2127253,37133,2092081,590401850168637171776022,7⟩,⟨2116475,35839,2115693,593624818261191684355022,7⟩,⟨2122366,35884,2142256,597265112055325321051025,7⟩,⟨2129064,35939,2172139,601384851318416687774501,7⟩,⟨2135780,35994,2202022,605529673589815219250505,7⟩,⟨2142515,36049,2231905,609700313861963739617102,7⟩]) (by decide +kernel)
private theorem cvlift6_10_37 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2231906 2516252 6 6 :=
  shortAgree (xs:=[⟨2148421,36097,2258052,613370301255245616463452,7⟩,⟨2154354,36146,2284199,617059889667716658302826,7⟩,⟨2143155,34898,2310346,620569715147889072583923,7⟩,⟨2149647,34953,2339761,624615803978806256613770,7⟩,⟨2156172,35009,2369176,628687083411935902836058,7⟩,⟨2162714,35065,2398591,632782072521870465980061,7⟩,⟨2169262,35120,2428006,636902420844261605447705,7⟩,⟨2175841,35176,2457421,641046765882187851736442,7⟩,⟨2164634,33979,2486836,645027438997205192419499,7⟩,⟨2171044,34035,2516251,649072681768188269003113,7⟩]) (by decide +kernel)
private theorem cvlift6_10_38 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2516252 2829826 6 6 :=
  shortAgree (xs:=[⟨2178291,34099,2549342,653652051625750803857270,7⟩,⟨2185548,34162,2582433,658262726994422303132455,7⟩,⟨2191929,34218,2611387,662321746634580520308008,7⟩,⟨2198329,34274,2640341,666405196044858332173463,7⟩,⟨2186300,33119,2669295,670304485845562270298913,7⟩,⟨2193320,33182,2701868,674788945517506647269900,7⟩,⟨2200348,33244,2734441,679303062252869827576420,7⟩,⟨2207431,33308,2767014,683847516741250397909676,7⟩,⟨2214520,33371,2799587,688420783998330161781325,7⟩,⟨2221098,33428,2829825,692693164850960601618792,7⟩]) (by decide +kernel)
private theorem cvlift6_10_39 : ShortCoverage 705 10 6 2288229 887285 887285 887285 6 6 16689487 25844 237788868490515032482840543 2829826 2853345 6 6 :=
  shortAgree (xs:=[⟨2102153,25844,2853344,694505324605413581031388,7⟩]) (by decide +kernel)
theorem lifted_6_10 : LocalPlan 705 10 6 := ⟨2288229,887285,16689487,25844,237788868490515032482840543,card_lift6_10,((((cvlift6_10_0.join cvlift6_10_1).join (cvlift6_10_2.join (cvlift6_10_3.join cvlift6_10_4))).stack (((cvlift6_10_5.join cvlift6_10_6).join (cvlift6_10_7.join (cvlift6_10_8.join cvlift6_10_9))).stack ((cvlift6_10_10.join (cvlift6_10_11.join cvlift6_10_12)).join (cvlift6_10_13.join (cvlift6_10_14.join cvlift6_10_15))))).stack ((((cvlift6_10_16.join (cvlift6_10_17.join cvlift6_10_18)).join (cvlift6_10_19.join (cvlift6_10_20.join cvlift6_10_21))).stack ((cvlift6_10_22.join (cvlift6_10_23.join cvlift6_10_24)).join (cvlift6_10_25.join (cvlift6_10_26.join cvlift6_10_27)))).stack (((cvlift6_10_28.join (cvlift6_10_29.join cvlift6_10_30)).join (cvlift6_10_31.join (cvlift6_10_32.join cvlift6_10_33))).stack ((cvlift6_10_34.join (cvlift6_10_35.join cvlift6_10_36)).join (cvlift6_10_37.join (cvlift6_10_38.join cvlift6_10_39))))))⟩
end Aster71.Bevel
end

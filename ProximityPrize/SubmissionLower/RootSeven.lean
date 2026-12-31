import ProximityPrize.SubmissionLower.TwinRowData
import ProximityPrize.SubmissionLower.TwinJetWitnessBand
import ProximityPrize.SubmissionLower.TwinJetWitnessDispatch
import ProximityPrize.SubmissionLower.PeakLinearBand7114
import ProximityPrize.SubmissionLower.TwinJetWitnessCover1
import ProximityPrize.SubmissionLower.TwinJetWitnessCover6
import ProximityPrize.SubmissionLower.TwinJetWitnessCover8
import ProximityPrize.SubmissionLower.TwinJetWitnessCover11
import ProximityPrize.SubmissionLower.SingleCover0
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.MixedPlain
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.MixedCover3
import ProximityPrize.SubmissionLower.MixedCover7
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.SingleCover1
import ProximityPrize.SubmissionLower.SingleCover10
import ProximityPrize.SubmissionLower.SingleCover2
import ProximityPrize.SubmissionLower.SingleCover3
import ProximityPrize.SubmissionLower.SingleCover4
import ProximityPrize.SubmissionLower.SingleCover5
import ProximityPrize.SubmissionLower.SingleCover6
import ProximityPrize.SubmissionLower.SingleCover7
import ProximityPrize.SubmissionLower.SingleCover8
import ProximityPrize.SubmissionLower.SingleCover9
import ProximityPrize.SubmissionLower.MidLocus
import ProximityPrize.SubmissionLower.JetLine17
import ProximityPrize.SubmissionLower.JetPlanSix
import ProximityPrize.SubmissionLower.SmoothSeven107
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000
namespace Aster71.Step14
open Bevel TwinRowData
private theorem tw9P0:WitnessCovered ⟨9,7,2,2,0,0⟩ 2 1179639 1472333:=
 witnessScanned (xs:=readSequence 1179639 [(rt715,0x9befc868980bd4c5714da086738409c53418e),(rt690,0x9e338189eb3538a74f4ae886a04409c542f05),(rt690,0xa02ef2d3db0f5c82fa4ae8874f6409c54fa8c),(rt690,0xa1879d2c450e77574c4ae887c5b409c55840c),(rt690,0xa25aa2865270f6d96e4ae8880de409c55d7f1),(rt691,0x7b9942cb398c0f000e556c0034223e4540b766c40313d4a116754c5488f7e462856774c)]) Kq
private theorem tw9P1:WitnessCovered ⟨9,7,2,2,0,0⟩ 2 1472333 1689625:=
 witnessScanned (xs:=readSequence 1472333 [(rt691,0xb949ed09e3d9d869204c548989b4628571d9a),(rt691,0xbae57b179554a616114c0a89f09462857aa8f),(rt691,0xbc42feabdfb386c6a74a8c89edc4628582427),(rt691,0x302d5fa4cec4a2a00bbf545fbe2b229140bdf0e8b4cad3f186c84a508a5ca462858ba18),(rt691,0x1421bd6780ddd93e069d4c700ca58dab140bf797e756b6517ea8549868a93f4628594174),(rt691,0x1482f7446f46c4300a4c627e7b88273a940c0ff4b9e3be6a6651849108ae1c462859c818)]) Kq
private theorem tw9P2:WitnessCovered ⟨9,7,2,2,0,0⟩ 2 1689625 1912194:=
 witnessScanned (xs:=readSequence 1689625 [(rt691,0x8dc38cbde152e4009effc6828783621140c2993dbb0da0ff18fb49348b63646285a54e9),(rt691,0xc41a49e762439114cc48828b9ad46285ada26),(rt691,0xc5dd9f47d6dbeb5cc848828c1db46285b7747),(rt691,0xc7bdf068e6539ff8d248828ca7d46285c1d1d),(rt691,0xc96fde8e6ac33564e348168cfef46285cb180),(rt691,0xcad87a2e22f8919a3f46a08ce5446285d2d81)]) Kq
private theorem tw9P3:WitnessCovered ⟨9,7,2,2,0,0⟩ 2 1912194 1930000:=
 witnessScanned (xs:=readSequence 1912194 [(rt691,0xcba47fe8296571569a46948d1ac46285d730f)]) Kq
theorem n45Z:WitnessCovered ⟨9,7,2,2,0,0⟩ 2 1179639 1930000:=((tw9P0.join tw9P1).join (tw9P2.join tw9P3))
private theorem tw9P4:WitnessCovered ⟨9,7,3,2,0,0⟩ 1 1179639 1520847:=
 witnessScanned (xs:=readSequence 1179639 [(rt692,0x17ebfb573cbd250001cde66aa821ffd140a3e02e58c74474caac4be686d55435d9425fb),(rt692,0xa577da6bb62ab94be34afc8722a435d94c0cf),(rt692,0xa6eb250a1e59b92cc64aa687883435d954ff8),(rt692,0xa8932ce50de071d45149f887e89435d95f52f),(rt692,0x4dadccc5b179b7e0095333c7653c5d7940aa45e02f65f1b2942949de88700435d969cc6),(rt692,0xabd2a53ab9d62e57b449de88f10435d9734ce)]) Kq
private theorem tw9P5:WitnessCovered ⟨9,7,3,2,0,0⟩ 1 1520847 1734531:=
 witnessScanned (xs:=readSequence 1520847 [(rt692,0xad1049476baef5374149c689512435d97ae03),(rt693,0xbd9401773c5bb9aa034aa489f1f466d18210c),(rt693,0x1479f1ee40f9fa2004f4641cfded1d0940bf43d7050b0c9fa3924aa48a71b466d18b60b),(rt693,0x3657a3b4c85e3860133184c3813ea8e140c12a3c4627615166354a9c8afe2466d195ca1),(rt693,0x94e5ef7bcce7aae05ab6fd67ce6739c540c2e99d64f37d23619b4a0c8b549466d19f4f0),(rt693,0x93830b57f70392e0ed6bf8a80960b3dd40c4682c547dfae7686848ca8b5f2466d1a7782)]) Kq
private theorem tw9P6:WitnessCovered ⟨9,7,3,2,0,0⟩ 1 1734531 1930000:=
 witnessScanned (xs:=readSequence 1734531 [(rt693,0xc5e9022981ee067c3148a28bc01466d1afaa7),(rt693,0xc7ab3529c5ce0ae5d748b48c475466d1b95bf),(rt693,0xc989e1d7188ef03c6248b48ccff466d1c3957),(rt693,0xcb6568a602974e816b48988d4d7466d1cdaff),(rt693,0xccf09caf6bd73fa15246d88d233466d1d61ff),(rt693,0xcd26bebc11bf26b71146d68d31a466d1d730f)]) Kq
theorem n46g:WitnessCovered ⟨9,7,3,2,0,0⟩ 1 1179639 1930000:=(tw9P4.join (tw9P5.join tw9P6))
private theorem tw9P7:WitnessCovered ⟨12,7,3,2,1,0⟩ 2 1572852 1859006:=
 witnessScanned (xs:=readSequence 1572852 [(rt694,0x266bd69787e94ac008634c2130bf169b00ba62dddadf07355fd249ec8a8654856190dc1),(rt694,0x3391d5193a150a8014308ddc474f665140bcdb4ff244482bed4a49ec8b44d485619ee18),(rt694,0x2c04f177d62c4d001e13fd80537ae0e140be69a6606c3db1cf1a49e68bba248561a79b6),(rt499,0x5d79c40ee6941b00e62e2bf7acee6d7140c5cf8ff600f21153c248aa8bc8548409b010f),(rt499,0x2c7c120bc57e00a008b75634a7ed9b6b60c7aa968c68ecc966ac48868c44c48409ba4c7),(rt499,0x4daefd694fb2ad6018def2147089cde160c9c6bab8883f0dd2fb487c8cdb848409c5dbd)]) Kq
private theorem tw9P8:WitnessCovered ⟨12,7,3,2,1,0⟩ 2 1859006 2100327:=
 witnessScanned (xs:=readSequence 1859006 [(rt499,0x1ac7ea956170ee3a0ddd9b8d6b753db9560cb8047ca6956dc6ff446d28cc9648409cf651),(rt499,0xaedfa2980c5fe060ee64a89d6f17925160cd41cd7fb3634bb54346c48d41448409d8fa6),(rt499,0x43f2b29a58b320400db9b99e180245d580cf0cb116f10eb2362046aa8db7748409e2c62),(rt499,0x11b865a0bd3ac5fa04d5bfa4864dd61d580d0eb4ff00d9c334de846368e13048409ed0ec),(rt499,0x2609f09c0be6997a0f6a49738e4cda9cd80d2a6f91cf5f488979744d68e0cc48409f6a31),(rt499,0x120ee9f0aabd70020f0b36b62394535e980d481f07306c40fc6bc44fe8e9c14840a00c66)]) Kq
private theorem tw9P9:WitnessCovered ⟨12,7,3,2,1,0⟩ 2 2100327 2120000:=
 witnessScanned (xs:=readSequence 2100327 [(rt499,0x93511262e2e72bc0f5867af5d2dd674d80d56416a9ae5ec8372945008ed9d4840a0593f)]) Kq
theorem n43b:WitnessCovered ⟨12,7,3,2,1,0⟩ 2 1572852 2120000:=(tw9P7.join (tw9P8.join tw9P9))
private theorem tw9P10:WitnessCovered ⟨10,7,2,2,0,0⟩ 4 1310710 1738727:=
 witnessScanned (xs:=readSequence 1310710 [(rt695,0xafd3a0b3d724cd5d8d4bf888fd7495c1699c9),(rt695,0xb322d877233c0909574adc89c07495c17d4f6),(rt695,0xb5167165d287f395a048e889cf8495c188f36),(rt695,0x15c412429b399d8007c58383fc2cd43940b74d89b5fe0882d73148e88a7ed495c19608b),(rt695,0xacb9fddda3c46b206dc0794715f1464940b8fa1852849324e47148028abbd495c19fd97),(rt695,0x4c1bb981f8e416e09a4c42590d4a11c140ba73ad23a1283802a347a88b121495c1a87e6)]) Kq
private theorem tw9P11:WitnessCovered ⟨10,7,2,2,0,0⟩ 4 1738727 1943496:=
 witnessScanned (xs:=readSequence 1738727 [(rt695,0xbbe43284c9ecc4f15747188b547495c1b1056),(rt695,0xbd7a400d7fe65944b847108bcc7495c1ba677),(rt695,0xbf19ef32dbaec4e6f447108c493495c1c3f4a),(rt695,0xc0a710469a906e652847128cc09495c1cd0b2),(rt695,0xc1b11f1f7aab465cc445408c6fa495c1d3195),(rt695,0xc2ee04d87e03905e1445548cd4a495c1da7c7)]) Kq
private theorem tw9P12:WitnessCovered ⟨10,7,2,2,0,0⟩ 4 1943496 1950000:=
 witnessScanned (xs:=readSequence 1943496 [(rt695,0xc3328ea3fa1b66bd1245548ce8f495c1dc12f)]) Kq
theorem n41U:WitnessCovered ⟨10,7,2,2,0,0⟩ 4 1310710 1950000:=(tw9P10.join (tw9P11.join tw9P12))
private theorem tw9P13:WitnessCovered ⟨11,7,2,2,0,0⟩ 5 1441781 1776609:=
 witnessScanned (xs:=readSequence 1441781 [(rt716,0xbc3511772ca24a3aa94c548a5204d09d8022b),(rt696,0xfb9ec8c513aa16003e376041f9f0b2140b74009b2779bbd9d3149888a28458ee18c15e),(rt696,0x21da96cf8e219d000d524f8143e724b940b952ff3fc22d69af1349888acac58ee1981c0),(rt696,0x1c2d877f4e1c70e014bb751f5b4541b540baf7613b6e6eb7036049888b4a958ee1a1911),(rt466,0x275e09796d374a007416f6865393022d40c3b923735229945271496e8bb0b4d09da9ba1),(rt466,0xc529114d7a8fba28eb48488bbef4d09db1be0)]) Kq
private theorem tw9P14:WitnessCovered ⟨11,7,2,2,0,0⟩ 5 1776609 1990000:=
 witnessScanned (xs:=readSequence 1776609 [(rt466,0xc6df5539bfc7294c2248488c3ce4d09dbb38d),(rt466,0xc8b4d9a7be40e7e15b48488cc334d09dc5551),(rt466,0xca83eb2b9567ce072c484e8d4924d09dcf42a),(rt466,0xcbfe3b4adb1526fe0c476a8d6614d09dd761f),(rt466,0xcd80c12bc179247f0a46768d7eb4d09ddfd00),(rt466,0xce97b05d909a280bcc46768dccd4d09de5d6f)]) Kq
theorem n42t:WitnessCovered ⟨11,7,2,2,0,0⟩ 5 1441781 1990000:=(tw9P13.join tw9P14)
private theorem tw9P15:WitnessCovered ⟨14,7,3,2,1,0⟩ 5 1834994 2116052:=
 witnessScanned (xs:=readSequence 1834994 [(rt697,0x23b05e0b7da058473113ec12bf5cfd7a9d6fe62a649b18e759f82a965d27b35ccce5ce20d),(rt697,0x53b3e5cd3c6245247d3aafbb284aa62796fff26b54410b6023f2b98af2935bccce5d97fd),(rt697,0x1a1b1dabbb65fafe058795a38acfc87ad90278e02bb66b7bad7bf9613297faccce5e49bf),(rt697,0x5396ab928e7485501abfd78aa74accb1590569e27d8e30ec87a0396012ad94ccce5f1610),(rt697,0x2ebb2817d46c6a3a1b43973d12d6d2d6590808e581fdd1f6c984596352c23dccce5fcaa7),(rt697,0x2f1ce84d4e93c6c04163e125a12432f81909e27c23bd9077d2ad395cd2cd7dccce6049d3)]) Kq
private theorem tw9P16:WitnessCovered ⟨14,7,3,2,1,0⟩ 5 2116052 2280000:=
 witnessScanned (xs:=readSequence 2116052 [(rt698,0x543695f15907c2d80f7ee3e2b4240e389a0e0d282fc1a272c725243fa8eb2d561f60a6eb),(rt698,0x2a3fa22436ee8fd20a05487346fd15c85a0e2b0b3fdf61866b5e044ca8f7dc561f6142e2),(rt698,0x2e52137354f1eccc1002bf8de0934ebbda0e4bbed41146b5736a744208fc03561f61ec3c),(rt698,0x156ef71efc00ee960f2de75a94185ce35a0e7093a1dc6eb27adf4445c906cb561f62a9d0),(rt698,0x1330a4865fa7a4a010900b069ece971f9a0e76e2e3df3b058a6f144369076c561f62ca3f)]) Kq
theorem n44m:WitnessCovered ⟨14,7,3,2,1,0⟩ 5 1834994 2280000:=(tw9P15.join tw9P16)
private theorem tw9P17:WitnessCovered ⟨13,7,2,2,1,0⟩ 0 1703923 1997213:=
 witnessScanned (xs:=readSequence 1703923 [(rt438,0x54b71e5b2d196a7a0990149ce786516cf60c4ee2ff7803d53a02747f28b4f948409ab473),(rt438,0x1061972cf0e56c8e03068c2a8ce93f78560c66bd159a6aa81234a48228bca748409b3885),(rt438,0x762ad49ac168278022b2a623d1fdd45160c962722d4520b5f03448668cb9348409c39a0),(rt438,0xe687a5eaa08f9f6083d196efad8d39fd60cbc2f10a2785261e0547a68d24d48409d0db1),(rt438,0x7dd3f6a58dc6c401fb765a63775cfd160ce00693f14223ebf7148a48e1bf48409dcdce),(rt438,0x223dfb522d349e240758adedd9423def2e0cfe6b5c6161d772d7745d48da9748409e799c)]) Kq
private theorem tw9P18:WitnessCovered ⟨13,7,2,2,1,0⟩ 0 1997213 2160000:=
 witnessScanned (xs:=readSequence 1997213 [(rt438,0x1592becc3fde21ee07a14cbe753e45e0180d21e6010c3392d778145e88e4cd48409f3c24),(rt438,0x15177baf572f8ebc0f30d568c8d9dd30580d435cd7150bb6fdfb944f88e86b48409ff453),(rt438,0x10ace29d25fc9720031219fb97ea1199a0d6452da2dfcdd034f2450a8f1b84840a0a774),(rt438,0x2b015c173e48d98008ebbfc09321c3d1a0d72be4e278cb924307450a8f5a94840a0f57f)]) Kq
theorem n43p:WitnessCovered ⟨13,7,2,2,1,0⟩ 0 1703923 2160000:=(tw9P17.join tw9P18)
private theorem tw9P19:WitnessCovered ⟨13,7,3,2,1,0⟩ 0 1703923 1998051:=
 witnessScanned (xs:=readSequence 1703923 [(rt699,0x555d81016c802780928985917f71c9d540c7031b31111dc65b7249a88c05e48875aea79),(rt699,0x1e8dd1d140ac7ce0073ccd13974c2dc160c9a4ad06440dfa2c9b48cc8c80a48875bd12d),(rt699,0x3af9259c5a64f4201a8a29720e17ddb560cc99fcf5d215343ee348c48d53f48875cd11e),(rt699,0x24f1b3e6ddf0e00035bfb662e5887f3560cee386752b4d6176a048a28dec548875d9590),(rt699,0xd07bd9e855c240277648a28e5e048875e1dd3),(rt699,0xd198d39b32b09024f648a28ead548875e7ce2)]) Kq
private theorem tw9P20:WitnessCovered ⟨13,7,3,2,1,0⟩ 0 1998051 2160000:=
 witnessScanned (xs:=readSequence 1998051 [(rt700,0x5939a7958f758f00220fee84e455800580d4074d20dbb9ea00ed46e48ebef48875f56c1),(rt700,0x6d6914d063c54c80644d14af7471f34180d64b4d4ba4ab2f232f46708f3294887601a6c),(rt700,0x32ef6fe4e511fefa09448142c1e1b52c5a0d7d1b345b893bcc67243fe8eae44887609f0e),(rt700,0x11326ff33b42b51c03913a841d36408e9a0d8cd3971864f24529444d28f43d488760f57f)]) Kq
theorem n43F:WitnessCovered ⟨13,7,3,2,1,0⟩ 0 1703923 2160000:=(tw9P19.join tw9P20)
private theorem tw9P21:WitnessCovered ⟨12,7,3,2,2,0⟩ 2 1572852 1946746:=
 witnessScanned (xs:=readSequence 1572852 [(rt701,0x2373116b3faee02011c713595ce935c140bb01e5fbd809799b1d49808b0374852d9c7cc),(rt701,0x3748c91078d79e01d4773286f226c2140bda3a4610257ada4e149828bced4852dab7ee),(rt701,0xbeebe0b8fb66c2466249768c2d74852db2c8b),(rt475,0xc8e51bedafa4208cfd48768c98948409c0fba),(rt475,0xcb959f8ed1ce61e77048788d5cb48409cfa88),(rt475,0xcdb43b7ef4c202bcca474c8d8eb48409db479)]) Kq
private theorem tw9P22:WitnessCovered ⟨12,7,3,2,2,0⟩ 2 1946746 2120000:=
 witnessScanned (xs:=readSequence 1946746 [(rt475,0xd004b4d917878f200146b28dfef48409e80ef),(rt475,0xd27803d2d9fbf41a1c46b28ead048409f5746),(rt475,0xd43073313ddc64a07c44ee8e7d248409fecee),(rt475,0xd56be0339844883fb845c68f24f4840a0593f)]) Kq
theorem n43j:WitnessCovered ⟨12,7,3,2,2,0⟩ 2 1572852 2120000:=(tw9P21.join tw9P22)
private theorem tw9P23:WitnessCovered ⟨12,7,3,2,2,0⟩ 5 1572852 1992043:=
 witnessScanned (xs:=readSequence 1572852 [(rt702,0xe5c3476f32446e010bd38e740c711b540c18650d22a42d3a1424a008ba60538d1a593a),(rt702,0xc3f7c8b70b062bf1cb49f28c585538d1b3045),(rt475,0xc8eb95bc4ff808c4ee486c8c96c54161c1185),(rt475,0xcb6409299c6bc4eb11486e8d4ae54161ce938),(rt475,0xcd283d30d19cdafa2047768d75454161d839d),(rt703,0xdfb97b89c9ecc3ce2548a08e9914912de656a)]) Kq
private theorem tw9P24:WitnessCovered ⟨12,7,3,2,2,0⟩ 5 1992043 2120000:=
 witnessScanned (xs:=readSequence 1992043 [(rt703,0xe2f14c19a48c6931b548a08f6d84912df640e),(rt703,0xe53a0754d83015b95b46988f3fa4912e017e3),(rt703,0xe614c6b7163051214148a2903c14912e0593f)]) Kq
theorem n43m:WitnessCovered ⟨12,7,3,2,2,0⟩ 5 1572852 2120000:=(tw9P23.join tw9P24)
private theorem tw9P25:WitnessCovered ⟨13,7,2,2,2,0⟩ 2 1703923 2090181:=
 witnessScanned (xs:=readSequence 1703923 [(rt704,0xf06dafd28ab4c19d40c44f770e28e6fb290d48548b84e4b2c9ad17d),(rt704,0xc7ce0b41c193eadd8a48548c8634b2c9c0730),(rt704,0xcb51008b1aa029034e48568d8704b2c9d3b75),(rt704,0xcdc777e144a8a7484048548e38a4b2c9e1213),(rt705,0xd06cd0a9a94ca4246b46948e5bc4b2c9f00bc),(rt705,0xd306695cf9af62fe3746968f1564b2c9fe4c4)]) Kq
private theorem tw9P26:WitnessCovered ⟨13,7,2,2,2,0⟩ 2 2090181 2160000:=
 witnessScanned (xs:=readSequence 2090181 [(rt705,0xd5120c24f5cfae26f044d08efb54b2ca09ad9),(rt705,0xd6184ffb664ab586ea44d08f4314b2ca0f57f)]) Kq
theorem n43z:WitnessCovered ⟨13,7,2,2,2,0⟩ 2 1703923 2160000:=(tw9P25.join tw9P26)
private theorem tw9P27:WitnessCovered ⟨12,7,3,2,2,0⟩ 1 1572852 2022868:=
 witnessScanned (xs:=readSequence 1572852 [(rt706,0x1a55064347314640100161ea61d8254140bb4b05e726a081403a49508b1a746cdd9f473),(rt706,0xbe17b51f8cca7fb05b49508bf2046cddaf46a),(rt707,0xd084bb92c8bd17922949a08cdde47d15bed42),(rt707,0xd3ce28924cc2d8e96949a28dc4a47d15cfd4a),(rt707,0xd685ca4ec1e64f848647f88def147d15de060),(rt707,0xd99165e53a47cb2e3347c88eaf347d15eddd3)]) Kq
private theorem tw9P28:WitnessCovered ⟨12,7,3,2,2,0⟩ 1 2022868 2120000:=
 witnessScanned (xs:=readSequence 2022868 [(rt707,0xdbe96cd729ad57d498468a8ed7d47d15f9e47),(rt707,0xde3f172819becf6ef545f88f3f147d160593f)]) Kq
theorem n43i:WitnessCovered ⟨12,7,3,2,2,0⟩ 1 1572852 2120000:=(tw9P27.join tw9P28)
private theorem tw9P29:WitnessCovered ⟨14,7,3,2,2,0⟩ 4 1834994 2263404:=
 witnessScanned (xs:=readSequence 1834994 [(rt717,0xd4f7cac6410ec84d4e49348ea1d5543de310e),(rt482,0xd80c1f41eda1375d6a473a8ec7f5543df3b20),(rt482,0xdae6660e119440ff5347248f83a5543e02aab),(rt482,0xdd482d6d0de92baa3645808f87e5543e0f6a0),(rt482,0xdff2013da2b4a0f5cc4580903ba5543e1d7c6),(rt482,0xe20ff0c3c27f9f5a8044b2907615543e2896b)]) Kq
private theorem tw9P30:WitnessCovered ⟨14,7,3,2,2,0⟩ 4 2263404 2280000:=
 witnessScanned (xs:=readSequence 2263404 [(rt482,0xe2d979f76072c8d1ec4584910015543e2ca3f)]) Kq
theorem n44t:WitnessCovered ⟨14,7,3,2,2,0⟩ 4 1834994 2280000:=(tw9P29.join tw9P30)
theorem n44H:WitnessCovered ⟨15,7,3,2,1,0⟩ 2 1966065 2320000:=
 witnessScanned (xs:=readSequence 1966065 [(rt708,0x1c1fff638140a5a00e219b929c511bf580d7bb870da30573fdd147408f22a4ae05fa74b),(rt708,0xc6983ff94bb98001ff3cff829f2d8f580da2a8383203b2ace0b47368fc6a4ae0607453),(rt447,0x11107ebf34089788045c8e2402b968759a0e32cce96d690759a45459e8fef84a006169c1),(rt447,0x1c698d99cbf7d6260d99a63cc10267a5da0e5ffe714403ea851494492903e54a00625325),(rt447,0xb342169557f5e4083055d119c33d11da0e929a25bcac55cb132456e916364a0063539b),(rt447,0xe5dd69baf6f29c21a0e963152ff438202e8c44a69120b4a0063667f)]) Kq
theorem n44u:WitnessCovered ⟨14,7,3,2,2,0⟩ 5 1834994 2280000:=
 witnessScanned (xs:=readSequence 1834994 [(rt718,0x1020c694d1d935fc59259a632ac85ccce5e214d),(rt709,0x1075975e7ad782f4561996bb2b872cda3df5343),(rt709,0x10aac170a812ac252b4496bb2d0fdcda3e03613),(rt709,0x10cc8b76af4c6372e34996bb2e082cda3e0c57f),(rt558,0xed2fc76d671f268bd346e290ebf4b4a2203c9),(rt558,0xefbbcdd55fdc3058e946e2918da4b4a22ca3f)]) Kq
theorem n44A:WitnessCovered ⟨15,7,2,2,0,0⟩ 3 1966065 2320000:=
 witnessScanned (xs:=readSequence 1966065 [(rt710,0xdf452cbd59daf9a45448988fd0f51a95fdf01),(rt710,0xe22dd1685b9844d26a48989093a51a960c878),(rt719,0xe3c1727aab10c7f5bc4626900c751a9614b86),(rt484,0xeb9e6770028a7bf7194674913be48ce229cd1),(rt484,0xee393454f7d5ed282344d09138548ce23667f)]) Kq
theorem n44R:WitnessCovered ⟨15,7,3,2,2,0⟩ 4 1966065 2320000:=
 witnessScanned (xs:=readSequence 1966065 [(rt711,0xdb1382dc423ec18bda47668fa58535ee035a5),(rt711,0xdd78da8eaf2ab1c2e6475c90452535ee0fcfd),(rt712,0xe071ac8f789310b91045729054b535ee1fe36),(rt712,0xe35f2aa9609c12142945729118b535ee2f3e8),(rt712,0xe4fd81214efbb83c8643ca90d79535ee3667f)]) Kq
theorem n45x:WitnessCovered ⟨17,7,2,2,0,0⟩ 0 2228207 2480000:=
 witnessScanned (xs:=readSequence 2228207 [(rt720,0xef36f1857b50cac31a47a8928ad48d6639c0c),(rt713,0xed6f31857b111ac32c44629256e47e86516e7),(rt713,0xefc969c1d7be5baeac444a92e3947e865d77f)]) Kq
theorem n45e:WitnessCovered ⟨16,7,2,2,2,0⟩ 3 2097136 2380000:=
 witnessScanned (xs:=readSequence 2097136 [(rt714,0xe0e6925213797dbe664594907f54e516222a5),(rt714,0xe5379c928c321249634594919f74e51638b23),(rt714,0xe7b8f04827ce82b8d3458a924164e516450df)]) Kq
theorem n44Y:WitnessCovered ⟨16,7,2,2,0,0⟩ 7 2097136 2380000:=
 witnessScanned (xs:=readSequence 2097136 [(rt721,0xe7c9611db5bc07f8c145d091c097553e3954a),(rt386,0xee1ce5403b8808282f445091b3c56716450df)]) Kq
end Aster71.Step14
end
section
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000
namespace Aster71.Step14
open Bevel TwinRowData
private theorem tw5P0:WitnessCovered ⟨9,7,2,2,0,0⟩ 6 1179639 1571326:=
 witnessScanned (xs:=readSequence 1179639 [(rt590,0xa378ed53756f2333014b0e878ce4fa4d536e7),(rt590,0x164b3877d3c2e840024e39c9a13d117140a548870e8559421aa5491087a8f4fa4d5f155),(rt590,0x5009102aa0d4320009a7c3b74eed7b2d40a7063d5eacec809315490e883cb4fa4d6a203),(rt590,0xa8774f0d5e0119775f491088b774fa4d733a2),(rt590,0xa98c4f363cdfc0041a490a891124fa4d7a07e),(rt591,0xb83ac0149dc40c8d0349c0898fd4570d7f9fd)]) Kq
private theorem tw5P1:WitnessCovered ⟨9,7,2,2,0,0⟩ 6 1571326 1741144:=
 witnessScanned (xs:=readSequence 1571326 [(rt591,0x1a1b3accef207860058b5308d6d7196140b97903125e6e6f0811499089e2d4570d86c51),(rt591,0x1a05294418d7200a06913be7f5d922a8940ba87ac8b892400d44948ae89f164570d8cbe4),(rt591,0x168a4f6bb9eac59407421ccb6c7dd55c540bbbac791cdb14ce7f648a48a49f4570d93989),(rt591,0x14e073744340fcec095e81ba2bae5ba0540bcf6b7dd2bfd853b6048648a9444570d9a9d2),(rt591,0x97b2d50e8ea01d2077587148cc801af540be50aa2e98e9ca34fb48c08b1684570da2456),(rt591,0x5872376e41b84500d2d6fc4bd9ef95a940bf8478c83922baf21d47f68b3254570da9157)]) Kq
private theorem tw5P2:WitnessCovered ⟨9,7,2,2,0,0⟩ 6 1741144 1919449:=
 witnessScanned (xs:=readSequence 1741144 [(rt591,0xc0cda2ef92b1137d2a47c48b8374570db06bf),(rt591,0xc23cad74c2442c9cd847c48bef54570db899a),(rt591,0xc3bee7d2bab9f7dbd647c48c6054570dc12ac),(rt591,0xc512e476f0603d4d7047648ca274570dc8a00),(rt591,0xc6036ea106d5dd66f445f88c6b44570dcdd76),(rt591,0xc73010b7b662e7c85f465c8ce4d4570dd49d8)]) Kq
private theorem tw5P3:WitnessCovered ⟨9,7,2,2,0,0⟩ 6 1919449 1930000:=
 witnessScanned (xs:=readSequence 1919449 [(rt591,0xc7a81a03d10168305545e28cdd14570dd730f)]) Kq
theorem n46d:WitnessCovered ⟨9,7,2,2,0,0⟩ 6 1179639 1930000:=((tw5P0.join tw5P1).join (tw5P2.join tw5P3))
private theorem tw5P4:WitnessCovered ⟨9,7,3,2,0,0⟩ 0 1179639 1558750:=
 witnessScanned (xs:=readSequence 1179639 [(rt592,0xa535b33663c85b650c4c3e86fd0439d943b3b),(rt592,0xa7f4f75a081a5590bb4c0a87d87439d9544c5),(rt592,0xa9c372647d0cc51a544a2a87f81439d95f819),(rt592,0x2be7d6ae88227c2005657888787d673940abb4578acf1d32ebcc4a30889b2439d96b59c),(rt592,0xad6e8a25ecc190bf244a34892b0439d975d23),(rt592,0xae8c1d0eec0df54817495289474439d97c8dd)]) Kq
private theorem tw5P5:WitnessCovered ⟨9,7,3,2,0,0⟩ 0 1558750 1784265:=
 witnessScanned (xs:=readSequence 1558750 [(rt593,0xcbf1f4c1a4f46a00291d1e39705331140bf6e05917673bc80a64ade8a27846b2184c17),(rt593,0x30d2222acf21d7a00d2eb08d0813bc7140c1465eb147690c20974ade8ab1e46b218ecfd),(rt593,0x441323a66f290b601d100922ddbc0b8d40c349588fd380a2dc5f4ad48b44b46b2199b37),(rt593,0x14628858642f8e6a0f8d05f9133fc100d40c4d0aa5207be92e9f148ea8b1f346b21a1f3f),(rt593,0x35b6b0e145dd3360ea95a9f8cc65bcbd40c66bdaf88d2c9d1e3e49228ba4d46b21aa9ba),(rt593,0xc8149e04739c0263ae48e08c08a46b21b39c8)]) Kq
private theorem tw5P6:WitnessCovered ⟨9,7,3,2,0,0⟩ 0 1784265 1930000:=
 witnessScanned (xs:=readSequence 1784265 [(rt593,0xc9ef531c156f18669148e08c8f946b21bdaf9),(rt593,0xcbe20e5aca0991038c48d88d19f46b21c837a),(rt593,0xcd7ed33ba67cc3710e479a8d20f46b21d0dbf),(rt593,0xceaa1c48de5c5b0bcc48a48dd0746b21d730f)]) Kq
theorem n46f:WitnessCovered ⟨9,7,3,2,0,0⟩ 0 1179639 1930000:=(tw5P4.join (tw5P5.join tw5P6))
private theorem tw5P7:WitnessCovered ⟨11,7,3,2,1,0⟩ 5 1441781 1755130:=
 witnessScanned (xs:=readSequence 1441781 [(rt594,0xefd94631dd360e022426315ded20d3920b4b7de349ba7b5a7494aac8a12951f0184487),(rt594,0x10a548065d411558030b17bacbf14f0eb00b63541ba28d7a5c15e486e89e6051f018d4dc),(rt594,0xb8f61c0b59e41b60341e1e87273b162940b7d83e08e6dd437ee448788a69151f0196ec7),(rt594,0x2581eb344231cb460e1fabba63219cd0140b90e45f27d5544f8c546e08a4c451f019e11e),(rt594,0x13ec88de50fdb24a0ba34644718ca711140ba5689011b2fcac5fb474c8acf951f01a59e7),(rt594,0xb72cb11ed9d13cc0d6f91e928afc379d40bb8703e0c9d677b87e47148b19551f01ac7f9)]) Kq
private theorem tw5P8:WitnessCovered ⟨11,7,3,2,1,0⟩ 5 1755130 1951474:=
 witnessScanned (xs:=readSequence 1755130 [(rt595,0x6998c607aba7c38e0f7970ec9e082748760c66b750300ed660ff446408b2e74b5ddb36ae),(rt595,0x4ef94731afb2cd440f83bfb644b7c15cb60c7b12f3c374dd7863d46508b8d34b5ddba5a3),(rt595,0x2dcc5aff049ef6360cd0f508eb1e2f08d60c922f28b4fb98238af46c88c1b24b5ddc2424),(rt595,0x1c81531d2727c0c00bb3930ee467f60bd60cacb64ac6e28ab457647088ca724b5ddcb5bb),(rt595,0xdbfd21058494c480ad09be4073b0ca8d60cc8145784cbef7c4b747408d3414b5ddd4ad0),(rt595,0x6f5e201289f310ac0ef172241fd806076e0cde5be90d09369f6eb44a08cae64b5dddc6f1)]) Kq
private theorem tw5P9:WitnessCovered ⟨11,7,3,2,1,0⟩ 5 1951474 1990000:=
 witnessScanned (xs:=readSequence 1951474 [(rt595,0x1f0d96c35958d28605f5737a88fe13b62e0cf8bf24a6b78a7f07c45ea8d9524b5dde5665),(rt595,0x392b9027563ca8ac0b34fa03b790aff86e0cfa3b8ecf6eecc55d645308d59a4b5dde5d6f)]) Kq
theorem n42B:WitnessCovered ⟨11,7,3,2,1,0⟩ 5 1441781 1990000:=(tw5P7.join (tw5P8.join tw5P9))
private theorem tw5P10:WitnessCovered ⟨11,7,3,2,1,0⟩ 7 1441781 1790612:=
 witnessScanned (xs:=readSequence 1441781 [(rt358,0x12cef5731d174d603c73e099d6f6002120bbd1120a680fefac4f4b888a61a538d1854b6),(rt358,0x1b91879d258eb5ee053d9bd1377bbbb2700bd541a23206b9d216a49248a26a538d18e23d),(rt358,0x47ad7d33ba1eb4c02034ca48e44ef2c300bf831adffad55cac6e49b68af60538d19a479),(rt358,0x13e882e455b1c37e0a603ad6726fbc81d40c13dc97383af499ed0488e8b1de538d1a3f72),(rt358,0xcc04e685d1328b60f4363b7c12c0a40140c2ca4594bc03d5b8fa47f08b5f4538d1aca1b),(rt358,0x1af23e6c771b6a00052bdce9ca98c5960c453a31b5b8a1a222a48088bd7c538d1b5293)]) Kq
private theorem tw5P11:WitnessCovered ⟨11,7,3,2,1,0⟩ 7 1790612 1984284:=
 witnessScanned (xs:=readSequence 1790612 [(rt358,0x2d1e28b433113e9409f180d7243bea9d760c5a46f13f012b6505d46a88bc69538d1bc904),(rt358,0xe5f39a98986d9c00495e3d84f18652ed60c74bd57feb92fd0bb547828c86f538d1c5c5d),(rt358,0x234e74e915cf48bc10287b86882de538d60c8a61c59250d5cba0946028c687538d1cd5db),(rt358,0x105c9f73dad7f81c0e60c8f9627f0cafd60ca26a299a4130d0b6a463e8ce90538d1d5be2),(rt358,0x6b044886b464b4de0e7b5b1edbafeccd2e0cb61ea7980fb6d60d644388c8d2538d1dcafa),(rt358,0x1f1f0a76ab4b985405b5ca3bd86c2dbf6e0ccc97ecc81e948297445808d632538d1e471b)]) Kq
private theorem tw5P12:WitnessCovered ⟨11,7,3,2,1,0⟩ 7 1984284 1990000:=
 witnessScanned (xs:=readSequence 1984284 [(rt358,0x5e2b94266a7c41e01275c12d927dba96e0cd0ee92b5104a1a08f46288db22538d1e5d6f)]) Kq
theorem n42D:WitnessCovered ⟨11,7,3,2,1,0⟩ 7 1441781 1990000:=(tw5P10.join (tw5P11.join tw5P12))
private theorem tw5P13:WitnessCovered ⟨10,7,2,2,0,0⟩ 0 1310710 1723270:=
 witnessScanned (xs:=readSequence 1310710 [(rt596,0xab3a5009631c4ff3e64b9288e39438d969b6f),(rt596,0xadcee2f28d22f8abdc49c489428438d979d77),(rt596,0xaf9c3f036789c3ccd6489489811438d984e5e),(rt596,0x213ffbdf476dafe009c06d10654efc2940b1993178162898c4d948288a04b438d991299),(rt596,0x26a8fd6bf12d818014277c10c8476c8540b38dff93c808d1739748268aa25438d99d181),(rt596,0xceb1ab4b7b1cf3a0d632c28c55bdf36940b4cde6d7b2f4676cc8464c8a747438d9a4b85)]) Kq
private theorem tw5P14:WitnessCovered ⟨10,7,2,2,0,0⟩ 0 1723270 1950000:=
 witnessScanned (xs:=readSequence 1723270 [(rt596,0x7a7d05f42ac28a0c80b785eff331b4940b6063da828019424af46808ae4a438d9ac223),(rt596,0xb76671493755c3b2e946688b4ae438d9b49ec),(rt596,0xb8d32d3af5e419c27846688bbbc438d9bd57d),(rt596,0xba3b0219ef4be9c55f46688c2ab438d9c5ea8),(rt597,0xd565097de0985bcd3248128d42648165d04a5),(rt597,0xd7c11ecbeba62982d348288ded348165dc12f)]) Kq
theorem n41Q:WitnessCovered ⟨10,7,2,2,0,0⟩ 0 1310710 1950000:=(tw5P13.join tw5P14)
private theorem tw5P15:WitnessCovered ⟨13,7,2,2,1,0⟩ 5 1703923 1988244:=
 witnessScanned (xs:=readSequence 1703923 [(rt564,0x251d3934b8709d806c1a51b35d425fa140c77225e7b1fec3ea6849cc8c2ba54689b0918),(rt564,0x1d5b750b3fa0c99e058e52677f551080360c90e57d8a3f3a477dc47d68c01e54689b993e),(rt564,0xf5ebd8ca6757e9204ec91cdc7bb6630160cb52642adc6ac17e4848088cb4f54689c5e01),(rt564,0xe85882daf913f640861544b4efb71f1d60cd5ee4559f53f5c58647a48d25d54689d0fbd),(rt564,0x800a6cabee43b780f1bd6c7876f8902560cf235d90b2a6424ef746c88d57d54689da9bf),(rt564,0xf769b638a36b94002f8075ed4257b62e0d120c3ad483bd1fd8246d08de7354689e5693)]) Kq
private theorem tw5P16:WitnessCovered ⟨13,7,2,2,1,0⟩ 5 1988244 2160000:=
 witnessScanned (xs:=readSequence 1988244 [(rt564,0xfce5e9aa9d4d46a04c6ee6b66f474ee180d30e951c0dee3827f846468e3d954689efe87),(rt564,0xb93d0e8139ea22805d587d8ab74e3f3580d503b23fb45b247837463a8ec1f54689fa80a),(rt564,0xc2517c378b065ee0f514776b9f9635c580d6c1e0fe129a1978eb45048ec7a5468a0408f),(rt564,0x2e43cd224abdda9a089c0603c53491d5da0d80b51e7fbe02c237c43ea8eb2d5468a0aeb7),(rt564,0xc68fb7bce467734029306198bb7a2e11a0d8dd6322f69300e76944c68f4055468a0f57f)]) Kq
theorem n43u:WitnessCovered ⟨13,7,2,2,1,0⟩ 5 1703923 2160000:=(tw5P15.join tw5P16)
private theorem tw5P17:WitnessCovered ⟨13,7,2,2,1,0⟩ 2 1703923 1990479:=
 witnessScanned (xs:=readSequence 1703923 [(rt503,0x723d8ab46a65d200b894014a463184e540c49e30f5afa99354dc48da8bc6a4b2c9ae5d1),(rt503,0x3660f40ae830bb800b4fd2f904bd51e360c6e5f7ab646e51821a48548c4434b2c9bb7c0),(rt503,0xd5e10aa4b51afd004ad9e5dfa11b8f1560c92993472a6d87630947de8cc2d4b2c9c7fcc),(rt503,0x10dd8dc4ff59ba640b14df057efc48d9160cb185490e32151008e470c8d07e4b2c9d2abc),(rt503,0x45c71e6aa9ce5680ec66e321cc19b56960cce09343c8be295e9b469c8d60d4b2c9dc7c3),(rt503,0x1fb550798b387bee0640640d73cbef572e0ce959fc2781574c40045c48d8ea4b2c9e5f4e)]) Kq
private theorem tw5P18:WitnessCovered ⟨13,7,2,2,1,0⟩ 2 1990479 2160000:=
 witnessScanned (xs:=readSequence 1990479 [(rt503,0xd4fb37933c619600439f81d09675ebf980d09eee30471db24cf046288e4314b2c9f12e8),(rt503,0x7830f5c75533c580451b7a2786015c4180d2ad6002f2adaae56f46408edd84b2c9fc76e),(rt503,0x7720b4f957d2f320f0eac1defa41a83580d4777cb45be61fbe3844da8ed5f4b2ca066c1),(rt503,0xcaf98e0ba0809e802a1ac056024d3feda0d645717a35fe56096a44948f38c4b2ca0f57f)]) Kq
theorem n43r:WitnessCovered ⟨13,7,2,2,1,0⟩ 2 1703923 2160000:=(tw5P17.join tw5P18)
private theorem tw5P19:WitnessCovered ⟨14,7,2,2,1,0⟩ 4 1834994 2140964:=
 witnessScanned (xs:=readSequence 1834994 [(rt409,0x21345058b6a1fa000f4a793ea7d49611d60d114e3a475169be02a473e8ce955543dcd797),(rt409,0x7a1440d1be669a60a0328688c5c5b89d60d30dec6547adf7b12348108db8a5543dd8c00),(rt598,0x205078d9c4d00ea006f67ac5dfbbb54580d54d9593b398a590f2474c8e1145543de5400),(rt598,0x40739eeaf81427a017740f49a24c608580d82b87805336eb22e6474c8ed7b5543df464b),(rt598,0x3f0021324bc0f020374168350c3f736d80da9f7d7efb2c58905647268f71f5543e0141b),(rt598,0x41c2a56d6c3581cd80dc6fad6ce550a0f64447268fed65543e0ab23)]) Kq
private theorem tw5P20:WitnessCovered ⟨14,7,2,2,1,0⟩ 4 2140964 2280000:=
 witnessScanned (xs:=readSequence 2140964 [(rt598,0xddd0ea0c05ed28ab284724904aa5543e11e2f),(rt598,0xdecd1c641b63222f8c4724908d95543e17018),(rt599,0x1e887599474f8ac00ffd3abe51b527631a0ee6ee7287707b2d2db4532909144b4a226a1f),(rt599,0x11d79cae5bf85f740f6640524daddeb61a0efa8fb2bfbab496a93455690ec24b4a22ca3f)]) Kq
theorem n44b:WitnessCovered ⟨14,7,2,2,1,0⟩ 4 1834994 2280000:=(tw5P19.join tw5P20)
private theorem tw5P21:WitnessCovered ⟨11,7,2,2,0,0⟩ 0 1441781 1857981:=
 witnessScanned (xs:=readSequence 1441781 [(rt600,0xbde4bb4e7f47a2555a4cbe8ab024662184acf),(rt600,0x31b24cd816b700600fb85e557716fd0d40c07a715303e4b4c22e4a808ad184662193263),(rt600,0x2697c65d351d7d601dd72bfc76a80ec540c337b730f09d112a254a808b9e246621a217e),(rt600,0xc535e547f02e56e3b549c88bf8546621aced3),(rt600,0xc759202d21345ecf6f48a48c3a846621b8cbb),(rt600,0xc9b06e41f1c652a80148a48ce5946621c59bc)]) Kq
private theorem tw5P22:WitnessCovered ⟨11,7,2,2,0,0⟩ 0 1857981 1990000:=
 witnessScanned (xs:=readSequence 1857981 [(rt600,0xcbd4db4347d985ae9048588d67246621d142a),(rt600,0xcdafa6dbe9715bfe3046c88d63746621db7ee),(rt600,0xcfa774aa61d0e1d4c546c88df0446621e5d6f)]) Kq
theorem n42o:WitnessCovered ⟨11,7,2,2,0,0⟩ 0 1441781 1990000:=(tw5P21.join tw5P22)
private theorem tw5P23:WitnessCovered ⟨12,7,2,2,2,0⟩ 5 1572852 2029312:=
 witnessScanned (xs:=readSequence 1572852 [(rt601,0x58a06375c7e0ec011316c37897220cd40c62c5d178f9ab8f6494aa28c13254689a9dcc),(rt601,0xc8dc148b2cc49e75bf48ae8c3b954689b8a2c),(rt601,0xcbdef76687cb11dff648ae8d15754689c8f23),(rt601,0xce7aea299557bd55b348ac8dd0354689d6fa6),(rt601,0xd09aa5658f6c65018746ce8dc3154689e2afa),(rt601,0xd2f3f0983d6a0afe4846ce8e69054689ef6ff)]) Kq
private theorem tw5P24:WitnessCovered ⟨12,7,2,2,2,0⟩ 5 2029312 2120000:=
 witnessScanned (xs:=readSequence 2029312 [(rt601,0xd4a7b70bf64331e27445de8e86b54689f88c4),(rt601,0xd6849b655ce293d85c45b48ef965468a02b6d),(rt601,0xd70cc7f31feec0ec7d45148ee285468a0593f)]) Kq
theorem n42Y:WitnessCovered ⟨12,7,2,2,2,0⟩ 5 1572852 2120000:=(tw5P23.join tw5P24)
private theorem tw5P25:WitnessCovered ⟨13,7,2,2,2,0⟩ 1 1703923 2077677:=
 witnessScanned (xs:=readSequence 1703923 [(rt575,0x116237c57e7ecaa0fea3a27972b6935140c50d1fdee66ea14531486e8b7d24a1edabe4c),(rt575,0xc82b4f131632bcffa7487e8c6724a1edbd13e),(rt575,0xcbe25d69e9aa8321f5487e8d7544a1edd15a0),(rt575,0xce83e33bed026348db47268dbcd4a1eddfd34),(rt575,0xd16df2b9464f2f1cf946c28e6a24a1edefdce),(rt575,0xd3874dd4a1497b3ccf45d28ea4d4a1edfb3ec)]) Kq
private theorem tw5P26:WitnessCovered ⟨13,7,2,2,2,0⟩ 1 2077677 2160000:=
 witnessScanned (xs:=readSequence 2077677 [(rt575,0xd5b32c51865af3e51b44fc8eed74a1ee07418),(rt575,0xd72bd1a710492a9ae944fc8f5414a1ee0f57f)]) Kq
theorem n43y:WitnessCovered ⟨13,7,2,2,2,0⟩ 1 1703923 2160000:=(tw5P25.join tw5P26)
private theorem tw5P27:WitnessCovered ⟨11,7,3,2,2,0⟩ 3 1441781 1899546:=
 witnessScanned (xs:=readSequence 1441781 [(rt602,0xb548abf8ec5d42c8454ad28a887494658c0fe),(rt602,0xb802b07728a85f684c49148ae33494659c877),(rt602,0xc68b19beab0a3601bfa96b6c3374a3140ba1d4f7e1c10baedc948ca8b72149465a8e44),(rt413,0xc81ab6b17c501ed4be48b28c05846a71b47d3),(rt413,0xca969a0796cb5a62d848b28cb9c46a71c1fad),(rt413,0xcd23e7e577ef11f8e348b48d72846a71cfc19)]) Kq
private theorem tw5P28:WitnessCovered ⟨11,7,3,2,2,0⟩ 3 1899546 1990000:=
 witnessScanned (xs:=readSequence 1899546 [(rt413,0xcf16345be4fdcf1e7b46d68d59446a71da566),(rt413,0xd1391353680184f90b46d68df0d46a71e5d6f)]) Kq
theorem n42H:WitnessCovered ⟨11,7,3,2,2,0⟩ 3 1441781 1990000:=(tw5P27.join tw5P28)
private theorem tw5P29:WitnessCovered ⟨15,7,3,2,1,0⟩ 3 1966065 2313246:=
 witnessScanned (xs:=readSequence 1966065 [(rt603,0x3084a5e3f4d4fa601650471e9212244d80dd8ec8a9f61d8257db489c8f905512e5f8fba),(rt603,0x17594d982b3ac980288c36ebd8f1ff0d80e0184bf73990e4d6e748949037f512e605c57),(rt447,0x47fa25e7d4ef713a0e10c5475e706940da0e1553ddfe4400e75e2443a8eeb24bea60cf8a),(rt447,0x3eae7855faf75ca81056d3e8ffb973efda0e34eca4739403e7587440a8f5934bea617382),(rt447,0x1836ed7adee4091e0beee6984eac39695a0e61c70e53473542d4244c29057b4bea625ad1),(rt447,0x156ca91ec0898ce094bc8f2710bf43e1a0e91464248d96c6d8e14540914a64bea634c1d)]) Kq
private theorem tw5P30:WitnessCovered ⟨15,7,3,2,1,0⟩ 3 2313246 2320000:=
 witnessScanned (xs:=readSequence 2313246 [(rt447,0x10d34198a09882c99a0e9651b461de7c76d18445490feb4bea63667f)]) Kq
theorem n44I:WitnessCovered ⟨15,7,3,2,1,0⟩ 3 1966065 2320000:=(tw5P29.join tw5P30)
theorem n44e:WitnessCovered ⟨14,7,2,2,2,0⟩ 3 1834994 2280000:=
 witnessScanned (xs:=readSequence 1834994 [(rt387,0xd5e9c9ce855fc9dcb349608ef3250365e7f00),(rt387,0xd98a36c640642848cc47448f32550365fb896),(rt387,0xdc31e8f8474ea3ebd145948f4605036609a87),(rt387,0xdf7a79bc200523414945ac902dc503661b09f),(rt387,0xe2073bd66635b7a73544c8907c75036628637),(rt387,0xe2d502f0f563d02b1144c690b17503662ca3f)]) Kq
theorem n45c:WitnessCovered ⟨16,7,2,2,1,0⟩ 5 2097136 2380000:=
 witnessScanned (xs:=readSequence 2097136 [(rt604,0xf0cf87327bde88003cc63d330049d45a0dea6f0f82fbd8466b5457a8fdc45543e1635e),(rt604,0x2543b4d2ac6b82e0160882b68b9a3c31a0e21b89e0096baa9c22457e90c5e5543e28611),(rt604,0xb9b76ae277f91a02c59a6e5d7dfc9cda0e44cb19ee4c9cd48c5456a914fb5543e33d0d),(rt604,0xe59e4c5bff56a181ae456a91a735543e3aac9),(rt386,0xee1878d10e8c9fbbaf446291bc84f666450df)]) Kq
theorem n44x:WitnessCovered ⟨15,7,2,2,0,0⟩ 0 1966065 2320000:=
 witnessScanned (xs:=readSequence 1966065 [(rt605,0xde5ae3d269fea2f844488a8fd87493f5fee4a),(rt605,0xe1ab7df4a4a6f05a74488a90b75493f60f9c3),(rt605,0xe34d04ab90f81fc3ba488a91246493f617ca5),(rt606,0xe5eef972794fe0d80845c090ff447e862ac4a),(rt606,0xe83782e4fc262e36a8444690fb747e863667f)]) Kq
theorem n44N:WitnessCovered ⟨15,7,3,2,2,0⟩ 0 1966065 2320000:=
 witnessScanned (xs:=readSequence 1966065 [(rt607,0xd7a9269e10fd59084f47228f5f848cddfff70),(rt607,0xdab35c93bbb9187a8d45568f84c48cde10727),(rt607,0xde1f92f3afd7dc0c794556906e648cde22c79),(rt607,0xe0beac5d648e162a76443e90ae648cde30d36),(rt607,0xe1c85b7b0696b9324443b290bb848cde3667f)]) Kq
theorem n45q:WitnessCovered ⟨16,7,3,2,2,0⟩ 1 2097136 2380000:=
 witnessScanned (xs:=readSequence 2097136 [(rt608,0xe08569c8a4c1a6c93a45a6906e84943e204a1),(rt608,0xe4db750a75baac4e9045a0918de4943e36eee),(rt608,0xe7948e5e25f81c65f1459c9240e4943e450dd),(rt608,0xe79964f64c19e0d598459e9242f4943e450df)]) Kq
theorem n45V:WitnessCovered ⟨17,7,3,2,2,0⟩ 6 2228207 2480000:=
 witnessScanned (xs:=readSequence 2228207 [(rt610,0xe77b7fc33e43b87bdc464091e5470e6a38717),(rt609,0xe98799be04ae70c2a143b291f045543e4f52f),(rt609,0xec84e0598556a06efc43b292b2d5543e5d77f)]) Kq
end Aster71.Step14
end
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def n0aK(b u r t:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ WitnessReady14 b u r t g (altStart b u) (altEnd b u)
theorem n5AO:n0aK 9 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n45X
 · exact .fixed n45Y
 · exact .fixed n45Z
 · exact .fixed n46a
 · exact .fixed n46b
 · exact .fixed n46c
 · exact .fixed n46d
 · exact .fixed n46e

theorem n5AP:n0aK 9 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n46f
 · exact .fixed n46g
 · exact .fixed n46h
 · exact .fixed n46i
 · exact .pair n46m n46n
 · exact .fixed n46j
 · exact .fixed n46k
 · exact .fixed n46l

theorem n5Ay:n0aK 10 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n41Q
 · exact .fixed n41R
 · exact .fixed n41S
 · exact .fixed n41T
 · exact .fixed n41U
 · exact .fixed n41V
 · exact .fixed n41W
 · exact .fixed n41X

theorem n5Az:n0aK 10 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n41Y n42g
 · exact .pair n41Z n42h
 · exact .pair n42a n42i
 · exact .pair n42b n42j
 · exact .pair n42c n42k
 · exact .pair n42d n42l
 · exact .pair n42e n42m
 · exact .pair n42f n42n

theorem n5AA:n0aK 11 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n42o
 · exact .fixed n42p
 · exact .fixed n42q
 · exact .fixed n42r
 · exact .fixed n42s
 · exact .fixed n42t
 · exact .fixed n42u
 · exact .fixed n42v

theorem n5AB:n0aK 11 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n42w n42E
 · exact .pair n42x n42F
 · exact .pair n42y n42G
 · exact .pair n42z n42H
 · exact .pair n42A n42I
 · exact .pair n42B n42J
 · exact .pair n42C n42K
 · exact .pair n42D n42L

theorem n5AC:n0aK 12 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n42M
 · exact .pair n42P n42U
 · exact .pair n42Q n42V
 · exact .pair n42R n42W
 · exact .pair n42S n42X
 · exact .pair n42T n42Y
 · exact .fixed n42N
 · exact .fixed n42O

theorem n5AD:n0aK 12 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n42Z n43h
 · exact .pair n43a n43i
 · exact .pair n43b n43j
 · exact .pair n43c n43k
 · exact .pair n43d n43l
 · exact .pair n43e n43m
 · exact .pair n43f n43n
 · exact .pair n43g n43o

theorem n5AE:n0aK 13 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n43p n43x
 · exact .pair n43q n43y
 · exact .pair n43r n43z
 · exact .pair n43s n43A
 · exact .pair n43t n43B
 · exact .pair n43u n43C
 · exact .pair n43v n43D
 · exact .pair n43w n43E

theorem n5AF:n0aK 13 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n43F n43N
 · exact .pair n43G n43O
 · exact .pair n43H n43P
 · exact .pair n43I n43Q
 · exact .pair n43J n43R
 · exact .pair n43K n43S
 · exact .pair n43L n43T
 · exact .pair n43M n43U

theorem n5AG:n0aK 14 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n43V
 · exact .fixed n43W
 · exact .pair n43Z n44d
 · exact .pair n44a n44e
 · exact .pair n44b n44f
 · exact .pair n44c n44g
 · exact .fixed n43X
 · exact .fixed n43Y

theorem n5AH:n0aK 14 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n44h n44p
 · exact .pair n44i n44q
 · exact .pair n44j n44r
 · exact .pair n44k n44s
 · exact .pair n44l n44t
 · exact .pair n44m n44u
 · exact .pair n44n n44v
 · exact .pair n44o n44w

theorem n5AI:n0aK 15 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n44x
 · exact .fixed n44y
 · exact .fixed n44z
 · exact .fixed n44A
 · exact .fixed n44B
 · exact .fixed n44C
 · exact .fixed n44D
 · exact .fixed n44E

theorem n5AJ:n0aK 15 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n44F n44N
 · exact .pair n44G n44O
 · exact .pair n44H n44P
 · exact .pair n44I n44Q
 · exact .pair n44J n44R
 · exact .pair n44K n44S
 · exact .pair n44L n44T
 · exact .pair n44M n44U

theorem n5AK:n0aK 16 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n44V
 · exact .fixed n44W
 · exact .pair n44Z n45d
 · exact .pair n45a n45e
 · exact .pair n45b n45f
 · exact .pair n45c n45g
 · exact .fixed n44X
 · exact .fixed n44Y

theorem n5AL:n0aK 16 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n45h n45p
 · exact .pair n45i n45q
 · exact .pair n45j n45r
 · exact .pair n45k n45s
 · exact .pair n45l n45t
 · exact .pair n45m n45u
 · exact .pair n45n n45v
 · exact .pair n45o n45w

theorem n5AM:n0aK 17 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n45x
 · exact .fixed n45y
 · exact .fixed n45z
 · exact .pair n45D n45F
 · exact .fixed n45A
 · exact .pair n45E n45G
 · exact .fixed n45B
 · exact .fixed n45C

theorem n5AN:n0aK 17 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair n45H n45P
 · exact .pair n45I n45Q
 · exact .pair n45J n45R
 · exact .pair n45K n45S
 · exact .pair n45L n45T
 · exact .pair n45M n45U
 · exact .pair n45N n45V
 · exact .pair n45O n45W

theorem witnessPlan_quad7{b r:ℕ}(hl:9≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  n0aK b 7 r 2:=by
 interval_cases r
 · interval_cases b
   · exact n5AO
   · exact n5Ay
   · exact n5AA
   · exact n5AC
   · exact n5AE
   · exact n5AG
   · exact n5AI
   · exact n5AK
   · exact n5AM
 · interval_cases b
   · exact n5AP
   · exact n5Az
   · exact n5AB
   · exact n5AD
   · exact n5AF
   · exact n5AH
   · exact n5AJ
   · exact n5AL
   · exact n5AN

end Peak7114Low
end
section
set_option maxRecDepth 40000
set_option maxHeartbeats 36000000
namespace Aster71.Step14
open Bevel PackedSingle
private theorem v0:SingleCovered ⟨14,7,3,0,1,0⟩ 0 1834994 2052444:=
 Unext 1897820 [(s23,[0x4d6e3c9a0b3e800947199724741a8750012380e425cff9c36bd9d6af746c5600776f488d4c011b6a50133691c996508c9c591b,0x5268d5e261ad8009b9f3496058fea2f001363f617260aa7e3bd9d6af746c560077a9904954041e665e132111c96e508c9c785b,0x4f33eb1cb492c00934a9d438921bb170012a2cde8a2f551203d9d6af746c560077e411f79175ae0463132111ccdc508c9c979b,0x49f3c77584a4c0087672f8e2604aab80011668948d3ea7a22bd9d6af746c5600781eb50a53c8184968932791d164508c9cb6db,0x4694a933e54e0007f33e1b66168a2d100109b731b450347eabd9d6af746c56007859654e920b1f4bec932791d4d6508c9cd61b,0x42f61550b24d00076c19d090588571a000fc16e6d5721213f3d9d6af746c56007893f4b0d55a2a227c932791d846508c9cf55b])] Kq (
 Unext 1977820 [(s23,[0x3f08bdaa41afc006dfb251172d4e94a000ed4e1553ca1ce2a3d9d6af746c560078ce841318a934f90c932791dbb6508c9d149b,0x3ab6489e110d80064c0e8957bdc0e92000dd0898e9a99bf893d9d6af746c5600790913755bf83fcf9c932791df26508c9d33db,0x35c76143a3bac005abe4109934a65e1000ca7622e08682322bd9d6af746c56007943a61a509f98e408932e11e3b4508c9d531b,0x30d84d93d9638005103dc127cd89f9f000b7e305f05f94902bd9d6af746c5600797e433099cc1ef323932e11e726508c9d725b,0x2b190a320e54c00463eb35c1e4102d2000a240266217d576b3d9d6af746c560079b8e046e2f8a5023e932e11ea98508c9d919b,0x25065cc06cdd0003b487f532ab0996a0008b633f10a8e4c5b3d9d6af746c560079f3687cdf683e37ab133091ee78508c9db0db,0x1cc89f2d76374002d42cb0f560c0f350006c5cb19c17660b2bd9d6af746c56007a2dfe32b69fcdc1c5133091f1ea508c9dd01b,0x11c09b212a988001b67a2cd2786086700042d51ad736f27c63d9d6af746c56007a6893e88dd75d4bdf133091f55c508c9def5b,0x1ce612c1309c0002bc81f7a10ad44f00006ccb91e65c9cc13d9d6af746c56007aa3299e650eecd5f9133091f8ce508c9e0e9b,0x132714550c2359f0000d1aff49558ab7e0000000000017007adce27b996dc66ce4933091fc3e508c9e2ddb])] Kq (
 Unext 2035436 [(s23,[0x19cc830b58860e800013431caf57a73190000000000017007b16a9d3ee2dc720ba133091ffb0508c9e4d1b,0x1ef023f88df8cb0000196a65a3028b4798000000000017007b508ab2d722ad14231330920322508c9e6c5b,0x2293b560b10065a0001f922a92f31aba30000000000017007b8a85083a095a01619330920694508c9e8b9b,0x1001d05f27d70a7c001028aa2439f057d7800000000000c007bc434589532044d4d12fc120090508c9eaadb,0xf62be5eda64ed8e00108d27444e689407000000000000c007bfe0eb545f81de3f212fc1203f8508c9eca1b,0xeb7649ba68178c00010f1a0608713584a000000000000c007c37fc57869bb41dee92fc120760508c9ee95b,0xdfff78a64793b4f0011565585e8f717e6000000000000c007c721eff8cc38bd23792fc120aca508c9f089b,0x1c70dcb91deca79d00238e84ce07415ccb800000000000c007c77ff30a7b8e2dff492b711fea0508c9f0c83]),(s24,[0x2243f2bb0b1e7d00002af168fd2bc5e2b8800000000000c007c7951791cf66aefdd129b11f9a0508c9f0d82,0x220e9cd9aa2e820b002ad469df17a74a8d800000000000c007c7befb229e9d2c6b1129b91f9de508c9f0eeb])] Kq (
 Ucheck [(s24,[0x21d3a86b6989cf3c002ab8a737f822a0e5800000000000c007c7f3a1ee4c6bb5a80129c11fa26508c9f10a5,0x21a96f5b4f270a20002abff64b0b2ac5ec000000000000c007c834778dec5ac8821129c11fa62508c9f12e4,0x218a929a00821953002aebcefbc0f29ecb800000000000c007c88e5be5e39e4ae57129b91fa9e508c9f15f0,0x21284a6e1e52cfe2002ad6dcd391036899000000000000c007c8ff8aa3a4b45de77929c11fb1e508c9f19c3,0x20cbe9b318124b45002ae729f8022331a0800000000000c007c99051d72c00fcbba129c11fba4508c9f1ea8,0x203dc7671a02dd45002ad9ff9c7414e5f1800000000000c007ca46aeab8d1f2a53a929c91fc64508c9f24d2,0x1f90084b82e70330002ad29f302d723037800000000000c007cb30e97b7311d3ed0929d11fd54508c9f2cad,0x1ed6c84fbfc1a53c002af71b3a96490ecf000000000000c007cc54ff358882ba7f9929d11fe62508c9f368d,0x1d7970ad4ac39fb0002a7288e7cfc0c450800000000000c007cdb713dbaf2883672929f92001e508c9f4287,0x1c5f94014ade5687002aa3e56a23a72c08000000000000c007cf6e5749a11ed7ae3929f9201b4508c9f515b])] Kq)))
private theorem v1:SingleCovered ⟨14,7,3,0,1,0⟩ 0 2052444 2280000:=
 Unext 2125749 [(s24,[0x1b01aba0848b8d52002ae0a74de93959bc000000000000c007d18ba2f90994acdfe929f9203a8508c9f6390,0x193bb3571f7ed0bf002ae3aa2f5cecedfd000000000000c007d40161018e366ac3e12a092061c508c9f78d2,0x17154ca3698ab456002ad22db4b4f2775b000000000000c007d6ef59685d3c2431b92a2120916508c9f920c,0x148f171a304cded9002a87db8630be3f8e000000000000c007da40822debaec895592a4920c9a508c9fae8d,0x1192fa2d95f3aebf0029793364b97d724d800000000000c007ddd197e65600a499d92aa1210e6508c9fcd17,0x6567b19205448cd70029670a8514197987000000000001c007e10e1831da41d6b9d920f11f6e8508c9fe97a,0xcc9376ebc0ac9b6002ab6867ebc1a1ef3000000000000c007e568362772e75bdf912a892179a508ca00cc8,0x9becf027bad45bf002af4c1b681d8d771800000000000c007e9945b2d8b54102eb12a9921b9c508ca031e4,0x5e96c9784a2939ad002dbd6734a297dc78800000000001c007ec836c1ff8bdb7091920011fe30508ca04b15,0x48a7ff95f716bec002ac8801fc6ef3718000000000000c007f0d910f2d154a93d092ad1222ec508ca06fb4])] Kq (
 Ucheck [(s24,[0x21e5aea2a63a8140028c0936f9c7d56bb000000000000c007f41d6285de9c0d76992b6122798508ca08b6e,0x448f3f6d229a0e1b002a76476d023441eb800000000001c007f9da23e786060e61a1212920dc0508ca0bf25,0x3ce797e88f958eac002af857444e462874800000000001c007ffc310a166dcbb8581213121314508ca0f1a3,0x29c8662fb2dbf25a0022f14f5a1c271e0d800000000001c0080664ddda7252ff9271234921f7c508ca12a5f,0x294c37e6d04c68c80029acc1120b181ba1000000000000d0080d04df717f164a2d7121e92211e508ca1632f,0x274ac9bd2b726c21002d607e27dbb47bcb000000000000d008146dbde7c18c3815e92191226b2508ca1a335,0x200ef5eb10020301002cdc9344846a5b8f000000000000d0081d5e866cf9218f731121e122fbe508ca1f0ac,0x17819da9f4e0c409002bef7b7be289c5da000000000000d00828045ead8178435a49224923a9e508ca24c9f,0xf8423db172e1a21002cc57310799e6732000000000000d00833463d917a593bca89228124562508ca2ad1c,0x88ca737bcf2fcde001d84005fc2fa1083800000000000d00836f7415e84e5c9c71125e125396508ca2ca3f])] Kq)
theorem n4QI:SingleCovered ⟨14,7,3,0,1,0⟩ 0 1834994 2280000:=(v0.join v1)
private theorem v2:SingleCovered ⟨14,7,3,0,1,0⟩ 1 1834994 2065885:=
 Unext 1889820 [(s25,[0xeb5fa6441483401c33d4a0ae79a538f103761ccc4b9884b136bd9d6af746c5614010f45571a551eaf11b0ba2db68acf0b9c591b,0xe4aa002b97bb541afceff5e5201a06c5035cda5afe7775edd83d9d6af746c56140ac2090faacff3c95c30ba2dbf4acf0b9c785b,0xddb5937ea1e6cc19c4ea22ee4fd4dc560342ab94af8eb020a2bd9d6af746c56141472a961f28d7e279730ba2dc808cf0b9c979b,0xd676cf780b4dc4188ac6e37451529099032764eef11b7f18babd9d6af746c56141e256d1a83085341e1b0ba2dd0c8cf0b9cb6db,0xcedb5b13dc2ac0174cdba3e8a7c28e19030ac156e15afb488e3d9d6af746c561427d60d6ccac5dda01c30ba2dd986cf0b9cd61b])] Kq (
 Unext 1969820 [(s25,[0xc6cdf26e55380416094cc191284f9ba102ec70bddb9b2d36f43d9d6af746c56143186adbf128367fe5730ba2de244cf0b9cf55b,0xbe32bd96ea579014bdae0bf77909d5b102cc0a514735fe581bbd9d6af746c56143b397177a2fe3d18a1b0ba2deb04cf0b9d149b,0xb4ddd84bb4ce9013660ddf62417347a902a8e8d3efd5dc6a97bd9d6af746c561444ea11c9eabbc776dcb0ba2df3c2cf0b9d33db,0xaa96f3ae679e2c11fd7c109c0c7d64960282384a181cadc9743d9d6af746c56144e9ab21c327951d51730ba2dfc80cf0b9d531b,0x9f0c9156d53d2c107cd39651793808890256c5e6ec8c318fe43d9d6af746c5614584d75d4c2f426ef61b0ba2e0540cf0b9d725b,0x91b7f3b2a6ec480ed8189f3d55ff36310224966846382e3019bd9d6af746c561461fe16270ab1b14d9cb0ba2e0dfecf0b9d919b,0x81d0ed7d0926280cfdbaa39284d2104001e8b832c7a9f9095fbd9d6af746c56146bb0d9df9b2c8667e730ba2e16becf0b9db0db,0x6deb6a9e54055c0acd7d7197389eac3f019dd0a0722d4150a93d9d6af746c561475617a31e2ea10c621b0ba2e1f7ccf0b9dd01b,0x5371d0cbe9c0b0080d0d5c31a40ed226013a24f3f09d2fc32f3d9d6af746c56147f121a842aa79b245cb0ba2e283acf0b9def5b,0x3cc76a00d3856005c1499c017bfe2c9900e4d09e213a6e8acdbd9d6af746c561488c4de3cbb22703ea6b0ba2e30facf0b9e0e9b])] Kq (
 Unext 2049820 [(s25,[0x387611b633bdfc053ead743580c37ffb00d48f51bcff0773e03d9d6af746c561492757e8f02dffa9ce230ba2e39b8cf0b9e2ddb,0x343512216e2a6404c18675148decd35900c48b8f8cea08f5a7bd9d6af746c56149c284247935acfb72c30ba2e4278cf0b9e4d1b,0x30008044c2e65c0449648375dd112f1800b4b6979974541fbbbd9d6af746c5614a5d8e299db185a156730ba2e4b36cf0b9e6c5b,0x14f1c046cb92b74cd0131f9da4474920cd5000000000001714af83035b27b20c25cd30ba2e53f4cf0b9e8b9b,0x13efaf3c149ffa66f0142012582fa68b52f000000000000c14b925e0f689ba420fd230ba2e5cb4cf0b9eaadb,0x13a369035165d8105015204cdd1dfbefce6800000000000c14c2c30f3f70751b3af2b0ba2e6572cf0b9eca1b,0x1337cccbf91084882016207648be2cb648d000000000000c14cc636797fb13df9afb30ba2e6e30cf0b9ee95b,0x12ad1a35d58ea568001720d9850ddfdf24f000000000000c14d6091c7cafdc1b025230ba2e76f0cf0b9f089b,0x1202eeb6d912a5b550182100beb2062dba4800000000000c14dfafc9a184fe87805ab0ba2e7faecf0b9f27db,0x11399d75e60a32ab201921553dd7ab6b7de800000000000c14e95bd365da2095c22630ba2e886ecf0b9f471b])] Kq (
 Ucheck [(s24,[0x1d1d0feae41e711d002ad374af70c09d92000000000000c007ced85f379ca03ee31929b92002e508c9f49fc,0x1cd867c0b04b4a68002adf69cb91b24a89000000000000c007cf427db4687a8ab8f929b920090508c9f4d91,0x1c45bc00984aeab2002a87eb157dc37a7c000000000000c007cfbde9a07599d3f9d129d120148508c9f51b2,0x1c0c6afd29c11e6b002add195fdaa94ddc800000000000c007d05aa2fd235173fe7929c1201aa508c9f5703,0x1b67304d31cafcef002aae984888f00a6a000000000000c007d1165ad29da754076129d120286508c9f5d54,0x1ae83d272635e6ae002aebeb021b80ed2d000000000000c007d201cfd004c9328b2129c920348508c9f6514,0x1a1bdeb83ef8818d002ae7cdd42313fc97800000000000c007d313b6a1f5a0da6da129d12045c508c9f6e7c,0x19394a9f11f2261d002aea4151341f4375000000000000c007d44edda10160ffa60929d920596508c9f791d,0x18061395a9796650002aae5b175410ebf7800000000000c007d5ca24eb54bd9999d129f12073a508c9f85dc])] Kq)))
private theorem v3:SingleCovered ⟨14,7,3,0,1,0⟩ 1 2065885 2280000:=
 Unext 2124857 [(s24,[0x16dfac8a3dce1d49002ae06a73d25aa122000000000000c007d7893f2fe4c9b0a5b929f1208d6508c9f94e8,0x15697f68346f3e7e002ad62cb5ba5b51c5000000000000c007d98ad6bbfd85ecb1d12a0120ade508c9fa61f,0x1333c32e3dc30732002936269ddc35fbbb800000000000c007db92a807fa216fe3192a7120e06508c9fb77c,0x11dd166fa5ce62be0029de60442b6fdd0e000000000000c007dde8ea3fe32c4325d12a5920fe6508c9fcb99,0x1056fcaf4e096a2b002ad45a672db4b6f0000000000000c007e0985777e2be1054c92a31211e8508c9fe2b7,0xe550bec578c7665002ae8ee35bbd5ab1a000000000000c007e383d4d9bd530f6b612a41214c6508c9ffb09,0xc21bda2c82c0121002ad1c0ba4b6364b9800000000000c007e6771d8447343bfea12a59217c2508ca014fc,0x9f3d2b5255cd653002af0bbe7a706bd13000000000000c007e98df0ead6c1004a492a6921ac6508ca02f61,0x5681f2a5eba711b8002a79de12016cda9c000000000001c007ed8b52d45e26416a5920a1200ea508ca0531c,0x4c8bce0dd6bcda9002a5b9cb37a37abab800000000000c007f0b1294dde84ea86112ab92223e508ca06c38])] Kq (
 Ucheck [(s24,[0x49cdefba2d1eb93600298f919d9219c3f4000000000001c007f5812ccee408481fb9211920974508ca095e0,0x4416f379274e3cce002a8708f62e40f2d7800000000001c007fa842cb4cf910014e120f920d86508ca0c29c,0x386e7996b5122af900278ffc8e8cd5549d800000000001c007ffbe9d4fa8afd9628921d9214de508ca0ef54,0x2addeb735f9f76190022b8f20cfbf5fed7800000000001c0080580d4d1ed751a3849232121df6508ca12070,0x1a327e83eeda796c0019780dafbe5b032f800000000001c0080baffd47d674a5beb1257122ab4508ca1552a,0x27d5501c19750507002bc6d3aa3506d863000000000000d0081213538376e1391b51218122428508ca18cac,0x7c712b9e2a62436000a4568490f2abec1800000000000d0081b3d761b74dd763f9929612454a508ca1dad9,0x19796d95b236df88002af3e43772186497000000000000d00824d682df20b3c92a2122212370a508ca22ee5,0x1182a57540cfa207002aaa69fe96ec43c9800000000000d0082fb342a082ca0e04692279241e2508ca28c6c,0xad887e4594908f60025718fe259433d50800000000000d0083723c8015964be180123e124d10508ca2ca3f])] Kq)
theorem n4QJ:SingleCovered ⟨14,7,3,0,1,0⟩ 1 1834994 2280000:=(v2.join v3)
theorem n4QY:SingleCovered ⟨16,7,3,0,0,0⟩ 0 2097136 2380000:=
 Unext 2189080 [(s26,[0x542ea4a41450000ad2b71f06b03fae00013cebd53c88ad8ec20bfcacb42580085f20f24fb8e704001130b12333852b5a0615f,0x86302143bd1d88228e930b1236a252b5a0809f,0x866deffd99d0b0f789930b123a0e52b5a09fdf,0x86aba8bd58eac4b310130b123d7852b5a0bf1f,0x86e993d2091d5b2824130b1240e452b5a0de5f,0x872768d90eb46fe1c3930b12444e52b5a0fd9f,0x87657042979fb65c67130b1247ba52b5a11cdf,0x87a3618ae6c2e7387a130b124b2452b5a13c1f,0x87e1854340d0d4ee8a930b124e9052b5a15b5f,0x87f8cd38e18e46e967130b124fd852b5a16717])] Kq (
 Unext 2200582 [(s27,[0x87fb8d31fad4c28c099305124ede52b5a168f4,0x87fffbfab50d4eef789305124f1c52b5a16b2c,0x88046ac9fc5b5edfc41305124f5a52b5a16d63,0x881049949578441da1130592501a52b5a1735b,0x8829604dc8a702b60713069251ac52b5a17fee,0x885189860245fc9d7f13069253de52b5a19405])] Kq (
 Ucheck [(s27,[0x88994b72934c53833a130912584a52b5a1b7f7,0x88f5d7bc731dac7430130c925e0652b5a1e60d,0x89740461d803d3d5ee930d92651c52b5a224fd,0x89f6a5d571fcd142ca130d926c3452b5a265d0,0x8a65e5d8b264e5e03c930592709c52b5a29ce8,0x8aca327ea2d8461ac312d9126d0052b5a2cef2,0x8b771ef725ea8a7eaa127a92632652b5a327b9,0x8bbf88c1b32a329ebb12f4927fd652b5a34871,0x8d07160631ca2db0429283927a7e52b5a3f1d3,0x8def33ef8145282dd91296928ace52b5a450df])] Kq))
end Aster71.Step14
end
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Peak7114Low
open Aster71.Step14 Aster71.Swell

theorem mixedPlan9{v:ℕ}(hv:v≤7):
  MixedCovered ⟨9,7,3,0,0,0⟩ v (altStart 9 7) (altEnd 9 7):=by
 interval_cases v
 · exact n2J8
 · exact n2J9
 · exact n2Ka
 · exact n2Kb
 · exact n2Kc
 · exact n2Kd
 · exact n2Ke
 · exact n2Kf
theorem n2Ki{v:ℕ}(hv:v≤7):
  MixedCovered ⟨10,7,3,0,0,0⟩ v (altStart 10 7) (altEnd 10 7):=by
 interval_cases v
 · exact n2I6
 · exact n2I7
 · exact n2I8
 · exact n2I9
 · exact n2Ja
 · exact n2Jb
 · exact n2Jc
 · exact n2Jd
theorem n2Kj{v:ℕ}(hv:v≤7):
  MixedCovered ⟨11,7,3,0,0,0⟩ v (altStart 11 7) (altEnd 11 7):=by
 interval_cases v
 · exact n2Je
 · exact n2Jf
 · exact n2Jg
 · exact n2Jh
 · exact n2Ji
 · exact n2Jj
 · exact n2Jk
 · exact n2Jl
theorem n2Kk{v:ℕ}(hv:v≤7):
  MixedCovered ⟨12,7,3,0,0,0⟩ v (altStart 12 7) (altEnd 12 7):=by
 interval_cases v
 · exact n2Jm
 · exact n2Jn
 · exact n2Jo
 · exact n2Jp
 · exact n2Jq
 · exact n2Jr
 · exact n2Js
 · exact n2Jt
theorem n2Kl{v:ℕ}(hv:v≤7):
  MixedCovered ⟨13,7,3,0,0,0⟩ v (altStart 13 7) (altEnd 13 7):=by
 interval_cases v
 · exact n2Ju
 · exact n2Jv
 · exact n2Jw
 · exact n2Jx
 · exact n2Jy
 · exact n2Jz
 · exact n2JA
 · exact n2JB
theorem n2Km{v:ℕ}(hv:v≤7):
  MixedCovered ⟨14,7,3,0,0,0⟩ v (altStart 14 7) (altEnd 14 7):=by
 interval_cases v
 · exact n2JC
 · exact n2JD
 · exact n2JE
 · exact n2JF
 · exact n2JG
 · exact n2JH
 · exact n2JI
 · exact n2JJ
theorem n2Kn{v:ℕ}(hv:v≤7):
  MixedCovered ⟨15,7,3,0,0,0⟩ v (altStart 15 7) (altEnd 15 7):=by
 interval_cases v
 · exact n2JK
 · exact n2JL
 · exact n2JM
 · exact n2JN
 · exact n2JO
 · exact n2JP
 · exact n2JQ
 · exact n2JR
theorem n2Ko{v:ℕ}(hv:v≤7):
  MixedCovered ⟨16,7,3,0,0,0⟩ v (altStart 16 7) (altEnd 16 7):=by
 interval_cases v
 · exact n2JS
 · exact n2JT
 · exact n2JU
 · exact n2JV
 · exact n2JW
 · exact n2JX
 · exact n2JY
 · exact n2JZ
theorem n2Kp{v:ℕ}(hv:v≤7):
  MixedCovered ⟨17,7,3,0,0,0⟩ v (altStart 17 7) (altEnd 17 7):=by
 interval_cases v
 · exact n2J0
 · exact n2J1
 · exact n2J2
 · exact n2J3
 · exact n2J4
 · exact n2J5
 · exact n2J6
 · exact n2J7
theorem mixedPlan{b v:ℕ}(hl:9≤b)(hr:b≤17)(hv:v≤7):
  MixedCovered ⟨b,7,3,0,0,0⟩ v (altStart b 7) (altEnd b 7):=by
 interval_cases b
 · exact mixedPlan9 hv
 · exact n2Ki hv
 · exact n2Kj hv
 · exact n2Kk hv
 · exact n2Kl hv
 · exact n2Km hv
 · exact n2Kn hv
 · exact n2Ko hv
 · exact n2Kp hv
end Peak7114Low

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}

open Peak7114Low
theorem JetTrace.mixedSeven(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (he:Raw.index H=7)(h₁:9≤H.totalDegree)(h₂:H.totalDegree≤17)
  (ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hl:altStart H.totalDegree (Raw.index H)≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)):False:=by
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤7:=by have:=(slope_range H).2;omega
 have hc:MixedCovered (data14 H 3 0 0 0) v (altStart H.totalDegree (Raw.index H))
   (altEnd H.totalDegree (Raw.index H)):=by
  change MixedCovered ⟨H.totalDegree,Raw.index H,3,0,0,0⟩ v _ _
  rw[he]
  exact Peak7114Low.mixedPlan h₁ h₂ hv
 obtain⟨s₀,x₀,hl',hr',h₀⟩:=hc _ hl hr
 exact τ.mixedWindow g hh hd ⟨he,h₁,h₂⟩ ht hmix hdg h₀ hl' hr'
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def n0aH(b u:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ PlainSingleReady14 b u g (altStart b u) (altEnd b u)

theorem n4Tt:n0aH 14 7:=by
 intro g hg hn
 interval_cases g
 · exact .spare rfl Dp Dp n4QI
 · exact .spare rfl Dp Dp n4QJ
 · exact .spare rfl Dp Dp n4QK
 · exact .spare rfl Dp Dp n4QL
 · exact .spare rfl Dp Dp n4QM
 · exact .spare rfl Dp Dp n4QN
 · exact .spare rfl Dp Dp n4QO
 · exact .spare rfl Dp Dp n4QP

theorem n4Tu:n0aH 15 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4QQ
 · exact .fixed n4QR
 · exact .fixed n4QS
 · exact .fixed n4QT
 · exact .fixed n4QU
 · exact .fixed n4QV
 · exact .fixed n4QW
 · exact .fixed n4QX

theorem n4Tv:n0aH 16 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4QY
 · exact .fixed n4QZ
 · exact .fixed n4Q0
 · exact .fixed n4Q1
 · exact .fixed n4Q2
 · exact .fixed n4Q3
 · exact .fixed n4Q4
 · exact .fixed n4Q5

theorem n4Tw:n0aH 17 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n4Q6
 · exact .fixed n4Q7
 · exact .fixed n4Q8
 · exact .fixed n4Q9
 · exact .fixed n4Ra
 · exact .fixed n4Rb
 · exact .fixed n4Rc
 · exact .fixed n4Rd

theorem singlePlan_seven{b:ℕ}(hl:14≤b)(hr:b≤17):n0aH b 7:=by
 interval_cases b
 · exact n4Tt
 · exact n4Tu
 · exact n4Tv
 · exact n4Tw
end Peak7114Low

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}

open Peak7114Low
theorem n4Tx(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:9≤H.totalDegree)(ht:H.totalDegree≤13)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  Dp Dp he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hh.raised.not_ge
 rw[hu]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSeven14 hb ht))

theorem JetTraceCore.singleSeven(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (he:Raw.index H=7)(h₁:9≤H.totalDegree)(h₂:H.totalDegree≤17)
  (ht:Clipped.endWeight H≤1)(hnomix:pderiv 2 (pderiv 3 (toE H))=0)
  (hl:altStart H.totalDegree (Raw.index H)≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)):False:=by
 by_cases hmin:H.totalDegree≤13
 · exact n4Tx g hh he h₁ hmin ht hnomix
 have h₃:14≤H.totalDegree:=by omega
 have hgate:=priceGate14 (Or.inr (Or.inr ⟨he,h₁,h₂⟩))
 have top:Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans ht
 have w₆:Banner.width (toE H)≤6:=noMixed14 (hh.full.index.trans he) top hnomix
 have card:n0aH H.totalDegree (Raw.index H):=by
  rw[he]
  exact singlePlan_seven h₃ h₂
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤Raw.index H:=by have:=(slope_range H).2;omega
 exact τ.n4Oj g hh hd hgate (Or.inr ⟨he,h₃,h₂⟩) ht (fun _=>hnomix)
  ⟨Plane.partial_width hh.full.derivative,w₆⟩ hdg hl hr (card v hv (fun h=>h))
end Aster71.Swell
end
end
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
private theorem mid_priceSeventeen:
  569750000000000*firstCost 16 4+mid_discard 17 6 ≤
   (mid_cost (income 17 6):ℚ):=by decide+kernel

theorem jet_interior{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:JetTrace embedK f D S)(g:JetInlet embedK f R extK)
  (hh:MidPrimeCase f (sitesK f) R H)(hd:980<D.natDegree)(hd':D.natDegree≤1054)
  (hp:Pending H.totalDegree (Raw.index H) D.natDegree)
  (hl:altStart H.totalDegree (Raw.index H)≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)):RemainingJet f H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 have hs:¬excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree):=
  fun h=>h
 have hcases:=hp.2.2
 have hu:Raw.index H≤7:=by clear * - hcases;omega
 have hgate:=priceGate14 hcases
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤Raw.index H:=by have:=(slope_range H).2;omega
 have hdegree:=pairDegree14 H
 have hmax:=pairHigh14 hu
 have ht:3*Clipped.endWeight H≤Raw.index H:=by
  have he:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[Clipped.tag_eq]
   rw[Contact.ord_eq] at hx'
   omega
  omega
 by_cases h:Clipped.endWeight H=2
 · have hmin:2≤Bevel.topPair H:=by
    change 2≤DoubleCut.topPair H
    refine h.ge.trans ?_
    refine Finset.sup_le fun x hx=> ?_
    have hx':Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
     Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw[Clipped.tag_eq]
    rw[DoubleCut.tag_eq] at hx'
    omega
   rcases hcases with ⟨he,_⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
   · omega
   · have card:n0aI H.totalDegree (Raw.index H) (Bevel.topPair H) 2:=by
      rw[he]
      exact sixPlan_quad6 h₁ h₂ hmin hmax hdegree
     exact⟨h₂,hu,h,(τ.toCore (by omega)).n4Ok g hh hd hgate hu h hdg hl hr (card v hv hs)⟩
   have card:n0aK H.totalDegree (Raw.index H) (Bevel.topPair H) 2:=by
    rw[he]
    exact witnessPlan_quad7 h₁ h₂ hmin hmax hdegree
   exact⟨h₂,hu,h,τ.n4Ol g hh hd hgate hu h hdg hl hr (card v hv hs)⟩
 have hlin:Clipped.endWeight H≤1:=by omega
 have hw:Banner.width P≤Raw.index H:=(Banner.width_bound P).trans hh.full.index.le
 rcases hcases with ⟨he,hb'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
 · exfalso
   have low:5≤Banner.width P:=Plane.mixed_width (hh.mixed he)
   have card:n0ax H.totalDegree (Raw.index H):=by rw[he,hb'];exact n2y6
   exact τ.routePlain14 g hh hd hgate (Or.inl ⟨he,hb'⟩) hlin
    ⟨(show 3≤5 by decide).trans low,hw.trans (he.le.trans (by decide:5≤6))⟩ hdg hl hr (card v hv hs)
 · exfalso
   have hmix:pderiv 2 (pderiv 3 P)≠0:=by
    intro ho
    obtain⟨table⟩:=g.table
    have hte:Clipped.endWeight P≤1:=by unfold P;rw[Clipped.base_top];exact hlin
    by_cases hb:H.totalDegree≤16
    · exact hh.close_sixteen table he h₁ hb hte ho
    have h17:H.totalDegree=17:=by omega
    have hf:=hh.full.mid_graph_countC_five table hh.short
     (show Raw.index H=4+2 from he) (show 16≤17 by decide)
     Dp Dp hte ho (by omega) Dp
     (show firstCost 16 4≤firstCost 16 4 from le_rfl)
    apply hh.raised.not_ge
    rw[h17,he] at hf ⊢
    exact(Nat.cast_le (α:=ℚ)).mp (hf.trans mid_priceSeventeen)
   have hmin:=(mixedIndex14 hmix).2
   change 2≤Bevel.topPair (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) at hmin
   rw[SlopeTrim.base_pair] at hmin
   have card:n0aw H.totalDegree (Raw.index H) (Bevel.topPair H) 1:=by
    rw[he]
    exact n2y4 h₁ h₂ hmin hmax hdegree
   exact τ.routeLin14 g hh hd hgate he hlin hmix hdg hl hr (card v hv hs)
 exfalso
 by_cases mix:pderiv 2 (pderiv 3 P)=0
 · exact(τ.toCore (by omega)).singleSeven g hh hd he h₁ h₂ hlin mix hl hr
 exact τ.mixedSeven g hh hd he h₁ h₂ hlin mix hl hr
end Peak7114Low
end

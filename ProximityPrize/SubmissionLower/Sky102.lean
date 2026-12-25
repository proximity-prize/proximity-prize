-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky101

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisBook1080 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book1080 : Book :=
  ⟨973, fun i => ⟨
    entry 5 0x84210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6314a5294a5294a5294a5294a5294a5294a5294a5294a5294aa5294a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a5294a5294a1084210842108421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a42118c6318c6318c5ad6b5ad6b5ad6b5ad4a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a1084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a52108420c6318c63739ce735ad6b5ac6318c62d6b5ad6b5a94a5294a5294a529294a5294a5294a5294210842108421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5290842108421084210842108421084210842108421084210842108421084210842108421090841ef7b9ce735ad6b18c6316b5ad6b5294a529494a5294a528421084210839ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a521084210842108421084 i,
    entry 3 0x5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c92492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    entry 5 0x15ad6b5ad6b5ad6b5ad4210842108421084210d6b5ad6b5ad6b5ad6b5a84210842108421084210d6b5ad6b5ad6b5ad6b5ad6a1084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b50842108421084210842108435ad6b5ad6b5ad6b5a8421084210842108435ad6b5ad6b5ad6b5ad4210842108421084210d6b5ad6b5ad6b5ad6b5a8421084210842108421ad6b5ad6b5ad6b5ad6b5ad6a108421084210842108421086b5ad6b5ad6b5ad6b5ad6b5ad6a108421084210842108421084210842108421084210842108421084210842108421084210842108421086b5ad6b5ad6b5ad6b5a84210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad4210842108421084210842108435ad6b5ad6b5ad6b5ad6b5ad6b5ad42108421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5a842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421ad6b5ad6b5ad6b5ad6b5ad6b5a8421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5a842108421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a10842108421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a84210842108421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad42108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 i,
    entry 14 0x2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af800500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af800500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af800500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8 i,
    entry 8 0x1512100e0c0a0908070605040302011512100e0c0a090807060504030201181512100e0c0a090807060504030201181512100e0c0a090807060504030201201c181512100e0c0a090807060504030201201c181512100e0c0a09080706050403020125201c181512100e0c0a09080706050403020125201c181512100e0c0a090807060504030201181512100e0c0a09080604030201181512100e0c0a090806040302011c181512100e0c0a090705040302011c181512100e0c0a09070504030201201c181512100e0c0b08060504030201201c181512100e0c0907050403020125201c181512100e0c0a09080706050403020125201c181512100e0c0a090807060504030201322b25201c181512100e0c0a090807060504030201322b25201c181512100e0c0a090807060504030201b838019f33011815100e0b0805030201201c181512100e0c09060403020125201c181512100e0c090705040302012b25201c1815100e0b080604030201322b25201c1815100e0b0806040302013a322b25201c181512100e0c0a09070605040302013a322b25201c181512100e0c0a0908060504030201433a322b25201c181512100e0c0a090807060504030201433a322b25201c181512100e0c0a0908070605040302014d433a322b25201c181512100e0c0a0908070605040302014d433a322b25201c181512100e0c0a0908070605040302015f2f01b680532b01af8a6d584227011912080301211b0f07030127180d0703012d1e110b07040201503c2c2119130e0b0805030201503c2c2119130e0b080604030201594d433a322b25201c181512100e0c090705030201594d433a322b25201c181512100e0c0906040201897767594d433a322b25201c181512100e0c090705030201897767594d433a322b25201c181512100e0c0907050302019e897767594d433a322b25201c181512100e0c090806040302019e897767594d433a322b25201c181512100e0c090806040302019e897767594d433a322b25201c181512100e0c0a09070605040302019e897767594d433a322b25201c181512100e0c0a09070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302011906011e060127190601331205014b230d040150411d0b04015c4927180b040199562f1b0f080301ab733d27180d070301ab6e482d1e140d080402019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c1815100e0c0a0908070605040302019e897767594d433a322b25201f150601 i,
    entry 11 0x7d00280440780d0160240400700c01402003004007e801402203c0680b0120200380600a01001802003f400b81402203c0680b0120200380600a01001802003f400b81402203c0680b0120200380600a01001802003f400f81b02e0500880f01a02c0480800e0180280400600800fd003e06c0b81402203c0680b0120200380600a01001802003f401201f03605c0a01101e0340580901001c0300500800c01001fa00900f81b02e0500880f01a02c0480800e0180280400600800fd002e0500880f01a02c0480800e01401802003f400b81402203c0680b0120200380500600800fd003605c0a01101e0340580901001802003004007e801b02e0500880f01a02c0480800c01001802003f400f81b02e0500880f01a02c0500700a01001802003f400f81b02e0500880f01a02c0400600800c01001fa00900f81b02e0500880f01a02c0480800e0180280400600800fd004807c0d8170280440780d0160240400700c01402003004007e80310540900f81b02e0500880f01a02c0480800e0180280400600800fd00620a81201f03605c0a01101e0340580901001c0300500800c01001fa02dc1bfd013c0cbe801702803c0680a00e01001001fa007c0d8170280440780d01602002803004007e802403e06c0b81402203c0680b01001802003004007e802a04807c0d81702803c0680a00e01401802003f401882a04807c0d81702803c0680a00e01401802003f401c8310540900f81b02e0500880f01a02c0480800c01402003004007e80390620a81201f03605c0a01101e0340580901001c0280400600800fd00840e41882a04807c0d8170280440780d0160240400700c01402003004007e80420720c41502403e06c0b81402203c0680b0120200380600a01001802003f40260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f40260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f402f02efa02d43f852055f40570890d815c20826fa006008807005f401001a01c018017d004c05c06006005f401601d02002803003003f402783b0560800c01201a02803804004007e804f0760ac100180240340500700a00c01001fa0160260420720c41502403e06c0b81402203c0680b01001802002003f402c04c0840e41882a04807c0d8170280440780d01602002803003f40440760cc160260420720c41502403e06c0b81402203c0680b01001802002003f40440760cc160260420720c41502403e06c0b81402203c0680b01001802002003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160200380500600800fd013a2203b0660b0130210390620a81201f03605c0a01101e0340580800e01401802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e809d1101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd0030017e801d00bf401301800bf4019011009f402502201800fe804f08007005003fa016c2402602e02801fd01301541701a01c01c017d01541c81e02602e03003002fa02a8368470580740980c00e00c00fd013a2203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa0274440760cc160260420720c41502403e06c0b81401e0340580901001c0300500800c01001fa0274440760cc160260420720c41502403e0780a005 i,
    entry 35 0x5ba4636008b3b6e8b0f7fdded3dd009788eb62d06ae26527e80b6b9700e89d6c7cf1e12ae1cd941543bfce4aa568bd42536db6b0fa61ff733f4ac9020be863916e76dd231b00443e8d208798ae76d4e358025e5a8aef44b318cbf8ef5c6f7fcc2b63e78f09570e6ca0aa1dfe72552b45ea129b6db587d30ffb99fa5648105f431c8b73b6e918d8020557517e3bee084e46b183715ec9362398979b619192d0256b6e54b4eb0b2a65a998f538aa84992659da6524b3cc86e4870d07d59051bec241f9b7746b3d575560b6e918d801fbd2b3fa3ac31bae66903d66e2c54361181723e5c17abed99df45474c7172a65a998f538aa84992659da6524b3cc86e4870d07d59051bec241f9b7746b3d575560b6e918d802123dbef1bd57c65aa6e97836c0cd032e1e970237defac25baa30550df9a08a43d39555349decb2a5d84768544df21a248532a030d01741fd01f0dccba13bdf207bc73fe75e0ce07b1e7a5ba4636008233109ccf0f4b51f9b209990d3245df57b5b179104cac69b59194c347ae7281cfa1844cefd66bc97611da150ce1975fa0c01f2b43f9e3d2807b7b63dd0ef743c921cff9d783381ec79e96e918d801f9a586d638a7645e1682bd53b8bd2e9f8216825f531a941f5cad4fa81a31e9a0adc91d2ab5a35c2126da5f34096f396e7d6dff104f36248961d7d125ca391e93c286e810ff9cd58cfe3119c2817beb748c6c00f94c001f5bedc7d873358306245c7720476afeb19d4542873490a6ef456944b5244bf692231c381039293c01f8c5beea3d48c964a76ed83a24e6b53e0a1bf143b3b361976bf8689bd6a80ca04287bdba4636008ac2d3d0500294db7de3a8e8a1b608ac36d658cdb8c6beb07b28d7214a7752d762f885540b428969b106865d30451f5ba29c7060c42f1d83d36e918d80222bbde023f138935a78ea3a286d822b0db596336e31afac1eca35c3392e3ab5d8be215502d0a25a6c41a1974c1147d6e8a71c18310bc760f4dba46360088d02d9e4f46852525c4635c5733b95bfa65e4b59868b2531e84d582f3bcdaa421857f4dfbfa954961c43ba90d6f42d0a08e6edde3f0d4e1707a5c2ce56dd231b004364e15297865dd432dece78a859dcadfd32e744fe2659298f426abd738aa150eb6902a6fdfd4aa4b0e21dd486b7a1685047376ef1f86a70b83d2e1672b6e918d8020a62f34ebbd2604d66b26ea568c6f6b10696b9bcb46a9aff8e1b50c084a289e98d82f12e07a0fea0ab1faaa3f749cb1a7b28e600ceed0d7f21ceb6507037f6c58b36e918d8020303148ebaf3a52d469992b58ac401af2e96b9bcb46a9ab0024b507a47f70996fa5cc50c3899519fba4e58d3d947300677686bf90e75b28381bfb62c59b748c6c00fc646dbd1c469e03833fc634465d7471d70adadbb56136267ab5a46094f61446bb065883582c044f90832bf9e813719d369b9622869dcb093ccd05f05498da285de301e4eb165cd518254b2e017c2dba4636007c6f9a410df0715a8199f83059ae0b94e2b558579fe898b4150791e91260b2196391ad406c566547c30eee3cf409b8ce9b01722a23491188506643ea7dcc6d142ef180f2758b2e6a8c12a59700be16dd231b00439ee678678ff3387ed7dc145a58472f840acdc77ca251030dad89631146510e5d2de920738d7273e66028bc784b04670d4ece69e99e54fb37325cb0bd661e0916a8bd70d1a316d578b1d2bfb042ee54925d5bca25379b55ba463600856b26bcaeeae1da25a9b37f232fde412f958703425c9fae2511127e4a97b212dad4ad3fafa97267a7ff39c8ec3ab1111a2404da732e2e120e62fbd2c10c076d974173f616d22cdc60718566f06838a65546af93f89be67b748c6c00e93e302688bd09fd55ba463600649719d8440c02fb4add231b0042115df8878aeead30d7b54e38181e3c0232d5cc0d485252e9eaa97c5428bd14365e36a16392834b748c6c010f3403b41f6007e6638908722d68dba4a62ce7b90abd72de031c2c7c667b95400ed6a298accf5090cc475f6a079603733ee3ada0c7a09af092dd231b0040d3d0582743405a22d5a484e3d839855a22e1de8e0f5ab6549e8a64fc31c941308eeca63fe7b0342e3e6d107e95f876cf5acd0499dc5ae6a439ae592bc6f9d86efadd231b003e9069a2b6fe0aa232c9c214b8975b4afaa2a4351a634bda81c6a8898a542901634a799e6d54a14346d5e1ac63220db1cbfed76c01724071a22c95ffc496e918d8022ccc513f3e44e09986f16b0ad6c7e8afea97164ad47a9b1032b24bda81c6a8898a542900e617089e6d54a14346d5e1ac63220db1cbfed76c01724071a22c95ffc496e918d8021a4f856f3c3f2a43d6bb9e5126c0319638d5a89ffc1a7bc4e54547402c6e28460da030edb5f45b1bbe4e7c4346132528640c64634bf8be1411676d24d02bee55d8a55de0e2e899c2473d931079abc2620f35784ad366fbadd231b0042ac680447757631bad565ab6197c9f4b162ae11e35c4ea878e5e8d04fbcdd060c46601db6be8b636e07b9ba6751c3f50c55cdcc197e3494cb2ede6b32c57dcabb14abbc1c5d1331836502613846424c2708c8495a6cdf75ba46360083623b28eea92e6f05a4fd62f9aefd02643540a9dd8e97f086af117becdd61f757064b3aaaef7a86a57d0f1cc92406889811164072e2a5324e587a58c84acf7768b132722f572542cbc68487c4a5388ee244f811bf036f2236e9461c45ab46c5add231b00411e64e8974369bf56d081a94c974582244a99c984524b3481e748a700bd58f91ababa1d065008a352be878e6337d4170bdfaeb3516c8cac3c2c2754960567bbb458991db04f12a165e34243e2529c475a874788df81b7911b1af1ab22d5a362d6e918d801f9825cc938789f33c651d2b958b594ff1e1448c6e2b246801a7b420d8ef847a2fa1c1cdd57eb761a3a5b8572fd5409c85bdd443a8b0a3f7ef1546b2b4a25a7847264946c2dc48e7cf99f914d2c09421984e298420121594840242ae105e1ab6020419347f6e918d801f5358aad37f937a29643599390b3ecbb0494179330ca40e34b6d41650b43c78f810d40daafbd6b19e0b646c2f33bc4405aac5cde4ae6cf9f5150480e16253607a8c486c8f5f48ce3469a911d4c273213f0a8da41ef00fb083de01f610599c03620419347f6e918d800ef62cac18ed6c1967b748c6c00e6be54a99432d64071a0faa8d31b197311f6e918d801bba8773a2bc9e063c4504a81386f73dd3e8a75670b40c42b17b7b748c6c00f4494f6c96a1a910525d9fd5a7429c71d016e918d8021bfd7887aef2407ef4d9ead734819146420f36e625a5ba4636006a840b27ca2bbb46190ae69d361db141d6437a6c16476e918d801b270d47d26831394c4007653426b7602facc5b6f3d81712c82af2c73f99876e918d802226ecaaab67fd514657a15678092c194030fe336e809ae10fd3231a65fbe85d7bff884ab3d0abd12f9d9b1a25f3b36344a965dd6edd231b003acaf495a5e33f4ae2982d352c9012a82f99bf5cad613063dbd025b526fbccac7864eb12930ca55238d3032c46c11b9cc8d0e34d2115b8f683b748c6c00d41b2954977d708642a2c1119c4bc1c9f0087c24dc04f37692349b5cdef2831a1e0a465ca106570aa5d2b191447170d926e4f798e4c41737a892210458110930643216ed918e424cf41d083818ae2104e250f820230eb596e918d801a619b9ea2ebd8ac3f53e7455aa96b80e3ad0e098ceb1e43d817d3669eb41862b645354b7f0bbfb952494e6628461fe524db4bc2a8987d0fed9244208b0221260c8642cb793e8835db4321049b382f20230eb596e918d802155087e13b3fc67cd692fec6e2ba5830d114ac008eb252f0d08942fae2c6477d584c14d787a534184fc50bf2c87b024054cecaa249c71e05c92bbef35223ad909c2475b21384894cd9a58feeab0de1eef480283cd15b4a478a1889c8ef4f594a1d8efe9a96e918d80212d4055b3af60707968a6a54d2b96789909491e08a124fde3fc7429e79886773281a24d6620eab182d6ff7c2c37716a05427d9bb09b4bbe9f129948c0423a59d79a474b3af34891e6dd08feeab0de1ee8637663cc3ce2587886a7990ef1a06ba1d8efe9a96e918d8020a44743839b19f05866b76ca9eb62f211d5434a867323f2776a040d89f5867494c21e0d1467008179dbe0c82b6591f1a50ea1472899921e8911cb2ecb12251dff92414a406bc81d8a67d100c395081da84b6f239acac0006fc9f7e80dd5709de1b706195c366f186706bebb9fe5ba46360081f933520e5b1a58c198e1e04d2d53627c6506d44ee48f0be7a69020e2a409cfe28cc53407b5e505df2e5f24ac546a279416b9faa261cdc6ee46ae8e1fc885e60e9104fe5e662070dcde240269fa4076a12dbc8e6b2b0001bf27dfa0374cb9b5c6daf9b000d998d5441afaee7f96e918d801bb773646b1134fde5578f77c6e9b2663b85140302af9ec7ab58c37b92736e63fa7b970b581033314f576bc826efb95b248517bf1489f484df90163b5451f44e36d83b79fdff875a447eb0e9f615141c453631c36e68185466579d5b8cadb520e19237f85431da29a4c62e184118c42969ee1866de6496e918d801b96b7eacb0d890ccf5722a61529a61a75b912ae15cf9e9fdc17d3771f68a86372cd240b449c49894cfca81a26add951447cb9a0b48900c26d0ffb2ddca1f15346163b749a64475999f200e9e0e2141c3ba74ac36e681854664e57698cac8f0b419213869e31d5a545c62d88e670c417a3cf1866de6496e918d8016fdd34eca8d5e56d148b4dd494813dc22e4e6dc73ff19fc9c1bb2f5263530566032bd49f22cc4812814186522590c3703fe02a9787ac75b748e6b3418a1c4cabbc0355c2293c6a3da9d98d1e90de01a102b84a2ee0059945ccb32de8b7dd892716c589b4e2d22f6c2c597edbfb0b17a43471600607242ba59c902dd231b002dc55573951482c9c690bd1aa0d01371f0d9cb5d879933a92af465e095f720ab96124593c20230f24c3f0c044435362e47edecd5b8f3fd06af1caa89b4e384c9fafc6a3761868d3bdae8e1a2d03bfa340eb74b45db6201d8b99665bc16fbb12382d8b1369c5a45ed858b2fdb7f6162f4868e2c00c0e48574b39205ba46360053791377c8310f1c26dd231b0025fc8d4323c1ea873f6e918d801aef08e72206c2128d377ebf5136e918d801341a4469995bb655e2c51f36c56e918d8017a345e1c1a4c0e3ba2622dfe804a5954b22dd231b003f7816ef0451af2b6a5b000ad0c8db47307114c4d1f0b748c6c00b2acb7b90e507241a960aad1c8239c2bc2c416eb33708012288c5ba4636005801fc67471ccc370ca6d21e6891bfd57bc1ef140c883c032cea875c1e820dba463600603fd3d04766022d74b2dce00c920842af4204aea5be37ffb39206d2f4d3c0d6e34f69b748c6c009bd5f8008e04181a2952696ff922b5b7ed63ec34492c7458a7010d4395b7a18ca7acf830c646f2061216748dba46360033c52be525ce0057c0a7f9529a130934216228326fde3e8edf9fc7348503d0d50c0e9f18ce1aa602e09bfb6455eb0ed88a198b5ea13b00c75e257633c104a9fcb2588f36b89811e6d713023cdae260479b5c4c081250b781000c10bc1fb52d7103ec0256387b8eb5640f2e7da261dcd2173c3a69030f8723eb266b748c6c005a54afb4ca24ad762925fdca8d2163072d23c62d6cf06dae71770cab6274517806fc242bbf798005156762909cfecbac139fd9758273fb2eb04e7f65d609cfecbac139fd9758273fb2eb04e7f65d609cfecbac139fd9758273fb2eb04e7f65d609cfecbac139fd9758273fb2eb04e7f65d609cfecba9b748c6c004d56fc7588b26bab48fc8c0b5a1ca8f009633dfa28bc5e7764560af2b8d561465abf3e25d00c88c46ae35db8857674890febe85e81e2c06130261e016081312d140 i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteLater71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select1080 : ℕ → ℕ := entry 10 0x1f27c5ef7b5eb7a5d8761c1705c169da769dbe7c9f07b9ec7a9e8761d8705c1705a769da76f9e3789e0779dc769d8705c169da769dbe6f5a167de3785df775db765d7705c169da769dbe6f5a167dba739cc729c8719c570dc169da76fdbe6f5bc6ed9b665ba735cb725c76bdc4709c069da7695a36859f6759b6659364990639b16bdad6ada969da568da167d9d66d9965d9564d9163d8d6c1ae6b1aa6a1a6691a26819e6719a66196651e379de5781de771da761d8705a769dbf6f9e3799e4781de771da761d8705a769dbf6f9d6755d3745c873dc5705c169da76f9bd6859f759d4749d0721c6715c3705a769dbe6f5a167dba6e5b76d5b36bdab6a5a969da36859f6759b665ba6e1b66d1b26bdad6ada7695a167d9d66d9964d926418e6318a62186611825a1686017f5f9605795c569936458f6358b6258761583605685a166591625815e5715a5f57c5e9785d9745c9705b96c5a96859964589605795c569585597d5ed795dd755cd715bd6d5ad6959d6558d6157d5d56d5955d554f539159234745678de2781de769d8705a76fdbe6e9ce731ca721c8719c5705a76f9bd6859f64d926418e6c5af6bdad6ada7695a167d9d66d995f17a5e1765d1725c16e5a968591605795c5697d5f17a5e1765d1725c16e5a968591605795c5695454d5153d4d52d4951d454b1435053f499084210815c5615856551525414e5314a521465112c509404f9264990842057158561593d4f13a4e1364d1324c12e4b1104a92849908421244110215c57158564f53b4e5374d5334c52f4b52b4412949d2542108419044085715c5615923489204791c4691845914449104390c4290841904409003f85715c56159234851f4751b46517455134450f4350b4250741503404ff3f45715c56158e634456154be2e0b0158552889e268962405678de0761a76f9ba739c669dbd67d93639ab6959d6657b5e1705a9665815c5693d4ed374cd2f4b9104a126420561585648d1f46d1744d124390a4210415c5715856398fc3e8f83d8f43c8f03b8ec3a8e818061184611645815c56158e63ecf93dcf53ccf13bced3ace939c60180611845915c56158e1380de370da360d6350d2340ce330ca320c618060184611685815c56158e137cdd36cd935cd534cd133ccd32cc931cc518060180611685815c5615855304bf2f4bb2e4b72d4b32c4af2b4ab2a4a72946218061184611685815c5615855300be2f0ba2e0b62d0b22c0ae2b0aa2a0a62906218060184611685815c561585528ca127c9d26c9925c9524c9123c8d22c8921c64188601846116c5a1645815c5615855288a02789c2689825894248902388c2288821864188601806116c5a1645815c5615855214832047f1f47b1e4771d4731c46f1b46b1a467194631845f1745c16c5a1645815c5615484208801f87c1e8781d8741c8701b86c1a86819864188601785d1705b1685916057159e3705bd6e9a76ed93635a36657d5bd625693d4d91015c5648d224550a15c56398d733cc918457158c02e0b02a0601845715855278962408a1805a15c56154801e8741c46818061160561585514c5113c4d12c4911c4510c410fc3d0ec390dc360d8360d8350d0330c8310c02f0b82d94a5093a4c92a4891a4490a408fa3d8f63d8f63d8f63d8f63d8f63d8f63d8f63d8f63d8623b8e6378d6338c62f8b62b8a6278962195253
theorem outside1080 : Outside catalog1080 404 27 499 = true := by decide +kernel
theorem verified1080 : book1080.certified catalog1080 404 27 select1080 = true := by decide +kernel
end Iris71.Geo.Radial
end
end

/- AtlasVoteResult71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {lo hi : ℕ}
theorem Book.voting {idx : ℕ → ℕ} (v : b.Valid lo hi) (hd : 0 < d)
    (hc : b.certified C n d idx = true) (ho : Outside C n d j = true) :
    Voting C (↑n/d) lo hi := by
  intro P F H g s t Γ h N pk hl hh hs on₀ p ig light hy hx ha hk ha' hk' hn hN hn₀ quart tiny
  by_cases he : 19 ≤ planeX F+2*planeY F ∨ 6 ≤ planeY F
  · exact exterior_vote ho hd he p.xy hN hy
  have h₀ : firstColumn (planeY F) ≤ planeX F := by
    unfold firstColumn
    split
    · exact hx (by assumption)
    exact p.xy
  have ht : Site (planeX F) (planeY F) (planeA F) (planeB F) :=
    ⟨h₀,by omega,hy,by omega,ha,ha',hk,hk'⟩
  obtain ⟨i,hi,j,hj,hu,hv,hcls⟩ := Book.gather hc hd ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hu
  have hz := v i hi pk hl hh hs on₀ p ig light h₁ h₂ h₃ h₄ h₅ h₆ hn hN hn₀ quart tiny
  exact ⟨j,hj,hv.relax (by positivity) hcls (by rw [h₁,h₂]) h₃ h₅ hz (Or.inr (by rw [h₁,h₂]))⟩
theorem first_vote (v : book880.Valid 880 1236) : FirstVote := by
  unfold FirstVote
  rw [show E₁ = ((1207:ℕ):ℚ)/↑(66:ℕ) by norm_num [E₁]]
  exact Book.voting v (by decide) verified880 outside880
theorem second_vote (v : book1080.Valid 1237 5310) : SecondVote := by
  unfold SecondVote
  rw [show E₂ = ((404:ℕ):ℚ)/↑(27:ℕ) by norm_num [E₂]]
  exact Book.voting v (by decide) verified1080 outside1080
end Iris71.Geo.Radial
end
end

/- QuartzTinyLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def TinyLinear : Prop :=
  ∀ {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {H : Raw}
    {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
    {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve},
    Host c E P true z g s t Γ h I D sh cv →
    ((c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) →
    dim (planeIdeal P) = 3 → PlaneLaw P F 1 → InGraph P F H →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    0 < tinyFee (planeX F) (planeY F) →
    Γ.card ≤ (if planeY F = 2 then 14000 else 400000) * (2130706433*planeB F+30100)
end Iris71.Geo.Radial
end
end

/- AtlasRelaySeeds71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
open MvPolynomial
theorem seed_positive (p : PlaneLaw P F d) (v : InGraph P F H) (l : TwoLight P)
    (hy : 1 ≤ planeY F) : 1 ≤ planeA F ∧ 1 ≤ planeB F := by
  obtain ⟨G,u⟩ := make_law p v hy
  have hn : tangent F (jetH H) ∉ P := axis_det l v
  have h₃ : degreeOf 3 (jetH H) ≤ planeA F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (3:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.1
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.1
  have h₄ : degreeOf 4 (jetH H) ≤ planeB F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.2
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.2
  rw [tangent_apply] at hn
  constructor
  · by_contra! ha
    apply hn
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
      pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H) = 0 by omega),
      zero_mul,mul_zero,sub_zero]
    exact P.zero_mem
  by_contra! hb
  apply hn
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H) = 0 by omega),
    zero_mul,mul_zero,sub_zero]
  exact P.zero_mem
end Radial
theorem Host.vote_caps (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F) :
    planeA F ≤ 11000 ∧ planeB F ≤ 2000 := by
  have b := q.axis_bounds he hv p hy
  constructor
  · by_cases h₀ : 500 ≤ planeA F
    · have hj := q.axisJ
      rw [Entry.R,Dual.A] at hj
      have hu := p.lowerJ q.parent.prime q.parent.size hv
      norm_num [θ] at hu
      have ht : (planeA F:ℚ) ≤ 11000 := by
        linarith only [q.grades.back (p.back h₀),q.charged.degree,hj,hu,
          mul_le_mul_of_nonneg_right he b.reverse]
      exact_mod_cast ht
    omega
  have ht : (planeB F:ℚ) ≤ 2000 := by linarith only [b.seedB,b.maxI]
  exact_mod_cast ht
end Iris71.Geo
end
end

/- AtlasRelayClass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem PlaneLaw.family_vote (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F) :
    Classified (Radial.family (planeX F) (planeY F) (planeB F)) P := by
  unfold Radial.family
  split
  · rename_i hh
    rcases hh with hl|hl
    · exact p.full (.inl hl)
    exact p.full (.inr (.inl ⟨hy,hl⟩))
  rename_i hh
  split
  · rename_i hh'
    exact p.weak hy hh'.ge hb
  split
  · rename_i h₀
    exact p.front hy (.inr (.inr (.inr ⟨hx (by omega),h₀⟩)))
  exact .inl rfl
theorem Host.vote_floors (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 0 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) :
    Radial.floorG E (planeX F) (planeY F) ≤ z.G ∧
    Radial.floorH E (planeX F) (planeY F) (planeB F) ≤ z.H ∧
    Radial.floorJ E (planeX F) (planeY F) (planeA F) ≤ z.J := by
  have hG : Radial.floorG E (planeX F) (planeY F) ≤ z.G := by
    rw [q.axisG]
    exact mul_le_mul_of_nonneg_left (p.fee_le q.parent.size) he
  refine ⟨hG,?_,?_⟩
  · have hi := mul_le_mul_of_nonneg_left (p.lowerI q.parent.prime q.parent.size hv) he
    rw [← q.axisI,Entry.I] at hi
    norm_num [Dual.B] at hi
    rw [Radial.floorH,add_comm,←le_sub_iff_add_le,div_le_iff₀ (mul_pos (by norm_num) Dual.B_pos)]
    unfold Plane.a Dual.B
    linarith only [hG,hi]
  have hj := mul_le_mul_of_nonneg_left (p.lowerJ q.parent.prime q.parent.size hv) he
  rw [← q.axisJ,Entry.R] at hj
  norm_num [Dual.A] at hj
  rw [Radial.floorJ,add_comm,←le_sub_iff_add_le,div_le_iff₀ (mul_pos (by norm_num) Dual.A_pos)]
  unfold Plane.a Dual.A
  linarith only [hG,hj]
end Iris71.Geo
end
end

/- AtlasRelayPaid71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.vote_apply (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 0 ≤ E) (ht : c.Tangent) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F)
    (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F)
    {i : ℕ} (hi : i < A₀.size)
    (v : Radial.Vote (A₀.item i) E (planeX F) (planeY F) (planeA F) (planeB F) z.N) :
    Outcome c A₀ P z := by
  let f := Radial.family (planeX F) (planeY F) (planeB F)
  have u := q.refresh f
  obtain ⟨hg,hh,hj⟩ := q.vote_floors he hv p
  refine ⟨f,p.family_vote hy hx hb,.axis u.charged
    ⟨i,hi,v.cls.symm,v.G.trans hg,v.H.trans hh,v.J.trans hj,
      v.g.trans hg,v.h.trans hh,v.j.trans hj,?_⟩⟩
  split
  · exact u.plain
  rename_i hz
  obtain ⟨hf,hn⟩ := v.paid.resolve_left hz
  exact u.axis_paid p hy ht (val_nn _) rfl hf hn
theorem Host.tiny_front (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F)
    (hc : Γ.card ≤ 14000*(2130706433*planeB F+30100)) : Outcome c A₀ P z := by
  apply q.small_front
  have b := q.axis_bounds he hv p hy
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  have hn := q.number
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hc
  push_cast at ht
  norm_num [val,unit,Certificate.rat,Census.scale] at hn ⊢
  linarith only [hi,hi',hg,hg',b.one,b.seedB,b.front,ht,hn]
end Iris71.Geo
end
end

/- AtlasRelayDecision71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {lo hi : ℕ}
open Radial (Voting tinyFee TinyLinear)
theorem Host.vote_graph (q : Host c E P true z g s t Γ h I D sh cv)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (hy : 1 ≤ planeY F) (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    Outcome c A₀ P z := by
  have he : 1496/100 ≤ E := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [E₁,E₂]
  have ht : c.Tangent := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact tangent_first
    exact tangent_second
  have hd := p.degree_one q.parent.prime q.parent.size ((v.lift.fits p.free).polar p.xy hy)
    v.graph.law v.graph.live
  subst d
  have h₂ : TwoLight P := q.parent.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v h₂ hy
  obtain ⟨ha',hb'⟩ := q.vote_caps he hv p hy
  have nt := tn q hc hv p v ha hb ha' hb'
  by_cases hx : planeY F ≤ 2 → 4 ≤ planeX F
  · have hq (hx' : planeX F = 4) (hy' : planeY F = 1) (hb₀ : planeB F ≤ 30) :
        Γ.card ≤ 300000*(2130706433*planeB F+30100) :=
      Slope.quartic rv vq q.packet q.tuning q.sample p hy' hx' (by omega) hb le_rfl hb₀ q.labels
    have hm (h₃ : 3 ≤ planeY F) (hu : 0 < tinyFee (planeX F) (planeY F)) :
        Γ.card ≤ 400000*(2130706433*planeB F+30100) := by
      have ht' := nt hu
      rw [ite_eq_right (by omega : planeY F ≠ 2)] at ht'
      exact ht'
    obtain ⟨i,hi',vi⟩ := vote q.packet hl hh q.sample q.labels p v h₂ hy hx ha hb (by omega) hb'
      q.charged.samples q.charged.limit q.number hq hm
    exact q.vote_apply (by linarith only [he]) ht hv p hy hx hb hi' vi
  push Not at hx
  by_cases hy' : planeY F = 1
  · exact q.axis_cubic he hv p v hy' (by omega)
  have h₀ : planeY F = 2 := by omega
  have h₁ := p.xy
  have h₃ : 0 < tinyFee (planeX F) (planeY F) := by
    rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with ha|ha <;>
      rw [ha,h₀] <;> decide
  have hsmall := nt h₃
  rw [ite_eq_left h₀] at hsmall
  exact q.tiny_front he hv p hy hsmall
end Iris71.Geo
end
end

/- AtlasRelayParents71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {lo hi : ℕ}
open Radial (Voting tinyFee TinyLinear)
theorem Host.vote_axis (q : Host c E P true z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    Outcome c A₀ P z := by
  have he : 1496/100 ≤ E := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [E₁,E₂]
  have he' : 14 ≤ E := by linarith only [he]
  rcases q.parent.projection with hv|⟨hv,F,d,p⟩
  · exact q.hollow_axis hd he' (by rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide) hv rv
  by_cases hy : planeY F = 0
  · exact q.scalar_axis hd he' hv p hy rv
  have hy' := Nat.pos_of_ne_zero hy
  have hy₀ : planeY F < p7000 := by
    have hb := (q.axis_bounds he hv p hy').width
    have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast p.xy
    have hy₁ : (planeY F:ℚ) ≤ θ*planeX F + (1-θ)*planeY F := by
      unfold θ
      linarith only [hx]
    have ht := (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg _) hy₁)
      (show (1:ℚ) ≤ d by exact_mod_cast p.pos)).trans (p.lowerG q.parent.size)
    have h₂ : (planeY F:ℚ) ≤ 228 := hy₁.trans (ht.trans hb)
    exact lt_of_le_of_lt (show planeY F ≤ 228 by exact_mod_cast h₂) (by decide)
  rcases p.branch q.parent.prime hy₀ with hp|⟨H,v⟩
  · exact q.axis_proper hd he' hc hv p hy' hp
  exact q.vote_graph hc hv p v hy' hl hh vote rv vq tn
theorem parents (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    ParentPrices c A₀ E g s t h := by
  intro P axis z Γ ι κ I D sh cv q hd
  cases axis
  · exact q.linked_phases hd (hc.imp And.left And.left) rv vq
  exact q.vote_axis hd hc hl hh vote rv vq tn
end Iris71.Geo
end
end

/- IrisRadialSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
def tray (F : R) (A B : ℕ) : Tray :=
  ⟨planeX F,planeY F,planeA F,planeB F,A,B⟩
abbrev Vector5 := Fin 5 →₀ ℕ
def allowed (q : Tray) (i j : ℕ) (e : Vector5) : Prop :=
  e 0 + e 1 + e 2 + q.x*i + j ≤ 11000 ∧
  e 1 + 2*e 2 + q.y*i + 2*j ≤ 3608 ∧
  e 3 + q.a*i < q.a*q.A ∧ e 4 + q.b*i < q.b*q.B
def bin (q : Tray) (i j : ℕ) : System :=
  restrictSupport Ω {e | allowed q i j e}
variable {q : Tray} {e : Vector5}
theorem mem_bin : Q ∈ bin q i j ↔ ∀ e ∈ Q.support, allowed q i j e := by
  rw [bin,mem_restrictSupport_iff]
  exact ⟨fun h e he => h he,fun h _ he => h _ he⟩
instance bin_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (bin q i j) := by
  have := (box_good slots Ω 11000 3608 ![q.a*q.A,q.b*q.B]).2
  apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω 11000 3608 ![q.a*q.A,q.b*q.B])
  intro Q hQ
  rw [boxSpace,mem_restrictSupport_iff]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hQ _ he
  refine ⟨show e 0 + e 1 + e 2 ≤ 11000 by omega,show e 1 + 2*e 2 ≤ 3608 by omega,?_⟩
  intro k;fin_cases k
  · exact (Nat.le_add_right (e 3) _).trans h₃.le
  exact (Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight (hn : Q ≠ 0) :
    Q ∈ bin q i j ↔ wt (jetF slots) Q + q.x*i + j ≤ 11000 ∧
      wt (idxF slots) Q + q.y*i + 2*j ≤ 3608 ∧
      degreeOf 3 Q + q.a*i < q.a*q.A ∧ degreeOf 4 Q + q.b*i < q.b*q.B := by
  rw [mem_bin]
  constructor
  · intro h
    have he := support_nonempty.mpr hn
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ he (jetF slots)
    obtain ⟨v,hv,ev⟩ := exists_mem_eq_sup _ he (idxF slots)
    obtain ⟨s,hs,es⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 3)
    obtain ⟨t,ht,et⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 4)
    rw [wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
    exact ⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
  rintro ⟨hx,hy,ha,hb⟩ e he
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin (p : PlaneLaw P F d) :
    F*Q ∈ bin (tray F A B) i j ↔ Q ∈ bin (tray F A B) (i+1) j := by
  by_cases h : Q = 0
  · simp [h]
  rw [mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
    sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
    sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
    degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
  simp only [tray,planeX,planeA,planeB,wt,Nat.mul_succ]
  have hi := p.index
  unfold wt at hi
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def fringe (q : Tray) (i j : ℕ) : System :=
  bin q i 0 ⊓ restrictSupport Ω {e | e 2 < j}
def times (Q : R) (U : System) : System := U.map (LinearMap.mulLeft Ω Q)
instance fringe_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (fringe q i j) :=
  Submodule.finiteDimensional_of_le (show fringe q i j ≤ bin q i 0 from inf_le_left)
instance times_finite (Q : R) (U : System) [Module.Finite Ω U] : Module.Finite Ω (times Q U) :=
  inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem rank_times (h : Q ≠ 0) (U : System) : finrank Ω (times Q U) = finrank Ω U :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
    (fun _ _ he => mul_left_cancel₀ h he) U).finrank_eq.symm
theorem low_degree (hn : Q ≠ 0) (h : Q ∈ fringe q i j) : degreeOf 2 Q < j := by
  rw [degreeOf_eq_sup]
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e : Vector5 => e 2)
  rw [eu]
  exact (mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint (q : Tray) (i j : ℕ) (U : System) :
    fringe q i j ⊓ times (MvPolynomial.X 2 ^ j) U = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,Q,hQ,rfl⟩
  by_cases hn : MvPolynomial.X 2 ^ j * Q = 0
  · exact hn
  have he := low_degree hn h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X,ite_eq_left rfl,mul_one] at he
  omega
theorem allowed_step :
    allowed q i 0 (e + Finsupp.single 2 j) ↔ allowed q i j e := by
  simp [allowed]
  omega
theorem mono_bin (h : allowed q i j e) (c : Ω) : monomial e c ∈ bin q i j := by
  intro d hd
  have := support_monomial_subset hd
  rwa [mem_singleton.mp this]
theorem split_jet (q : Tray) (i j : ℕ) :
    fringe q i j ⊔ times (MvPolynomial.X 2 ^ j) (bin q i j) = bin q i 0 := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Q,hQ,rfl⟩
    rw [LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    rw [mul_comm,← monomial_add_single]
    exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
  intro Q hQ
  rw [as_sum Q]
  apply Submodule.sum_mem
  intro e he
  have ha := mem_bin.mp hQ e he
  by_cases hl : e 2 < j
  · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
    intro d hd
    rwa [mem_singleton.mp (support_monomial_subset hd)]
  apply Submodule.mem_sup_right
  let e' := e - Finsupp.single 2 j
  have hd : e' + Finsupp.single 2 j = e := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
  have h' : allowed q i j e' := allowed_step.mp (by rwa [hd])
  refine ⟨_,mono_bin h' (Q.coeff e),?_⟩
  rw [LinearMap.mulLeft_apply,mul_comm,← monomial_add_single,hd]
end Iris71.Geo.Radial
end
end

/- IrisRadialRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def successive (U : System) (F : R) (i : ℕ) := U.comap (LinearMap.mulLeft Ω (F^i))
theorem success_zero (U : System) (F : R) : successive U F 0 = U := by
  ext x;change F^0*x ∈ U ↔ x ∈ U;simp
theorem success_step :
    Q ∈ successive U F (i+1) ↔ F*Q ∈ successive U F i := by
  change F^(i+1)*Q ∈ U ↔ F^i*(F*Q) ∈ U
  rw [pow_succ,mul_assoc]
theorem success_le (p : PlaneLaw P F d) (hu : U ≤ bin (tray F A B) 0 0) (i : ℕ) :
    successive U F i ≤ bin (tray F A B) i 0 := by
  induction i with
  | zero => rwa [success_zero]
  | succ i ih => exact fun _ h => (mul_bin p).mp (ih (success_step.mp h))
theorem Law.root_le (p : Law F J N D G) (h : ¬F ∣ Q) :
    (vertical F Q).rootMultiplicity G ≤ degreeOf 2 Q := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hn : vertical F Q ≠ 0 := fun he => h (vertical_dvd p.prime p.free p.balance.positive he)
  obtain ⟨q,_,_,hl⟩ := normal_coeff (v:=G) hn
    (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) rfl
  exact (Nat.le_add_right _ _).trans hl
theorem Law.success_inter (p : Law F J N D G) (V : System)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).rootMultiplicity G) :
    (fringe q i j ⊔ times F V) ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
  rintro Q ⟨h,hq⟩
  suffices F ∣ Q by
    obtain ⟨Q,rfl⟩ := this
    exact ⟨Q,success_step.mpr hq,rfl⟩
  by_contra hn
  obtain ⟨L,hl,_,⟨Q',_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  change L + F*Q' = Q at he
  have hd : ¬F ∣ L := fun h => hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv : vertical F F = 0 := by
    have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [vertical_free F p.free,hr,map_zero]
  have ht := hj Q hq hn
  rw [← he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact (low_degree (show L ≠ 0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (p.root_le hd))
theorem Law.success_rank (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).rootMultiplicity G) :
    finrank Ω (successive U F i) + finrank Ω (bin (tray F A B) (i+1) j) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i j) := by
  let q := tray F A B
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  let T := fringe q i j ⊔ times F V
  let L := bin q i 0
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : T ⊔ successive U F i ≤ L := sup_le
    ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := Submodule.finrank_mono (p.success_inter (q:=q) V hj)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have h₇ := le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
    (cut_disjoint _ _ _ _)) bot_le
  rw [h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  rw [rank_times p.prime.ne_zero] at h₃
  dsimp only [T,V,L,q] at *
  rw [rank_times hw] at h₅
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
structure Tangent where
  μ : ℚ
  α : ℚ
  β : ℚ
  L : ℚ
  c : ℚ
  t : ℚ
  e : ℚ
structure Fits (r : Tangent) (q : Tray) (h : ℕ) : Prop where
  a : 0 < q.a
  b : 0 < q.b
  A : 0 < q.A
  B : 0 < q.B
  first : q.a*(q.y*q.A+3608+(2*q.y-1)*1804) < p7000
  second : q.b*q.B < p7000
  Lpos : 0 < r.L
  Lbound : (36315+h:ℚ) ≤ r.L*((129/1000)*p7000)
  ebound : (47381+h:ℚ) ≤ r.e*(3*h)
  α : 0 ≤ r.α
  β : 0 < r.β
  c : 0 ≤ r.c
  t : 0 ≤ r.t
  leading : 1 ≤ r.μ*r.β
  square : r.c-2*(r.μ*r.β-1)*r.t ≤ (r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-9
  linear : (r.μ*r.β-1)*r.t^2-2*r.c*r.t ≤ 9*r.α-4*r.L
  base : r.c*r.t^2 ≤ 4*r.L*r.α
def envelope (r : Tangent) (q : Tray) (i j : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  let k := max (0:ℚ) ((3608-y*i)/2-2*j)
  let d := y*11000+(x-y)*3608-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
  let v := y*q.B+3608+1-2*y*i-2*j+(2*y-1)*k
  i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Packet g s t h → 880 ≤ h → h ≤ 5310 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Packet g s t h → 880 ≤ h → h ≤ 5310 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (36315+h:ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial
end
end

/- AtlasRadCurve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
theorem cost_eq {u : ℚ} (hu : u < 1) : cost u * (1-u)^2 = 4 + 5*(1-u) := by
  have := sub_pos.mpr hu
  unfold cost
  field_simp
theorem cost_pos (hu : u < 1) : 0 < cost u := by
  have := sub_pos.mpr hu
  unfold cost;positivity
theorem cost_lower (hu : 0 ≤ u) (hl : u < 1) : 9 ≤ cost u := by
  have he := cost_eq hl
  apply le_of_mul_le_mul_right _ (show 0 < (1-u)^2 from sq_pos_of_pos (sub_pos.mpr hl))
  rw [he]
  nlinarith
structure Band (u c : ℚ) : Prop where
  lower : 0 ≤ u
  upper : u < 1
  openL : u < c
  base : 2/3 ≤ c
  peak : c < 1
  ratio : (1-c)*cost u = 2
  slope : (1-c)*(2+2*(u/(1-u))) ≤ c
theorem band (hu : 0 ≤ u) (hl : u < 1) : ∃ c, Band u c := by
  have hp := cost_pos hl
  have hq := cost_lower hu hl
  have he := cost_eq hl
  have ht := sub_pos.mpr hl
  let c := 1-2/cost u
  have hr : (1-c)*cost u = 2 := by
    unfold c
    rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have ha : 2/3 ≤ c := by nlinarith
  have hb : c < 1 := by nlinarith
  have hf : (1-c)*(4+5*(1-u)) = 2*(1-u)^2 := by
    rw [← he,← mul_assoc,hr]
  have hh : (1-c)*2 ≤ c*(1-u) := by
    apply le_of_mul_le_mul_right _ (show 0 < 4+5*(1-u) by linarith)
    linarith only [hf,congrArg (fun s : ℚ => s*(1-u)) hf,
      mul_nonneg ht.le (show 0 ≤ 4+5*(1-u)-2*(1-u)^2-4*(1-u) by nlinarith)]
  refine ⟨c,hu,hl,?_,ha,hb,hr,?_⟩
  · nlinarith
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
  linarith only [hh]
theorem Band.pos (h₀ : Band u c) : 0 < c := by linarith only [h₀.base]
theorem Band.under (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) : u*r < 1 :=
  (mul_lt_mul_of_pos_right h₀.openL (by linarith : 0 < r)).trans hi
theorem Band.progression (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) :
    (1-c*r) * cost (u*r) + 2*r*(r-1) ≤ 2 := by
  have hp : 0 < r := by linarith
  have he : 0 < 1-u := sub_pos.mpr h₀.upper
  have hm := h₀.under hr hi
  have hy : 0 ≤ r-1 := sub_nonneg.mpr hr
  have hd : 0 ≤ 1-2*(r-1) := by linarith only [mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
  let t := (u/(1-u))*(r-1)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg h₀.lower he.le) hy
  have ht₁ : (1-t)*(1-u) = 1-u*r := by
    unfold t
    field_simp
    <;> ring
  have hx : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-t)^2 := by
    have hq : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-2*t) := by
      have h' := mul_le_mul_of_nonneg_right h₀.slope hy
      have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hy) ht
      unfold t at hk ⊢
      linarith only [h',hk]
    exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  have hh : (1-t)^2 * cost (u*r) ≤ cost u := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    rw [mul_right_comm,← mul_pow,ht₁,mul_comm,cost_eq hm,cost_eq h₀.upper]
    linarith only [mul_nonneg h₀.lower hy]
  have hl := mul_le_mul_of_nonneg_right hx (cost_pos hm).le
  rw [mul_assoc ((1-2*(r-1))*(1-c))] at hl
  have hk := hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  rw [mul_assoc,h₀.ratio] at hk
  nlinarith
theorem Band.power (h₀ : Band u c) (hb : 0 < b) (hk : a ≤ b) (hl : c*b < a)
    (hv : v*a ≤ u*b) :
    v < 1 ∧ a*(a-c*b)*cost v + 2*b*(b-a) ≤ 2*a^2 := by
  have ha : 0 < a := (mul_pos h₀.pos hb).trans hl
  have he : 1 ≤ b/a := (one_le_div ha).mpr hk
  have hc : c*(b/a) < 1 := by
    rw [← mul_div_assoc,div_lt_one ha]
    exact hl
  have hm : v ≤ u*(b/a) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr hv
  have hh := h₀.under he hc
  have hq := h₀.progression he hc
  have hv' := mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
  refine ⟨hm.trans_lt hh,?_⟩
  have hx := (add_le_add_left hv' _).trans hq
  field_simp at hx
  linarith only [hx]
end Iris71.Geo.Radial
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {x y v : ℚ}
theorem Fits.cubic (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ (r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
      ((9*x+4*r.L*y)*y+x^2)*(x-r.α*y) := by
  have ha : 0 ≤ ((r.μ*r.β-1)*x + r.c*y)*(x-r.t*y)^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
      (mul_nonneg p.c hy)) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right p.square (show 0 ≤ y*x^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right p.linear (show 0 ≤ y^2*x by positivity)
  have hd := mul_le_mul_of_nonneg_right p.base (show 0 ≤ y^3 by positivity)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc,hd]
theorem Fits.ceiling (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*(x+r.L*y)-y/p7000)*x^2 ≤ ((9*x+4*r.L*y)*y+x^2)*v) :
    x ≤ r.α*y + r.β*v := by
  have hu : 0 < (9*x+4*r.L*y)*y+x^2 := by have := p.Lpos; positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end Iris71.Geo.Radial
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (36315+h:ℚ) ≤ u*((129/1000)*p7000)) :
    radius h d m ≤ u*d/m := by
  have h₀ : 0 < (129/1000:ℚ)*p7000 := by unfold p7000;norm_num
  have h₁ : 0 < (m:ℚ) := by positivity
  rw [radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (d:ℚ)*m by positivity)]
theorem bad_price (v : ValuePrice) : BadPrice := by
  intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound p ig ht l ha
  have hr : radius h (badDegree (planeX F) (planeY F)) 1 ≤
      u * badDegree (planeX F) (planeY F) := by
    simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
  have hc := v pk hl hh hs (by decide : 0 < 1) (hr.trans_lt hm) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
  simp only [Nat.cast_one,one_pow,mul_one] at hc
  dsimp only
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hm)
      (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
    (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
  linarith only [hc,hk]
end Iris71.Geo.Radial
end
end

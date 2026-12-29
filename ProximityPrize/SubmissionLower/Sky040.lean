-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky039
import ProximityPrize.SubmissionLower.Sky034
set_option linter.all false

set_option Elab.async false

namespace PackedRepeatSky040
def p0 : Nat := 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4
def p1 : Nat := 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090
def p2 : Nat := 0xe9d383ff40ea4800004ea27a0efa507d9597aa240ca616f14d2e7a74ce7bbbd14cab86f95a3c7fe8e6e84e5d2274bc183a6232904817a88064e2000000b6a516bb71baa70c103172f52235d2d23d37f9b42b784d5da57ec24cd454c80356e03612966b5bd7577a7f7d3896c79345e9d097a6b78b0500b9d38c341ccc9b4c64d2bffcec92d2d2490db50ac5b05afcd4b76cda189c8cb7a959759e637a71c0afc13b8533b7eb7a2086950ba9d77aa5d0bae174b64b5be6d1c67c9ce7a2
def p3 : Nat := 0x7bbea1bcca5135dd8a000005fe52d134fdb14f2517156671a9be3075bf5e72e7bc45eef695bdd4ea92d4b134b93215f2659d50f3b2a333649cee8f020ffb499b39db334266a9451cd86e62d84cfc31b52d398aa793feff9521ad74700763b7ea59e96d08320aa6d488edb7a033d4591495d6341d32b174dc183c4641a1eeb77aae2fa6ae6b9790bb2c006ced09f454c8ed5c5261ba490043622f348c401a831475c4b424d5d89904d80000028884a39f9ef5e534f6d2265fcdacadd2
def p4 : Nat := 0x6875f5ab30d720e91a531350d2156358b6100bda55f671e24dea93683a58e33a5b9674f681348aa762ad3d1ebfcc272c047d50752d201f9612b28c82bb096eaf9e33ccc9f36e351eac663e9e0aff1b4fc694fe4af07568c1beaedacd094a8561a77a9493ff3a2a53381ab6de50c168790d72a3155ccb13dc8e4999651109b3f6d6cec6a23749f0cfeec313004bb9bd2d20b0af7562b1d0891a1a1e3d187c33520600888dae17d63c378e310c38c1f908000000141280a8d2442666172a3478fc3221ee07631c1d3ce499b6f30231ce9749451be1417e35c2825a1d74
def p5 : Nat := 0x80805c398c22628d2e5a9b0729d846debedc95bd60ab246d3afde8a5ed398f295ea8c6fd8213ce4f59c66f84c3188615c1eaed1a194110423405cdfc6c29cb4dcd19c79788ad861619e00000056c7854ed244b7139835a149292ca82a69495af2bb111a9a36e2de36e807f845d61e4252b2a07898f964e3a967ddb543fc4a40abd2ce3a9acb54e9b6a76cbd387ca98d7d5c581b5b4dd9bddec31455b217bca6ae5bff31f4dfabc2de2e17ee8cff5b4eba01c8c8c93e08222f9f3f92bbece1b762452ae9e095fc90a4cf14c9ba23473500fe7
def p6 : Nat := 0x408c94368898a5ceeb638a2f4db628fa3344979e01cad74654751d6b07ad80000ff1d7e4eb9cb6bdcea25d0ccbb5e329a9967eec362d83465a2296e00c101000001044d2054a2dcc733662430c3527d861ba570c2a7f96a8e3669ca21a3897ae104bc13ec9e39d77f9e4e7af21c2ff1cd00060fac8f442b25573aa464628f4d31ed8db9d0e46d0eb8a2099cd37051eaf49df22539996a4fb4c926851f62c8cd415649240715857cc34ee1bba0cdc051bc17ba0000
def p7 : Nat := 0x10100030a0908070706050403030201051210e309ce5aa87076b280aa1500098ae836d3b21311924ca572fa75627b2d8c3b99eab695e43382d22171c31160b00254a3f64897e73685d52577c91867b70655a5f54
def p8 : Nat := 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
def p9 : Nat := 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1
def p10 : Nat := 0x7de2f1ce0b7ad4e000014c053d8fe02ac26bf105a268758ecca09c553ef07816808c866c41dc000008b211841a7423842cb336033f74490552b85c8d579521f52c0f364c40ad4b3255db60aa6b9e419832293d6a48d35463601b6bfd78076b660fce22452451f6fb66099141f6abfe359db2b2788beb577073945adefee829607dca40e010d86438ccca17218b353798c75dd7846121b3000001fb687e27178633e62e9b1c9723935b1d
def p11 : Nat := 0x5e46e641b5705966424d4050d4b6d955dc85fab268e70719b579d3e819a988f8c8ff7f96a009cf96a30aba8db6ac610771d8445454a8a7509245670f5c2c261c88674af6cb777212e7760c7ca5477bef5201557a7a5d4f062fa668ad66e6a87434f7a0f35e5b253d325a3ef60c28675ff6e19874f197bea281ddd8470f876a98aca78e90c92bd497505869c67655c7c1f3824f388e5664f6f4114d4707b23f9702d4a0bdf4155051f27929656340973269a12aae000000c44b18efa260103378b4156e4f9b55e464
def p12 : Nat := 0x7d1d089fdf3a48216c1a0f390384a8be61ccda389b742230d2ea8eac44e4478fc938b0e257cc1a98567966ad6e79d110ce7da2f8a1bd0869038c0a647cde991f3da65c6dea29ff8aaf1162b4dfa2af7cac2c6fe3eb400c3ed901c9b87ecf2eaeffabcf82fefb1bf9bf3387f05b8d1c3a85af17887cc81badf2954a0cc8eb773b21f9cf867f3440a94d33d4df55e286d7b4c2f67c75bdc3003f79bdbee05323f843acce1c9f5f8a13b6e33f9cb8fe80fe4b427b944458e56e07b989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb
def p13 : Nat := 0x832550bdfccd7d840ea01707b1d5d12a6bd8586fb55f2121a1391749fca14ef400000002a0b4ac33852e146a8ceb58afebb26580e1b04775e866b41b54c4fa4c213d4d25cb1cf940dd919a67531d905d012ab07b34cfa205039ff2a1c035abd65657bded1601a4848688906000005d0213c0e40b1cc830231104f01041746cad3220c871b1111000003d5f5eda66d69eadd1e6bcf53c3c2c52c0e39d4aa27e58e46b3144f259378f8c9bbed3489f7e226fd7394573ed
def p14 : Nat := 0x5862941a6873d3a719cf6ae550b14b87e18b83a1859aa1d13ef495c0c5a22000000f48000001a518531bd876eb98b767ecc1eadbfe9e2ea065661208f2c6143879e56090dcd54f0012b195e880791401fd246c1415e62903fa85d48a50dc72357d30f1931f72803bf34ba92e5661a8ddbcf8b77e7cd3b22b68d5c94572970bb669b192f96d059b2c733310cb8155508ec031478f86e4a2d955f54ef247bb600000273012d606c7e22a74a5ba2f74cd2ea
def p15 : Nat := 0x6680023f38a73d5e90e174a99531298b832a48fc29cad055a58e25c238c83a18419b8b244178a82a002d9d8e25c2b9087a385a4c3e30222416182a1c0e00224446687a7c6e60525456788a7c7e7062645648
def p16 : Nat := 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4
def p17 : Nat := 0xe7777bbf2169f500004eb2798ef3504193f7a023d2a4deeadd0db9d2ec109c858f6fec65995baba365b62abfa519249b4d526f122e9a41eba7c0aee8829b1ea317fe53ee6985b511bf9e5aa34fdc5a93096620ef57102c20af08000017c835ef351c51ef4c87607458218cfad9dd844360195f5549ffecf8451b9793009431e6bfd45f1938f1febf0fdabd49dae90de7037a90a66b9b9d144b2aa4099358d8ee5b000001a0c467999350d3337e7f5312fdaac0ff
def p18 : Nat := 0x7f6f23c24b30ce09be000006fab3417122d059ed99fad72d25eb167fe460937821d9fdbcb10657eef727b139efa21f50617f4fc902695a5adead08c5d5a8c128e8f04d3712e9f9bd17a3664dce6219fefa462e098ef54af9ec8295f4dc925bd062363fe6c9fdc989833b9f28e87d5076b116d7172b03db64e75d341bba9e39fdd66f88b49238223338aeedf02a060ec9c4dc5009b82b0000022e2c8df69b1234965eba8456fcc1363a0802a3cafcd51e2669064f70fb6de5c4558834
def p19 : Nat := 0x82faf9f02a07a15919fca2460b4913df4440b3d0d38742c8910a0754280c90b2fe43692d1179945b0c51d966498175302494d7b8c968dd000000132fa0a0fd83f3e4160ed4734442419bcafafb344af8f4e6c46bb5d23a0b31eaccf52a64945b1577a063180dc3d297f77223a86c82f9da16ffc95d8822f1b3825d29e66f37182d5a8499634aad74aee57b5c54ba364ec5252d2b24879e0ff6c537ec04dc79b36fab8de03b2bf660840032302d465b2710f81c564b21ad7c4831c7276108ba96732db98bb16f2f1930e44dd43b8ad3c23e5b04659eacb74fd4e0bebb
def p20 : Nat := 0x252a61aabc506d06af6fc77a4840ec762cc0f274fd9b3d250f69a9ed4b5923fb080ad9bee2d61816d2b6b6a955ade66d48cbb15cdfa6dffb4547c66a5d7332e482a6e286b4bfb3910e7bce43d807fa880ef36cdfb04eecfa4ca33dd8f2a1c644d726f25cd8350397b8253260db058000000df610d6cd89aa8862cda3b0f521d1712c84ca312a56daf2d8ab178dfcc084273cc2432e12152310635a7fd20507f230646579f44dbb7e7c1d33bc391c98a0d95e1666c32fccd577d44d351f6f29ab325fd7375ea5bb9484c89e9494c5cda4a558
def p21 : Nat := 0x10761825c6864cbce9da392a9673d31912440f99c3eebc64498d998006a00000096ee58fcc2895c19d59bb060ca8b30a0bca987bd8fee6871237de507464a6a8e86060255d6b50d645eed653a5947f9d3be732f69f227eb15215074e20feb30cfe5000001e96d3cf9f5b2927924c96ec900060fac8f442b25573aa464628f4d31ed8db9d0e46d0eb8a2099cd37051eaf49df22539996a4fb4c926851f62c8cd415649240715857cc34ee1bba0cdc051bc17ba0000
def p22 : Nat := 0x3a184b5519645bd876719e6b5b9709b86edbb6e1b26a64dbbaccade9fa126691631829e06cda3801da685654d8f42fc872b09e174892c8c83ad0b4a1425255d5b97c61d9f711b66d5b176a007ce138c21a805e5719a463d976315e4b4f93088816c1b
def p23 : Nat := 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1
def p24 : Nat := 0x78765facf3e72c000099a47558af78a624393fe65b99664f888e1e1b76ed7f738564415a000008bd11971a8e23a22cd336223f8e491a52c35c8d57a2226b2c73369c40e54b4f55db60886b58419e32403d55488e53eb5f6d6b1476df10cba32cf87d4591443230d041be46ffc07ad1000003ac353b78beb985ecb0799217f351c2e310cb85d69926dfb0ea6770cb12bea0c9ea2fd61bbb245ab49c2f942f626ce044b546c1188660
def p25 : Nat := 0x5894d5fef86dfe961d863c7944909d54c0f5fb0669e8e737967c70584da48cc32943629b3d3a1e2aa82eaae2a2b1b3879d10448924ade650f9156df75c98262289679696ce6f721f2774357c58776db74f4a554bf75a3155fa3a651a26a97f7020875b6b589ec4d4865374f59b8060140668b76d20f73d6a7aaf281ac588d0a901dd979639f3b7a70fb972bb87ae48d8bd925999795a725534d29351da52d9270b3c2131d61b6d3242b52d58236f353452c139b6000000b5c517270236043007f3d1e44aa2f58964
def p26 : Nat := 0x7388741d7cea17898425e957eb7b334e5f715bc804f4720b458e854c4a61f01cc8a2e51e3259348ef8c5245585993ae922580a3b98525026a78899cd1dea7347849ce644a7cabe7a16c7c68eac0ba5e6c92a07ffeaa56dbeb22e2aaebe3e6c3bc80b31e5ead388e3b54c20adde24eb9a3db2ef387abdf78670080d2c24850b11bfecc527ccb1a5d6dc8be9072b9700cd0d0af3cd246d15c78b4e137dd5ade9f5f5edfda026d370b8a4de5b10782250fe2b8e7f8f44d0e4ea1fb989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb
def p27 : Nat := 0x18b0a84e90b7e5f0b6748c77b3da399c200d7ae26739028c65b323814948e00000002e079d0248c28366954e32ea8261ba4c4c197ca32bfd64cba47a9c8a66108be1f4d9c20ebbc2eb6555e9fb3cdf5d8e9d6fff15bfcbaf40e87e5525c75f9e53440050eb66f5c472e700000ca336ae5b99188873b1754cca34d0613b1f0eb8f096d900000045730897920740387b33d7fe558726cdde70ef874e9378cac7c93d8044289dc1a1e35b3e9fb767dbacbebe161c145bc45aac7548ca32e
def p28 : Nat := 0x685b9815866deba0f44c4963c050877783bb57e571e099513b881488054ea000001ffc0000009357013b427ac2a9ac68e9d7ea18966b8b9366e2c4581dd9df1a6cc75d24cbc4cebdb3a19524afb82e41c7fd6008d33ed8358651007eed1a1b050b54df031d85807eadde20bf73ca0aa38182a61fa4420e121bb1116b700fdc00000102b02024e20475204752f62a2f62b2fedc3f85d4eed05e2356d2927bfe6865cf865d18aa3099175a75b2b56edc3521d1053de881ebdad
end PackedRepeatSky040

namespace PackedSmallSky040

def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)

def atIndex (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let gain := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let loss := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      gain-loss
  else 0

def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (atIndex n block ob rb pb sb tb header data)

end PackedSmallSky040
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisMove1080Part0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
open Finset
def rows1080_0G : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p0,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 64 11 5 26 18 0 0x20ed707981c7500af19f9b2a00a000 PackedRepeatSky040.p2),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 11 0x1801c60b007494c0ce6ce3af07a09c9800 PackedRepeatSky040.p3),
    (PackedSmallSky040.atIndex 80 128 0 5 28 14 15 0x2268c57710457016 PackedRepeatSky040.p4),
    (PackedSmallSky040.atIndex 80 128 0 5 28 17 13 0x65a3da0123b348d5 PackedRepeatSky040.p5),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xc72726a25f28ca019b523a2c80a2202bc467075c48800 PackedRepeatSky040.p6),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 4 0x5830023ba4888283180112074a0004ac0086cf2000 PackedRepeatSky040.p7)⟩
def rows1080_0Gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_0Gvalid : rows1080_0G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_0 = true := by decide +kernel
theorem rows1080_0Gcap : rows1080_0G.toRows.prefixCheck table1080_0.size table1080_0.right table1080_0.G rows1080_0Gpick = true := by decide +kernel
theorem rows1080_0Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_0.size table1080_0.right table1080_0.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_0Gvalid).prefix (by decide) H.nonneg rows1080_0Gcap hi
def rows1080_0H : MoveRows :=
  ⟨⟨79,
    entry 33 PackedRepeatSky040.p9,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 18 0 0x11a170027a31f1808921822c1e104c1cedbc7d55169800 PackedRepeatSky040.p10),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1a7fc6f6f0e35ad4 PackedRepeatSky040.p11),
    entry 26 PackedRepeatSky040.p12,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xf4bd2d732c9252827a3e55f52e94d201f056a7992f09000 PackedRepeatSky040.p13),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa77b382a0748c80bf4fb22efea9240600af4d565c9000 PackedRepeatSky040.p14),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 3 0xf6ec0091e89e20116c00891d2500044c0086bd2000 PackedRepeatSky040.p15)⟩
def rows1080_0Hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_0Hvalid : rows1080_0H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_0 = true := by decide +kernel
theorem rows1080_0Hcap : rows1080_0H.toRows.prefixCheck table1080_0.size table1080_0.right table1080_0.H rows1080_0Hpick = true := by decide +kernel
theorem rows1080_0Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_0.size table1080_0.right table1080_0.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_0Hvalid).prefix (by decide) H.nonneg rows1080_0Hcap hi
def rows1080_0g : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p16,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0x20b073344f074c04321f4609e69a60be617af77469800 PackedRepeatSky040.p17),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 12 0x34ba1bf7e235298143ec074705ebd89800 PackedRepeatSky040.p18),
    (PackedSmallSky040.atIndex 80 128 0 5 28 16 15 0xb00f6a810e9d1e56 PackedRepeatSky040.p19),
    (PackedSmallSky040.atIndex 80 128 0 5 28 18 13 0xeac40479268dec95 PackedRepeatSky040.p20),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xba58aaae32a8ca09fee2473288a2202bc467075c48800 PackedRepeatSky040.p21),
    (PackedSmallSky040.atIndex 80 128 0 4 30 6 3 0x6870021baea PackedRepeatSky040.p22)⟩
def rows1080_0gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_0gvalid : rows1080_0g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_0 = true := by decide +kernel
theorem rows1080_0gcap : rows1080_0g.toRows.guardCheck 100000000 table1080_0.size table1080_0.right table1080_0.g rows1080_0gpick
    5931000 7831000 (table1080_0.moments 0) (table1080_0.moments 1) = true := by decide +kernel
theorem rows1080_0gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_0.size table1080_0.right table1080_0.g 5931000 7831000 (table1080_0.moments 0) (table1080_0.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_0gvalid).guard (by decide) HM rows1080_0gcap
def rows1080_0h : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p23,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 19 14 0xbc85076c206d2c74600000440ac30cedc8260ade29749c82fe909800 PackedRepeatSky040.p24),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1c87d270f0fa1ad4 PackedRepeatSky040.p25),
    entry 26 PackedRepeatSky040.p26,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xe214adb8fa0a33823a5056ffa604d40300eaa63346ea000 PackedRepeatSky040.p27),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa2cc3ac7c228cc0b6e4350eff29280000033180d6a000 PackedRepeatSky040.p28),
    (PackedSmallSky040.atIndex 80 128 0 4 30 7 3 0x90b00217a2a 0x7c20d86261b62edbc2f1bc2fdbe2f1be2edbc2e1b82cdb2361fe3ddf43c1e838dde361d232dc4311dc34dca301b62ada0261a829d9e241861dd6c1815010d360a11a02d000010400d0a041220cd3c1315817d62191661ad701f18420d862118220d801f1)⟩
def rows1080_0hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_0hvalid : rows1080_0h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_0 = true := by decide +kernel
theorem rows1080_0hcap : rows1080_0h.toRows.guardCheck 100000000 table1080_0.size table1080_0.right table1080_0.h rows1080_0hpick
    5931000 7831000 (table1080_0.moments 2) (table1080_0.moments 3) = true := by decide +kernel
theorem rows1080_0hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_0.size table1080_0.right table1080_0.h 5931000 7831000 (table1080_0.moments 2) (table1080_0.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_0hvalid).guard (by decide) HM rows1080_0hcap
def rows1080_1G : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p0,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 64 11 5 26 18 0 0x20ed707981c7500af19f9b2a00a000 PackedRepeatSky040.p2),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 11 0x1801c60b007494c0ce6ce3af07a09c9800 PackedRepeatSky040.p3),
    (PackedSmallSky040.atIndex 80 128 0 5 28 14 15 0x2268c57710457016 PackedRepeatSky040.p4),
    (PackedSmallSky040.atIndex 80 128 0 5 28 17 13 0x65a3da0123b348d5 PackedRepeatSky040.p5),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xc72726a25f28ca019b523a2c80a2202bc467075c48800 PackedRepeatSky040.p6),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 4 0x5830023ba4888283180112074a0004ac0086cf2000 PackedRepeatSky040.p7)⟩
def rows1080_1Gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_1Gvalid : rows1080_1G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_1 = true := by decide +kernel
theorem rows1080_1Gcap : rows1080_1G.toRows.prefixCheck table1080_1.size table1080_1.right table1080_1.G rows1080_1Gpick = true := by decide +kernel
theorem rows1080_1Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_1.size table1080_1.right table1080_1.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_1Gvalid).prefix (by decide) H.nonneg rows1080_1Gcap hi
def rows1080_1H : MoveRows :=
  ⟨⟨79,
    entry 33 PackedRepeatSky040.p9,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 18 0 0x11a170027a31f1808921822c1e104c1cedbc7d55169800 PackedRepeatSky040.p10),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1a7fc6f6f0e35ad4 PackedRepeatSky040.p11),
    entry 26 PackedRepeatSky040.p12,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xf4bd2d732c9252827a3e55f52e94d201f056a7992f09000 PackedRepeatSky040.p13),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa77b382a0748c80bf4fb22efea9240600af4d565c9000 PackedRepeatSky040.p14),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 3 0xf6ec0091e89e20116c00891d2500044c0086bd2000 PackedRepeatSky040.p15)⟩
def rows1080_1Hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_1Hvalid : rows1080_1H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_1 = true := by decide +kernel
theorem rows1080_1Hcap : rows1080_1H.toRows.prefixCheck table1080_1.size table1080_1.right table1080_1.H rows1080_1Hpick = true := by decide +kernel
theorem rows1080_1Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_1.size table1080_1.right table1080_1.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_1Hvalid).prefix (by decide) H.nonneg rows1080_1Hcap hi
def rows1080_1g : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p16,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0x20b073344f074c04321f4609e69a60be617af77469800 PackedRepeatSky040.p17),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 12 0x34ba1bf7e235298143ec074705ebd89800 PackedRepeatSky040.p18),
    (PackedSmallSky040.atIndex 80 128 0 5 28 16 15 0xb00f6a810e9d1e56 PackedRepeatSky040.p19),
    (PackedSmallSky040.atIndex 80 128 0 5 28 18 13 0xeac40479268dec95 PackedRepeatSky040.p20),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xba58aaae32a8ca09fee2473288a2202bc467075c48800 PackedRepeatSky040.p21),
    (PackedSmallSky040.atIndex 80 128 0 4 30 6 3 0x6870021baea PackedRepeatSky040.p22)⟩
def rows1080_1gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_1gvalid : rows1080_1g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_1 = true := by decide +kernel
theorem rows1080_1gcap : rows1080_1g.toRows.guardCheck 100000000 table1080_1.size table1080_1.right table1080_1.g rows1080_1gpick
    5931000 7831000 (table1080_1.moments 0) (table1080_1.moments 1) = true := by decide +kernel
theorem rows1080_1gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_1.size table1080_1.right table1080_1.g 5931000 7831000 (table1080_1.moments 0) (table1080_1.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_1gvalid).guard (by decide) HM rows1080_1gcap
def rows1080_1h : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p23,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 19 14 0xbc85076c206d2c74600000440ac30cedc8260ade29749c82fe909800 PackedRepeatSky040.p24),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1c87d270f0fa1ad4 PackedRepeatSky040.p25),
    entry 26 PackedRepeatSky040.p26,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xe214adb8fa0a33823a5056ffa604d40300eaa63346ea000 PackedRepeatSky040.p27),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa2cc3ac7c228cc0b6e4350eff29280000033180d6a000 PackedRepeatSky040.p28),
    (PackedSmallSky040.atIndex 80 16 11 6 42 20 0 0x176dac005c0969749d5050ffb800b953a02938415531b00177b158726bc0000000030022004a03800025000600436ac3800 0x998d8d53c9eebc2661e1de285de28000008876221f8665c810f40aa6e265c86edaa21f04cc66953c308512cc53b10aa1113a00000bbb18eeb64cc32775f1aa6fccc32c872aeebe2992dca9debffad2a9c2aa855ffb49549d553a2ffc16aa2c6aa4c00000554d155443ffbd2aa22aa995ffccffff8604c1ffff8c0431ffffa603a1ffffcc0311ffffdc0281ffffe601f1ffffec0161fffff00121fffff200e100000000800000000050000000002000000000200000000020000000000000000000003884b0b001452f88e5f3350b5117)⟩
def rows1080_1hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_1hvalid : rows1080_1h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_1 = true := by decide +kernel
theorem rows1080_1hcap : rows1080_1h.toRows.guardCheck 100000000 table1080_1.size table1080_1.right table1080_1.h rows1080_1hpick
    5931000 7831000 (table1080_1.moments 2) (table1080_1.moments 3) = true := by decide +kernel
theorem rows1080_1hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_1.size table1080_1.right table1080_1.h 5931000 7831000 (table1080_1.moments 2) (table1080_1.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_1hvalid).guard (by decide) HM rows1080_1hcap
def rows1080_2G : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p0,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 64 11 5 26 18 0 0x20ed707981c7500af19f9b2a00a000 PackedRepeatSky040.p2),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 11 0x1801c60b007494c0ce6ce3af07a09c9800 PackedRepeatSky040.p3),
    (PackedSmallSky040.atIndex 80 128 0 5 28 14 15 0x2268c57710457016 PackedRepeatSky040.p4),
    (PackedSmallSky040.atIndex 80 128 0 5 28 17 13 0x65a3da0123b348d5 PackedRepeatSky040.p5),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xc72726a25f28ca019b523a2c80a2202bc467075c48800 PackedRepeatSky040.p6),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 4 0x5830023ba4888283180112074a0004ac0086cf2000 PackedRepeatSky040.p7)⟩
def rows1080_2Gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_2Gvalid : rows1080_2G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_2 = true := by decide +kernel
theorem rows1080_2Gcap : rows1080_2G.toRows.prefixCheck table1080_2.size table1080_2.right table1080_2.G rows1080_2Gpick = true := by decide +kernel
theorem rows1080_2Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_2.size table1080_2.right table1080_2.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_2Gvalid).prefix (by decide) H.nonneg rows1080_2Gcap hi
def rows1080_2H : MoveRows :=
  ⟨⟨79,
    entry 33 PackedRepeatSky040.p9,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 18 0 0x11a170027a31f1808921822c1e104c1cedbc7d55169800 PackedRepeatSky040.p10),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1a7fc6f6f0e35ad4 PackedRepeatSky040.p11),
    entry 26 PackedRepeatSky040.p12,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xf4bd2d732c9252827a3e55f52e94d201f056a7992f09000 PackedRepeatSky040.p13),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa77b382a0748c80bf4fb22efea9240600af4d565c9000 PackedRepeatSky040.p14),
    (PackedSmallSky040.atIndex 80 32 10 4 30 9 3 0xf6ec0091e89e20116c00891d2500044c0086bd2000 PackedRepeatSky040.p15)⟩
def rows1080_2Hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_2Hvalid : rows1080_2H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_2 = true := by decide +kernel
theorem rows1080_2Hcap : rows1080_2H.toRows.prefixCheck table1080_2.size table1080_2.right table1080_2.H rows1080_2Hpick = true := by decide +kernel
theorem rows1080_2Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_2.size table1080_2.right table1080_2.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_2Hvalid).prefix (by decide) H.nonneg rows1080_2Hcap hi
def rows1080_2g : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p16,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0x20b073344f074c04321f4609e69a60be617af77469800 PackedRepeatSky040.p17),
    (PackedSmallSky040.atIndex 80 64 11 5 26 19 12 0x34ba1bf7e235298143ec074705ebd89800 PackedRepeatSky040.p18),
    (PackedSmallSky040.atIndex 80 128 0 5 28 16 15 0xb00f6a810e9d1e56 PackedRepeatSky040.p19),
    (PackedSmallSky040.atIndex 80 128 0 5 28 18 13 0xeac40479268dec95 PackedRepeatSky040.p20),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xba58aaae32a8ca09fee2473288a2202bc467075c48800 PackedRepeatSky040.p21),
    (PackedSmallSky040.atIndex 80 128 0 4 30 6 3 0x6870021baea PackedRepeatSky040.p22)⟩
def rows1080_2gpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_2gvalid : rows1080_2g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_2 = true := by decide +kernel
theorem rows1080_2gcap : rows1080_2g.toRows.guardCheck 100000000 table1080_2.size table1080_2.right table1080_2.g rows1080_2gpick
    5931000 7831000 (table1080_2.moments 0) (table1080_2.moments 1) = true := by decide +kernel
theorem rows1080_2gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_2.size table1080_2.right table1080_2.g 5931000 7831000 (table1080_2.moments 0) (table1080_2.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_2gvalid).guard (by decide) HM rows1080_2gcap
def rows1080_2h : MoveRows :=
  ⟨⟨79,
    entry 34 PackedRepeatSky040.p23,
    entry 23 PackedRepeatSky040.p1⟩,
    (PackedSmallSky040.atIndex 80 32 11 5 27 19 14 0xbc85076c206d2c74600000440ac30cedc8260ade29749c82fe909800 PackedRepeatSky040.p24),
    (PackedSmallSky040.atIndex 80 128 0 5 26 18 12 0x1c87d270f0fa1ad4 PackedRepeatSky040.p25),
    entry 26 PackedRepeatSky040.p26,
    (PackedSmallSky040.atIndex 80 32 11 5 28 19 0 0xe214adb8fa0a33823a5056ffa604d40300eaa63346ea000 PackedRepeatSky040.p27),
    (PackedSmallSky040.atIndex 80 32 11 5 26 18 0 0xa2cc3ac7c228cc0b6e4350eff29280000033180d6a000 PackedRepeatSky040.p28),
    (PackedSmallSky040.atIndex 80 16 11 6 42 18 0 0x2004b2494d5088ce2002ac67fce4a18000010015651b5328bc00000000c008801280e00025000600436ac3800 0x40000000001c000000000a000000000400000000018000000000800000000001000d8dff718006c4ff68c00361ff886001b07fae3000d81fcd18006befe10c0035efee06001af3f5a3000d75fa3177820ef0400001119c88ca1342491481560c19c2178042240199ec2aba1bbe4b3381ddfc00270001d000130000a0000001ff601fec01fe301fdf03fd903fcf05fc607fbc07fb309faa0bfa00fffd7204c1fffd760431fffd7803a1fffd7a0311fffd7e0281fffd8201f1fffd860161fffd880121fffd8a00e100000000800000000050000000002000000000200000000020000000000000000000003884b0b001452f88e5f3350b5117)⟩
def rows1080_2hpick : ℕ → ℕ := entry 7 PackedRepeatSky040.p8
theorem rows1080_2hvalid : rows1080_2h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_2 = true := by decide +kernel
theorem rows1080_2hcap : rows1080_2h.toRows.guardCheck 100000000 table1080_2.size table1080_2.right table1080_2.h rows1080_2hpick
    5931000 7831000 (table1080_2.moments 2) (table1080_2.moments 3) = true := by decide +kernel
theorem rows1080_2hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_2.size table1080_2.right table1080_2.h 5931000 7831000 (table1080_2.moments 2) (table1080_2.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_2hvalid).guard (by decide) HM rows1080_2hcap
end Iris71.Certificate.Data
end

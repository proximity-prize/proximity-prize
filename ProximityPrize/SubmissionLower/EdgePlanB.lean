import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.FundCodec103
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def extup : Trial := ⟨1469,24,12,216,[6, 3]⟩
def extupH : List (List Window) := [r103 2 0x82018f4133c64182583a0f422003274688024e00f03c07,r103 2 0x820230449bde4184a63a1e022006afe65ec49c00787704,r103 2 0x8202d433cd3241876c3a2fc2200c0ad84ee76200a5be02,r103 1 0x8201071dba9e90600e7e802,r103 2 0x82042b006fae4188b63a380a20133ebc8478ac0129df03,r103 2 0x8204e05e40324188483a354a0815e457c5c83e016bd403,r103 2 0x82059dd470164187ee3a330a0818949b8077e401adcb03,r103 2 0x820664578b924187b23a318a081b71c3b7d7a801efc504,r103 2 0x2820734c3160e4187803a304a081e66a7b9a7760231c004,r103 3 0x20836ee599299062418e8e8382080a655ace3f075839ef4a08217bebd6b74e0273bc04,r103 3 0x2083c8c3222590623c8e8e60820f05dadbde3a073a396e8a0824bb55ed873002b5b905,r103 3 0x208425f0631590623c8e8e60821077123f0a3a0726396e0a20282ff0ead71c02f7b705,r103 3 0x2084869d3a2590623c8e8e6082137682eb0a3a0712396d8a202bbeb41a57080339b505,r103 2 0x8213abd56abe4188f23a398808639c747988e8037be506,r103 2 0x82154c82056e4188f23a3988206bb7655928e803bde506,r103 2 0x8216fd0ab4e64188f23a398a20741d3c9828e803ffe506,r103 2 0x8218bdf1701e4188f23a398a207cd0811fc8e80441e507,r103 2 0x821a8fab20c64188f23a398a2085d37d1628e80483e507,r103 2 0x821c72a09bf64188f23a398a208f2841eae8e804c5e507,r103 2 0x821e672f970a4188f23a398a2098d0ac63f8e80507e508,r103 2 0x82206dab948e4188f23a398a20a2ce689968e80549e508,r103 2 0x8222865ec6a24188f23a398a20ad22f5d078e8058be508,r103 2 0x8224b18ae4be4188f23a398a20b7cfaa2d98e805cde509,r103 2 0x8226ef69f3b64188f23a398a20c2d5b63398e8060fe509,r103 2 0x8229402eff424188f23a398a20ce36280d68e80651e509,r103 2 0x2822ba406c50e4188f23a398a20d9f1ee9e18e80693e50a,r103 2 0x28a2e1b18518e4188f23a398c20e609dc57e8e806d5e50a,r103 2 0x28a30a5858ee64188f23a398a21025233b168e80717e50a,r103 2 0x30a33436bc6de4188f23a398a210fc8c16968e80759e50b,r103 2 0x30c35f4e4188e4188f23a398a211da0636a78e8079be50b,r103 2 0x30c38ba03e26a4188f23a398a212bd9a75c18e807dde50b,r103 2 0x30c3b92dd22164188f23a398a213a7507f8f8e8081fe50c,r103 2 0x30c3e7f7eca424188f23a398a214972eec558e80861e50c,r103 2 0x30c417ff510064188f23a398a2158d3b59db8e808a3e50c,r103 2 0x30c449449b00a4188f23a398a216897a82148e808e5e50d,r103 2 0x30c47bc842c9e4188f23a398a2978bf04fb78e80927e50d,r103 2 0x38c4af8aa05424188f23a398a298949ff0dd8e80969e50d,r103 2 0x38c4e48bee8664188f23a398a299a38be7ed8e809abe50e,r103 2 0x38c51acc4dfea4188f23a398a29ab8b61ae38e809ede50e,r103 2 0x38e5524bc78e64188f23a398a29bd41fe1238e80a2fe50e,r103 2 0x38e58b0a4e74e4188f23a398a29cf5ca0ffc8e80a71e50f,r103 2 0x38e5c507c25de4188f23a398a29e1db505f68e80ab3e50f,r103 2 0x38e60043f129a4188f23a398c29f4be0b5098e80af5e50f,r103 2 0x38e63cbe988624188f23a398c2a0804cabd58e80b37e510,r103 2 0x38e67a77675e24188f23a398c2a1baf81e038e80b79e510,r103 2 0x38e6b96dff2124188f23a398c2a2fbe1ebc98e80bbbe510,r103 2 0x38e6f9a1f4eae4188f23a398c2a44308a8c18e80bfde511,r103 2 0x38e73b12d28b64188f23a398c2a5906aa2138e80c3fe511,r103 2 0x38e77dc01774e4188f23a398a2a7fc53ec978e80c81e511,r103 2 0x38e7c1a93991e4188f23a398a2a95e313b918e80cc3e512,r103 2 0x38e806cda60464188f23a398a32ac663f2a48e80d05e512,r103 2 0x38e84d2cc1d424188f23a398a32c34e98fed8e80d47e512,r103 2 0x38e894c5ea89e4188f23a398a32da9bf5ec78e80d89e513,r103 2 0x38e8dd9876bb64188f23a398c32f24e27b7a8e80dcbe513,r103 2 0x40e927a3b68b64188f23a398c330a64fd6818e80e0de513,r103 2 0x40e972e6f41c24188f23a398c3322e0437968e80e4fe514,r103 2 0x40e9bf6173f564188f23a398c333bbfc406a8e80e91e514,r103 2 0x40ea0d12756364188f23a398c33550346f258e80ed3e514,r103 2 0x40ea5bf932cbe4188f23a398c336eaa920af8e80f15e515,r103 2 0x40eaac14e1f9a4188f23a398c3388b5692c28e80f57e515,r103 2 0x410afd64b462e4188f23a398c3ba3238e5cc8e80f99e515,r103 2 0x410b4fe7d768a4188f23a398c3bbdf4c1eaa8e80fdbe516,r103 2 0x410ba39d748ea4188f23a398c3bd928c283e8e8101de516,r103 2 0x410bf884b1b1a4188f23a398c3bf4bf4d4da8e8105fe516,r103 2 0x410c4e9cb134e4188f23a398c3c10b81df998e810a1e517,r103 2 0x410ca5e4922d64188f23a398c3c2d12eed8b8e810e3e517,r103 2 0x410cfe5b708a64188f23a398c4449cf78ed58e81125e517,r103 2 0x410d58006537a4188f23a398c4466ed73fb28e81167e518,r103 2 0x410db2d2863e24188f23a398c44846c9695d8e811a9e518,r103 2 0x410e0ed0e6e2a4188f23a398c44a24c962ed8e811ebe518,r103 2 0x410e6bfa97bf64188f23a398c44c08d2721b8e8122de519,r103 2 0x410eca4ea6dda4188f23a398c44df2dfcbf68e8126fe519,r103 2 0x410f29cc1fcc24188f23a398c4cfe2ec958f8e812b1e519,r103 2 0x410f8a720bb2e4188f23a398c4d1d8f3e48e8e812f3e51a,r103 2 0x410fec3f7166e4188f23a398c4d3d4f0bfc18e81335e51a,r103 2 0x49104f33557a64188f23a398c555d6de1f9d8e81377e51a,r103 2 0x4910b34cba4d24188f23a398c557deb6eeb88e813b9e51b,r103 2 0x4931188aa019a4188f23a398c559ec760a308e813fbe51b,r103 2 0x49317eec0503e4188f23a398c5dc001642138e8143de51b,r103 2 0x4931e66fe52324188f23a398c5de199259be8e8147fe51c,r103 2 0x49324f153a8ee4188f23a398c66038e5082d8e814c1e51c,r103 2 0x4932b8dafd66e4188f23a398e6625e08f8488e81503e51c,r103 2 0x493323c023dd24188f23a398c6654e57a56e8e81545e51d,r103 2 0x49338fc3a23de4188f23a398e6e782f269f58e81587e51d,r103 2 0x4933fce46af764188f23a398e769bd581ac08e815c9e51d,r103 3 0x144d1ac85ba8090623c8e8e638f6e60a583ca3a08d43978ce7ea8f3a90d18ca160be21e,r103 3 0x1455369e66ff590623c8e8e638d7616e9747e3a082039744c7e403191ee1816164dd01e,r103 3 0x145552baf802090623c8e8e638d898259b9fe3a0762396f8c7dc938cb1cf758168fbd1e,r103 3 0x14556f1dc97cd90623c8e8e638d9f078778de3a06fe396d0c85952aacfd36f416d1b31f,r103 3 0x14558bc695cbe90623c8e8e638fc3dc39bd3a3a063639680c8509d885b6762c17139f1f,r103 3 0x1655a8b516dbb90623c8e8e6391de509951623a05d5795f0c8475523dd985d557557b1f,r103 3 0x165dc5e9062a690623c8e8e6395e7d9ebcfb63a05e5f956cc8c170c8d82c5e5d7975a20,r103 4 0x59778d88732024188f23a398e47bcff8a3af8e81810e59b32549e8c20fd17e85f66689988b61db70e4c5f657d92520,r103 2 0x597804804d5fa4188f23a398e4ebb6e3a0af8ee23b8e520,r103 2 0x61787c8a8842a4188f23a398e56dcbb066ac8ee23b8e521,r103 2 0x6198f5a602f524188f23a399056fe533c6378ee23b8e521,r103 2 0x61996fd19af564188f23a3998be487fc8c6f8ee23b8e521]
def extupF : List (List Window) := [r103 1 0x7401,r103 1 0x7402,r103 1 0x7402,r103 1 0x7402,r103 1 0x7403,r103 1 0x7403,r103 1 0x7403,r103 1 0x7404,r103 1 0x7404,r103 1 0x7404,r103 1 0x7405,r103 1 0x7405,r103 1 0x7405,r103 1 0x7406,r103 1 0x7406,r103 1 0x7406,r103 1 0x7407,r103 1 0x7407,r103 1 0x7407,r103 1 0x7408,r103 1 0x7408,r103 1 0x7408,r103 1 0x7409,r103 1 0x7409,r103 1 0x7409,r103 1 0x740a,r103 1 0x740a,r103 1 0x2206a7518f4f47e0717740a,r103 1 0x2206f5f95bb947e0759740b,r103 1 0x2207465c7e0a47e079b740b,r103 1 0x2207987e312f47e07dd740b,r103 1 0x2207ec6138f647e081f740c,r103 1 0x22084207e8f847e0861740c,r103 1 0x220899742b2d47e08a3740c,r103 1 0x2208f2a7862b47e08e5740d,r103 1 0x22094da3230947e0927740d,r103 1 0x2209aa67d2ed47e0969740d,r103 1 0x220a08f6144747e09ab740e,r103 1 0x220a694e17b547e09ed740e,r103 1 0x220acb6fc49747e0a2f740e,r103 1 0x220b2f5abd6047e0a71740f,r103 1 0x220b950e639147e0ab3740f,r103 1 0x220bfc89db7647e0af5740f,r103 1 0x220c65cc0fa347e0b377410,r103 1 0x220cd0d3b42947e0b797410,r103 1 0x220d3d9f499b47e0bbb7410,r103 1 0x220dac2d1fd947e0bfd7411]
theorem extupOK : Trimmed extup 0 0 := Quick.trimTest.sound (M:=extupH) (N:=extupF) (by decide +kernel)
theorem Passextup.valid : extup.Checked := extupOK.checked
theorem extup_small {b u : ℕ} (h : possible extup b u) : graphI b u (extup.price u) true :=
  of_decide_eq_true (limits_sound (by decide +kernel : limits extup (fun e v => decide (graphI e v (extup.price v) true)) = true) h)
def extnext : Trial := ⟨882,24,12,56,[4, 3]⟩
def extnextH : List (List Window) := [r103 2 0x820135a0611241847e3a1d022003657a25247400a07305,r103 1 0x820074ae16939060078e804,r103 2 0x8202360be0ea4188b63a380a200a36e94c98ac00a5df02,r103 2 0x8202be1eae5e4188023a338a080c1ae684a7f800e7cd02,r103 2 0x82034d9528fe41878a3a308a080e12f74a87800129c103,r103 2 0x28203e5c534364187303a2e4a08101c3b152726016bb803,r103 3 0x2081f1bb04d890623c8e8e608207b87e633e3a06f4396cca08124939d0f6ea01adb203,r103 3 0x208235cabc2990623c8e8e608208c65370963a06c2396b8a08148bdff7c6b801efad04,r103 3 0x20827d1515e990623c8e8e608209e0d7c3e63a06a4396aca081700afab269a0231aa04,r103 3 0x2082c7db82cc90623c8e8e60820b090d5cfa3a0690396a4a0819a1aec156860273a804,r103 3 0x208316585bb790623c8e8e60820c3fda7f5e3a087a39768a0837df94fb887002b5d905,r103 3 0x208368bf53e590623c8e8e60820d860b69163a087039764a083d73562c886602f7d805,r103 3 0x2083bf3df6c690623c8e8e60821008fbbf9e3a08b639780c204a56b33fe8ac0339df05,r103 3 0x208419fc2ce690623c8e8e6082118615b52e3a08b639780c205134cca198ac037bdf06,r103 3 0x2084791cc2df90623c8e8e60821314d704563a08b639780c2058635ad388ac03bddf06,r103 3 0x2084dcbdede990623c8e8e608214b5c261263a08c039784e206030967098b603ffe006,r103 3 0x208544f9caae90623c8e8e6082166949da023a08d43978ce2068b64708a8ca0441e207,r103 3 0xa285b1e6d41b90623c8e8e6082182fd0927e3a08d43978d02070fc859748ca0483e207,r103 3 0xa286239850c490623c8e8e60821a09ac62023a08de397910207a01829cc8d404c5e307,r103 3 0xc3069a1eb63e90623c8e8e60821bf72752563a08e83979522083745a5d28de0507e408,r103 3 0xc3071588025b90623c8e8e628a1df880fc623a08e8397952208cdf6a2c08de0549e408,r103 2 0x30c1e57802a6e4188f23a399420972b60ed48e8058be508,r103 2 0x38c206cc3097e4188f23a399420a15e9ef9c8e805cde509,r103 2 0x38e229609e26e4188f23a399220abf2257928e8060fe509,r103 2 0x38e24d370373a4188f23a399220b6e68f7df8e80651e509,r103 2 0x40e27250c8c564188f23a399220c23c5e2b48e80693e50a,r103 2 0x410298af10c464188f23a399220cdf3fbdee8e806d5e50a,r103 2 0x4102c052c15b64188f23a398e20e7107ac9c8e80717e50a,r103 2 0x4102e93c8b6a24188f23a398e20f4220dc248e80759e50b,r103 2 0x4903136cf16e24188f23a398e290199e78148e8079be50b,r103 2 0x49033ee44d4824188f23a398e290f783df0a8e807dde50b,r103 2 0x49036ba2d53be4188f23a398e291dbd397708e8081fe50c,r103 2 0x490399a8a040a4188f23a398e292c68f68118e80861e50c,r103 2 0x4903c8f5a9c324188f23a398e293b7b86db58e808a3e50c,r103 2 0x4903f989d4e224188f23a398e294af4f2e0a8e808e5e50d,r103 2 0x49042b64ef41a4188f23a398e295ad53a8468e80927e50d,r103 2 0x49045e86b37ce4188f23a398e296b1c563b98e80969e50d,r103 2 0x490492eecb46e4188f23a398e297bca37c9a8e809abe50e,r103 2 0x4904c89cd14464188f23a398e298cdecaf4a8e809ede50e,r103 3 0x12413fe414aa590623c8e8e630c57dc40aace3a08de39790c299b119cdc88d40a2fe30e,r103 2 0x490537c8d0a224188f23a398e29b03b9ae998e80a71e50f,r103 2 0x49057145c18de4188f23a398e31c283968128e80ab3e50f,r103 2 0x4905ac06921364188f23a398e31d531c23838e80af5e50f,r103 2 0x4905e80aa61264188f23a398e31e845f3cfd8e80b37e510,r103 2 0x49062551597724188f23a398e31fbbffdd0b8e80b79e510,r103 2 0x410663da00f664188f23a398c320f9fafd628e80bbbe510,r103 2 0x4106a3a3eab0e4188f23a398c3223e4d6d038e80bfde511,r103 2 0x4106e4ae5ec3e4188f23a398c32388f3d3e98e80c3fe511,r103 2 0x410726f89fc8a4188f23a398c325d135a2878e80c81e511,r103 2 0x41076a81eb4664188f23a398c3273046d6b58e80cc3e512,r103 2 0x4107af497a15a4188f23a398c32895c3d6a38e80d05e512,r103 2 0x4107f54e80b824188f23a398c3aa01a8c9958e80d47e512,r103 2 0x41083c902fa864188f23a398c3ab73f1bad88e80d89e513,r103 2 0x4108850db39f24188f23a398c3acec9a9bbd8e80dcbe513,r103 2 0x4108cec635d1a4188f23a398c3ae6b9f45648e80e0de513,r103 2 0x410919b8dc27e4188f23a398c3aff0fb7a538e80e4fe514,r103 2 0x410965e4c96f64188f23a398c3b17caae7e98e80e91e514,r103 2 0x4109b3491d8664188f23a398c4330ea927a28e80ed3e514,r103 2 0x410a01e4f582e4188f23a398c434a6f1c0428e80f15e515,r103 2 0x410a51b76bd664188f23a398c436458026de8e80f57e515,r103 2 0x410aa2bf986ce4188f23a398c437ea4fbfcd8e80f99e515,r103 2 0x410af4fc90c924188f23a398c439955bdf7d8e80fdbe516,r103 2 0x410b486d681da4188f23a398c43b469fcb388e8101de516,r103 2 0x410b9d112f63a4188f23a398c4bcfe16b9d28e8105fe516,r103 2 0x410bf2e6f56f24188f23a398c4bebbbbd4468e810a1e517,r103 2 0x410c49edc70124188f23a398c4c07f8a364a8e810e3e517,r103 2 0x410ca224aed7e4188f23a398c542497ceec88e81125e517,r103 2 0x40ecfb8ab5bda4188f23a398c544198f005a8e81167e518,r103 2 0x40ed561ee29624188f23a398c545efbb61af8e811a9e518,r103 2 0x40edb1e03a6924188f23a398c5c7cbfcfded8e811ebe518,r103 2 0x410e0ecdc06ee4188f23a398c5c9ae4eb5068e8122de519,r103 2 0x410e6ce67617e4188f23a398c5cb96ab5c068e8126fe519,r103 2 0x410ecc295b1724188f23a398c64d850dbd5a8e812b1e519,r103 2 0x410f2c956d6824188f23a398c64f7970990f8e812f3e51a,r103 2 0x410f8e29a956a4188f23a398c6d173cea5108e81335e51a,r103 2 0x410ff0e5098424188f23a398c75374228d528e81377e51a,r103 2 0x411054c686ee64188f23a398c7557a66f40b8e813b9e51b,r103 2 0x4110b9cd18f364188f23a398c857869671d98e813fbe51b,r103 2 0x41111ff7b55524188f23a398c8d998ab95e68e8143de51b,r103 2 0x41118745503ee4188f23a398c95bb0a0e6118e8147fe51c,r103 2 0xb1cd32d8660ea41883e3a350c9d639bace0983414c1d31c,r103 2 0xb1ad8a27e7d4e4187443a2eca9cd60e08aa373a1503ba1c,r103 2 0xb1adef94e09724187443a2ecaa4fada4e54f73a1545ba1d,r103 2 0xb20f8225609524186363a280aa4512cf630662c15879f1d,r103 3 0x1044e72c4d30790623c8e8e63119d01fad90a3a0572795e0cab98f3d480057255c9771d,r103 3 0x104502ae9dacf90623c8e8e6395a5fcbc1d2a3a0582f9548cb3353013719582d60b511e,r103 2 0x411479df38b1e4188f23a398e45b8c3002258ee23b8e51e,r103 2 0x4114ea1e628524188f23a398e45d7e377bdd8ee23b8e51e,r103 2 0x41155b76da7064188f23a398e4df751a75738ee23b8e51f,r103 2 0x4115cde7853224188f23a398e4e170d3f7128ee23b8e51f,r103 2 0x4116416f460364188f23a398e4e3715f019d8ee23b8e51f,r103 2 0x4116b60cfe99a4188f23a398e4e576b68eb48ee23b8e520,r103 2 0x41172bbf8f25a4188f23a398e56780d590bb8ee23b8e520,r103 2 0x4937a285d654a4188f23a398e5698fb6f2da8ee23b8e520,r103 2 0x49381a5eb14ea4188f23a398e56ba35599078ee23b8e521,r103 2 0x49389348fbb7a4188f23a398e5edbbac60048ee23b8e521,r103 2 0x49390d438fae24188f23a39929e2fd2a2e028ee23b8e521]
def extnextF : List (List Window) := [r103 1 0x7401,r103 1 0x7402,r103 1 0x7402,r103 1 0x7402,r103 1 0x7403,r103 1 0x7403,r103 1 0x7403,r103 1 0x7404,r103 1 0x7404,r103 1 0x7404,r103 1 0x7405,r103 1 0x7405,r103 1 0x7405,r103 1 0x7406,r103 1 0x7406,r103 1 0x7406,r103 1 0x7407,r103 1 0x7407,r103 1 0x7407,r103 1 0x7408,r103 1 0x7408,r103 1 0x20842233046647e058b7408,r103 1 0x22046096985547e05cd7409,r103 1 0x2204a0cc17af47e060f7409,r103 1 0x2204e2d8710c47e06517409,r103 1 0x220526bfdc1e47e0693740a,r103 1 0x22056c85e7da47e06d5740a,r103 1 0x2205b42d87c547e0717740a,r103 1 0x2205fdb9204747e0759740b,r103 1 0x2206492a921d47e079b740b,r103 1 0x2206968344e447e07dd740b,r103 1 0x2206e5c430d247e081f740c,r103 1 0x220736ede79947e0861740c,r103 1 0x22078a009c9547e08a3740c,r103 1 0x2207defc2c3c47e08e5740d,r103 1 0x220835e022ee47e0927740d,r103 1 0x22088eabc32347e0969740d,r103 1 0x2208e95e0b1247e09ab740e,r103 1 0x220945f5b9cc47e09ed740e,r103 1 0x2209a47153e547e0a2f740e,r103 1 0x220a04cf27ac47e0a71740f,r103 1 0x220a670d510147e0ab3740f,r103 1 0x220acb29bcc747e0af5740f,r103 1 0x228b31222c1147e0b377410,r103 1 0x228b98f436f447e0b797410,r103 1 0x228c029d4f2047e0bbb7410,r103 1 0x228c6e1ac23047e0bfd7411]
theorem extnextOK : Trimmed extnext 0 0 := Quick.trimTest.sound (M:=extnextH) (N:=extnextF) (by decide +kernel)
theorem Passextnext.valid : extnext.Checked := extnextOK.checked
theorem extnext_small {b u : ℕ} (h : possible extnext b u) : graphI b u (extnext.price u) true :=
  of_decide_eq_true (limits_sound (by decide +kernel : limits extnext (fun e v => decide (graphI e v (extnext.price v) true)) = true) h)
end Aster71.Tests
namespace Aster71.Biv
def edge_twin_24_13_data : List TwinStep := [
  ⟨3900866,773,328,638,3,175,2,16,1071,361723384132⟩,
  ⟨4628575,789,356,659,3,181,2,4,345,118006910281⟩,
  ⟨5910908,691,316,545,1,162,1,1,161,27390813388⟩,
  ⟨6597988,439,253,440,3,190,1,1,0,4541112666⟩]
theorem edge_twin_24_13 : Contact.TwinPlan 24 13 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_24_13_data) (by decide +kernel)
def edge_twin_25_13_data : List TwinStep := [
  ⟨3686507,693,285,553,2,175,2,16,757,223598984717⟩,
  ⟨4780331,1447,645,1203,5,180,2,1,1137,346789160777⟩,
  ⟨6079963,691,316,546,1,163,1,1,159,27524667468⟩,
  ⟨6776312,439,253,443,3,190,1,1,0,4618132342⟩]
theorem edge_twin_25_13 : Contact.TwinPlan 25 13 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_25_13_data) (by decide +kernel)
def edge_twin_27_12_data : List TwinStep := [
  ⟨4369428,670,304,547,2,178,2,128,7335,2010760996894⟩,
  ⟨4867736,670,304,547,2,160,1,1,104,19877280902⟩,
  ⟨6154800,573,313,486,2,160,1,1,80,15930779287⟩,
  ⟨6954636,528,302,546,4,190,1,1,0,9465881904⟩]
theorem edge_twin_27_12 : Contact.TwinPlan 27 12 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_27_12_data) (by decide +kernel)
def edge_twin_28_12_data : List TwinStep := [
  ⟨4653598,681,313,553,2,181,2,16,991,276990880212⟩,
  ⟨6033965,572,299,454,1,160,1,1,101,16385694948⟩,
  ⟨7132183,573,322,541,3,156,1,1,47,15278337409⟩,
  ⟨7132960,459,259,399,1,190,1,1,0,5793197136⟩]
theorem edge_twin_28_12 : Contact.TwinPlan 28 12 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_28_12_data) (by decide +kernel)
def edge_twin_29_12_data : List TwinStep := [
  ⟨4798540,677,303,552,2,183,2,8,439,128493814177⟩,
  ⟨6197493,572,299,455,1,160,1,1,101,16430733072⟩,
  ⟨7310496,573,322,544,3,156,1,1,43,15212670968⟩,
  ⟨7311284,459,259,400,1,190,1,1,0,5883011627⟩]
theorem edge_twin_29_12 : Contact.TwinPlan 29 12 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_29_12_data) (by decide +kernel)
def edge_twin_30_12_data : List TwinStep := [
  ⟨4943482,685,314,559,2,184,2,1,62,17963036224⟩,
  ⟨6361020,572,299,456,1,161,1,1,100,16538929315⟩,
  ⟨7488810,573,322,547,3,156,1,1,40,15212178796⟩,
  ⟨7489608,459,259,401,1,190,1,1,0,5972392356⟩]
theorem edge_twin_30_12 : Contact.TwinPlan 30 12 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_30_12_data) (by decide +kernel)
def edge_twin_31_12_data : List TwinStep := [
  ⟨5088423,685,313,559,2,186,2,1,60,17891103562⟩,
  ⟨6524547,572,299,457,1,161,1,1,100,16585241255⟩,
  ⟨7667123,573,322,550,3,156,1,1,36,15165285358⟩,
  ⟨7667932,459,259,402,1,190,1,1,0,6061339931⟩]
theorem edge_twin_31_12 : Contact.TwinPlan 31 12 162900000000000000 182 76 :=
  twinTest.sound (xs:=edge_twin_31_12_data) (by decide +kernel)

end Aster71.Biv
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section

namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Clipped Bevel
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

def edgeCore (b u : ℕ) := (u = 12 ∧ 27 ≤ b ∧ b ≤ 31) ∨ (u = 13 ∧ 24 ≤ b ∧ b ≤ 25)
instance {b u : ℕ} : Decidable (edgeCore b u) := by unfold edgeCore; infer_instance

section EdgeSelect
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {a b c d e i j k l m n p q r s t u v w : ℕ}
  {f g h : Polynomial Φ} {x y z : Φ}
  {μ τ κ : ℚ} {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {family : Family} {J : K → Coord → E} {I₀ : Finset K}
  {B₁ : Box Coord} {u₁ : ℕ}
  {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]

theorem bounds_edge (hp : edgeCore b u₁) :
    2≤b ∧ b≤39 ∧ 5≤u₁ ∧ u₁≤13 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤76 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧ 7≤vertical u₁) := by
  rcases hp with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel

theorem price_le_edge (hp : edgeCore b u₁) (a w : ℕ) :
    price b u₁ a w ≤ 1000000*(bill b u₁ a w:ℚ) := by
  have he := gross_identity (bounds_edge hp).2.2.2.2.2.1.le a w
  have hh : (gross b u₁ a w:ℚ) ≤ 36000000*(bill b u₁ a w:ℚ) := by
    exact_mod_cast (show gross b u₁ a w ≤ 36000000*bill b u₁ a w by unfold bill;omega)
  linarith only [he,hh]

private theorem wideCore_clear_edge (hp : edgeCore b u₁) :
    13700000000000*(vertical u₁)^2*b ≤ 1000000*(cash b u₁+18) := by
  rcases hp with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel

theorem tile_rates_edge (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : edgeCore b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht₀ : 1 < I₀.card) (ht : 13700000000000*(vertical u₁)^2*b < I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117540/(6:ℚ)) := by
  obtain ⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩ := bounds_edge hp
  have hu : u₁ ≠ 5 := by unfold edgeCore at hp; omega
  obtain ⟨h₃,h₄,h₅⟩ := hg hu
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)

theorem regular_edge (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117540/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht' : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by
    exact_mod_cast (clear_price h g hn hx).1
  have ht := (wideCore_clear_edge hp).trans_lt ht'
  have ht₀ : 1 < (clearSet H J I₀).card := by
    have h₀ := (clear_price h g hn hx).2.1
    omega
  have hh := h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds_edge hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates_edge hh g hp hB ht₀ ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem Slash.toll_edge (hp : edgeCore b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ hτ) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

theorem SlashF.toll_edge (hp : edgeCore b u) (hl : l<18000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

theorem select_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_edge hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    have hne : u₁ ≠ 5 := by unfold edgeCore at hp; omega
    rw [radius, if_neg hne]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds_edge hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_edge hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    have hne : u₁ ≠ 5 := by unfold edgeCore at hp; omega
    rw [radius, if_neg hne]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds_edge hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll_edge hp page.bound hμ hk).not_gt
      (select_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll_edge hp page.bound hμ hk₀ hk).not_gt
      (selectBF_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
end EdgeSelect

section EdgeHalt
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k}
  {a b c d e h i j l m n p q r s t u v w : ℕ} {μ : I → ℕ}
  {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {y : Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.further_edge (τ : Trace ρ fam D S)
    (hu : Raw.index H ≤ 14)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => m-e*μ i) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47253*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard; split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  by_cases hh8 : Raw.index H ≤ 8
  · exact ctx.triangle hne hzero hh8 hε τ.nonzero
      (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
      (τ.cost_eq ha hc a) h₁ h₂ hy
  rw [hazard,if_neg (by omega : Raw.index H ≠ 5)] at h₂
  exact ctx.triangle_four hne hzero hu τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy

def EdgePlan (b u : ℕ) := ∀ h L g, h ≤ 1007 → (131071+h)*b ≤ L → L ≤ (b+u)*178324 → g ≤ u →
    ∃ a w l d c, Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem Trace.haltB_edge (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hr : Rich fam jets R H (income H.totalDegree (Raw.index H)))
    (hecore : edgeCore H.totalDegree (Raw.index H))
    (hp : EdgePlan H.totalDegree (Raw.index H)) : False := by
  have hu : Raw.index H ≤ 14 := by unfold edgeCore at hecore; omega
  have hhigh : slice H.totalDegree (Raw.index H) (256+H.totalDegree) (111+Raw.index H) <
      income H.totalDegree (Raw.index H) := by
    generalize H.totalDegree = b at hecore ⊢
    generalize Raw.index H = u at hecore ⊢
    rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hhigh.not_ge (Inlet.tall_cost hr g he.le hd τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
      (altitude_degree d hr.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hfw : start (Raw.index H) ≤ Banner.width (toE H) := by
    have hu5 : Raw.index H ≠ 5 := by unfold edgeCore at hecore; omega
    rw [start,ite_eq_right hu5]
    exact Plane.partial_width hr.full.derivative
  have hq := (Banner.width_bound (toE H)).trans hr.full.index.le
  obtain ⟨r,hr',hs⟩ := p.supply _ hfw hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hr.full.prime
  choose μ hμ using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hr.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectB_edge hr.full table hr.large hecore (hr.toAtom.short g.seed) hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further_edge hu hμ hφ hallow hy hz h₁ h₂)


private def ns_ext_12_27_lo : List Swell.Node := [⟨29,17400336⟩,⟨114,17441494⟩,⟨257,17510988⟩,⟨457,17608712⟩,⟨714,17608712⟩,⟨1029,17609060⟩,⟨1400,17625807⟩,⟨1829,17655076⟩,⟨2314,17700879⟩,⟨2857,17768027⟩,⟨3457,17861482⟩,⟨4114,17986634⟩,⟨4829,18149376⟩,⟨4978,18186710⟩,⟨5600,18355050⟩,⟨6429,18610010⟩,⟨7314,18919347⟩,⟨8257,19289211⟩,⟨9257,19724330⟩,⟨9956,20053251⟩,⟨10314,20229242⟩,⟨11429,20808407⟩,⟨12600,21464019⟩,⟨13829,22199713⟩,⟨14933,23137717⟩,⟨15114,23300313⟩,⟨16457,24518899⟩,⟨17857,25808787⟩,⟨19314,27168364⟩,⟨19911,27729721⟩,⟨20829,28597137⟩,⟨22400,30091943⟩,⟨24029,31653558⟩,⟨24889,32482025⟩,⟨25714,33279080⟩,⟨27457,34969577⟩,⟨29257,36723334⟩,⟨29867,37319254⟩,⟨31114,38539694⟩,⟨33029,40419066⟩,⟨34844,42205263⟩,⟨35000,42358988⟩,⟨37029,44360987⟩,⟨39114,46422707⟩,⟨39822,47123708⟩,⟨41257,48545787⟩,⟨43457,50728942⟩,⟨44800,52063227⟩,⟨45714,52971910⟩,⟨48029,55275455⟩,⟨49778,57017523⟩,⟨50400,57637382⟩,⟨52829,60059500⟩,⟨54756,61982564⟩,⟨55314,62539653⟩,⟨57857,65079693⟩,⟨59733,66954656⟩,⟨60457,67678493⟩,⟨63114,70335937⟩,⟨64711,71933930⟩,⟨65829,73052923⟩,⟨68600,75827355⟩,⟨69689,76918056⟩,⟨71429,78661153⟩,⟨74314,81552236⟩,⟨74667,81906056⟩,⟨77257,84502540⟩,⟨79644,86896195⟩,⟨80257,87511002⟩,⟨83314,90577564⟩,⟨84622,91889920⟩,⟨86429,93703179⟩,⟨89600,96885794⟩]
private theorem card_ext_12_27_lo : Swell.Card 27 12 110000 44800 244493 944 9818433985036028750991 := by
  have hp : Swell.pageMix 27 12 110000 44800 244493 944 0 17386319 ns_ext_12_27_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_27_lo : Bevel.Coverage 27 12 110000 44800 44800 44800 12 12 244493 944 9818433985036028750991 3538917 3880528 0 12 :=
  Bevel.agree (xs:=[⟨101684,950,3862814,6667862752432554965,0⟩,⟨101647,944,3880527,6682194470808967968,0⟩]) (by decide +kernel)

private def ns_ext_12_27_hi : List Swell.Node := [⟨39,16671994⟩,⟨156,16728753⟩,⟨352,16857029⟩,⟨625,16858191⟩,⟨977,16866370⟩,⟨1406,16886483⟩,⟨1914,16924638⟩,⟨2500,16987803⟩,⟨3164,17083866⟩,⟨3906,17221454⟩,⟨4727,17543583⟩,⟨5625,17984108⟩,⟨6602,18530141⟩,⟨7656,19185955⟩,⟨8789,19955647⟩,⟨10000,20839323⟩,⟨11250,21805159⟩,⟨11289,21836051⟩,⟨12656,22943806⟩,⟨14102,24160789⟩,⟨15625,25482393⟩,⟨16875,26591633⟩,⟨17227,26907405⟩,⟨18906,28431243⟩,⟨20664,30053140⟩,⟨22500,31769874⟩,⟨24414,33579389⟩,⟨26406,35479887⟩,⟨28125,37131441⟩,⟨28477,37470770⟩,⟨30625,39548761⟩,⟨32852,41714623⟩,⟨33750,42590774⟩,⟨35156,43965401⟩,⟨37539,46302176⟩,⟨39375,48107695⟩,⟨40000,48723218⟩,⟨42539,51227874⟩,⟨45000,53661169⟩,⟨45156,53815577⟩,⟨47852,56486826⟩,⟨50625,59239211⟩,⟨53477,62074341⟩,⟨56250,64834525⟩,⟨56406,64989899⟩,⟨59414,67987588⟩,⟨61875,70442429⟩,⟨62500,71066160⟩,⟨65664,74225389⟩,⟨67500,76059784⟩,⟨68906,77465079⟩,⟨72227,80786052⟩,⟨73125,81684410⟩,⟨75625,84186154⟩,⟨78750,87314749⟩,⟨79102,87667245⟩,⟨82656,91227198⟩,⟨84375,92949654⟩,⟨86289,94867906⟩,⟨90000,98588267⟩]
private theorem card_ext_12_27_hi : Swell.Card 27 12 110000 45000 224000 730 10217496974298560324546 := by
  have hp : Swell.pageMix 27 12 110000 45000 224000 730 0 16653123 ns_ext_12_27_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_27_hi_part0 : Bevel.Coverage 27 12 110000 45000 45000 45000 12 12 224000 730 10217496974298560324546 3880528 4950241 0 12 :=
  Bevel.agree (xs:=[⟨101791,924,3993346,6837886821865600350,0⟩,⟨102495,925,4124555,6950665084345735871,0⟩,⟨102846,911,4257227,7063458819708563383,0⟩,⟨103165,897,4387682,7174511944395489071,0⟩,⟨103908,899,4525042,7292935816826051123,0⟩,⟨104275,886,4665837,7412624984121056639,0⟩,⟨104629,873,4808168,7533718305756526649,0⟩,⟨104961,860,4950240,7654695925032213175,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_hi_part1 : Bevel.Coverage 27 12 110000 45000 45000 45000 12 12 224000 730 10217496974298560324546 4950241 6155681 0 12 :=
  Bevel.agree (xs:=[⟨105265,847,5090780,7774502112071065651,0⟩,⟨106055,850,5238208,7901463366874184341,0⟩,⟨106403,838,5387770,8028726640554397571,0⟩,⟨106737,826,5538653,8157186386532013434,0⟩,⟨107089,815,5690878,8286908044308485242,0⟩,⟨107427,804,5844161,8417577613674571174,0⟩,⟨107748,793,5997873,8548671351484428327,0⟩,⟨108555,796,6155680,8684711105494384293,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_hi_part2 : Bevel.Coverage 27 12 110000 45000 45000 45000 12 12 224000 730 10217496974298560324546 6155681 6955027 0 12 :=
  Bevel.agree (xs:=[⟨108913,786,6315616,8820993028556602234,0⟩,⟨109225,775,6477508,8958838024404984275,0⟩,⟨109600,766,6641256,9098515521079900202,0⟩,⟨109928,756,6806877,9239696458581485989,0⟩,⟨110204,747,6955026,9366033373825664500,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_hi : Bevel.Coverage 27 12 110000 45000 45000 45000 12 12 224000 730 10217496974298560324546 3880528 6955027 0 12 :=
  ((cov_ext_12_27_hi_part0.join cov_ext_12_27_hi_part1).join cov_ext_12_27_hi_part2)

theorem plan_ext_12_27 : EdgePlan 27 12 := by
  intro h L g hh hd hl hg
  by_cases he : L < 3880528
  · exact ⟨_,_,_,_,_,card_ext_12_27_lo,cov_ext_12_27_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_12_27_hi,cov_ext_12_27_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_12_28_lo : List Swell.Node := [⟨30,17219458⟩,⟨118,17262094⟩,⟨266,17334074⟩,⟨474,17435811⟩,⟨740,17435811⟩,⟨1066,17435811⟩,⟨1451,17445851⟩,⟨1895,17478103⟩,⟨2398,17528433⟩,⟨2960,17601828⟩,⟨3582,17703895⟩,⟨4263,17840308⟩,⟨5003,18017102⟩,⟨5158,18057827⟩,⟨5802,18240438⟩,⟨6661,18516798⟩,⟨7579,18851889⟩,⟨8556,19251348⟩,⟨9592,19720325⟩,⟨10316,20074149⟩,⟨10687,20263364⟩,⟨11842,20884861⟩,⟨13056,21587414⟩,⟨14329,22373315⟩,⟨15473,23356950⟩,⟨15661,23527994⟩,⟨17052,24804972⟩,⟨18503,26155426⟩,⟨20013,27576856⟩,⟨20631,28162588⟩,⟨21582,29067857⟩,⟨23210,30627198⟩,⟨24897,32253804⟩,⟨25789,33117610⟩,⟨26644,33947713⟩,⟨28450,35707147⟩,⟨30315,37531400⟩,⟨30947,38151055⟩,⟨32239,39419858⟩,⟨34223,41372971⟩,⟨36104,43229239⟩,⟨36266,43389293⟩,⟨38368,45468417⟩,⟨40529,47609987⟩,⟨41262,48337224⟩,⟨42749,49813690⟩,⟨45029,52080249⟩,⟨46420,53464480⟩,⟨47367,54407432⟩,⟨49765,56797019⟩,⟨51578,58605231⟩,⟨52222,59247826⟩,⟨54739,61760683⟩,⟨56736,63755787⟩,⟨57314,64333447⟩,⟨59949,66967982⟩,⟨61893,68912684⟩,⟨62643,69663172⟩,⟨65397,72419911⟩,⟨67051,74076218⟩,⟨68209,75236104⟩,⟨71081,78113667⟩,⟨72209,79244173⟩,⟨74011,81050520⟩,⟨77002,84049601⟩,⟨77367,84415657⟩,⟨80051,87107840⟩,⟨82524,89588999⟩,⟨83159,90226183⟩,⟨86327,93405581⟩,⟨87682,94765697⟩,⟨89554,96644985⟩,⟨92840,99944352⟩]
private theorem card_ext_12_28_lo : Swell.Card 28 12 110000 46420 225603 952 10982304129969516514980 := by
  have hp : Swell.pageMix 28 12 110000 46420 225603 952 0 17204950 ns_ext_12_28_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_28_lo : Bevel.Coverage 28 12 110000 46420 46420 46420 12 12 225603 952 10982304129969516514980 3669988 4016325 0 12 :=
  Bevel.agree (xs:=[⟨102798,974,3970447,7269945884170548361,0⟩,⟨102548,952,4016324,7308734452184373216,0⟩]) (by decide +kernel)

private def ns_ext_12_28_hi : List Swell.Node := [⟨39,16974478⟩,⟨156,17031202⟩,⟨352,17163139⟩,⟨625,17164156⟩,⟨977,17172026⟩,⟨1406,17191577⟩,⟨1914,17228809⟩,⟨2500,17329310⟩,⟨3164,17505700⟩,⟨3906,17754305⟩,⟨4727,18087842⟩,⟨5625,18516130⟩,⟨6602,19048497⟩,⟨7656,19689697⟩,⟨8789,20444283⟩,⟨10000,21312832⟩,⟨11250,22264323⟩,⟨11289,22294789⟩,⟨12656,23388413⟩,⟨14102,24592082⟩,⟨15625,25901310⟩,⟨16875,27001513⟩,⟨17227,27314906⟩,⟨18906,28828293⟩,⟨20664,30440652⟩,⟨22500,32148710⟩,⟨24414,33950345⟩,⟨26406,35843690⟩,⟨28125,37489790⟩,⟨28477,37828075⟩,⟨30625,39900164⟩,⟨32852,42060655⟩,⟨33750,42934827⟩,⟨35156,44306544⟩,⟨37539,46638855⟩,⟨39375,48441286⟩,⟨40000,49055819⟩,⟨42539,51556741⟩,⟨45000,53986804⟩,⟨45156,54141019⟩,⟨47852,56809120⟩,⟨50625,59558608⟩,⟨53477,62391065⟩,⟨56250,65148907⟩,⟨56406,65304156⟩,⟨59414,68299560⟩,⟨61875,70752695⟩,⟨62500,71376014⟩,⟨65664,74533277⟩,⟨67500,76366614⟩,⟨68906,77771137⟩,⟨72227,81090406⟩,⟨73125,81988329⟩,⟨75625,84488917⟩,⟨78750,87616171⟩,⟨79102,87968522⟩,⟨82656,91527086⟩,⟨84375,93248912⟩,⟨86289,95166492⟩,⟨90000,98885631⟩]
private theorem card_ext_12_28_hi : Swell.Card 28 12 110000 45000 224000 730 10441491458953055548516 := by
  have hp : Swell.pageMix 28 12 110000 45000 224000 730 0 16955618 ns_ext_12_28_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_28_hi_part0 : Bevel.Coverage 28 12 110000 45000 45000 45000 12 12 224000 730 10441491458953055548516 4016325 5042032 0 12 :=
  Bevel.agree (xs:=[⟨102521,925,4129703,6955350708001479800,0⟩,⟨102814,911,4251114,7058412515383708378,0⟩,⟨103082,897,4371345,7160700984124940543,0⟩,⟨103788,899,4501412,7272733767827828045,0⟩,⟨104093,885,4634674,7385911962409878434,0⟩,⟨104408,872,4768737,7499992195737063241,0⟩,⟨104697,859,4901462,7613087120166633893,0⟩,⟨105432,861,5042031,7734027309690660362,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_hi_part1 : Bevel.Coverage 28 12 110000 45000 45000 45000 12 12 224000 730 10441491458953055548516 5042032 6237040 0 12 :=
  Bevel.agree (xs:=[⟨105772,849,5185209,7855842092079159624,0⟩,⟨106099,837,5329722,7978876730634688627,0⟩,⟨106408,825,5474547,8102275116095649855,0⟩,⟨107188,828,5622349,8229914185224164567,0⟩,⟨107497,816,5773068,8358038636490200463,0⟩,⟨107829,805,5925955,8488205731460549009,0⟩,⟨108150,794,6080605,8619929104068118534,0⟩,⟨108495,784,6237039,8753282454324214079,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_hi_part2 : Bevel.Coverage 28 12 110000 45000 45000 45000 12 12 224000 730 10441491458953055548516 6237040 7133361 0 12 :=
  Bevel.agree (xs:=[⟨108829,774,6394979,8887945032411274253,0⟩,⟨109151,764,6554250,9023778364800347249,0⟩,⟨109459,754,6714434,9160432968767732196,0⟩,⟨110269,757,6878230,9301615871675303356,0⟩,⟨110616,748,7044061,9443015915758491278,0⟩,⟨110629,739,7133360,9518450421922457573,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_hi : Bevel.Coverage 28 12 110000 45000 45000 45000 12 12 224000 730 10441491458953055548516 4016325 7133361 0 12 :=
  ((cov_ext_12_28_hi_part0.join cov_ext_12_28_hi_part1).join cov_ext_12_28_hi_part2)

theorem plan_ext_12_28 : EdgePlan 28 12 := by
  intro h L g hh hd hl hg
  by_cases he : L < 4016325
  · exact ⟨_,_,_,_,_,card_ext_12_28_lo,cov_ext_12_28_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_12_28_hi,cov_ext_12_28_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_12_29_lo : List Swell.Node := [⟨30,18090700⟩,⟨122,18135237⟩,⟨273,18208608⟩,⟨486,18312681⟩,⟨760,18312681⟩,⟨1094,18312681⟩,⟨1489,18327022⟩,⟨1945,18359094⟩,⟨2461,18409208⟩,⟨3039,18482608⟩,⟨3677,18584543⟩,⟨4376,18720996⟩,⟨5136,18898112⟩,⟨5294,18938623⟩,⟨5956,19121888⟩,⟨6837,19398835⟩,⟨7779,19735103⟩,⟨8782,20136540⟩,⟨9846,20608541⟩,⟨10588,20964208⟩,⟨10970,21155404⟩,⟨12155,21781667⟩,⟨13401,22490686⟩,⟨14708,23379873⟩,⟨15883,24429236⟩,⟨16075,24602353⟩,⟨17503,25902476⟩,⟨18992,27278392⟩,⟨20542,28728427⟩,⟨21177,29326890⟩,⟨22153,30251086⟩,⟨23824,31844090⟩,⟨25556,33507219⟩,⟨26471,34390000⟩,⟨27349,35239460⟩,⟨29203,37039925⟩,⟨31117,38906863⟩,⟨31765,39540565⟩,⟨33092,40840571⟩,⟨35128,42840460⟩,⟨37060,44743302⟩,⟨37225,44906017⟩,⟨39383,47036792⟩,⟨41601,49231401⟩,⟨42354,49977392⟩,⟨43880,51490486⟩,⟨46220,53813741⟩,⟨47648,55233133⟩,⟨48620,56199904⟩,⟨51082,58650727⟩,⟨52942,60504052⟩,⟨53604,61164009⟩,⟨56187,63740559⟩,⟨58236,65786007⟩,⟨58831,66380212⟩,⟨61535,69081819⟩,⟨63531,71077231⟩,⟨64300,71846248⟩,⟨67127,74674381⟩,⟨68825,76373807⟩,⟨70013,77563110⟩,⟨72961,80515341⟩,⟨74119,81675365⟩,⟨75969,83528987⟩,⟨79039,86605972⟩,⟨79413,86980901⟩,⟨82168,89743220⟩,⟨84708,92290667⟩,⟨85359,92943675⟩,⟨88611,96206277⟩,⟨90002,97602083⟩,⟨91923,99529968⟩,⟨95296,102915706⟩]
private theorem card_ext_12_29_lo : Swell.Card 29 12 110000 47648 235353 976 12190266959381396826041 := by
  have hp : Swell.pageMix 29 12 110000 47648 235353 976 0 18076204 ns_ext_12_29_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_29_lo : Bevel.Coverage 29 12 110000 47648 47648 47648 12 12 235353 976 12190266959381396826041 3801059 4152122 0 12 :=
  Bevel.agree (xs:=[⟨103838,976,4152121,7849552711051560365,0⟩]) (by decide +kernel)

private def ns_ext_12_29_hi : List Swell.Node := [⟨39,17324144⟩,⟨156,17432880⟩,⟨352,17697207⟩,⟨625,17698701⟩,⟨977,17712854⟩,⟨1406,17748581⟩,⟨1914,17816749⟩,⟨2500,17929348⟩,⟨3164,18099230⟩,⟨3906,18339350⟩,⟨4727,18662397⟩,⟨5625,19078370⟩,⟨6602,19596892⟩,⟨7656,20223179⟩,⟨8789,20962238⟩,⟨10000,21815127⟩,⟨11250,22751673⟩,⟨11289,22781694⟩,⟨12656,23860504⟩,⟨14102,25050141⟩,⟨15625,26346264⟩,⟨16875,27436863⟩,⟨17227,27747722⟩,⟨18906,29249958⟩,⟨20664,30852110⟩,⟨22500,32550860⟩,⟨24414,34344022⟩,⟨26406,36229662⟩,⟨28125,37869879⟩,⟨28477,38207036⟩,⟨30625,40272750⟩,⟨32852,42427433⟩,⟨33750,43299462⟩,⟨35156,44668028⟩,⟨37539,46995504⟩,⟨39375,48794586⟩,⟨40000,49408046⟩,⟨42539,51904917⟩,⟨45000,54331473⟩,⟨45156,54485478⟩,⟨47852,57150161⟩,⟨50625,59896502⟩,⟨53477,62726056⟩,⟨56250,65481351⟩,⟨56406,65636463⟩,⟨59414,68629384⟩,⟨61875,71080663⟩,⟨62500,71703534⟩,⟨65664,74858657⟩,⟨67500,76690844⟩,⟨68906,78094527⟩,⟨72227,81411941⟩,⟨73125,82309392⟩,⟨75625,84808723⟩,⟨78750,87934516⟩,⟨79102,88286711⟩,⟨82656,91843762⟩,⟨84375,93564901⟩,⟨86289,95481750⟩,⟨90000,99199559⟩]
private theorem card_ext_12_29_hi : Swell.Card 29 12 110000 45000 224000 730 10675369587979443214022 := by
  have hp : Swell.pageMix 29 12 110000 45000 224000 730 0 17287929 ns_ext_12_29_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_29_hi_part0 : Bevel.Coverage 29 12 110000 45000 45000 45000 12 12 224000 730 10675369587979443214022 4152122 5108123 0 12 :=
  Bevel.agree (xs:=[⟨102830,911,4254386,7061443150710258181,0⟩,⟨102975,896,4355146,7147059930755160398,0⟩,⟨103614,898,4472103,7247571348212196885,0⟩,⟨103856,884,4592357,7349694060447444894,0⟩,⟨104103,871,4712037,7451596114448629565,0⟩,⟨104795,873,4842337,7563633403878057881,0⟩,⟨105081,860,4975398,7676731418068263136,0⟩,⟨105346,847,5108122,7789729999826896034,0⟩]) (by decide +kernel)
private theorem cov_ext_12_29_hi_part1 : Bevel.Coverage 29 12 110000 45000 45000 45000 12 12 224000 730 10675369587979443214022 5108123 6276279 0 12 :=
  Bevel.agree (xs:=[⟨106090,850,5245850,7908566596631079797,0⟩,⟨106367,837,5386908,8028351802096818538,0⟩,⟨106698,826,5530561,8150644803957752020,0⟩,⟨106983,814,5675047,8273681151512891868,0⟩,⟨107285,803,5820319,8397511676276044199,0⟩,⟨108060,806,5969760,8526405247687710637,0⟩,⟨108368,795,6121909,8655854724991525354,0⟩,⟨108667,784,6276278,8787268031787371962,0⟩]) (by decide +kernel)
private theorem cov_ext_12_29_hi_part2 : Bevel.Coverage 29 12 110000 45000 45000 45000 12 12 224000 730 10675369587979443214022 6276279 7311695 0 12 :=
  Bevel.agree (xs:=[⟨108991,774,6432423,8920336236327250396,0⟩,⟨109304,764,6590086,9054733187271977619,0⟩,⟨109605,754,6749091,9190317681165919089,0⟩,⟨109934,745,6909729,9327349618832162284,0⟩,⟨110254,736,7072112,9465891431697677114,0⟩,⟨111061,739,7237720,9608667356849133417,0⟩,⟨110997,730,7311694,9670854827491352664,0⟩]) (by decide +kernel)
private theorem cov_ext_12_29_hi : Bevel.Coverage 29 12 110000 45000 45000 45000 12 12 224000 730 10675369587979443214022 4152122 7311695 0 12 :=
  ((cov_ext_12_29_hi_part0.join cov_ext_12_29_hi_part1).join cov_ext_12_29_hi_part2)

theorem plan_ext_12_29 : EdgePlan 29 12 := by
  intro h L g hh hd hl hg
  by_cases he : L < 4152122
  · exact ⟨_,_,_,_,_,card_ext_12_29_lo,cov_ext_12_29_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_12_29_hi,cov_ext_12_29_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_12_30_lo : List Swell.Node := [⟨31,17699920⟩,⟨124,17744971⟩,⟨279,17820347⟩,⟨496,17926486⟩,⟨775,17926486⟩,⟨1116,17926486⟩,⟨1519,17934161⟩,⟨1984,17968768⟩,⟨2511,18022702⟩,⟨3100,18101296⟩,⟨3751,18210346⟩,⟨4464,18356018⟩,⟨5239,18544739⟩,⟨5401,18588104⟩,⟨6076,18783048⟩,⟨6975,19077450⟩,⟨7936,19434241⟩,⟨8959,19859340⟩,⟨10044,20358134⟩,⟨10802,20734077⟩,⟨11191,20935337⟩,⟨12400,21594899⟩,⟨13671,22339948⟩,⟨15004,23294420⟩,⟨16202,24376793⟩,⟨16399,24556339⟩,⟨17856,25896064⟩,⟨19375,27311762⟩,⟨20956,28801793⟩,⟨21603,29415666⟩,⟨22599,30364713⟩,⟨24304,31999252⟩,⟨26070,33703338⟩,⟨27004,34608441⟩,⟨27899,35477939⟩,⟨29790,37321257⟩,⟨31743,39232565⟩,⟨32405,39881939⟩,⟨33758,41211233⟩,⟨35835,43256712⟩,⟨37805,45201498⟩,⟨37974,45368524⟩,⟨40175,47546251⟩,⟨42438,49789529⟩,⟨43206,50551689⟩,⟨44763,52098038⟩,⟨47150,54471497⟩,⟨48607,55921705⟩,⟨49599,56909658⟩,⟨52110,59412302⟩,⟨54008,61305604⟩,⟨54683,61979237⟩,⟨57318,64610291⟩,⟨59409,66699590⟩,⟨60015,67305312⟩,⟨62774,70064164⟩,⟨64809,72100130⟩,⟨65595,72886726⟩,⟨68478,75772889⟩,⟨70210,77507469⟩,⟨71423,78722555⟩,⟨74429,81734636⟩,⟨75611,82919357⟩,⟨77498,84811057⟩,⟨80629,87950743⟩,⟨81012,88334877⟩,⟨83822,91153633⟩,⟨86412,93752339⟩,⟨87077,94419666⟩,⟨90394,97748790⟩,⟨91813,99173225⟩,⟨93773,101140958⟩,⟨97214,104596124⟩]
private theorem card_ext_12_30_lo : Swell.Card 30 12 110000 48607 214440 968 13021582916826716489552 := by
  have hp : Swell.pageMix 30 12 110000 48607 214440 968 0 17684932 ns_ext_12_30_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_30_lo : Bevel.Coverage 30 12 110000 48607 48607 48607 12 12 214440 968 13021582916826716489552 3932130 4287919 0 12 :=
  Bevel.agree (xs:=[⟨104411,969,4287918,8318563733155831888,0⟩]) (by decide +kernel)

private def ns_ext_12_30_hi : List Swell.Node := [⟨39,17934370⟩,⟨156,18043208⟩,⟨352,18322382⟩,⟨625,18323371⟩,⟨977,18336470⟩,⟨1406,18370314⟩,⟨1914,18435444⟩,⟨2500,18543530⟩,⟨3164,18707147⟩,⟨3906,18939067⟩,⟨4727,19251922⟩,⟨5625,19655862⟩,⟨6602,20160764⟩,⟨7656,20772275⟩,⟨8789,21495841⟩,⟨10000,22332995⟩,⟨11250,23254425⟩,⟨11289,23283993⟩,⟨12656,24347728⟩,⟨14102,25523006⟩,⟨15625,26805655⟩,⟨16875,27886341⟩,⟨17227,28194579⟩,⟨18906,29685259⟩,⟨20664,31276800⟩,⟨22500,32965847⟩,⟨24414,34750159⟩,⟨26406,36627733⟩,⟨28125,38261782⟩,⟨28477,38597757⟩,⟨30625,40656778⟩,⟨32852,42805355⟩,⟨33750,43675130⟩,⟨35156,45040380⟩,⟨37539,47362764⟩,⟨39375,49158317⟩,⟨40000,49770645⟩,⟨42539,52263244⟩,⟨45000,54686100⟩,⟨45156,54839883⟩,⟨47852,57500958⟩,⟨50625,60243975⟩,⟨53477,63070461⟩,⟨56250,65823065⟩,⟨56406,65978033⟩,⟨59414,68968327⟩,⟨61875,71417645⟩,⟨62500,72040042⟩,⟨65664,75192902⟩,⟨67500,77023872⟩,⟨68906,78426667⟩,⟨72227,81742119⟩,⟨73125,82639069⟩,⟨75625,85137070⟩,⟨78750,88261318⟩,⟨79102,88613346⟩,⟨82656,92168797⟩,⟨84375,93889210⟩,⟨86289,95805284⟩,⟨90000,99521685⟩]
private theorem card_ext_12_30_hi : Swell.Card 30 12 110000 45000 224000 730 10914549372537612879658 := by
  have hp : Swell.pageMix 30 12 110000 45000 224000 730 0 17898121 ns_ext_12_30_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_30_hi_part0 : Bevel.Coverage 30 12 110000 45000 45000 45000 12 12 224000 730 10914549372537612879658 4287919 5177819 0 12 :=
  Bevel.agree (xs:=[⟨103047,896,4369606,7159623026127665881,0⟩,⟨103584,898,4466298,7242788529861498212,0⟩,⟨103750,884,4571147,7331677484143249676,0⟩,⟨104325,885,4681664,7426930019378352742,0⟩,⟨104562,872,4800494,7527717642781281736,0⟩,⟨104789,859,4920843,7630061738767899815,0⟩,⟨105455,861,5047093,7738881121657257720,0⟩,⟨105706,848,5177818,7849852176773355598,0⟩]) (by decide +kernel)
private theorem cov_ext_12_30_hi_part1 : Bevel.Coverage 30 12 110000 45000 45000 45000 12 12 224000 730 10914549372537612879658 5177819 6312641 0 12 :=
  Bevel.agree (xs:=[⟨105977,836,5310467,7962710699574045741,0⟩,⟨106230,824,5443083,8075701954151596846,0⟩,⟨106937,826,5582254,8195454772522131374,0⟩,⟨107241,815,5724577,8316544523876326843,0⟩,⟨107537,804,5869017,8439520927269955722,0⟩,⟨107781,792,6013413,8562546482429403119,0⟩,⟨108544,795,6161502,8690321591011403899,0⟩,⟨108862,785,6312640,8818982023026903245,0⟩]) (by decide +kernel)
private theorem cov_ext_12_30_hi_part2 : Bevel.Coverage 30 12 110000 45000 45000 45000 12 12 224000 730 10914549372537612879658 6312641 7490029 0 12 :=
  Bevel.agree (xs:=[⟨109137,774,6466186,8949627063013454395,0⟩,⟨109439,764,6621726,9082142921899009767,0⟩,⟨109771,755,6779431,9216610680848386249,0⟩,⟨110054,745,6938590,9352291539649057454,0⟩,⟨110366,736,7099390,9489448040026814256,0⟩,⟨110802,730,7264409,9630241394864157686,0⟩,⟨111480,730,7429804,9772921923664338600,0⟩,⟨111727,730,7490028,9825088551321074904,0⟩]) (by decide +kernel)
private theorem cov_ext_12_30_hi : Bevel.Coverage 30 12 110000 45000 45000 45000 12 12 224000 730 10914549372537612879658 4287919 7490029 0 12 :=
  ((cov_ext_12_30_hi_part0.join cov_ext_12_30_hi_part1).join cov_ext_12_30_hi_part2)

theorem plan_ext_12_30 : EdgePlan 30 12 := by
  intro h L g hh hd hl hg
  by_cases he : L < 4287919
  · exact ⟨_,_,_,_,_,card_ext_12_30_lo,cov_ext_12_30_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_12_30_hi,cov_ext_12_30_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_12_31_lo : List Swell.Node := [⟨31,18474407⟩,⟨122,18518429⟩,⟨275,18592714⟩,⟨489,18697187⟩,⟨764,18697187⟩,⟨1101,18697187⟩,⟨1498,18714111⟩,⟨1957,18745729⟩,⟨2476,18795176⟩,⟨3057,18867619⟩,⟨3699,18968406⟩,⟨4402,19103338⟩,⟨5167,19278736⟩,⟨5326,19318860⟩,⟨5992,19500374⟩,⟨6879,19775039⟩,⟨7826,20108234⟩,⟨8835,20506502⟩,⟨9905,20974917⟩,⟨10652,21328474⟩,⟨11036,21518322⟩,⟨12229,22141427⟩,⟨13482,22890837⟩,⟨14797,24028103⟩,⟨15979,25072926⟩,⟨16172,25245288⟩,⟨17609,26542112⟩,⟨19107,27915784⟩,⟨20666,29364555⟩,⟨21305,29963155⟩,⟨22287,30887793⟩,⟨23968,32482218⟩,⟨25711,34148485⟩,⟨26631,35032520⟩,⟨27514,35883593⟩,⟨29379,37688512⟩,⟨31305,39561444⟩,⟨31957,40197270⟩,⟨33292,41501659⟩,⟨35341,43509496⟩,⟨37284,45419067⟩,⟨37450,45582437⟩,⟨39621,47721955⟩,⟨41852,49925648⟩,⟨42610,50675395⟩,⟨44145,52195113⟩,⟨46499,54529028⟩,⟨47936,55955542⟩,⟨48914,56927100⟩,⟨51391,59390061⟩,⟨53262,61252406⟩,⟨53928,61915693⟩,⟨56527,64505780⟩,⟨58588,66561438⟩,⟨59186,67158148⟩,⟨61907,69874627⟩,⟨63915,71880590⟩,⟨64689,72654074⟩,⟨67532,75496360⟩,⟨69241,77205754⟩,⟨70437,78402367⟩,⟨73402,81369990⟩,⟨74567,82536419⟩,⟨76429,84401134⟩,⟨79516,87493711⟩,⟨79893,87871478⟩,⟨82665,90649648⟩,⟨85220,93211105⟩,⟨85875,93867871⟩,⟨89146,97148318⟩,⟨90546,98552662⟩,⟨92479,100491933⟩,⟨95872,103896658⟩]
private theorem card_ext_12_31_lo : Swell.Card 31 12 110000 47936 227489 963 12872142842571228456775 := by
  have hp : Swell.pageMix 31 12 110000 47936 227489 963 0 18459438 ns_ext_12_31_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_31_lo : Bevel.Coverage 31 12 110000 47936 47936 47936 12 12 227489 963 12872142842571228456775 4063201 4351613 0 12 :=
  Bevel.agree (xs:=[⟨104609,963,4351612,8149990702196268863,0⟩]) (by decide +kernel)

private def ns_ext_12_31_hi : List Swell.Node := [⟨39,18549642⟩,⟨156,18658575⟩,⟨352,18952746⟩,⟨625,18953257⟩,⟨977,18965361⟩,⟨1406,18997428⟩,⟨1914,19059685⟩,⟨2500,19163495⟩,⟨3164,19321160⟩,⟨3906,19545259⟩,⟨4727,19848349⟩,⟨5625,20240692⟩,⟨6602,20732387⟩,⟨7656,21329473⟩,⟨8789,22037809⟩,⟨10000,22859387⟩,⟨11250,23765758⟩,⟨11289,23794876⟩,⟨12656,24843500⟩,⟨14102,26004308⟩,⟨15625,27273312⟩,⟨16875,28343920⟩,⟨17227,28649490⟩,⟨18906,30128374⟩,⟨20664,31709049⟩,⟨22500,33388135⟩,⟨24414,35163337⟩,⟨26406,37032594⟩,⟨28125,38660274⟩,⟨28477,38995026⟩,⟨30625,41047123⟩,⟨32852,43189377⟩,⟨33750,44056816⟩,⟨35156,45418627⟩,⟨37539,47735727⟩,⟨39375,49527615⟩,⟨40000,50138767⟩,⟨42539,52626927⟩,⟨45000,55045934⟩,⟨45156,55199487⟩,⟨47852,57856807⟩,⟨50625,60596366⟩,⟨53477,63419657⟩,⟨56250,66169458⟩,⟨56406,66324277⟩,⟨59414,69311834⟩,⟨61875,71759108⟩,⟨62500,72381010⟩,⟨65664,75531512⟩,⟨67500,77361214⟩,⟨68906,78763082⟩,⟨72227,82076488⟩,⟨73125,82972917⟩,⟨75625,85469529⟩,⟨78750,88592167⟩,⟨79102,88944021⟩,⟨82656,92497801⟩,⟨84375,94217457⟩,⟨86289,96132723⟩,⟨90000,99847655⟩]
private theorem card_ext_12_31_hi : Swell.Card 31 12 110000 45000 224000 730 11157129133609792448407 := by
  have hp : Swell.pageMix 31 12 110000 45000 224000 730 0 18513359 ns_ext_12_31_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_31_hi_part0 : Bevel.Coverage 31 12 110000 45000 45000 45000 12 12 224000 730 11157129133609792448407 4351613 5055935 0 12 :=
  Bevel.agree (xs:=[⟨103251,897,4405343,7190464703821993948,0⟩,⟨103575,898,4464658,7241599295057656053,0⟩,⟨103574,883,4541016,7306061093765247234,0⟩,⟨104042,884,4630132,7382614813058729969,0⟩,⟨104132,870,4723740,7462022292445199374,0⟩,⟨104703,872,4829445,7552893370942618348,0⟩,⟨104885,859,4940901,7647468157129678781,0⟩,⟨105497,861,5055934,7746774255765059705,0⟩]) (by decide +kernel)
private theorem cov_ext_12_31_hi_part1 : Bevel.Coverage 31 12 110000 45000 45000 45000 12 12 224000 730 11157129133609792448407 5055935 6123495 0 12 :=
  Bevel.agree (xs:=[⟨105708,848,5178393,7850564806381093477,0⟩,⟨105909,835,5302528,7956086218138472599,0⟩,⟨106600,838,5430266,8066419678637226938,0⟩,⟨106850,826,5563653,8179619809665868994,0⟩,⟨107094,814,5699656,8295236792168947535,0⟩,⟨107361,803,5837502,8412619789485439231,0⟩,⟨107764,796,5979356,8533678408232839985,0⟩,⟨108339,794,6123494,8657562938480441501,0⟩]) (by decide +kernel)
private theorem cov_ext_12_31_hi_part2 : Bevel.Coverage 31 12 110000 45000 45000 45000 12 12 224000 730 11157129133609792448407 6123495 7358996 0 12 :=
  Bevel.agree (xs:=[⟨108641,784,6270706,8782894644789281381,0⟩,⟨108897,773,6419477,8909546770440684106,0⟩,⟨109179,763,6569941,9037785163801381358,0⟩,⟨109449,753,6721558,9167075187142241739,0⟩,⟨110223,756,6877062,9301140329894995424,0⟩,⟨110537,747,7035234,9435912853999695669,0⟩,⟨110804,737,7195718,9572544170677848111,0⟩,⟨111189,730,7358995,9711952450637979648,0⟩]) (by decide +kernel)
private theorem cov_ext_12_31_hi_part3 : Bevel.Coverage 31 12 110000 45000 45000 45000 12 12 224000 730 11157129133609792448407 7358996 7668363 0 12 :=
  Bevel.agree (xs:=[⟨111849,730,7519999,9851316374051244198,0⟩,⟨112458,730,7668362,9980541984670694856,0⟩]) (by decide +kernel)
private theorem cov_ext_12_31_hi : Bevel.Coverage 31 12 110000 45000 45000 45000 12 12 224000 730 11157129133609792448407 4351613 7668363 0 12 :=
  (((cov_ext_12_31_hi_part0.join cov_ext_12_31_hi_part1).join cov_ext_12_31_hi_part2).join cov_ext_12_31_hi_part3)

theorem plan_ext_12_31 : EdgePlan 31 12 := by
  intro h L g hh hd hl hg
  by_cases he : L < 4351613
  · exact ⟨_,_,_,_,_,card_ext_12_31_lo,cov_ext_12_31_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_12_31_hi,cov_ext_12_31_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_13_24_lo : List Swell.Node := [⟨29,17050944⟩,⟨117,17093527⟩,⟨264,17164932⟩,⟨470,17265569⟩,⟨734,17265569⟩,⟨1057,17265569⟩,⟨1438,17275258⟩,⟨1879,17307302⟩,⟨2378,17357258⟩,⟨2935,17430032⟩,⟨3552,17531318⟩,⟨4227,17666577⟩,⟨4961,17841998⟩,⟨5114,17882209⟩,⟨5753,18063451⟩,⟨6604,18337309⟩,⟨7514,18669555⟩,⟨8483,19065846⟩,⟨9510,19530887⟩,⟨10228,19881892⟩,⟨10596,20069642⟩,⟨11741,20685982⟩,⟨12945,21383482⟩,⟨14207,22490733⟩,⟨15342,23506694⟩,⟨15528,23674758⟩,⟨16907,24932711⟩,⟨18345,26263714⟩,⟨19842,27666171⟩,⟨20456,28245589⟩,⟨21398,29138660⟩,⟨23012,30678965⟩,⟨24686,32287892⟩,⟨25569,33140511⟩,⟨26417,33961584⟩,⟨28208,35702095⟩,⟨30057,37506747⟩,⟨30683,38119281⟩,⟨31965,39375872⟩,⟨33932,41308914⟩,⟨35797,43146552⟩,⟨35957,43304400⟩,⟨38041,45362885⟩,⟨40184,47483999⟩,⟨40911,48204455⟩,⟨42385,49666420⟩,⟨44645,51910852⟩,⟨46025,53282872⟩,⟨46964,54217040⟩,⟨49342,56584760⟩,⟨51139,58375668⟩,⟨51778,59012817⟩,⟨54273,61502031⟩,⟨56253,63478921⟩,⟨56827,64052243⟩,⟨59439,66662316⟩,⟨61367,68590009⟩,⟨62110,69333122⟩,⟨64840,72064550⟩,⟨66481,73707115⟩,⟨67629,74856499⟩,⟨70476,77707878⟩,⟨71594,78827940⟩,⟨73382,80619606⟩,⟨76346,83590608⟩,⟨76708,83953537⟩,⟨79370,86622822⟩,⟨81822,89082193⟩,⟨82452,89714182⟩,⟨85592,92864633⟩,⟨86936,94213363⟩,⟨88792,96076131⟩,⟨92050,99346626⟩]
private theorem card_ext_13_24_lo : Swell.Card 24 13 110000 42485 224321 905 9085798921910455940004 := by
  have hp : Swell.pageMix 24 13 110000 42485 224321 905 0 17036938 ns_ext_13_24_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_13_24_lo : Bevel.Coverage 24 13 110000 42485 42485 42485 13 13 224321 905 9085798921910455940004 3145704 3387389 0 13 :=
  Bevel.agree (xs:=[⟨98285,905,3387388,5899091363530361266,0⟩]) (by decide +kernel)

private def ns_ext_13_24_hi : List Swell.Node := [⟨42,17449665⟩,⟨169,17567722⟩,⟨381,17822684⟩,⟨677,17825517⟩,⟨1058,17843386⟩,⟨1523,17886693⟩,⟨2074,17968072⟩,⟨2708,18100888⟩,⟨3428,18300325⟩,⟨4232,18580332⟩,⟨5120,18954078⟩,⟨6094,19433775⟩,⟨7152,20027175⟩,⟨8294,20739928⟩,⟨9521,21575668⟩,⟨10833,22535165⟩,⟨12188,23584097⟩,⟨12230,23617423⟩,⟨13711,24819433⟩,⟨15277,26139107⟩,⟨16927,27572432⟩,⟨18281,28775029⟩,⟨18662,29117091⟩,⟨20482,30770087⟩,⟨22386,32527727⟩,⟨24375,34388436⟩,⟨26449,36350020⟩,⟨28607,38409598⟩,⟨30469,40199059⟩,⟨30850,40566442⟩,⟨33177,42818137⟩,⟨35589,45164392⟩,⟨36562,46113888⟩,⟨38086,47604128⟩,⟨40667,50135431⟩,⟨42656,52091658⟩,⟨43333,52758470⟩,⟨46084,55472548⟩,⟨48750,58108779⟩,⟨48919,58276069⟩,⟨51839,61169491⟩,⟨54844,64152357⟩,⟨57933,67223270⟩,⟨60938,70214541⟩,⟨61107,70382871⟩,⟨64365,73629854⟩,⟨67031,76289292⟩,⟨67708,76964943⟩,⟨71136,80387897⟩,⟨73125,82375224⟩,⟨74648,83897506⟩,⟨78245,87494580⟩,⟨79219,88468994⟩,⟨81927,91178950⟩,⟨85312,94567921⟩,⟨85693,94949466⟩,⟨89544,98806995⟩,⟨91406,100672773⟩,⟨93480,102751418⟩,⟨97500,106781625⟩]
private theorem card_ext_13_24_hi : Swell.Card 24 13 110000 45000 224000 730 11202597678073043660711 := by
  have hp : Swell.pageMix 24 13 110000 45000 224000 730 0 17410658 ns_ext_13_24_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_13_24_hi_part0 : Bevel.Coverage 24 13 110000 45000 45000 45000 13 13 224000 730 11202597678073043660711 3387389 4520246 0 13 :=
  Bevel.agree (xs:=[⟨99188,917,3518088,6713758493915321498,0⟩,⟨99923,919,3652803,6830229031489406890,0⟩,⟨100360,905,3795991,6951843506558835260,0⟩,⟨100777,891,3939676,7073989579641903271,0⟩,⟨101193,878,4083035,7196017519321466401,0⟩,⟨101579,865,4224521,7316538141485340227,0⟩,⟨102339,867,4370814,7442781315562886982,0⟩,⟨102759,855,4520245,7569913470202472442,0⟩]) (by decide +kernel)
private theorem cov_ext_13_24_hi_part1 : Bevel.Coverage 24 13 110000 45000 45000 45000 13 13 224000 730 11202597678073043660711 4520246 5768517 0 13 :=
  Bevel.agree (xs:=[⟨103168,843,4671601,7698738907919578042,0⟩,⟨103561,831,4823894,7828419026196244072,0⟩,⟨103967,820,4977344,7959192582478369302,0⟩,⟨104358,809,5131659,8090740866933269778,0⟩,⟨104731,798,5286206,8222536563554986336,0⟩,⟨105534,801,5444801,8359365504117743869,0⟩,⟨105909,790,5605717,8496352600325362905,0⟩,⟨106305,780,5768516,8635104866942206842,0⟩]) (by decide +kernel)
private theorem cov_ext_13_24_hi_part2 : Bevel.Coverage 24 13 110000 45000 45000 45000 13 13 224000 730 11202597678073043660711 5768517 6598359 0 13 :=
  Bevel.agree (xs:=[⟨106691,770,5933225,8775498508449350816,0⟩,⟨107065,760,6099451,8917199350170398504,0⟩,⟨107463,751,6267394,9060467536174637861,0⟩,⟨107852,742,6437246,9205366581385761581,0⟩,⟨108188,733,6598358,9342768960703671524,0⟩]) (by decide +kernel)
private theorem cov_ext_13_24_hi : Bevel.Coverage 24 13 110000 45000 45000 45000 13 13 224000 730 11202597678073043660711 3387389 6598359 0 13 :=
  ((cov_ext_13_24_hi_part0.join cov_ext_13_24_hi_part1).join cov_ext_13_24_hi_part2)

theorem plan_ext_13_24 : EdgePlan 24 13 := by
  intro h L g hh hd hl hg
  by_cases he : L < 3387389
  · exact ⟨_,_,_,_,_,card_ext_13_24_lo,cov_ext_13_24_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_13_24_hi,cov_ext_13_24_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩

private def ns_ext_13_25_lo : List Swell.Node := [⟨31,16365461⟩,⟨124,16410528⟩,⟨279,16485956⟩,⟨495,16591726⟩,⟨774,16591726⟩,⟨1114,16591726⟩,⟨1517,16591726⟩,⟨1981,16626435⟩,⟨2507,16685562⟩,⟨3095,16771315⟩,⟨3745,16889870⟩,⟨4457,17047765⟩,⟨5231,17251749⟩,⟨5393,17298606⟩,⟨6067,17508624⟩,⟨6964,17824683⟩,⟨7924,18206973⟩,⟨8945,18660532⟩,⟨10029,19191410⟩,⟨10785,19589639⟩,⟨11174,19802995⟩,⟨12381,20499246⟩,⟨13650,21282762⟩,⟨14981,22248006⟩,⟨16178,23351083⟩,⟨16374,23533023⟩,⟨17828,24892657⟩,⟨19345,26327106⟩,⟨20924,27833976⟩,⟨21570,28453866⟩,⟨22564,29411030⟩,⟨24266,31058122⟩,⟨26031,32775280⟩,⟨26963,33685167⟩,⟨27857,34559744⟩,⟨29745,36411781⟩,⟨31695,38330784⟩,⟨32355,38981514⟩,⟨33707,40316229⟩,⟨35781,42367662⟩,⟨37748,44317050⟩,⟨37916,44483698⟩,⟨40114,46665977⟩,⟨42374,48913210⟩,⟨43140,49675569⟩,⟨44695,51224139⟩,⟨47078,53599529⟩,⟨48533,55051070⟩,⟨49523,56039181⟩,⟨52031,58543915⟩,⟨53926,60437749⟩,⟨54600,61111579⟩,⟨57231,63743032⟩,⟨59318,65831539⟩,⟨59923,66437149⟩,⟨62678,69195824⟩,⟨64711,71232399⟩,⟨65495,72017957⟩,⟨68373,74902459⟩,⟨70103,76636913⟩,⟨71314,77851256⟩,⟨74316,80862272⟩,⟨75496,82046081⟩,⟨77380,83936447⟩,⟨80507,87074727⟩,⟨80888,87457158⟩,⟨83695,90275054⟩,⟨86281,92871602⟩,⟨86945,93538384⟩,⟨90257,96864675⟩,⟨91673,98286983⟩,⟨93630,100252883⟩,⟨97066,103704983⟩]
private theorem card_ext_13_25_lo : Swell.Card 25 13 110000 44800 192640 927 10528397914277310714984 := by
  have hp : Swell.pageMix 25 13 110000 44800 192640 927 0 16350470 ns_ext_13_25_lo=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_13_25_lo : Bevel.Coverage 25 13 110000 44800 44800 44800 13 13 192640 927 10528397914277310714984 3276775 3556768 0 13 :=
  Bevel.agree (xs:=[⟨99606,928,3556192,6689937187421744353,0⟩,⟨99589,927,3556767,6690268066682846054,0⟩]) (by decide +kernel)

private def ns_ext_13_25_hi : List Swell.Node := [⟨42,18134265⟩,⟨169,18252417⟩,⟨381,18523929⟩,⟨677,18526108⟩,⟨1058,18542616⟩,⟨1523,18583488⟩,⟨2074,18660942⟩,⟨2708,18787969⟩,⟨3428,18979401⟩,⟨4232,19249029⟩,⟨5120,19610039⟩,⟨6094,20074848⟩,⟨7152,20651662⟩,⟨8294,21346683⟩,⟨9521,22164119⟩,⟨10833,23105291⟩,⟨12188,24136850⟩,⟨12230,24169663⟩,⟨13711,25354577⟩,⟨15277,26658156⟩,⟨16927,28076518⟩,⟨18281,29268195⟩,⟨18662,29607384⟩,⟨20482,31247743⟩,⟨22386,32993863⟩,⟨24375,34844090⟩,⟨26449,36796151⟩,⟨28607,38847087⟩,⟨30469,40629961⟩,⟨30850,40996083⟩,⟨33177,43240647⟩,⟨35589,45580414⟩,⟨36562,46527517⟩,⟨38086,48014239⟩,⟨40667,50540149⟩,⟨42656,52492642⟩,⟨43333,53158259⟩,⟨46084,55867823⟩,⟨48750,58500147⟩,⟨48919,58667203⟩,⟨51839,61556821⟩,⟨54844,64536184⟩,⟨57933,67603866⟩,⟨60938,70592303⟩,⟨61107,70760482⟩,⟨64365,74004702⟩,⟨67031,76662077⟩,⟨67708,77337229⟩,⟨71136,80757805⟩,⟨73125,82743852⟩,⟨74648,84265201⟩,⟨78245,87860213⟩,⟨79219,88834101⟩,⟨81927,91542659⟩,⟨85312,94930008⟩,⟨85693,95311378⟩,⟨89544,99167226⟩,⟨91406,101032241⟩,⟨93480,103110073⟩,⟨97500,107138801⟩]
private theorem card_ext_13_25_hi : Swell.Card 25 13 110000 45000 224000 730 11463258228872265722450 := by
  have hp : Swell.pageMix 25 13 110000 45000 224000 730 0 18095225 ns_ext_13_25_hi=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_13_25_hi_part0 : Bevel.Coverage 25 13 110000 45000 45000 45000 13 13 224000 730 11463258228872265722450 3556768 4575167 0 13 :=
  Bevel.agree (xs:=[⟨99593,903,3653340,6829184930017027997,0⟩,⟨100216,904,3772008,6931266951632499740,0⟩,⟨100574,891,3899240,7039367114641061485,0⟩,⟨100874,877,4023099,7144764913654794619,0⟩,⟨101583,879,4157520,7260571940001256192,0⟩,⟨101949,866,4295846,7378116011776299051,0⟩,⟨102330,854,4436266,7497627714759910909,0⟩,⟨102659,841,4575166,7615937318579903098,0⟩]) (by decide +kernel)
private theorem cov_ext_13_25_hi_part1 : Bevel.Coverage 25 13 110000 45000 45000 45000 13 13 224000 730 11463258228872265722450 4575167 5789234 0 13 :=
  Bevel.agree (xs:=[⟨103394,843,4719507,7740379608378371972,0⟩,⟨103790,832,4867227,7866103348055408089,0⟩,⟨104148,820,5016817,7993382745995778597,0⟩,⟨104522,809,5167926,8122105771010364144,0⟩,⟨104882,798,5320070,8251769412807393450,0⟩,⟨105261,788,5473756,8382813927553653538,0⟩,⟨106017,790,5630230,8517794740107497097,0⟩,⟨106395,780,5789233,8653234747864344475,0⟩]) (by decide +kernel)
private theorem cov_ext_13_25_hi_part2 : Bevel.Coverage 25 13 110000 45000 45000 45000 13 13 224000 730 11463258228872265722450 5789234 6776693 0 13 :=
  Bevel.agree (xs:=[⟨106765,770,5950510,8790635854644760872,0⟩,⟨107125,760,6113683,8929676165496878502,0⟩,⟨107511,751,6278951,9070629119053186295,0⟩,⟨107888,742,6446062,9213158133473838540,0⟩,⟨108256,733,6615086,9357326563977178334,0⟩,⟨108807,730,6776692,9496118405594135937,0⟩]) (by decide +kernel)
private theorem cov_ext_13_25_hi : Bevel.Coverage 25 13 110000 45000 45000 45000 13 13 224000 730 11463258228872265722450 3556768 6776693 0 13 :=
  ((cov_ext_13_25_hi_part0.join cov_ext_13_25_hi_part1).join cov_ext_13_25_hi_part2)

theorem plan_ext_13_25 : EdgePlan 25 13 := by
  intro h L g hh hd hl hg
  by_cases he : L < 3556768
  · exact ⟨_,_,_,_,_,card_ext_13_25_lo,cov_ext_13_25_lo h L g hh hd (by omega) he (Nat.zero_le _) hg⟩
  · exact ⟨_,_,_,_,_,card_ext_13_25_hi,cov_ext_13_25_hi h L g hh hd (by omega) (by omega) (Nat.zero_le _) hg⟩
theorem kill_edge_core (τ : Trace ρ fam D S) (src : Source ρ fam R E)
    (fit : Contact.Fits fam 132078) (hr : Rich fam jets R H (primary.price (Raw.index H)))
    (hecore : edgeCore H.totalDegree (Raw.index H)) : False := by
  obtain ⟨q⟩ := src.table
  have h0 : Rich fam jets R H 104700000000000000 := by
    refine ⟨hr.toAtom, hr.full, lt_of_not_ge fun hn₀ => ?_⟩
    have hre : extup.r ≤ H.totalDegree := by change 24 ≤ _; unfold edgeCore at hecore; omega
    have hte : extup.t ≤ Raw.index H := by change 12 ≤ _; unfold edgeCore at hecore; omega
    have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) extup.z := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    have hbd : 104700000000000000 + 256 + extup.price (111 - Raw.index H) < target := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    have hd := hr.reserve q.toSetup hre hte hah.sound
    obtain ⟨G,hG⟩ := src.seed.retry (W:=extup) q.toSetup hr.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q src.seed Passextup.valid hd
    exact hg.reject q src.seed (graph_sound (extup_small (hg.possible src.seed hk)))
  have h1 : Rich fam jets R H 162900000000000000 := by
    refine ⟨h0.toAtom, h0.full, lt_of_not_ge fun hn₀ => ?_⟩
    have hre : extnext.r ≤ H.totalDegree := by change 24 ≤ _; unfold edgeCore at hecore; omega
    have hte : extnext.t ≤ Raw.index H := by change 12 ≤ _; unfold edgeCore at hecore; omega
    have hah : Ahead H.totalDegree (Raw.index H) 104700000000000000 extnext.z := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    have hbd : 162900000000000000 + 256 + extnext.price (111 - Raw.index H) < target := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    have hd := h0.reserve q.toSetup hre hte hah.sound
    obtain ⟨G,hG⟩ := src.seed.retry (W:=extnext) q.toSetup h0.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q src.seed Passextnext.valid hd
    exact hg.reject q src.seed (graph_sound (extnext_small (hg.possible src.seed hk)))
  have h2 : Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
    refine ⟨h1.toAtom, h1.full, lt_of_not_ge fun hn₀ => ?_⟩
    have htw : Contact.TwinPlan H.totalDegree (Raw.index H) 162900000000000000 182 76 := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b
      · exact Biv.edge_twin_27_12
      · exact Biv.edge_twin_28_12
      · exact Biv.edge_twin_29_12
      · exact Biv.edge_twin_30_12
      · exact Biv.edge_twin_31_12
      · exact Biv.edge_twin_24_13
      · exact Biv.edge_twin_25_13
    obtain ⟨F,hF,_,huF⟩ := htw.seed src h1 fit
    have hnF := right_ne_zero_of_mul hF.ne
    have hy : Raw.index (H*F) ≤ 76 + Raw.index H := by
      rw [index_mul h1.prime.ne_zero hnF, add_comm]; exact Nat.add_le_add_right huF _
    have h' : Rich fam jets (H*F) H 162900000000000000 :=
      ⟨⟨h1.prime, dvd_mul_right .., h1.positive⟩, h1.full, h1.large⟩
    have hre : extnext.r ≤ H.totalDegree := by change 24 ≤ _; unfold edgeCore at hecore; omega
    have hte : extnext.t ≤ Raw.index H := by change 12 ≤ _; unfold edgeCore at hecore; omega
    have hah : Ahead H.totalDegree (Raw.index H) 162900000000000000 extnext.z := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    have hbd : income H.totalDegree (Raw.index H) + 256 + extnext.price 76 < target := by
      generalize H.totalDegree = b at hecore ⊢
      generalize Raw.index H = u at hecore ⊢
      rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b <;> decide +kernel
    obtain ⟨G,hG⟩ := hF.retry_cap (W:=extnext) q.toSetup h'.divides hy
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q hF Passextnext.valid (h'.reserve q.toSetup hre hte hah.sound)
    exact hg.reject q hF (graph_sound (extnext_small (hg.possible hF hk)))
  have hplan : EdgePlan H.totalDegree (Raw.index H) := by
    generalize H.totalDegree = b at hecore ⊢
    generalize Raw.index H = u at hecore ⊢
    rcases hecore with ⟨rfl, hl, hr⟩|⟨rfl, hl, hr⟩ <;> interval_cases b
    · exact plan_ext_12_27
    · exact plan_ext_12_28
    · exact plan_ext_12_29
    · exact plan_ext_12_30
    · exact plan_ext_12_31
    · exact plan_ext_13_24
    · exact plan_ext_13_25
  exact τ.haltB_edge ⟨src.seed, fit, src.table⟩ h2 hecore hplan

end EdgeHalt
end Aster71.Swell
end

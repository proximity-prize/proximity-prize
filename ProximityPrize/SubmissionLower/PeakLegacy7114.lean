import ProximityPrize.SubmissionLower.PriceRead116
import ProximityPrize.SubmissionLower.RibbonSea
import ProximityPrize.SubmissionLower.FullRebate
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakAllocation7114
import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.PeakPrices7114
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
namespace Iris71.Certificate.Corridor.Auction.Port.Early
open Iris71.Geo Iris71.Geo.Radial
abbrev mode : Sea.Mode := ⟨910,114,47389,by decide,by decide,by decide⟩
abbrev offer (i : ℕ) : Ticket := desk2.book.row i
def offsetSlice (i : ℕ) : ℕ :=
  if i = 1191 then 1 else
  if i = 1192 then 27 else
  if i = 1999 then 59 else
  if i = 2000 then 91 else
  if i = 2017 then 129 else
  if i = 2018 then 161 else
  if i = 2036 then 199 else
  if i = 2037 then 231 else
  if i = 2038 then 269 else
  if i = 2763 then 292 else
  if i = 2765 then 315 else
  if i = 2823 then 332 else
  if i = 2832 then 334 else
  if i = 2900 then 357 else
  if i = 2901 then 376 else
  if i = 3152 then 399 else
  if i = 3178 then 428 else
  if i = 3674 then 449 else
  0
private def boxA5 (i : ℕ) : ℕ :=
  (entry 31 0x3f7fab5b2a54ac0b2447d1fe2e2be67843b67168658f04f0966f9460e19cc9c1961fdc82b31559043ab4640874d24c0caf3b70195bd1c02894526032a988004379e600651aa200a19710008dda440068423800a2d11001353fc001e927c001844180024b5a000297a60003b4fc0005bcc8000788b0000daf60001040c0001f188000331800003f4600007cec0000eb380001d19000039ca00006d140000d7b80001a8f000033b2000066fc0000c6a800018530000303e00005edc0000b738000167f00002c620000585c0000af1800015c900002af6000053e40000a6f800014a6000028860000503c00009fa800013db0000274e00004e3400009b98000130b000025ae00004af4000095180001289000024aa000048ec0000903800011ed000023720000461400008b5800011510000226e000044740000881800010e900002136000040cc000080c80000fcb00001f2e00003d8c00007a480000e1100001b1e00003504000066c80000ca5000018e20000308c00005f780000ba1000016a600002c14000056880000ab700001506000029a4000052780000a1b000013ce000026cc00004b28000094b000012620000245c0000471800008c90000115e00002254000043d800008610000108e000020b40000409800007f900000fbe00001f1400003d58000079100000eba00001d0c00003948000070f00000dea00001b6c000036d000006c100000d1a0000198c000032f0000065900000c7e000018e4000031a8000063300000c5a00001890000030b8000060b00000bf2000017c400002f4000005e300000bba000016f400002c48000056700000aaa00001484000028c00000507000009ea000013b40000275800004d8000009a60000133c0000261800004b900000968000012c8000024f8000049300000912000012140000233000004030000076a00000e0400001b38000035f0000069a00000d140000199800003290000063200000bfc0000172800002cb0000056200000a5c000013e80000263000004c200000924000011b8000022f00000444000008540000100800001fb000003dc0000078400000ee000001d6000003960000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB5 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt5 (i : ℕ) : ℕ :=
  (entry 31 B16.x53 (i-0))
private def pivotAt5 (i : ℕ) : ℕ :=
  (entry 32 B16.x67 (i-0))
private def pickCue5 (i : ℕ) : ℕ :=
  (if i < 2291 then (if i < 1145 then (if i < 572 then (entry 20 0x7220fe9fb0ea1b0ea2b0e25b0e27b00000000000000000000000000000000000000000000000000000000000007201e7221ce9fb0ea1b0ea2b0e25b0e27b0000000000000000000000000000000000000000000000000000000000000f1cbcf1dbce9ebcea0bcea2b0e25b0e27b0000000000000000000000000000000000000000000000000000000000000f1cbef1dbee9ebeea0beea2bee24bee25be000000000000000000000000000000000000000000000000000000000000f1cc4f1dc4e9ec4ea0c4ea2c4e24c4e26c400000000000000000000000000000000000000000000000000000000000000000f1cc6f1dc6e9ec6ea0c6ea2c6e24c6e26c600000000000000000000000000000000000000000000000000000000000000000f1cc8f1dc8e9ec8ea0c8ea2c8e24c8e26c800000000000000000000000000000000000000000000000000000000000000000f1ccaf1dcae9ecaea0caea2cae24cae26ca00000000000000000000000000000000000000000000000000000000000000000f1ccbf1dcbe9ecbea0cbea2cbe24cbe26cb0000000000000000000000000000000000000000000000000000000000000000000000718ccf9accf1cccf1ecce9fccea0ccea2cce24cce26cc0000000000000000000000000000000000000000000000000000000000000000000000718cdf9acdf1ccdf1ecde9fcdea0cdea2cde24cde26cd0000000000000000000000000000000000000000000000000000000000000000000000718cef9acef1ccef1ecee9fceea0ceea2cee24cee26ce0000000000000000000000000000000000000000000000000000000000000000000000718cff9acff1ccff1ecfe9fcfea0cfea2cfe24cfe26cf0000000000000000000000000000000000000000000000000000000000000000000000718d0f9ad0f1cd0f1ed0e9fd0ea0d0ea2d0e24d0e26d00000000000000000000000000000000000000000000000000000000000000000000000718d1f9ad1f1cd1f1ed1e9fd1ea0d1ea2d1e24d1e26d1000000000000000000000000000000000000000000000000000000000000000000000079c0879e07f9bb0f1cb0f1eb0f1fb0f22b0ea3b0fac05fae04f2f04f3004f3004f3004f3104f3104f3104f3104f3204f3204f3204f3304f3304f3304f3404f3403f3403f3503f3503f3603f3603f3603f3603f3603f3703f3703f3703f3703f3803f3803f3803f3803f3903f3903f3903f3a03f3a03f3a030000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98b9f99b9f9ab9f1cb9f1db9f1fb9f22b9ea3b9ea4b9ea5b9ea6b9ea7b9ea7b9ea7b9ea7b9ea8b9e28b9e28b9e28b9e29b9e29b9e29b9e29b9e2ab9e2ab9e2ab9e2bb9e2bb9e2bb9e2cb9e2cb9dacb9dacb9dacb9dadb9dadb9dadb9dadb9dadb9daeb9daeb9daeb9dafb9dafb9dafb9d2fb9d30b9d30b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98c4f99c4f9ac4f1cc4f1dc4f1fc4f22c4ea2c4ea4c4ea5c4ea6c4ea7c4ea7c4ea7c4ea7c4ea8c4e28c4e28c4e28c4e29c4e29c4e29c4e29c4e2ac4e2ac4e2ac4e2bc4e2bc4e2bc4e2bc4e2cc4dacc4dacc4dacc4dadc4dadc4dadc4dadc4dadc4dadc4daec4daec4daec4dafc4dafc4d2fc4d2fc4d30c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98ccf99ccf9accf1cccf1dccf1fccf22ccea2ccea4ccea5ccea6ccea7ccea7ccea7ccea7ccea8cce28cce28cce28cce29cce29cce29cce29cce2acce2acce2acce2acce2bcce2bcce2bcce2cccdacccdacccdacccdacccdadccdadccdadccdadccdadccdaeccdaeccdaeccdafccdafccd2fccd2fccd30cc000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0xda3b0da5b0da8b0e2e06e2e06e2e06e2e06e2e06e2f06e2f06e2f06e2f06e3006e3005e3005e3005e3105e3105e3105e3205e3205d2db0d2db0d2db0d2db0d2db0d2eb0d2eb0d2eb0d2eb0d2fb0d2fb0d2fb0d2fb0cb0b0cb0b0cb0b0cb1b0cb1b0cb1b0cb1b0cb2b0cb2b0cb3b0cb3b0cb3b0cb4b0cb4b0cb5b0cb5b0cb6b0cb7b0cb7b0cbe20cbe20cbf20cbf20cc020cc020cc120cc220cc220cc320cc320c4420c4520c4620c4620c4720c4820c4920c4b20c4c20c4d20bcf20bd720b6020b6b200000061bb959eb959eb9e22b9da3b9da4b9da7b9d27b9d27b9d27b9d27b9d28b9d28b9d28b9d28b9d29b9d29b9d29b9d29b9d29b9d2ab9d2ab9d2ab9d2bb9d2bb9d2bb9d2bb9d2bb9d2cb9d2cb9d2cb9d2cb9d2cb9d2db9cadb9cadb9cadb9cadb9cadb9caeb9caeb9caeb9cafb9cafb9cafb9cafb9cb0b9cb0b9cb0b9cb1b9cb1b9cb1b9cb2b9c32b9c33b9c33b9c33b9cbca0cbd9ecbd9ccbe9bcbf9acbf99cc097cc097cc197c4293c4293c4391c4490c458fc468dc478bc488ac4989c4a87c4c85c4d83bcf81bd77eb617bb6b7a0000061bc461ec459ec4e22c4da3c4da4c4da7c4d27c4d27c4d27c4d27c4d27c4d28c4d28c4d28c4d28c4d29c4d29c4d29c4d29c4d2ac4d2ac4d2ac4d2bc4d2bc4d2bc4d2bc4d2bc4d2bc4d2cc4d2cc4d2cc4d2cc4d2cc4cadc4cadc4cadc4cadc4caec4caec4caec4caec4caec4cafc4cafc4cafc4cafc4cb0c4cb0c4cb0c4cb1c4cb1c4c31c4c32c4c32c4c33c4c33c4c34c4c34c4c35c4c36c4c36c4c37c4bb8c4bb9c4bbbc4bbcc4bbdc4bbfc4bc0c4bc1c4bc3c4bc4c4bc6c4bc7c4b49c4b4bc4b4dc4b4fc4b58c4ae3c4aeec40000069bb061cb06a2076a407ea1b0e23b0e24b0eab06ead06ead06ead06eae06eae06eae06eaf05eaf05eaf05eb005e3005eb005eb105eb105e3105e3205e3205e3205e3205e3304d2db0d2db0d2eb0d2eb0d2eb0d2fb0d2fb0d2fb0d30b0d30b0d30b0d30b0d31b0d31b0d31b0d32b0d32b0e3803e3903e3903e3903e3a03e3a03e3a03e3b03e3b03dbc03dbc03dbd03dbd03dbe03dbe03dbf03cc320cc320cc420dc102dc202dc302dc402cc820cc920c4a20c4b20d4902d4b01c5020bd220bd520adbb0adfb0ae6b0a71b00000061bb9f1eb9e9fb9e20b9e22b9e23b9e24b9da6b9da6b9da6b9da6b9da7b9da7b9da7b9da8b9da8b9da8b9da9b9da9b9da9b9da9b9daab9daab9daab9daab9d2ab9d2bb9d2bb9d2cb9d2cb9d2cb9d2db9d2db9d2db9d2db9d2db9d2eb9d2eb9d2eb9d2eb9d2fb9d2fb9cafb9cb0b9cb0b9cb0b9cb0b9cb1b9cb1b9cb2b9cb2b9cb2b9cb3b9c33b9cbe94cbe93cbf92cc091cc090cc18fcc28dcc28bcc38bcc489cc488cc587cc686cc784c4882c4a80c4b7fc4c7fc4e7ec507dbd27cbd57badbb0adfb0ae6b0a71b00000061bc4f1ec4e9fc4ea1c4e22c4da3c4e24c4da6c4da6c4da6c4da6c4da7c4da7c4da7c4da8c4da8c4da8c4da9c4da9c4da9c4da9c4daac4daac4daac4daac4daac4d2bc4d2bc4d2cc4d2cc4d2cc4d2dc4d2dc4d2dc4d2dc4d2dc4d2ec4d2ec4d2ec4d2ec4d2ec4d2fc4cafc4cafc4cb0c4cb0c4cb0c4cb1c4cb1c4cb1c4cb2c4cb2c4cb3c4c33c4c33c4c34c4c35c4c35c4c36c4c37c4bb7c4bb8c4bb9c4bbbc4bbec4bbfc4b41c4b43c4b45c4b47c4b49c4b4bc4b4dc4ad0c4ad3c4ad6c4adac4adfc4ae6c4af1c4000000000069acc61cccf1eccea0ccea0cce22ccda3cce24ccda6ccda6ccda6ccda6ccda7ccda7ccda7ccda8ccda8ccda8ccda9ccda9ccda9ccda9ccdaaccdaaccdaaccdaaccdaaccd2bccd2bccd2cccd2cccd2cccd2dccd2dccd2dccd2dccd2dccd2eccd2eccd2eccd2eccd2eccd2fcccafcccafcccb0cccb0cccb0cccb1cccb1cccb1cccb2cccb2cccb3ccc33ccc33ccc34ccc35ccc35ccc36ccc37ccbb7ccbb8ccbb9ccbbbccbbeccbbfccb41ccb43ccb45ccb47ccb49ccb4bccb4dccad0ccad3ccad6ccadaccadfccae6ccaf1cc0000072011 (i-572))) else
    (if i < 1718 then (entry 20 0x42dc942ec942ec94b0c9430c9430c93b0c93b1c9d31c9d31c9d32c9cb2c9cb2c9cb3c9c34c9bb4c9bb4c9bb5c9bb6c9bb6c9bb7c9bb8c9b39c9b3ac9b3bc9b3dc9b3ec9b3fc9b41c9b42c9b44c9b46c9b48c9acac9ad4c9adfc9aebc9000000000061cb659eb651fb6520b6522b6524b6524b6524b6525b64a5b64a5b64a6b64a6b64a6b64a7b64a7b64a7b64a7b64a8b64a8b64a8b64a8b64a9b64a9b64a9b64aab64aab64aab64abb642bb642bb64acb642cb642cb64aeb64aeb64aeb642eb642eb642fb642fb6d30b6d31b6c30b6c30b6bb1b6bb1b6c31b6c31b6c32b6c32b6c33b6c33b6c34b6bb4b6bb5b6bb6b6bb7b6bb7b6bb8b6bb9b6bbdaebbeabbbfaabc1a7bc2a4bc3a2bc4a1bc69fbc79abc997bcb96b508fb5887b5e82ae97f000000000061dc259ec259fc2520c2522c2524c2524c2524c2525c2525c24a5c24a6c24a6c24a6c24a7c24a7c24a7c24a7c24a7c24a8c24a8c24a8c24a8c24a9c24a9c24a9c24aac24aac24abc24abc242bc242bc24acc252ec24aec24aec24aec24aec242ec242fc242fc242fc2d2fc2d31c2c30c2bb0c2bb1c2c31c2c31c2c32c2c32c2c32c2c33c2bb4c2bb4c2bb5c2bb5c2bb6c2bb7c2bb8c2bb9c2bbac2b3bc2b3cc2b3ec2b3fc2b41c2b43c2b44c2b46c2b48c2acbc2acec2ad5c2adac2ae0c2aecc2000000000061dc959ec951fc9521c9522c9524c9524c9524c9525c9525c94a5c94a5c94a6c94a6c94a7c94a7c94a7c94a7c94a7c94a8c94a8c94a8c94a8c94a9c94a9c94a9c94aac94aac94abc94abc942bc942bc94acc942cc94aec94aec94aec94aec942ec942ec942fc942fc9d30c9d31c9c30c9bb0c9bb1c9c31c9c31c9c32c9c32c9c32c9c33c9bb4c9bb4c9bb5c9bb5c9bb6c9bb7c9bb8c9bb9c9bbac9b3bc9b3cc9b3ec9b3fc9b41c9b43c9b44c9b46c9b48c9acbc9acec9ad5c9adac9ae0c9aecc9000000000059b9859d9859e985a0985a298523985a70e5a80c5aa0c5ab0a5ad065ae065b0055b107db705d3a05d3e04d4203d4502bcc20ccd02b5420b5920b5f20ae9200000059ab759cb759eb759fb7521b7522b7524b7525b7526b7527b7e2cb74acb7daeb7c2fb7cb0b7c34b7c3da9c41a0c449abc695bc891bcc8cbce89bd186b5482b597fb5f7eb6a7c0000061bc259cc259ec259fc25a1c2522c2524c2525c2526c2527c24a9c252cc242dc2c2fc2cb0c2c34c2bb8c2b3ec2b41c2b45c2b49c2acbc2acec2ad2c2ad6c2adbc2ae1c2aedc2000000000059bc959cc959ec95a0c95a1c9522c9524c9525c9526c9527c94a9c952cc942dc9c2fc9cb0c9c34c9bb8c9b3ec9b41c9b45c9b49c9acbc9acec9ad2c9ad6c9adbc9ae1c9aedc900000ab5b8a4ab89e7b800000ab5c4a4ac49e7c400000b37b8accb89e7b800000b39c4accc49e7c400000b3cb8aceb8a67b800000babc4b3cc4acec4a67c400000baeb0b3db0ad1b0a68b000000baeb9b40b9ad1b9a68b900000bb1c4b40c4ad1c4a68c400000425b8badb8bb6b8b44b8ad4b8a68b00000000000425c4bacc4bb6c4b44c4ad4c4ae8c40000000000c28b8bb0b8bbbb8b47b8ad5b0ae9b00000000000c28c4bb0c4bbbc4b47c4ad5c4ae9c400000000004a0b04a3b052907c28b0caab0c2eb0c34b0bbcb0b47b0b55b0aeab0000000000049fb94a2b94a3b9c27b9ca9b9c2cb9c33b9bbbb9b47b0b55b0aeab0000000000049fc44a2c44a3c4c27c4ca9c4c2cc4c32c4bbbc4b47c4b55c4aeac400000000005a6095a807ca9b0cabb0c31b0c3ab0bc3b0b4cb0b5ab0aebb00000000000520b9522b9ca8b9caab9c2fb9c38b9bc3b0b4cb0b5ab0aebb00000000000520c40000000000ca8c4caac4c2fc4bb8c4bc2c4b4cc4b5ac4aebc4000005a607da4b0d28b0cadb0cb3b0c3bb0bc6b0b4fb0b5bb0aecb0000005a0b9da4b9d27b9cabb9c30b9c3bb0bc6b0b4fb0b5bb0aecb0000005a0c4da4c4d27c4cabc4c30c4c39c4bc4c4b4ec4b5bc4aecc40000061ab061db059fb062507 (i-1145)) else
    (entry 20 0x329c232dc22b2c29bac2a44c29d0c29dbc29e6c200000000003ac982b2983b80dac298a4898a51989db989e698000000000032bb72b1b7338b7ac1b7a48b7a51b7a5cb79e6b700000000002abc22b0c2238c2ac1c2a48c2a51c2a5cc29e6c200000000003a7983ac983319833798abd98ac998a56989e7980000000000000003a5b73a9b732bb732db7332b72b8b7abfb7ac9b7a56b79e7a60000000000424c23a5c23a9c232bc232dc2332c22b8c2abfc2ac9c2a56c2a67c200000000004a2b6425b63a5b63a5b63a5b63a6b63a6b63a6b63a6b63a6b63a7b63a7b63a7b63a7b63a7b63a8b63a8b63a8b63a8b63a9b63a9b63a9b63a9b63a9b63a9b63aab63aab63aab63aab63aab63aab63abb63abb63abb63abb63abb63abb63acb63acb63acb63acb63adb63adb63adb63adb63adb63aeb63aeb63aeb63aeb63afb63afb63afb63b0b63b0b63b0b6331b6331b6331b6332b6333b6333b6334b6334b6335b62b5b6336b6336b6b37b6ab8b6ab9b6abab6abab6abbb6abcb6abdb6abeb6abfb6ac0b6ac2b6ac4b6ac6b6ac7b6ac9b6acbb6a56a6a679e00000000004a2c2423c2423c2423c2424c2424c23a4c23a4c23a5c23a5c23a5c23a5c23a6c23a6c23a6c23a7c23a7c23a7c23a7c23a7c23a8c23a8c23a8c23a8c23a9c23a9c23a9c23a9c23aac23aac23aac23abc23abc23abc23abc23acc23acc23acc23acc23acc23adc23adc23adc23adc23aec23aec23aec23aec23afc23afc23afc23b0c2330c2330c2331c2331c2331c2332c2332c2333c2333c2334c2334c22b5c2336c2336c2b37c2ab8c2ab9c2abac2abac2abbc2abcc2abdc2abec2abfc2ac0c2ac2c2ac4c2ac6c2ac7c2ac9c2acbc2a56c2a68c2000000000000000000004a4b64a5b6426b6428b642ab63acb63adb63afb63b1b6333b6b36b6b3eb6acaacad79ea67940000051fc20000000000524c24a6c2426c2428c242ac23acc23adc23afc23b1c2b35c2b3ec2acac2ad7c2a69c20000051fc90000000000524c94a6c9426c9428c942ac93acc93adc93afc93b1c9b35c9b3ec9acac9ad7c9a69c900000520b6521b6523b64a3b64a5b6427b6429b642ab642cb63adb63afb6432b6bb7b6b3fb6b48a7ad39aadd92a688e0000051fc2521c2523c24a3c24a5c2427c2429c242ac242bc242dc23afc23b0c23b2c2b35c2b38c2b3ec2ac8c2ad3c2adfc2aeac20000051fc9521c9523c94a3c94a5c9427c9428c942ac942bc942dc93afc93b0c93b2c9b35c9b38c9b3ec9ac8c9ad3c9adfc9aeac90000059fb65a0b6521b64a3b64a3b64a3b64a3b64a4b64a4b64a4b64a4b64a4b64a5b64a5b64a5b64a6b64a6b64a6b64a7b64a7b64a7b64a7b64a8b64a8b64a8b64a8b6429b6429b6429b642ab642ab642ab642bb642bb642bb642cb642cb642cb642cb642cb642db642db642db642eb642eb642fb6430b6430b63b0b63b0b6d31b6d31b6d32b6cb2b6cb2b6cb3b6c34b6c34b6bb4b6bb5b6bb5b6bb6b6bb7b6bb7b6bb8b6b3ab6b3ab6b3bb6b3db6bc0afbc1adbc2aab44a7b45a5b47a2b49a1b4b9db5393ade8aae8860000059fc25a0c2521c24a3c24a3c24a3c24a3c24a4c24a4c24a4c24a4c24a4c24a5c24a5c24a5c24a6c24a6c24a6c24a7c24a7c24a7c24a7c24a8c24a8c24a8c24a8c24a9c24a9c2429c242ac242ac242ac242bc242bc242bc242bc242cc242cc242cc242cc242dc242dc242dc242dc242ec242ec24b0c2430c2430c23b0c23b1c2d31c2d31c2d32c2cb2c2cb3c2cb3c2c34c2bb4c2bb4c2bb5c2bb6c2bb6c2bb7c2bb8c2b39c2b3ac2b3bc2b3dc2b3ec2b3fc2b41c2b42c2b44c2b46c2b48c2acac2ad4c2adfc2aebc20000059fc95a0c9521c94a3c94a3c94a3c94a3c94a3c94a4c94a4c94a4c94a4c94a5c94a5c94a5c94a5c94a6c94a6c94a7c94a7c94a7c94a7c94a8c94a8c94a8c94a8c94a9c94a9c9429c942ac942ac942ac942bc942bc942bc942bc942cc942cc942cc942cc942dc942dc942dc9 (i-1718)))) else
    (if i < 3436 then (if i < 2863 then (entry 20 0x2b1b42b2b42b2b42b3b42b3b42b4b42b5b42b5b42b6b42b7b42b8b4ab9b4a3ab4a3bb4a3cb4a3eb4abeb4abfb4ac0b4a42b4a44b4a46b4a48b4a51b4a5cb49e7b400000000004a2c1423c100000426c1426c1427c1428c1428c1428c1429c1429c100000429c142ac142ac142ac1329c13aac13aac132ac132ac132bc132bc132bc132bc132cc132cc132cc132cc132dc132dc132dc132ec132ec132ec132fc132fc132fc1330c12b0c12b1c12b1c12b1c12b2c12b2c12b3c12b4c12b4c12b5c12b6c12b6c12b7c12b8c1a39c1a3bc1a3cc1a3dc1abdc1abfc1ac0c1a42c1a43c1a45c1a48c1a51c1a5cc19e7c1000000000000000423c700000426c7426c7427c7428c7428c7428c7429c7429c7429c7429c742ac742ac742ac7329c73aac73a9c732ac732ac732bc732bc732bc732bc732cc732cc732cc732dc732dc732dc732dc732ec732ec732ec732fc732fc732fc7330c72b0c72b1c72b1c72b1c72b2c72b2c72b3c72b4c72b4c72b5c72b6c72b6c72b7c72b8c7a39c7a3bc7a3cc7a3dc7abdc7abfc7ac0c7a42c7a43c7a45c7a48c7a51c7a5cc79e7c7000000000000000000004a3b4424b4424b4425b4425b4425b44a6b44a7b4425b4426b44a7b44a7b44a7b4427b4428b4428b4428b43a7b43a7b43a8b43a8b43a8b43a9b43a9b43a9b43a9b43aab43aab432ab43ab773ac753ac733ac713ac703ad6f3ad6e3ad6b3ae6b3ae693ae673ae663af653af643af623b0613b05f3b15d3b15c3b15a3b25b3b2573b2553b3543b3533b4523b4513b5503364e3364c3374b3374b3b8573394db3a51b3b51b3c51b3d4cb3e4cb3f48b4047b4240b4340b453ab4739b4939acf36ad92fa6329000000000000000000004a3bd424bd424bd425bd425bd425bd4a6bd4a7bd425bd426bd4a7bd4a7bd4a7bd427bd428bd428bd428bd428bd428bd3a8bd3a9bd3a8bd3a9bd3a9bd3a9bd3a9bd3a9bd3aabd3aabd32abd32abd32bbd32bbd32bbd32bbd32bbd32cbd32cbd32cbd32cbd32dbd32dbd32dbd32ebd32ebd32ebd32fbd32fbd32fbd330bd330bd331bd331bd2b2bd2b2bd2b3bd2b3bd3b6bd336bd2b6bdab7bdab8bdab9bdb39bdababdabbbdabcbdabebdabfbdac0bdac2bdac4bdac6bdac8bda4abda51bda5ca89e7a30000000000000004a2c14a3c14a5c14a5c14a6c14a6c14a6c14a6c14a7c14a7c14a7c14a7c14a7c14a7c1427c1428c1428c1428c1428c1428c1428c13a8c13a8c13a9c13a9c13a9c13a9c13a9c13aac132ac132ac132ac132bc132bc132bc132bc132bc132cc132cc132cc132cc132dc132dc132dc132ec132ec132ec132fc132fc132fc1330c1330c1331c1331c12b2c12b2c12b3c12b3c13b6c1336c12b6c1bb7c1bb7c1bb8c1ab9c1abac1abbc1abcc1abec1abfc1ac0c1ac2c1ac4c1ac6c1a48c1a4ac1a51c1a5cc1a67c100000000004a0c74a2c74a3c74a5c7425c7425c74a6c74a6c74a7c74a7c74a7c74a7c74a7c7427c7428c7428c7428c7428c73a8c73a8c73a9c73a8c73a9c73a9c73a9c732ac732ac732ac732ac732bc732bc732bc732bc732bc732cc732cc732cc732cc732dc732dc732dc732ec732ec732ec732fc732fc732fc7330c7330c7331c7331c72b2c72b2c72b3c72b3c73b6c7336c72b6c7bb7c7bb7c7bb8c7ab9c7abac7abbc7abcc7abec7abfc7ac0c7ac2c7ac4c7ac6c7a48c7a4ac7a51c7a5cc7a67c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009509896598000002b1b72bfb79d0b7965b7000002b1c22bfc29d0c2965c2000002b3982b8989c4989d498965980000032db72b2b72b7b7a44b79d4b7965b70000032dc232fc22b2c293ac2a44c29d4c29e5c2000000000000000a42989d0989db98966980000032bb732fb79b9b7a42b79d0b79dbb79e6b7 (i-2291)) else
    (entry 20 0x230bb231bb231bb232bb232bb233bb233bb234bb235bb235bb2b8bb238bbb38bba3abbabbbba3bbba3cbba3ebba3fbba41bba43bb9c4bb9c7bb9ccbb9d0bb9d4bb9dabb9e5bb000000000000000000003a5c0426c03a6c03a6c03a7c0428c0428c03a7c0428c0429c03a9c0328c0328c02a8c03a9c03aac032ac032ac02a9c02aac02aac02aac02abc02abc022bc022bc022cc022cc022cc022dc022dc022dc022ec022ec022ec022fc022fc0230c0230c0231c0231c0232c0232c0233c0233c0234c0235c0235c02b8c0238c0b38c0a3ac0a3bc09bcc0a3cc0a3ec0a3fc0a41c09c3c09c5c09c7c09c9c09d0c09d4c09dbc0966c0000000000000000000003a5c5426c53a6c53a6c5427c5428c5428c5428c5428c5429c53a9c53a9c5328c52a8c53a9c53aac532ac532ac52a9c522ac52aac52aac52abc52abc522bc522bc522cc522cc522cc522dc522dc522dc522ec522ec522ec522fc522fc5230c5230c5231c5231c5232c5232c5233c5233c5234c5235c5235c52b8c5238c5b39c5a3ac5abac5a3bc5a3cc5a3ec5a3fc5a41c59c3c59c5c59c7c59c9c59cfc59d4c59dbc5966c500000000000000000000000000000000000000000000000000000008c26b8c56b8c76b8ca6b9536b8e46b00000230b5235b5238b523bb58c2b58c5b58c7b594bb595ab5965b500000230c1235c1238c123bc18c2c18c5c18c7c194bc195ac1965c1000002af6b2336b1ba6b9416b9466b94f6b95a6b9656b000002aeb5233b51b8b5238b5940b5946b594fb595ab5965b5000002aec12b0c11b4c11bac1940c1946c194fc195ac1965c10000000000000000000023a6b9c16b9486b94f6b95a6b9656b000002abb52b0b51b7b523bb59c1b5948b59cfb595ab5965b5000000000032ac12abc12adc11b1c11b4c123bc19c1c1948c19cfc195ac1965c10000000000000002ab6b2af6b2b46b2b96b2be0b9c76b9d06b95a6b9656b0000000000000002abb52b1b52b6b52bab59bfb59c2b59c7b59d0b59dbb59e6b500000000003a8c12abc122ec12b3c12b9c19bfc19c2c19c7c19d0c19dbc19e6c10000000000424b43a6b4325b4326b4326b4326b4326b42a7b42a7b42a7b42a7b42a7b42a8b42a8b42a8b42a9b42a9b42a9b42aab42aab42aab42abb42abb42abb42abb42acb42acb42acb42acb42adb42adb42adb42adb42aeb42aeb42aeb42aeb42afb42afb42afb42b0b42b0b42b1b42b1b42b1b42b2b42b2b42b3b42b3b42b4b42b4b42b5b42b5b42b6b42b7b42b8b42b9b423ab42bab4a3bb4a3db4a3eb4a3fb4a40b4a41b4a44b4a45b4a47b49d0b49dbb49e6b4000000000000000423c1424c13a6c1325c12a5c12a5c12a6c12a6c12a6c12a7c12a7c12a7c12a7c12a8c12a8c12a8c12a8c12a9c12a9c12a9c12aac12aac12aac12abc12abc12abc12abc12acc12acc12acc12acc12adc12adc12adc12adc12aec12aec12aec12aec12afc12afc12afc12b0c12b0c12b1c12b1c12b1c12b2c12b2c12b3c12b3c12b4c12b5c12b5c12b6c12b7c12b8c12b8c12b9c123ac1a3bc1a3dc1a3dc1a3ec1a40c1a41c1a43c1a45c1a47c1a50c19dbc19e6c1000000000000000423c7424c73a6c72a5c72a5c72a5c72a6c72a6c72a6c72a7c72a7c72a7c72a7c72a8c72a8c72a8c72a8c72a9c72a9c72a9c72aac72aac72aac72abc72abc72abc72abc72acc72acc72acc72acc72adc72adc72adc72adc72aec72aec72aec72afc72afc72afc72b0c72b0c72b0c72b1c72b1c72b1c72b2c72b2c72b3c72b3c72b4c72b5c72b5c72b6c72b7c72b8c72b8c72b9c723ac7a3bc7a3dc7a3dc7a3ec7a40c7a41c7a43c7a45c7a47c7a50c79dbc79e6c700000000004a2b4000000000000000427b4427b4428b4428b4428b4429b4429b4429b4429b43a9b43a9b4329b4329b4329b432ab432ab432ab432bb432bb432bb432cb432cb432cb432db432db432db432db432eb432eb432eb432fb432fb42afb42b0b42b0b42b0b42b1b4 (i-2863))) else
    (if i < 4009 then (entry 20 0x8c5c08c8c08cbc094ec0959c08e4c0000001aec51b4c51b9c51bdc58c2c58c5c58c8c58cbc594ec5959c58e4c5000002abb11aeb11b2b11b5b11b7b11bab193fb1941b1944b1946b194cb1954b195ab1965b1000002adc022fc0231c01b4c0138c013bc093fc0941c0944c0945c094bc0953c095ac0965c00000032bb122db122fb11b2b11b5b11b8b11bab193eb19c2b1946b194cb194fb1954b195ab1965b10000032ac032bc022cc022ec01b2c01b5c01b8c01bac023dc0940c09c3c09c8c094fc0953c095ac0965c000000328c532bc522cc522ec51b2c51b5c51bac523dc5940c5943c59c6c5948c594fc5953c595ac5965c50000000000000000000000000000003a8383a8383283832838328382a8382a8382a8382a8382a9382a9382aa382aa382aa382ab3822b3822c3822c3822c3822c3822d3822d3822d3822d3822e3822e3822f3822f3822f3822f38230382303823038231382313823238232382323823338233382343823438235382353823638236382373823738238382393823a3823b382ba0ba3d38a3f38a3f38a41389c3389c4389c6389cb389533895a3896538000000000000000000003a7b33a7b33a7b33a7b33a7b3328b3328b3328b3328b3328b32a8b3228b3228b3229b3229b3229b322ab322ab322ab322bb322bb322bb322bb322cb322cb322cb322cb31adb31adb31aeb31aeb31aeb31afb31afb31afb31b0b31b0b31b0b31b1b31b1b31b2b31b2b31b3b31b3b31b4b31b4b31b5b31b6b31b6b31b7b31b8b31b8b31b9b323ab39bcb39bdb39bfb39bfb39c1b39c3b39c4b39c6b39ccb39cfb3954b395ab3965b3000000000000000000003a6c03a6c03a7c03a7c03a7c03a7c03a8c03a8c03a8c03a8c03a8c0328c0329c02a8c0228c0229c0229c0229c022ac022ac022ac022ac022bc022bc022bc022bc022bc022cc022cc01adc01adc01adc01aec01aec01aec01afc01afc01afc01b0c01b0c01b1c01b1c01b1c01b2c01b2c01b3c01b3c01b4c01b5c01b5c01b6c01b7c0237c0238c0239c01bac023bc09bdc09bec09bfc09c0c09c2c09c4c09c6c09c9c09cfc0954c095ac0965c0000000000000000000003a6c53a6c53a7c53a7c53a7c53a7c53a8c53a8c53a8c53a8c53a8c53a9c5329c5329c5329c53aac53abc53abc50000022ac522ac522ac522bc522bc522bc522bc522bc522cc522cc51adc51adc51adc51aec51aec51aec51afc51afc51afc51b0c51b0c51b1c51b1c51b1c51b2c51b2c51b3c51b3c51b4c51b5c51b5c51b6c51b7c5237c5238c5239c51bac523bc59bdc59bec59bfc59c0c59c2c59c4c59c6c59c9c59cfc5954c595ac5965c50000000000000004262f4262c3a7263a7293a72642835428313a82642933429304292e3a92d3aa2a3aa2b3aa2a3aa283aa2732b2532a2332b2132b2132b1f32c1b32c1b32c1a32d1932d1932d1832d1732e1732e1732e1632f1632f1532f153301433014331122b1122b1102b2102b2102b30e2b30c2b40c2b50c2b50c2b60a2b60a2b7062b8062b906abb0aabc0aabd0aabe0aabf06ac006a4305ac305ac504a4a03a51029d8029e30100000000000000000000425b3425b3425b3425b3426b3426b33a6b3427b3427b3428b3428b3428b3428b33a9b3328b3328b32a8b32a8b32a8b32a9b32a9b32a9b32aab32aab32aab32aab32abb32abb32abb32acb322cb322cb322cb322db32ae792ae782af742af722af6f2b06d2b06a2b1682b1662b2652b2622b3602b35e2b45b2b45a2b5562b5542b6532b7512b84f2b84e2ba5dabb55abc55abd53abe51abf4ea414ba4248a4447a4640a4b39a4e379d2369d8349e32f00000000000000000000425bb425bb425bb425bb426bb426bb3a6bb3a6bb427bb428bb428bb428bb428bb3a9bb3a9bb3a9bb3a9bb3a9bb3a9bb3aabb32abb32abb2a9bb2aabb2aabb2aabb2abbb2abbb2abbb22bbb22cbb22cbb22cbb22dbb22dbb22dbb22ebb22ebb22ebb22fbb22fbb230bb (i-3436)) else
    (entry 20 0x1bf09943139481394a138d2138da13865130000012cb212fb2132b2135b2138b213cb200000942b2946b294bb28cfb28d3b28dab28e5b20000012cbf12ebf131bf137bf13bbf13fbf942bf946bf94bbf94fbf953bf8d9bf8e4bf0000012cc312ec3131c3137c313bc313fc3942c3946c394bc394fc3953c38d9c38e4c3000000000000000000001bc139bf139c1139451394b1395313959138e313000001aab21acb212fb2132b2135b2139b293db293fb2942b2944b2946b2949b294cb294fb2954b295ab28e5b2000001aabf1abbf1adbf130bf133bf136bf138bf13cbf940bf942bf946bf94bbf94fbf953bf95abf965bf00000000000000000000000001b513238139bb13a3c13a3f139c4139c81394b1394e1395313959139641300000227b21a8b21a9b21abb21aeb2131b2133b2136b293ab29bcb29bfb2942b2944b2947b2949b294cb2950b2954b295ab2965b200000327bf2a8bf1a9bf1abbf1adbf1b0bf133bf136bfababf9bbbf9bfbf9c2bf944bf946bf949bf94cbf94fbf954bf95abf965bf00000327c32a8c31a9c31abc31adc31b0c3133c3136c3ab9c39bbc39bfc39c2c3944c3946c3949c394cc394fc3954c395ac3965c3000000000000000000000000000000000000000000000000003a7493a74a3a74632744327433274132845328423283f3283c3283d3293b2a93b2a92c2a92422a2322a2222a2122a2122b1d22b1b22b1a22c1922c1922c1822d1722d1722d1622d1522e1422e1422f1422f1222f1223012230102310e2310e2320e2320e2330c2330c2340a2340a2350623606ab90aab90aaba0aaba0aabb06abd06abe06abf05a4005a4204a4304a4504a4a03a4d029d1029d8029e20100000324b2324b2325b2325b2325b2325b22a6b2326b2326b2326b2327b2327b2327b2328b2328b2227b2228b2228b2228b2228b2228b2228b2229b2229b21a9b21a9b21aab21aab21aab21aab21abb21abb21abb21acb21acb21acb21acb21adb21adb21aeb21af761af722306e1b06c231681b1661b2631b25f1b35c1b3591b456a3760a375fa385ea385da395aa3a58a3b56a3c53a3d50a3e4ea404ba4148a4347a44409c63e9c8399cb399ce379d2369d8329632c00000324ba324ba325ba325ba325ba325ba2a6ba326ba326ba326ba326ba327ba327ba328ba328ba328ba2a8ba2a9ba2a9ba2a9ba2a9ba2a9ba2a9ba2a9ba229ba22aba229ba1aaba1aaba1aaba1aaba1abba1abba1abba1acba1acba1acba1adba1adba1adba1aeba1aeba1afba1afba1b0ba1b0ba1b1ba1b1ba1b2ba1b3ba1b3bab37baab7baab7baa37baa38ba9b9ba9baba9bbba9bcba9beba9bfba9c1ba9c2ba9c4ba9c6ba949ba94cba94fba954ba95bba966ba000000000000000000000000000000325bf325bf325bf325bf325bf2a5bf2a6bf2a6bf2a6bf327bf327bf327bf328bf328bf328bf2a8bf228bf228bf228bf2a9bf2a9bf2a9bf229bf1a9bf1a9bf1aabf1aabf1aabf1aabf1abbf1abbf1abbf1acbf1acbf1acbf1adbf1adbf1adbf1aebf1aebf1afbf1afbf1b0bf1b0bf1b1bf1b1bf1b2bf1b3bf1b3bf235bf1b6bfa37bf9b8bfa38bf9b9bf9babf9bbbf9bcbf9bebf9bfbf9c1bf9c2bf9c4bf9c6bf949bf94cbf950bf954bf95bbf966bf000000000000000000000000000000325c3325c3325c3325c3325c32a5c32a6c32a6c32a6c32a6c3327c3327c3328c3328c3328c32a8c32a8c32a9c32a9c32a9c32a9c3229c3229c31a9c31aac31aac31aac31aac31abc31abc31abc31acc31acc31acc31adc31adc31adc31aec31aec31afc31afc31b0c31b0c31b1c31b1c31b2c31b3c3235c3235c3ab7c3a37c3a37c3a38c39b9c39bac39bbc39bcc39bec39bfc39c1c39c2c39c4c39c6c3949c394cc3950c3954c395bc3966c3000001adb11b0b11b3b11b5b11b7b11bab11bdb18c2b18c5b18c7b18c9b194bb1953b18dab18e5b1000001aec01b4c01b9c01bdc08c2c0 (i-4009)))))
private def pickSlice5 (i : ℕ) : ℕ :=
  (entry 20 0x3abc53abc5327c1327c1327c1327c1327c1327c1327c1327c1327c1328c1328c1328c1328c1328c1328c1328c1328c1328c1328c1329c1329c13a6b53a6b53a6b53a6b53a6b53a6b53a6b53a6b53a6b53a7b53a7b53a7b53a7b53a7b53a7b53a7b53a7b53a7b53a7b53a7b53a8b53a8b53a8b53a8b53a8b53a8b53a8b53a8b53a8b5424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4424b4425b4425b4425b4425b4425b4425b4425b4425b4425b4425b4425b4425b4425b4426b4426b4426b4426b4426b4426b4426b4426b4426b4426b4426b4427b4427b4427b44a3c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a4c14a5c14a5c14a5c14a5c1425c1425c1425c1429c1429c14a1c74a1c74a1c74a1c74a1c74a1c74a1c74a1c74a1c74a2c74a2c74a2c74a2c74a2c74a2c74a2c74a2c74a3c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a4c74a5c7425c7425c7425c7425c7425c7425c751fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb651fb6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6520b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6521b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6522b6523b651fc251fc251fc2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2520c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2521c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c2522c251fc951fc951fc9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9520c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9521c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9522c9520c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4521c4522c4522c4522c4522c4522c4522c4522c4522c4522c4522c4522c4522c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da4c4da5c4da5c4 (i-0))
private def buildCue (r : Ticket) (code : ℕ) : Sea.Cue :=
  let A := boxA5 (code%256)
  let B := boxB5 ((code/256)%128)
  let j := (code/32768)%16
  let a := alphaAt5 j
  let t := pivotAt5 j
  let S := 1000000000000
  let p := 2130706433
  let s := 40344010
  let d := r.y*(3*r.x-1)+(r.x-r.y)*(3*r.y)
  let w := 6*r.y*(r.ah+p*r.bh)
  let v := S-s*d
  let m := ((r.rate*10000000-d)*v*v-((4*S*S+5*S*v)*d+v*v)*w)/(p*r.bh*v*v)
  let c := 4*s*a*S/(t*t)
  let u := (c+8001000000000-a+2*t)*S
  let z := m*(2*t+s)*p-S
  let e := 40*(a+s)*m
  let b := max ((u*p+z-1)/z) ((89*S*S+40*S*(a+s)+e-1)/e)
  let n := min (min A B) (min ((88021+r.x)/r.x) ((28892+r.y)/r.y))
  let step := max 3 (2*((n+12)/13/2)+1)
  ⟨A,B,m,a,b,c,t,step,13,false⟩
def s9 (i : ℕ) := pickSlice5 i / 524288
def e9 (i : ℕ) := pickCue5 i / 524288
def sliceOffer (i k : ℕ) : Ticket :=
  { offer i with bl := (offer i).bl+k, bh := (offer i).bl+k }
def segmentCheck (i k : ℕ) : Bool :=
  let b := offsetSlice i - 1 + k
  if s9 b = 1 then
    @Sea.Cue.tiltTest mode (buildCue (sliceOffer i k) (pickSlice5 b)) (sliceOffer i k) mode.start 1051
  else
    @Sea.Cue.test mode (buildCue (sliceOffer i k) (pickSlice5 b)) (sliceOffer i k) mode.start 1051
def splitCheck (i : ℕ) : Bool :=
  decide (0 < offsetSlice i) && allN ((offer i).bh+1-(offer i).bl) (segmentCheck i)

def note (i : ℕ) : Sea.Cue := buildCue (offer i) (pickCue5 i)
def inspect (j : ℕ) : Bool :=
  splitCheck j || @Sea.verify mode false (offer j) (note j) (decide (e9 j = 1)) 1051
private theorem extend2 (p n : ℕ)
    (u : allN p inspect = true) (v : allN n (fun j => inspect (p+j)) = true) :
    allN (p+n) inspect = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch2_0 : allN 224 (fun i => inspect (0+i)) = true := by decide +kernel
private theorem upto2_224 : allN 224 inspect = true :=
  extend2 0 224 (by rfl) batch2_0
private theorem batch2_224 : allN 224 (fun i => inspect (224+i)) = true := by decide +kernel
private theorem upto2_448 : allN 448 inspect = true :=
  extend2 224 224 upto2_224 batch2_224
private theorem batch2_448 : allN 224 (fun i => inspect (448+i)) = true := by decide +kernel
private theorem upto2_672 : allN 672 inspect = true :=
  extend2 448 224 upto2_448 batch2_448
private theorem batch2_672 : allN 224 (fun i => inspect (672+i)) = true := by decide +kernel
private theorem upto2_896 : allN 896 inspect = true :=
  extend2 672 224 upto2_672 batch2_672
private theorem batch2_896 : allN 224 (fun i => inspect (896+i)) = true := by decide +kernel
private theorem upto2_1120 : allN 1120 inspect = true :=
  extend2 896 224 upto2_896 batch2_896
private theorem batch2_1120 : allN 224 (fun i => inspect (1120+i)) = true := by decide +kernel
private theorem upto2_1344 : allN 1344 inspect = true :=
  extend2 1120 224 upto2_1120 batch2_1120
private theorem batch2_1344 : allN 224 (fun i => inspect (1344+i)) = true := by decide +kernel
private theorem upto2_1568 : allN 1568 inspect = true :=
  extend2 1344 224 upto2_1344 batch2_1344
private theorem batch2_1568 : allN 224 (fun i => inspect (1568+i)) = true := by decide +kernel
private theorem upto2_1792 : allN 1792 inspect = true :=
  extend2 1568 224 upto2_1568 batch2_1568
private theorem batch2_1792 : allN 224 (fun i => inspect (1792+i)) = true := by decide +kernel
private theorem upto2_2016 : allN 2016 inspect = true :=
  extend2 1792 224 upto2_1792 batch2_1792
private theorem batch2_2016 : allN 224 (fun i => inspect (2016+i)) = true := by decide +kernel
private theorem upto2_2240 : allN 2240 inspect = true :=
  extend2 2016 224 upto2_2016 batch2_2016
private theorem batch2_2240 : allN 224 (fun i => inspect (2240+i)) = true := by decide +kernel
private theorem upto2_2464 : allN 2464 inspect = true :=
  extend2 2240 224 upto2_2240 batch2_2240
private theorem batch2_2464 : allN 224 (fun i => inspect (2464+i)) = true := by decide +kernel
private theorem upto2_2688 : allN 2688 inspect = true :=
  extend2 2464 224 upto2_2464 batch2_2464
private theorem batch2_2688 : allN 224 (fun i => inspect (2688+i)) = true := by decide +kernel
private theorem upto2_2912 : allN 2912 inspect = true :=
  extend2 2688 224 upto2_2688 batch2_2688
private theorem batch2_2912 : allN 224 (fun i => inspect (2912+i)) = true := by decide +kernel
private theorem upto2_3136 : allN 3136 inspect = true :=
  extend2 2912 224 upto2_2912 batch2_2912
private theorem batch2_3136 : allN 224 (fun i => inspect (3136+i)) = true := by decide +kernel
private theorem upto2_3360 : allN 3360 inspect = true :=
  extend2 3136 224 upto2_3136 batch2_3136
private theorem batch2_3360 : allN 224 (fun i => inspect (3360+i)) = true := by decide +kernel
private theorem upto2_3584 : allN 3584 inspect = true :=
  extend2 3360 224 upto2_3360 batch2_3360
private theorem batch2_3584 : allN 224 (fun i => inspect (3584+i)) = true := by decide +kernel
private theorem upto2_3808 : allN 3808 inspect = true :=
  extend2 3584 224 upto2_3584 batch2_3584
private theorem batch2_3808 : allN 224 (fun i => inspect (3808+i)) = true := by decide +kernel
private theorem upto2_4032 : allN 4032 inspect = true :=
  extend2 3808 224 upto2_3808 batch2_3808
private theorem batch2_4032 : allN 224 (fun i => inspect (4032+i)) = true := by decide +kernel
private theorem upto2_4256 : allN 4256 inspect = true :=
  extend2 4032 224 upto2_4032 batch2_4032
private theorem batch2_4256 : allN 224 (fun i => inspect (4256+i)) = true := by decide +kernel
private theorem upto2_4480 : allN 4480 inspect = true :=
  extend2 4256 224 upto2_4256 batch2_4256
private theorem batch2_4480 : allN 102 (fun i => inspect (4480+i)) = true := by decide +kernel
private theorem upto2_4582 : allN 4582 inspect = true :=
  extend2 4480 102 upto2_4480 batch2_4480
theorem paid : allN desk2.book.size inspect = true := upto2_4582
end Iris71.Certificate.Corridor.Auction.Port.Early
end

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual Live72
variable {R₀ : Entry} {v : Family} {c : Peak.Concert}
theorem peak_gates : Gates72 billPeak := ⟨rfl,rfl⟩

theorem peak_book {m : Peak.Manifest} {p : Auction.Sheet}
    (ok : Peak.Stamped m i p) (hi : i.check = true) :
    TickBook 11431922 i p billPeak strongPeak m.widths := by
  have hz : dJPeak.Valid (backMotion strongPeak.h) 100000000
      (secondProjection.lens.cutoff (backMotion strongPeak.h)) := by
    have eq : backMotion strongPeak.h = mJPeak := rfl
    rw [eq]
    have hc : secondProjection.lens.cutoff mJPeak = 109/100 := by
      norm_num [Lens.cutoff,Projection.lens,topRate,mJPeak]
    rw [hc]
    exact okJPeak
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeak.gv ok.strong,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeak.hv ok.high,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak.gv ok.base,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak.hv ok.front,?_⟩
  intro tab pool w t hx source n hn
  exact ok.boundary hx source (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).1

theorem admitPeak (hv : Admissible72 v P) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) : AdmitGrade billPeak P (WithGrade R₀ v) := by
  have hf := o.2.2.1
  norm_num [Dual.val,Dual.unit,rat] at hf
  obtain ⟨hg,hh⟩ := hv.directions peak_gates
  constructor
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        change 3/100*R₀.G ≤ R₀.N
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      change 303/10000*R₀.H ≤ R₀.N
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

theorem fifthScreen (hv : Admissible72 v P) (h : v.useG = true) :
    baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions peak_gates).1 h
  exact ⟨⟨F,d,p,le_trans (show mZPeak.Y ≤ billPeak.g.Y by norm_num [mZPeak,billPeak,mgPeak]) y⟩,
    Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZPeak.gain*mZPeak.Y ≤ billPeak.g.Y by
      norm_num [mZPeak,billPeak,mgPeak]) y⟩⟩

theorem baseSite (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeak.g P)
    (hr : (WithGrade R₀ v).g ≠ 0) : Weak.Site baseProjection billPeak.g P := by
  have h : v.useG = true := by
    by_contra hn
    exact hr (by simp [WithGrade,Entry.g,hn])
  cases v with
  | full =>
    change Iris71.Geo.Classified .full P at hv
    rcases hv with h|⟨F,d,p,hy⟩
    · contradiction
    exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billPeak.g.gain*billPeak.g.Y ≤ topRate by
      norm_num [billPeak,mgPeak,topRate]) hy⟩
  | weak => exact hg rfl
  | _ => contradiction

theorem chooseRaw (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (ha : AdmitGrade billPeak P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billPeak.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1
    norm_num [Dual.val,Dual.unit,rat] at hf
    linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz];exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFrom (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeak.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ :=
  chooseRaw hp o h (admitPeak hv o h) (baseSite hv hg) values u

def ordinaryPanel (c : Peak.Concert) : QuotePanel :=
  {c.panel with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCase (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P) (ok : c.panel.well = true)
    (obs : Observed c.panel (WithGrade R₀ v))
    (it : Item (ordinaryPanel c) (WithGrade R₀ v)) :
    ChoiceAt c P R₀ := by
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hp o h hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.small obs ok hs)
  | @curve k hk =>
    have route := Peak.profile obs ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billPeak P (WithGrade R₀ .front) := by
        exact ⟨fun h => (h rfl).elim,(admitPeak hv o h).2⟩
      change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
      exact chooseRaw hp o h hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreen hv rfl⟩) route
    rw [Peak.ordinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']
      simp [face,he]
      split_ifs <;> simp
    apply chooseFrom hp o h hv (fun h => (hn h).elim) _ route
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreen hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]
        unfold Peak.Uses at hu
        unfold face
        split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
      have hn : R₀.N ≤ Dual.val 0 := charge.limit
      have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
      exact (hp.not_ge (hn.trans val_zero.le)).elim
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual

open Live72
theorem fullObservation {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured c.panel u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 c.panel P u) (hv : Eligible72 v P) :
    Observed c.panel (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem ordinaryPeak {tab : Layers (value 11431922)}
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) (axis : isAxis P = false)
    (o : OpenGroup (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (meas : Measured (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (live : Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billPeak Δ cut P))
    (caps : AllGrades72 (Peak.venue i).panel P (postedRow N C i billPeak Δ cut P)) :
    ChoiceAt (Peak.venue i) P (postedRow N C i billPeak Δ cut P) := by
  let panel := ordinaryPanel (Peak.venue i)
  have terms := Peak.all_terms i s.located.row
  have prices := Peak.specs i s.located.row
  have tune := terms.tuning hl hu
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
  have pay := Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (15480/1000) panel := ⟨pay.lines,pay.face⟩
  have hi := (Peak.all_ready i s.located.row).high.symm.trans_le terms.upper
  have it := q.peakItem (p:=panel) (D:=billPeak) (v:=v) s hp hne
    (Sheets.frame terms.frame) tune u hi (by decide) paid peak_limits live.right cert
  have ctr := q.control (D:=billPeak) s hp hne terms.frame.2.2.1
  exact noAxisCase hne o meas hv terms.ok (fullObservation meas ctr caps ⟨hv,hb⟩) it

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def Last (i : Bin) : Prop :=
  let b := (venue i).core.sheet
  (b.row b.n).C ≤ 1200*unit ∧ (b.row b.n).G ≤ 620*unit

private theorem added {i : Bin} {l : List Bin}
    (h : Last i) (t : ∀ j ∈ l, Last j) : ∀ j ∈ i::l, Last j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem last : ∀ i ∈ bp0 :: peakLane, Last i := by
  exact
    added (i:=bp0) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp1) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp2) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp3) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp4) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp5) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp6) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp7) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp8) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp9) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp10) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp11) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp12) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp13) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp14) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp15) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp16) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp17) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp18) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp19) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp20) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp21) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp22) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp23) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp24) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp25) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp26) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp27) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp28) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp29) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp30) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp31) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp32) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp33) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp34) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp35) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp36) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp37) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp38) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp39) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp40) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp41) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp42) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp43) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp44) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp45) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp46) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp47) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp48) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp49) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp50) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp51) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp52) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp53) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp54) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp55) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp56) (by unfold Last;dsimp only;decide +kernel) <|
    fun _ h => by simp at h
end Iris71.Certificate.Corridor.Auction.Peak

namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def PeakAxes : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11431922)} {i j : Bin},
    Selection N (c*15480) (c*1000) (15480/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → isAxis P = true →
      Measured (Peak.venue i).panel a →
      Live72 g w t (fiber (keepOnly N (c*1000) i t cut) (home N (c*1000) i cut) P) h P a →
      AllGrades72 (Peak.venue i).panel P a → ChoiceAt (Peak.venue i) P a




open Iris71.Certificate.Interval
theorem groups_of_axes (f : PeakAxes) : PeakGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o
  let C := c*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billPeak Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_ready i s.located.row
  have reg := q.register (15480/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
    (15480/1000) pick
  have pay := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  have meas : Measured (Peak.venue i).panel r := q.measured (D:=billPeak) s hn ready.stop ready.high hp pay
  obtain ⟨d,ok⟩ := Peak.enrolled i s.located.row
  have tc := peak_book ok s.located.valid
  have coins := Peak.expandedPeak s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venue i).panel P r := by
    intro v hv hb
    have sH : v = .full → firstProjection.lens.Rebates strongPeak.h {P} id
        (fun J => (registerRow N C i (15480/1000) Δ cut pick J).H) := by
      intro heq
      have hhigh := o.2.2.1
      norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
      apply q.full_rebate u (by omega) rfl (by norm_num [strongPeak,mHPeak])
        (by norm_num [strongPeak,mHPeak]) strongPeak.hc.volume (15480/1000) pick _ hp
      · change 303/10000 * r.H ≤ r.N
        linarith only [hhigh,meas.height]
      · subst v
        exact hv
    exact reg.tick hp hne s tc coins inv peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
      (fun _ => baseProjection.rebate_free (by norm_num [strongPeak,mGPeak])) sH
      (fun _ => .inr (fun n hn => of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).2))
      (fun _ => firstProjection.lens.rebate_free (by norm_num [billPeak,mhPeak]))
  have lastCap : r.H ≤ 1460 ∧ r.J ≤ 1460 := by
    have ht' := o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specs i s.located.row).2.1)
    obtain ⟨hc,_⟩ := Peak.last i s.located.row
    have v := caps .base trivial (by simp) _ le_rfl ht'
    have lim := (Iris71.Dual.val_le.mpr hc).trans
      (show Iris71.Dual.val (1200*Iris71.Dual.unit) ≤ 1460 by
        norm_num [Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
    exact ⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
  have live := q.livePeak s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
  cases he : isAxis P with
  | false => exact ordinaryPeak s q u (by omega) hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}

structure PeakFence (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 10751/1000 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1200
  right : r.J ≤ 1200
  wide : 15480/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 620
  first : Iris71.Geo.Classified .front P → r.H ≤ 640
  second : Iris71.Geo.Classified .back P → r.J ≤ 640

namespace PeakFence
variable (a : PeakFence r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree
  have h₁ := a.front
  have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    have he := a.wide
    have hs := mul_le_mul_of_nonneg_right he h₀
    have ht := mul_le_mul_of_nonneg_right he hi
    have hu := mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,h₀]
    linarith only [hu,h₂,a.right,hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        have he := a.wide
        have hs := mul_le_mul_of_nonneg_right he h₀
        have hu := mul_le_mul_of_nonneg_right he hj
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

end PeakFence
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.PeakFence
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {φ : Phase}

theorem proper (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front
  norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 10751/2000*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 1171/1000*(r.H-10751/2000*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 15480/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 42 := by
      linarith only [mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 ∨ (degreeG P+1)/θ ≤ 135 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 42 := by
      rw [θ]
      rcases le_total (degreeG P) 20 with ht|ht
      · left;linarith
      exact Or.inr ⟨by linarith only [hv'],ht,hv'⟩
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
    exact .inr ⟨.inl hc,fun _ h => (room' a.wide).large b.seedB hs h⟩
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega];norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
  exact .inr ⟨.inr hc,fun _ h => (room' a.wide).medium b.seedB hs h⟩
end Iris71.Certificate.Corridor.Section.PeakFence
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

theorem PeakFence.floors (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢
    linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢
  linarith only [hg,hh]

end Iris71.Certificate.Corridor.Section
end

end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {P : Ideal R} {F : R} {d : ℕ} {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem Batch.payPeak (u : Batch c g w t E e) (s : Selection N G C E L f (bp0::peakLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (ht : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w t N C i j E p)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay srv he
  intro J hj hd r hr m hm hm' z hz
  have π := u.peakPanel s frame tune pk ht hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  have cart := Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'

namespace Peak
private theorem more {i : Bin} {l : List Bin}
    (h : Edge72.Pass 0 (venue i).panel) (t : ∀ j ∈ l, Edge72.Pass 0 (venue j).panel) :
    ∀ j ∈ i::l, Edge72.Pass 0 (venue j).panel := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

set_option maxHeartbeats 36000000 in
theorem physical : ∀ i ∈ bp0 :: peakLane, Edge72.Pass 0 (venue i).panel := by
  exact
    more (i:=bp0) (by decide +kernel) <|
    more (i:=bp1) (by decide +kernel) <|
    more (i:=bp2) (by decide +kernel) <|
    more (i:=bp3) (by decide +kernel) <|
    more (i:=bp4) (by decide +kernel) <|
    more (i:=bp5) (by decide +kernel) <|
    more (i:=bp6) (by decide +kernel) <|
    more (i:=bp7) (by decide +kernel) <|
    more (i:=bp8) (by decide +kernel) <|
    more (i:=bp9) (by decide +kernel) <|
    more (i:=bp10) (by decide +kernel) <|
    more (i:=bp11) (by decide +kernel) <|
    more (i:=bp12) (by decide +kernel) <|
    more (i:=bp13) (by decide +kernel) <|
    more (i:=bp14) (by decide +kernel) <|
    more (i:=bp15) (by decide +kernel) <|
    more (i:=bp16) (by decide +kernel) <|
    more (i:=bp17) (by decide +kernel) <|
    more (i:=bp18) (by decide +kernel) <|
    more (i:=bp19) (by decide +kernel) <|
    more (i:=bp20) (by decide +kernel) <|
    more (i:=bp21) (by decide +kernel) <|
    more (i:=bp22) (by decide +kernel) <|
    more (i:=bp23) (by decide +kernel) <|
    more (i:=bp24) (by decide +kernel) <|
    more (i:=bp25) (by decide +kernel) <|
    more (i:=bp26) (by decide +kernel) <|
    more (i:=bp27) (by decide +kernel) <|
    more (i:=bp28) (by decide +kernel) <|
    more (i:=bp29) (by decide +kernel) <|
    more (i:=bp30) (by decide +kernel) <|
    more (i:=bp31) (by decide +kernel) <|
    more (i:=bp32) (by decide +kernel) <|
    more (i:=bp33) (by decide +kernel) <|
    more (i:=bp34) (by decide +kernel) <|
    more (i:=bp35) (by decide +kernel) <|
    more (i:=bp36) (by decide +kernel) <|
    more (i:=bp37) (by decide +kernel) <|
    more (i:=bp38) (by decide +kernel) <|
    more (i:=bp39) (by decide +kernel) <|
    more (i:=bp40) (by decide +kernel) <|
    more (i:=bp41) (by decide +kernel) <|
    more (i:=bp42) (by decide +kernel) <|
    more (i:=bp43) (by decide +kernel) <|
    more (i:=bp44) (by decide +kernel) <|
    more (i:=bp45) (by decide +kernel) <|
    more (i:=bp46) (by decide +kernel) <|
    more (i:=bp47) (by decide +kernel) <|
    more (i:=bp48) (by decide +kernel) <|
    more (i:=bp49) (by decide +kernel) <|
    more (i:=bp50) (by decide +kernel) <|
    more (i:=bp51) (by decide +kernel) <|
    more (i:=bp52) (by decide +kernel) <|
    more (i:=bp53) (by decide +kernel) <|
    more (i:=bp54) (by decide +kernel) <|
    more (i:=bp55) (by decide +kernel) <|
    more (i:=bp56) (by decide +kernel) <|
    fun _ h => by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
end
end

section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
def OrdinaryEnd (b : QuotePanel) : Prop := (b.sheet.row b.sheet.n).G ≤ 365*unit
instance (b : QuotePanel) : Decidable (OrdinaryEnd b) := by unfold OrdinaryEnd;infer_instance
theorem nextOrdinaryEnd {k : ℕ} {l : List Bin} {i : Bin}
    (h : OrdinaryEnd (venue k i))
    (next : ∀ j ∈ l, OrdinaryEnd (venue k j)) :
    ∀ j ∈ i::l, OrdinaryEnd (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem ordinaryEndBand0 : ∀ i ∈ Settlement.lane 0, OrdinaryEnd (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem ordinaryEndBand1 : ∀ i ∈ Settlement.lane 1, OrdinaryEnd (venue 1 i) :=
  nextOrdinaryEnd (i:=b1_0) (show OrdinaryEnd panel67 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_1) (show OrdinaryEnd panel93 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_2) (show OrdinaryEnd panel16 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_3) (show OrdinaryEnd panel42 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_4) (show OrdinaryEnd panel68 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_5) (show OrdinaryEnd panel94 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_6) (show OrdinaryEnd panel17 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_7) (show OrdinaryEnd panel43 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_8) (show OrdinaryEnd panel69 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_9) (show OrdinaryEnd panel95 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_10) (show OrdinaryEnd panel18 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_11) (show OrdinaryEnd panel44 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_12) (show OrdinaryEnd panel70 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand2 : ∀ i ∈ Settlement.lane 2, OrdinaryEnd (venue 2 i) :=
  nextOrdinaryEnd (i:=b2_0) (show OrdinaryEnd panel96 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_1) (show OrdinaryEnd panel19 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_2) (show OrdinaryEnd panel45 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_3) (show OrdinaryEnd panel71 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_4) (show OrdinaryEnd panel97 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_5) (show OrdinaryEnd panel20 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_6) (show OrdinaryEnd panel46 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_7) (show OrdinaryEnd panel72 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_8) (show OrdinaryEnd panel98 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_9) (show OrdinaryEnd panel21 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_10) (show OrdinaryEnd panel47 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand3 : ∀ i ∈ Settlement.lane 3, OrdinaryEnd (venue 3 i) :=
  nextOrdinaryEnd (i:=b3_0) (show OrdinaryEnd panel73 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_1) (show OrdinaryEnd panel99 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_2) (show OrdinaryEnd panel22 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_3) (show OrdinaryEnd panel48 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_4) (show OrdinaryEnd panel74 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_5) (show OrdinaryEnd panel100 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_6) (show OrdinaryEnd panel23 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_7) (show OrdinaryEnd panel49 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_8) (show OrdinaryEnd panel75 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_9) (show OrdinaryEnd panel101 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_10) (show OrdinaryEnd panel24 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_11) (show OrdinaryEnd panel50 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_12) (show OrdinaryEnd panel76 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand4 : ∀ i ∈ Settlement.lane 4, OrdinaryEnd (venue 4 i) :=
  nextOrdinaryEnd (i:=b4_0) (show OrdinaryEnd panel102 from by decide +kernel) <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem ordinaryEndAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    OrdinaryEnd (venue k i) := by
  interval_cases k
  · exact ordinaryEndBand0 i hi
  · exact ordinaryEndBand1 i hi
  · exact ordinaryEndBand2 i hi
  · exact ordinaryEndBand3 i hi
  · exact ordinaryEndBand4 i hi
end Iris71.Certificate.Corridor.Auction
end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
section
set_option maxHeartbeats 9000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Ticket} {d : ℕ} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

abbrev currents : ℕ → Sea.Mode
  | 0 => rowMode0
  | 1 => rowMode1
  | 2 => rowMode2
  | 3 => rowMode3
  | _ => rowMode4

def finish : ℕ → ℕ
  | 0 => 1165
  | 1 => 1122
  | 2 => 1069
  | 3 => 1626
  | _ => 5505

def Received (k : ℕ) (j : ℕ) :=
  ∃ u tilt, @Sea.verify (currents k) (decide (k = 0)) ((desk k).book.row j) u tilt (finish k) = true

theorem receipts {k j : ℕ} (hk : k ≤ 4) (hj : j < (desk k).book.size) : Received k j := by
  interval_cases k
  · exact ⟨note0 j,decide (cap0_9 j = 1),allN_eq.mp paid0 j hj⟩
  · exact ⟨note1 j,tilt1 j,allN_eq.mp paid1 j hj⟩
  · exact ⟨note2 j,tilt2 j,allN_eq.mp paid2 j hj⟩
  · exact ⟨note3 j,decide (cap3_9 j = 1),allN_eq.mp paid3 j hj⟩
  · exact ⟨note4 j,decide (cap4_9 j = 1),allN_eq.mp paid4 j hj⟩

theorem rate_five {a b A B : ℕ} (peak : Bool) (ha : a ≤ A) (hb : b ≤ B) :
    Quintic.Catalog.charge peak a b ≤ Quintic.Catalog.charge peak A B := by
  cases peak <;> unfold Quintic.Catalog.charge <;> split_ifs <;> omega

theorem fee {k j : ℕ} (hk : k ≤ 4) (hj : j < (desk k).book.size)
    (site : @Sea.Site (currents k) g w t (h-(currents k).shift))
    (hi : h-(currents k).shift ≤ finish k)
    (main : Quintic.Catalog.mainBand h m = decide (k = 0))
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : ((desk k).book.row j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost (currents k).start (planeX F) (planeY F) (planeB F)) :
    N ≤ val ((desk k).book.row j).rate := by
  letI : Sea.Mode := currents k
  obtain ⟨u,tilt,ok⟩ := receipts hk hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have use (c : ((desk k).book.row j).validSea (currents k).start (finish k)) :
      N ≤ val ((desk k).book.row j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (rate_five (decide (k = 0)) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)

namespace Early
theorem fee {j : ℕ} (hj : j < desk2.book.size)
    (site : @Sea.Site mode g w t (h-mode.shift))
    (hi : h-mode.shift ≤ 1051)
    (main : Quintic.Catalog.mainBand h m = false)
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost mode.start (planeX F) (planeY F) (planeB F)) :
    N ≤ val (offer j).rate := by
  letI : Sea.Mode := mode
  have ok := allN_eq.mp paid j hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  rw [inspect,Bool.or_eq_true] at ok
  rcases ok with ok|ok
  · rw [splitCheck] at ok
    have complete := (Bool.and_eq_true_iff.mp ok).2
    let j' := planeB F - (offer j).bl
    have hk : j' < (offer j).bh+1-(offer j).bl := by unfold j'; omega
    have eq : (offer j).bl + j' = planeB F := Nat.add_sub_of_le hb
    have payment := allN_eq.mp complete j' hk
    have use (c : (sliceOffer j j').validSea mode.start 1051) : N ≤ val (offer j).rate :=
      c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm)
        hn hu hc q₄ q₃
    simp only [segmentCheck] at payment
    split at payment
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
  have use (c : (offer j).validSea mode.start (1051)) :
      N ≤ val (offer j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (rate_five (false) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)

end Early

open Atlas71.Physical.Mixed.Numeric

theorem sailing (pk : Packet72 g w t h) (hl : 1004 ≤ h) (hu : h ≤ 5505)
    (hm : m ≤ h) (lf : CommonLift g w t h m) (late : ¬(h ≤ 1165 ∧ m ≤ 682)) :
    let k := Atlas71.Physical.Mixed.Numeric.band h m
    let z := currents k
    @Sea.Site z g w t (h-z.shift) ∧ h-z.shift ≤ finish k ∧
    Quintic.Catalog.mainBand h m = decide (k = 0) ∧
    (z.start = 1627 → ((factor72 k:ℚ)/1000) < 1595/100) := by
  let k := Atlas71.Physical.Mixed.Numeric.band h m
  let z := currents k
  obtain ⟨clear,lf⟩ := lf
  have ht : z.shift ≤ h := z.small.trans (by omega)
  have hh := Nat.sub_add_cancel ht
  have a : z.start ≤ h-z.shift ∧ h-z.shift ≤ finish k ∧
      2*h+m ≤ 3*(h-z.shift) ∧ 3*(h-z.shift) ≤ z.tip+(h-z.shift) ∧
      47275+h ≤ z.tip+(h-z.shift)+2*m ∧
      Quintic.Catalog.mainBand h m = decide (k = 0) ∧ (z.start = 1627 → k = 4) := by
    have hk : k ≤ 4 := by unfold k Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
    have hw : k = Atlas71.Physical.Mixed.Numeric.band h m := rfl
    unfold z
    generalize k = n at hk hw ⊢
    unfold Atlas71.Physical.Mixed.Numeric.band at hw
    unfold Quintic.Catalog.mainBand
    interval_cases n
    · change 1129 ≤ h-0 ∧ h-0 ≤ 1165 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 45459+(h-0) ∧ 47275+h ≤ 45459+(h-0)+2*m ∧
        decide (h ≤ 1165 ∧ 908 ≤ m) = decide (0 = 0) ∧ (1129 = 1627 → 0 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1045 ≤ h-43 ∧ h-43 ≤ 1122 ∧ 2*h+m ≤ 3*(h-43) ∧
        3*(h-43) ≤ 45732+(h-43) ∧ 47275+h ≤ 45732+(h-43)+2*m ∧
        decide (h ≤ 1165 ∧ 908 ≤ m) = decide (1 = 0) ∧ (1045 = 1627 → 1 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 928 ≤ h-96 ∧ h-96 ≤ 1069 ∧ 2*h+m ≤ 3*(h-96) ∧
        3*(h-96) ≤ 46005+(h-96) ∧ 47275+h ≤ 46005+(h-96)+2*m ∧
        decide (h ≤ 1165 ∧ 908 ≤ m) = decide (2 = 0) ∧ (928 = 1627 → 2 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1166 ≤ h-0 ∧ h-0 ≤ 1626 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47275+(h-0) ∧ 47275+h ≤ 47275+(h-0)+2*m ∧
        decide (h ≤ 1165 ∧ 908 ≤ m) = decide (3 = 0) ∧ (1166 = 1627 → 3 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1627 ≤ h-0 ∧ h-0 ≤ 5505 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47275+(h-0) ∧ 47275+h ≤ 47275+(h-0)+2*m ∧
        decide (h ≤ 1165 ∧ 908 ≤ m) = decide (4 = 0) ∧ (1627 = 1627 → 4 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := a
  refine ⟨⟨hh.symm ▸ pk,by omega,by omega,ha,by have := z.small;omega,?_⟩,hb,hf,?_⟩
  · rw [hh]
    exact lf _ _ hc hd he
  intro hs
  change (factor72 k:ℚ)/1000 < _
  rw [hg hs]
  norm_num [factor72]

end Iris71.Certificate.Corridor.Auction.Port
end
end
section
set_option maxHeartbeats 7000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

namespace Live72
variable (q : Live72 g w t Γ h P r)
include q

theorem tiny72 (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hp : 0 < tinyFee (planeX F) (planeY F)) :
    Γ.card ≤ Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
      (2130706433*planeB F+11010+2000000*planeY F) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  have hs : Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G) := by
    change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
    rw [l.width,l.slope]
    unfold Quartz72.Pressure.Tiny.Small
    unfold tinyFee at hp
    split at hp <;> omega
  have hc := Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  have he : Quartz72.jetDegree G = planeX F := l.width
  rw [he,l.slope] at hc
  exact hc

theorem quartic72 (p : PlaneLaw P F d) (v : InGraph P F H) (ha : planeA F ≤ 11000)
    (hb : 1 ≤ planeB F) (hx : planeX F = 4) (hy : planeY F = 1) :
    Γ.card ≤ 392000*(2130706433*planeB F+30100) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
    (l.first.trans_le (ha.trans (by decide))) (l.second.symm ▸ hb) l.second.le l.samples

theorem more72 (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : Fence72 r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hy : planeY F = 2) : 4 ≤ planeX F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < tinyFee (planeX F) (planeY F) := by
    rw [hy]
    rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.tiny72 p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*planeB F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [Settlement.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.floors hv p
  have hf : 2 ≤ Plane.fee θ (planeX F) (planeY F) :=
    (show (2:ℚ) ≤ planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have h₁ := mul_le_mul_of_nonneg_right a.size hm
  unfold Port.height floorG at hb'
  norm_num [Plane.a,θ,Lines.B] at hb'
  unfold θ at hf'
  rcases a.wide with hw|hw
  · have h₂ := mul_le_mul_of_nonneg_right hw hm
    linarith only [hh,he,hb',hf',h₂,hw,hm]
  by_cases h : 18 ≤ planeB F
  · have h₂ := hw.2.2.2 (p.front (by omega) (.inl ⟨by omega,h⟩))
    linarith only [hh,he,hb',hf',h₁,h₂,a.size]
  have h₂ : (planeB F:ℚ) < 18 := by exact_mod_cast Nat.lt_of_not_ge h
  linarith only [hh,he,hb',hf',h₁,h₂,a.size,hm]

theorem budget72 (tot : 264940000000000000 = t.card) : 0 ≤ r.N ∧ r.N ≤ 265 := by
  have h₁ := (mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
  have h₂ := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
  rw [← tot] at h₂
  norm_num [Settlement.scale] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩
end Live72
theorem Fence72.byProbe {k : ℕ} (f : Fence72 r P E) (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : Edge72.Pass k b) (tune : Tuning72 b.sheet.law.phase h) :
    Live72.Outlet72 b P r := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1.1.trans (by decide)
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,trivial,by simp,.small (.front rfl ?_)⟩
    intro x h
    change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.sheet.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (val_nn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) :
      r.N ≤ b.sheet.law.phase.curveFee x*r.H := by
    exact (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv with hv|hv
  · exact ⟨.full,hv,by simp,.small (.proper (.inr rfl) (fun x _ hx => hl x hx))⟩
  exact ⟨.front,hv,by simp,.small (.proper (.inl rfl) (fun x _ hx => hl x hx))⟩

theorem Fence72.last {k : ℕ} (cfg : Edge72.Pass k b) (last : Ends72 b)
    (o : OpenGroup b r) (cap : Live72.AllGrades72 b P r)
    (hk : k = 4) :
    r.H ≤ 207 ∧ r.J ≤ 207 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 75) ∧
      (Iris71.Geo.Classified .front P → r.H ≤ 64) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg,hh⟩ := cfg.2.2.2 hk
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (207*unit) ≤ 207 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_,fun h => ?_⟩
  · exact (cap .full h (by simp) _ le_rfl ht).1.trans
      ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
  exact (cap .front h (by simp) _ le_rfl ht).2.1.trans
    ((val_le.mpr hh).trans (by norm_num [Dual.val,unit,rat]))

theorem Fence72.cutoff (f : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 3 ≤ planeY F) (hs : E < 1595/100) : planeB F ≤ 120 := by
  by_contra! hb
  have hx := p.xy
  have h₀ := (f.wide.resolve_left hs.not_ge).2.2.2 (p.front (by omega) (.inl ⟨by omega,by omega⟩))
  have h₁ := (f.floors hv p).2.1
  have h₂ := Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast hx)
  have h₃ := mul_le_mul_of_nonneg_left
    ((show (3:ℚ) ≤ planeY F by exact_mod_cast hy).trans h₂) (show 0 ≤ E by linarith only [f.size])
  have h₄ := mul_le_mul_of_nonneg_left (show (120:ℚ) < planeB F by exact_mod_cast hb).le
    (show 0 ≤ E by linarith only [f.size])
  unfold Port.height floorG at h₁
  norm_num [Plane.a,θ,Lines.B] at h₁
  unfold θ at h₃
  linarith only [h₀,h₁,h₃,h₄,f.size]
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open Atlas71.Physical.Mixed.Numeric
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {i : Bin}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

theorem Live72.lastGraph (q : Live72 g w t Γ h P r)
    (f : Fence72 r P ((Port.factor72 (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : Physical72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Live72.Outlet72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.more72 hv p v f ha' hb (by omega)
  obtain ⟨hl,hu⟩ := q.budget72 tot
  apply f.voted hv p hy hx' hb pay
  apply Port.Panel.locate (Port.prices hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  by_cases early : h ≤ 1165 ∧ m ≤ 682
  · have clear := lf.1
    have low : 1024 ≤ h := by omega
    have via : Atlas71.Physical.Mixed.Numeric.band h m = 2 := by
      unfold Atlas71.Physical.Mixed.Numeric.band
      split_ifs <;> omega
    rw [via] at hj cov ⊢
    have st : @Sea.Site Port.Early.mode g w t (h-114) := by
      change Packet72 g w t (h-114+114) ∧ 1004 ≤ h-114+114 ∧ h-114+114 ≤ 5505 ∧
        910 ≤ h-114 ∧ 2*(h-114+114) ≤ 3*(h-114) ∧
        Atlas71.Lift.HasMixedLift g w t (h-114+114) (47389+(h-114)) (3*(h-114))
      rw [show h-114+114 = h by omega]
      exact ⟨q.data,by omega,by omega,by omega,by omega,lf.2 _ _ (by omega) (by omega) (by omega)⟩
    have m₀ : Quintic.Catalog.mainBand h m = false := by
      unfold Quintic.Catalog.mainBand
      exact decide_eq_false (by omega)
    refine Port.Early.fee (h:=h) (j:=j) hj st (show h-114 ≤ 1051 by omega) m₀ pr
      q.subset q.cover p v lt cov hl hu q.count (fun z w _ => q.quartic72 p v ha' hb z w) ?_
    intro h₀ h₁
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ Port.Early.mode.start = 1627)]; exact hb')]
    exact q.tiny72 p v ha' hb h₁
  obtain ⟨site,top,main,hs⟩ := Port.sailing q.data q.span.low q.span.high hm lf early
  refine Port.fee hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
    (fun hl hh _ => q.quartic72 p v ha' hb hl hh) ?_
  intro hl hf
  unfold smallCost
  rw [min_eq_left (by split
                      next h => exact f.cutoff hv p hl (hs h)
                      exact hb')]
  exact q.tiny72 p v ha' hb hf

theorem Live72.axisRoute (q : Live72 g w t Γ h P r)
    (axis : isAxis P = true)
    (f : Fence72 r P ((Port.factor72 (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : Physical72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (tune : Tuning72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i).sheet.law.phase h) :
    Live72.Outlet72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · exact f.byProbe q hv p hy hx hn (Edge72.edgeAt hk hi).2 tune
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact q.lastGraph f hk hi hm tot pr lf pay hv p hy hx v

end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 11000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Dual
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical

theorem axisGrades : AxisGrades72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let E : ℚ := (panel h m).slope/1000
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have eq : ((Port.factor72 (band h m):ℚ)/1000) = E := by
    unfold E Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
    split_ifs <;> rfl
  have he : 10751/1000 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk ⊢
    interval_cases k <;> norm_num [Port.factor72]
  have hw (hn : band h m ≠ 4) : 1595/100 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk hn ⊢
    interval_cases k <;> norm_num [Port.factor72]
    exact (hn rfl).elim
  have loc := s.sel.located.row
  have hq := quoted_at hk loc
  have a := audited hk loc
  have u := ready i loc
  have cfg := (Edge72.edgeAt hk loc).2
  have last := endsAt hk loc
  intro _ _ _ P hp _ hn ho live cap axis
  let r := postedRow N C i plan.terms Δ cut P
  have lid := lids last ho cap
  have sharp (hc : Iris71.Geo.Classified .full P) : r.G ≤ 365 := by
    have htick := ho.2.1.le.trans (val_le.mpr last.1)
    have hu := cap .full hc (by simp) _ le_rfl htick
    exact hu.1.trans ((val_le.mpr (ordinaryEndAt hk loc)).trans
      (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat]))
  have f : Fence72 r P E := by
    refine ⟨?_,he,?_,?_,?_,live.left,live.right,?_,sharp,lid.front,lid.back⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      change E*degreeI P = 4*Lines.B*(E*(degreeG P/2+degreeI P/(4*Lines.B))-E*degreeG P/2)
      norm_num [Lines.B];ring
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      change E*degreeJ P = 4*Lines.A*(E*(degreeG P/2+degreeJ P/(4*Lines.A))-E*degreeG P/2)
      norm_num [Lines.A];ring
    by_cases hd : band h m = 4
    · exact .inr (Fence72.last cfg last ho cap hd)
    exact .inl (hw hd)
  have pay : Physical72 (venue (band h m) i) P r := by
    intro F d p hy b hx hz
    have hi := (live.budget72 s.count).1
    apply (q.batch (D:=plan.terms) s.sel hp).payPlane s.sel u.1 hc (by have := s.low; omega) s.high s.data
      ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  have hjet := jetCeiling71_mono hc
  have hjFrame := jetFrame72_mono hc
  obtain ⟨_,_,h₁,h₂,h₃⟩ := u.1
  exact live.axisRoute axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
    ⟨by have := s.low; omega,s.high,by omega,by omega,by omega⟩

theorem finalShape : Shape72 := shapeByGrades motion72 axisGrades
end Atlas71.Physical.Mixed.Numeric
end
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a k : ℕ} {N : ℚ}

theorem remote (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) (hc : x=6 → y=6 → k ≤ 60 → N ≤ val (cornerRate k)) : CoveredPeak x y a k N := by

  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht18 : x+2*y ≤ 18
  · have eq₁ : x = 6 := by omega
    have eq₂ : y = 6 := by omega
    subst x
    subst y
    by_cases h12 : k ≤ 12
    · have rate : N ≤ val 16332291022 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_pos h12] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner0
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 1 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand0] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h24 : k ≤ 24
    · have rate : N ≤ val 19975565569 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_pos h24] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner1
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 13 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand1] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h32 : k ≤ 32
    · have rate : N ≤ val 21807645304 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_pos h32] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner2
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 25 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand2] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h46 : k ≤ 46
    · have rate : N ≤ val 22601100329 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_neg h32,if_pos h46] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner3
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 33 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand3] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h60 : k ≤ 60
    · have rate : N ≤ val 24893849058 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_neg h32,if_neg h46,if_pos h60] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner4
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 47 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand4] at open'
      simp [OpenFlags,open'] <;> omega
    have rate : N ≤ val 26500000000 := hn.trans (by norm_num [val,rat,unit])
    obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner5
    obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
    have open' := of_decide_eq_true hf'
    have b := (test.sound ok).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ (le_refl _) ha (show 61 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
    · exact b.cls
    simp [visible,cornerBand5] at open'
    simp [OpenFlags,open'] <;> omega
  by_cases ht19 : x+2*y ≤ 19
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge19
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(17 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band19,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band19] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht20 : x+2*y ≤ 20
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge20
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(18 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 18 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band20,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 21*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(21*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band20] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht21 : x+2*y ≤ 21
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge21
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(19 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 19 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band21,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 22*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(22*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band21] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht22 : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge22
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(20 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 20 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band22,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 23*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(23*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band22] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht23 : x+2*y ≤ 23
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge23
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(21 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 21 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band23,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band23] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht24 : x+2*y ≤ 24
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge24
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(22 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 22 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band24,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 25*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(25*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band24] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht25 : x+2*y ≤ 25
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge25
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(23 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 23 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band25,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 26*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(26*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band25] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht26 : x+2*y ≤ 26
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge26
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(24 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 24 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band26,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 27*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(27*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band26] at hf₀
    simp [OpenFlags,hf₀]
  obtain ⟨i,hp,hc⟩ := traverse_ok outside
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inl hh),?_⟩
  · rw [hf]
    exact b.cls
  · change Plane.fee θ (↑(25 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
    rw [fee_num,fee_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show numeratorF 25 1 ≤ numeratorF x y by unfold numeratorF; omega)
  · exact hn.trans (by norm_num [outsideRow,val,rat,unit])
  simp [visible,outsideRow] at hf₀
  simp [OpenFlags,hf₀]

end Iris71.Certificate.Corridor.Auction.Port.Peak
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

namespace Live72
variable (q : Live72 g w t Γ h P r)
include q

theorem morePeak (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : PeakFence r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hy : planeY F = 2) : 4 ≤ planeX F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < tinyFee (planeX F) (planeY F) := by
    rw [hy]
    rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.tiny72 p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*planeB F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [Settlement.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.floors hv p
  have hf : 2 ≤ Plane.fee θ (planeX F) (planeY F) :=
    (show (2:ℚ) ≤ planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have h₁ := mul_le_mul_of_nonneg_right a.size hm
  unfold Port.height floorG at hb'
  norm_num [Plane.a,θ,Lines.B] at hb'
  unfold θ at hf'
  have hw := a.wide
  have h₂ := mul_le_mul_of_nonneg_right hw hm
  linarith only [hh,he,hb',hf',h₂,hw,hm]
end Live72
theorem PeakFence.byProbe {k : ℕ} (f : PeakFence r P E) (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : Edge72.Pass k b) (tune : Tuning72 b.sheet.law.phase h) :
    ∃ v, Eligible72 v P ∧ Small b.sheet.law.phase (WithGrade r v) := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1.1.trans (by decide)
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
    intro x h
    change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.sheet.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (val_nn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) :
      r.N ≤ b.sheet.law.phase.curveFee x*r.H := by
    exact (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv with hv|hv
  · exact ⟨.full,⟨hv,by simp⟩,.proper (.inr rfl) (fun x _ hx => hl x hx)⟩
  exact ⟨.front,⟨hv,by simp⟩,.proper (.inl rfl) (fun x _ hx => hl x hx)⟩

variable {m : ℕ}
theorem Live72.peakGraphRoute (q : Live72 g w t Γ h P r)
    (f : PeakFence r P (15480/1000))
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hs : 719 ≤ m) (hm : m ≤ h)
    (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Tight5 g w t h m) (pr6 : Sextic.Catalog.Price6 g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.morePeak hv p v f ha' hb (by omega)
  obtain ⟨hn,ht⟩ := q.budget72 tot
  by_cases hbr : planeX F + 2*planeY F ≤ 18 ∧ planeY F ≤ 5
  · have st : Radial.Site (planeX F) (planeY F) (planeA F) (planeB F) :=
      ⟨by have := p.xy;unfold firstColumn;split <;> omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,cov⟩ := Port.Peak.coverage st
    have site := Port.Peak.site q.data hl hu hs hm lf
    refine Port.Peak.to_forest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
      (q.unit51Bound (by omega) hu hm lf p v lt ha hb)
      (q.quartic72 p v ha' hb) (q.pair42Bound p v ha') (q.pair52Bound p v ha') ?_
    intro _ hf
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ 1004 = 1627)]; exact hb')]
    exact q.tiny72 p v ha' hb hf
  exact Port.Peak.remote hy p.xy ha hb ht hbr
    (Port.Peak.cornerPrice (Port.Peak.site q.data hl hu hs hm lf) hu
      q.subset q.cover p v lt ha ha' hb hn ht q.count)
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

open Live72 Iris71.Certificate.Interval

theorem peakClosed {c : Peak.Concert} (cfg : Peak.Layout c) (ok : c.panel.well = true)
    (q : Live72 g w t Γ h P r)
    (f : PeakFence r P (15480/1000))
    (hne : P ≠ ⊥) (o : OpenGroup c.panel r) (meas : Measured c.panel r)
    (ctr : val c.core.sheet.law.tax.s*r.Q ≤ r.H) (caps : AllGrades72 c.panel P r)
    (pay : Physical72 c.panel P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H)
    (chosen : Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N)
    :
    ChoiceAt c P r := by
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := f.floors hv p
  have hb := (Radial.seed_positive p v f.par.light hy).2
  let fam := Radial.family (planeX F) (planeY F) (planeB F)
  have elig : Eligible72 fam P := by
    constructor
    · unfold fam Radial.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam Radial.family;split_ifs <;> simp
  have obs := fullObservation meas ctr caps elig
  have fee : PricedAxis c.core.sheet.law (Peak.boundsPeak i) (WithGrade r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.paid.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : Peak.Alerts c (WithGrade r fam) i := by
    constructor
    · intro h j hj ht
      exact (caps .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      exact (caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    intro _ he
    rw [cfg.direct] at he
    contradiction
  have anchor : fam = .weak → Weak.Site baseProjection billPeak.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he
      split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZPeak P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZPeak,weakTop])
  exact chooseFrom hne o meas elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,p.peak_z (by omega)⟩,site⟩) (Peak.axis obs ok cfg hk ht path fee alert)

theorem PeakFence.endpoints {i : Bin} (cfg : Peak.Last i) (last : Ends72 (Peak.venue i).panel)
    (o : OpenGroup (Peak.venue i).panel r) (cap : AllGrades72 (Peak.venue i).panel P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 620) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg⟩ := cfg
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (1200*unit) ≤ 1200 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_⟩
  exact (cap .full h (by simp) _ le_rfl ht).1.trans
    ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
theorem peakAxes : PeakAxes := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
  let C := c*1000
  let Δ := keepOnly N C i t cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have loc := s.located.row
  have terms := Peak.all_terms i loc
  have prices := Peak.specs i loc
  have cfg := Peak.physical i loc
  have tune := terms.tuning hl hu
  have ctr := q.control (D:=billPeak) s hp hne terms.frame.2.2.1
  have lid := lids prices.2 o caps
  obtain ⟨left,right,full⟩ := PeakFence.endpoints (Peak.last i loc) prices.2 o caps
  have f : PeakFence r P (15480/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,lid.front,lid.back⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      change 15480/1000*degreeI P = 4*Lines.B*(15480/1000*(degreeG P/2+degreeI P/(4*Lines.B))-15480/1000*degreeG P/2)
      norm_num [Lines.B];ring
    simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
    change 15480/1000*degreeJ P = 4*Lines.A*(15480/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-15480/1000*degreeG P/2)
    norm_num [Lines.A];ring
  have pay : Physical72 (Peak.venue i).panel P r := by
    intro F d p hy b hx hz
    have hi := (live.budget72 hn).1
    have high := (Peak.all_ready i loc).high.symm.trans_le terms.upper
    have srv := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
    apply (q.batch (D:=billPeak) s hp).payPeak s (Sheets.frame terms.frame) tune u high
      (by decide) srv cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  obtain ⟨hv,F,d,p⟩ := live.plane
  have hc := live.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · obtain ⟨v,hv,small⟩ := f.byProbe live hv p hy hx hn cfg tune
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hne o meas hv.1 (fun h => (hn h).elim) (z:=0) (fun h => (h rfl).elim)
      (Peak.small (fullObservation meas ctr caps hv) terms.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact peakClosed (Peak.layouts i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
    (live.peakGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end

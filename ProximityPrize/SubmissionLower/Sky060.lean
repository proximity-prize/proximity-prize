-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky059

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c : ℕ → ℕ := entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G : ℕ → ℕ := entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H : ℕ → ℕ := entry 34 0x5c6687aaafd3969ed1b10b78646c42de18aa390e231bf6ca526cdf1e05c9f0ece6423630f3bd7dfbbba3dc1752a0764b0e98956bda62e852354fff929b43d68439dd6c906b0a0d8c46ad1506d0f73228b4e64d0829503ebfeb521d9fd1559a1400b537d37c4d68847d46563cfefed4d479b0258d17534d15734e5a52bf6e8a933a4f8395a5c5e2c568c434a0523d7b7e54beab59449405c9616e42946e613b849398c090ee4648d2cb05b0a8714866ba7bb45c50a0e50310e6e3d0cb54b58931dc254d8c38c74e45e3471d49dd4fcbac2e5e94d98b97a536682d502df92d88d90b2e3343d5614b68b9e567c1f056b77695252a8a625d0aa298974a19ecc1add76181da4eef1d3a123b66ee748ed9bb9ca34e443826e180e4c9b86039326e180e4cae4d612125bd27cbe9ec0edc68b7a5118ddc329d9761a5f59e11d886dbb226ae85be9a2f89638578cf98a15e33e626273acaed66c98fd14544ba415019e476735b438f60d6d0e3d82b00e01223072dc958c1cb72559c9610496725841253386a78ca2e300e0a073fb88174317cfe5a21470165609827c139050759477209454f2fac1863cbeb0618e36a403a320b577d8c82d5df62f203f3f89d5ffa672757fe99c9597b9c1246ce65b889eb58c91f8fbdf407a5ad77d1e96b5df6dc95663da2b7afdc60692747074062bfa1a1672c065e9f7a3255778c5e04e15f0d251d1ae105417087c50f24d7d7538af3f0a8d32c7adf31e006798a47af6fc272cad95c98ce9604224f852e08559f465205d7504c7d91b3c01e6b64db479ad936d
def a1080J : ℕ → ℕ := entry 33 0x1636b1ca0b1b58e507478b8632c6d63941636b1ca0b1b58e50677e4d0a418e1f2299df9342906387c8a677e4d0a418e1f2299df9342906387c8a677e4d0a418e1f2299df9342a2e5127330be76209936c079a42a3367a64c559648fc9698188c1a44a9befa5501e05a1a0ad178745428b165e913ea3b2f9de9b51d0b0991037176a2e713420d9ed460f126e80faed7d907d76bec837a892115c9b90106dd47c02467ff6131b3d45f94d82b67904c0adf8726056fc3936e7a9675800168c4db9ea59d595bdb50ac829ca4571e3ddbeb20a729158ae97402c574ba0162ba5d00a366ecaf51b37657a8ae6a27d534249dca2b9a89f4a61b3672530d9b392986cd9cafb413f94a0b115f250588af95f6827f29afd9f0c4a0b115f24da37ab526d1bd5a861fe0ed430ff076a187f83b50c3fc1da861fe0ed430ff076a316864ad42211c2e85729cdc462d0c95a15ca737118b4325685729cdc462d0c95a15ca73710ae539b8a0634a074262ac662818d281d098ab19884c558cc4936841b1f6da4d28ed9e2df6926d08363edb49a51db3c5bed24da106c7db6934a3b678b7da49b420d8fb6d269476cf16fb4936841b1f6da4d28ed9e2df6926d08363b678b7d9f6da4d28ed9e2df6926d08363b678b7d9d8874bacec43a5d691bfc4263b10e975a46ff1098ec43a5d691bfc4263b10e975a46ff1098ec43a5d691bfc4263b10e975a46ff1098ec43a5d67621d2eb48dfe2131d8874bacec43a5d691bfc4263b10e975a46ff1099237f884c7621d2eb
def a1080g : ℕ → ℕ := entry 30 0x30ded02c02d22e207f7670020043fac824e7f130ded6f80d267e11cc5d8c48094845239c69449f05b092bcf3cd8c19fd3f349343bce59f9933c3919d8fcfa9f708e2f04c221c6e61ccebf0c6646d231a1c9a78202891e17570bd820127ae18441c306058ede159e70007bee53f198ef8286c0a4d7078d2d5455ed233191dbb245ca270c1ba9ce4c1c56efb071036301c2ac1d069e4a881a6313309dd5d4818854d91ef9285c7df14d2208a4ae880803d00a91c6cc16a78801f8ce5cc822464e05a45c405d79bc92089097c14c9c26103d632c14b3ab7205a5740821e36907aaf1182bcc13210f8ed6850f5d5814424dd87d2ee8f2083b79c820ede82085c5d48199b942099f61c1cc1be1091adee02e369070e4f19c04c3e0032084bab83e784ee13b388dc4fc31231bde3ef47b3832029e7bb9cb21446f349b829cd3b3cc23ab8d5745560ab91598532c78922341e8af28ca4882b3102baf885345b6117004794688b12a209a852c900df9325edddb8af344a32d6c4ca0bddb9c83433fff4d20934c35c29604e4c1b0939363974fe441fa3fc19d6d0484926414009610d649c1458229a40f0443b1d2d26348b8840d2706a2b8b2353e43128424cd6330083a605e10f39362543893df121819e04cf463ed38b925e4fa9f18d4a0438651bc866d6a2f7355cad91bd79cdae35f4b1ed98d7cb85636c7d619aa5569
def a1080h : ℕ → ℕ := entry 29 0x6609a57c59aa1decbd25506664bd69f537564f70ba0c2dc3f1bb17982ad83948e2b7e9fb15a762f7ab1051ed56031329e6ed254b5e00e9de966620d0b670240ac04114db6b21d90699025f5b480dfc7a16083d31ee6a5a85becbf08518b863fd24871eb241f912d80848e6a58645f1a880b852581066d6f88c4a7e044f3357245a69985d639703195aea193ecae0cd1be486e51b4c5401a2e1ce10601f9992910b3a11487722c6418e0e6165411e879b479483ba83043ebbf810ae06793e7409487dcd1821f532b22744320b1544a8879d1fa442d520216634811633ddc906c9a84fed67e2800453914be13088e8ab24474559223c54b9333526885db228481773e25f8a08948ff998a71c5ca515d32e2176dcfa7154db93c1886a9ff77ce5273efa2984b4c15cede1eac55c8054e76732ab56b612f8e212b4aaa175b64d732ef4d6e17ca3078bf0adb258f02542d9ff1b968f6d7ab879d9c5eb7729af9472896e004b4b3adfe05d2aa9aad8f0e1d60d8af2b174f78558b88d25fca4d93003fb8a08a40f4e6a5ea25e9b50916257fa8b1eed747caa378bacb52284e4e87332783699c4761cef092fe77d70d5384ea0b9acce6bc9b284b25857c8529c69469422fc8c615436a1bb8250e66bd896cbcfdababbd0edaff1df2d5dd05d68bcd0eb4f7fab19ad5466d41b16d
def a1080j : ℕ → ℕ := entry 29 0x621f37c40b53fcc53dd9362024376905a1354c43e8ac0698e132492a2b902055c4b50f0664fc6f7b37af8c61848b7050b4f9ca73322a94c8c7bf9fba6bc423970581113d951fd36cd8ccd18c8736b0441019eb119ed6790403b7e463dc81235873f31808ee60f834330695a65c3c609e4078ffe68c0315a47063b6634203ce1f21eff038c46801d2d7340e1b03106a11b9834dcaec27878640c4848f1f0763a920a26448265302499fd7d0a9703602d659888359a4e41328f205a72d50bb50ce482651e80a6a83510463068297ddf887306c4413283b07af81e857cc4e8440c22230243fd144e6c20faf394c9aac67c44384ce20993a0903cf35082b63580e6a5ea0920e2a05caa2f4396236426382ed209a360083beaa05f5c52627fc03c1d62d060f71403cb0c0154594541c37790549a880b78eb7f4a633b3e4c15a6bc81240f4647a7d520527afc013fcd120b0bc8505c45c10409c1d122994a4120f2e08bb872145cf68662d8e2f59d55802cdd9744a6952f2642731b29e582cece5839e49d243b93ff12d6228ebb8505c2da8a67d81a45b604201e1f100750c28e56540dd2723ea91b9071ccc53490884865043a8c2aaa5acca3d0eefa78b31df4f4d2e20eb05ecd553f96dbaa57dea06523edead67e63973cc6b2e9bf0c75f929e43d7b2c59ec1b438cdecb87
def a1080Z : ℕ → ℕ := entry 28 0xa45419d025f16f1ac99201aea0d51b6294129150c202c37f6182ffcb1b05b141def929216b7ee24d3eb528b11c42c325393041e2832a026e352a6dd0000000072b324183777f157e8c315f34f706c2256139ed4f06bd80f14661db143f8cb122c70e1a0b906157c3f716b4a210659189120ee3d151d0e41377cbd174136605f4b0205f00bb05eb674059047b058ba34084ae8c05273ad1a0986a1a77ca41b5abbe1b016e408e291e04c2d261a85b8a1b59baf04be2df13a50ae1b59adb045e6a00da6d830459c591b326c91b586e606721e0093450a0e447f41103b6e1107c9a1a4eefe1b5534e1b5534e1b56ef31b3c9661b67e7d060b22607a769309b64bc0c075471005e0b1b560eb0d20ec3108fc5510c33ed176d4ba19e5498233a1b1256cc5f2c394202c7db7f315d1fa11f15e912274d61956c9919ace122293eb80d97f6c11801a41355e4915f87e21b686021e463a21fe273924d2196262f27427e678d2be23e52c241112d314f130133fb3018205356fad2359884936c006436d9feb389d8353a6e6480327e7d1886d3b1d52ec120ce79e2573b382952c422d040d93112c17333086d38c5f053cd79f340b0d5841b8b4e42f7dbe455b18244b5e264c1dccb4de88a24f66100501b63453890f853943fc564d014
def a1080R : ℕ → ℕ := entry 36 0xd09586ded1a9e1d90b57c4eeb7557f89f43f58b74e0e76bfbae36d1cb761d275383d8adf5824819c05ca37c20761b866a98666ccac036b7c8157b6fdbe1a2074b2c82cf776b7e8a07a4380ad30000000002e016303253906c2144ed887f294fa84a1c92caffd1e34b69ad9052ca0d6c3d4cdbe56fe4c94d5e8a48a48dc895693f129c4ed46a72e50fb58aac2b53e4674486ab99bd4e2947f8c4b20436e051ee30eac29fc34eae29ec0a28329dbd8e882898b40d62887f5f45316d980012716b9b955690a558d57423759158aaf27e6581dbefef3322da7652596ccca657588acbe58a95d98c2584aa31f4b7554b4558a948b73240653ed73f261889023f3604c0586b5487a58a7517ad2ba7d3d2434084e82840878a5b34656dcb0a465f18bce57009af5858a23c46058a23c46058a4f583b587b6367758bfb15972a4a05c892f83c3a52356cd9c0c3b58bf6ad444d8728258a393a263df34954c456ac24b145d3fd9ae5239b84c85655f2d63643ec8382673999d706fe4571037037bcad975fa843a14830c33b1489a8300c556d7a87f55fa3eb656358a7fbc3f044f6d547508a51f4ae041a434fb17532b58c06ebef5d2548a425f8475d2e666a57b85683b8c4016a789e02f6f79f32a16fca7883871113cf5a747c6ed1074821f4727a8fe8f347abce05c37c0017d4b7c1c526197e02a753c7feedee3b1eab131cb541554c9d5bb6d9dfe60d8cb8da6742d79fa6c49e5e6970da99d1575a4da264780ecd0067e2dcb213826fbbe1b8652ad6d08757a51828890512828ade62d878a4001bc5912b36a7892c965046941de27dc94be799ab97bcf010797c6986d29a1a9d74e
def catalog1080 : Catalog :=
  ⟨135,fun i =>
    let f := match a1080c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
theorem catalog1080_valid : catalog1080.valid = true := by decide +kernel
end Iris71.Dual.Data
end

/- IrisDualPlan1080_0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data.Plan1080_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 3 0x49246db6db6db6db6da492492492492249249249249240000000000000000
def wo : ℕ → ℕ := entry 6 0x2ba21380
def wm : ℕ → ℕ := entry 5 0x119e6e
def wl : ℕ → ℕ := entry 23 0x58ba16866654c04244ddde783d090
def wt : ℕ → ℕ := entry 23 0x5e9ac0b1742f0cccad808491bbbd0
def wG : ℕ → ℕ := entry 34 0x304e1ca95a0d8e21c98490ca6c49c7f2954e559cc7c
def wH : ℕ → ℕ := entry 34 0x2b13067048900a9a5534f8079836c4b7e54aa3fdbc8
def wg : ℕ → ℕ := entry 34 0x38b65f1e5b46145d55a039dc3449c7f2954e559cc7c
def wh : ℕ → ℕ := entry 34 0x2f35e0d0392c1585393c2205083809d0a5caa3fdbc8
def wC : ℕ → ℕ := entry 36 0x9127a064270cdfa04f3a0701dc22668f19b81a9e082f3
def ag : ℕ → ℕ := entry 37 0x9127a06423866fd02785f693d1b217e17654c3a0701dc20d2db7073454c835d6e201159ba20da4aea1785a05832f0168faee7c4cd1e3370197fb80a988b46c08242547e0580120fd340508c88fe4304474daf8c215938b561038c6b0807dd429f803ca06f9a41ce3d12b20d7aca1360601956b6025807211809cf0d65a023b1d0410069f45b9800f74daac6a7820bcc0f21de1400720ceb0a83621eccec19b64e1220c2578ad705a7fe275028c986d6810ddb89a4051c1e06f016f21e11805a8a8ad4012c6adca00330f1bc
def av : ℕ → ℕ := entry 32 0xb6246428a097a4434a093e24348d196f73414d624dcd41d945d19e5f3ccbe96d3820ed003309184c246070835dd598184c883bdf3f53aebd2e8336092dcc0c042d2d0f592c99acac2c08a6322b717d1d2aca5a862a054909290ae28127ad68132581de312140d49218668be21108ffc50b6715d207f17d7d4e2ebd9b29fccdd428c781d127c1157426c51b4125b5edfb246d358b22a267bf1f98249118e060ec130d1bcb0e0956700a1fe6a807a297fb
def ay : ℕ → ℕ := entry 52 0x858c2b06371900eda89387a46b00fc2399e7c97007232b9e870c00000000002fb000000000025d00312f0f5ada5002f21331d7ae002f6a70f5a2000347e99b76c800181c951bbbc00000000002850000000000233002c4c454291c0011a8191f5e5001181d86e13600115ec14452700113c93c0fa00011195382b240010f2cbbf6b10010c5f88b1df00108df855fba0010419e77ea5000fcca90353a000ef790cbd05000c2ffa7459f0005043c6af1c00019a5d90e4c00005e47ed95300000eef17d8800448c4997218000a71f75c21f000a47a13cca6000a1fc943fd70009f5cd5ddce0009c42c0273700098141cb12c00091631a579600081f0269b6d000438de31fb60001e1344b9120000abdfa4f5200002e8d2585e00000945d3901
def plan : Plan :=
  ⟨⟨5, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨474712913,⟨0,5605848⟩,⟨2604331095,719372104⟩,⟨398571424,42203743⟩,⟨104434680,5219432⟩⟩⟩
theorem checked : plan.check (bin1080 2).upper second params1080 catalog1080 = true := by decide +kernel
theorem bound0 : Bound second params1080 catalog1080 (bin1080 0) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound1 : Bound second params1080 catalog1080 (bin1080 1) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound2 : Bound second params1080 catalog1080 (bin1080 2) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
end Iris71.Dual.Data.Plan1080_0
end

/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem bound880 {i : ℕ} (hi : i < 23) :
    Bound first (paramsFor880 i) catalog880 (bin880 i) 24168000000 := by
  interval_cases i
  · exact Plan880_0.bound0
  · exact Plan880_1.bound1
  · exact Plan880_2.bound2
  · exact Plan880_3.bound3
  · exact Plan880_4.bound4
  · exact Plan880_5.bound5
  · exact Plan880_6.bound6
  · exact Plan880_7.bound7
  · exact Plan880_8.bound8
  · exact Plan880_9.bound9
  · exact Plan880_10.bound10
  · exact Plan880_11.bound11
  · exact Plan880_12.bound12
  · exact Plan880_13.bound13
  · exact Plan880_14.bound14
  · exact Plan880_15.bound15
  · exact Plan880_16.bound16
  · exact Plan880_17.bound17
  · exact Plan880_18.bound18
  · exact Plan880_19.bound19
  · exact Plan880_20.bound20
  · exact Plan880_21.bound21
  · exact Plan880_22.bound22
theorem boundBase {i : ℕ} (hi : i < 8) :
    Bound first (paramsForBase i) catalog880 (binBase i) 24168000000 := by
  interval_cases i
  · exact PlanBase_0.bound0
  · exact PlanBase_1.bound1
  · exact PlanBase_2.bound2
  · exact PlanBase_3.bound3
  · exact PlanBase_4.bound4
  · exact PlanBase_5.bound5
  · exact PlanBase_6.bound6
  · exact PlanBase_7.bound7
theorem boundMid {i : ℕ} (hi : i < 12) :
    Bound first (paramsForMid i) catalog880 (binMid i) 24168000000 := by
  interval_cases i
  · exact PlanMid_0.bound0
  · exact PlanMid_1.bound1
  · exact PlanMid_2.bound2
  · exact PlanMid_3.bound3
  · exact PlanMid_4.bound4
  · exact PlanMid_5.bound5
  · exact PlanMid_6.bound6
  · exact PlanMid_7.bound7
  · exact PlanMid_8.bound8
  · exact PlanMid_9.bound9
  · exact PlanMid_10.bound10
  · exact PlanMid_11.bound11
theorem bound1080 {i : ℕ} (hi : i < 3) :
    Bound second params1080 catalog1080 (bin1080 i) 21000000000 := by
  interval_cases i
  · exact Plan1080_0.bound0
  · exact Plan1080_0.bound1
  · exact Plan1080_0.bound2
theorem Sources.bound880 {L : Layers (val params880.mass)}
    (h : Sources κ params880 first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 241680/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := select880.{u,v,u,v,u,v,u,v,u} h.pressure
  have hh : Sources κ (paramsFor880 i) first catalog880 I r L Q :=
    ⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩
  apply (hh.sum_bound hs hv (Dual.bound880 hi)).trans
  norm_num [val,rat,unit]
theorem Sources.boundBase {L : Layers (val paramsBase.mass)}
    (h : Sources κ paramsBase first catalog880 I r L Q) (hq : Q ≤ rat 200 5638) :
    (∑ i ∈ I, (r i).N) ≤ 241680/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectBase.{u,v,u,v,u,v,u,v,u} h.pressure hq
  have hh : Sources κ (paramsForBase i) first catalog880 I r L Q :=
    ⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩
  apply (hh.sum_bound hs hv (Dual.boundBase hi)).trans
  norm_num [val,rat,unit]
theorem Sources.boundMid {L : Layers (val paramsMid.mass)}
    (h : Sources κ paramsMid first catalog880 I r L Q) (hq : Q ≤ rat 200 6342) :
    (∑ i ∈ I, (r i).N) ≤ 241680/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectMid.{u,v,u,v,u,v,u,v,u} h.pressure hq
  have hh : Sources κ (paramsForMid i) first catalog880 I r L Q :=
    ⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩
  apply (hh.sum_bound hs hv (Dual.boundMid hi)).trans
  norm_num [val,rat,unit]
theorem Sources.bound1080 {L : Layers (val params1080.mass)}
    (h : Sources κ params1080 second catalog1080 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 210000/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := select1080.{u,v,u,v,u,v,u,v,u} h.pressure
  apply (h.sum_bound hs hv (Dual.bound1080 hi)).trans
  norm_num [val,rat,unit]
end Iris71.Dual
end

/- AtlasTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
def Accounted (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (p : Parameters) (tab : Layers (val p.mass))
    (c : Phase) (D₁ : Catalog) (Γ : Finset K) (loss : ℚ) : Prop :=
  ∃ (κ : Type) (U : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) (x : ℚ),
    Board N C E (val p.gap) U M ax u ∧
    Lens.Invoices p.G U M (fun i => (u i).N) ∧
    (∀ i ∈ U, Dual.Local c D₁ (u i)) ∧ (∑ i ∈ U, (u i).Q) ≤ x ∧
    Pressure tab (val 250000) (val p.gap) (val 205000) x ∧
    (Γ.card:ℚ) ≤ (∑ i ∈ U, (u i).N)*Census.scale + loss
theorem accounted_first {tab : Layers (val params880.mass)} (ss : Survey N G C Dual.E₁ params880 tab)
    (hh : Accounted N C Dual.E₁ params880 tab Dual.first catalog880 Γ (878/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.sources ss hi hl ht hp).bound880
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_base {tab : Layers (val paramsBase.mass)} (ss : Survey N G C Dual.E₁ paramsBase tab)
    (hh : Accounted N C Dual.E₁ paramsBase tab Dual.first catalog880 Γ (878/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : Certificate.PayTable tab 1024 100000000 XBase_8 := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  rcases le_total (Certificate.rat 200 5638) x with hx|hx
  · exact XBase_8pay hp hx
  have hu := (h.sources ss hi hl ht hp).boundBase hx
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_mid {tab : Layers (val paramsMid.mass)} (ss : Survey N G C Dual.E₁ paramsMid tab)
    (hh : Accounted N C Dual.E₁ paramsMid tab Dual.first catalog880 Γ (878/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : Certificate.PayTable tab 1024 100000000 XMid_12 := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  rcases le_total (Certificate.rat 200 6342) x with hx|hx
  · exact XMid_12pay hp hx
  have hu := (h.sources ss hi hl ht hp).boundMid hx
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_second {tab : Layers (val params1080.mass)} (ss : Survey N G C Dual.E₂ params1080 tab)
    (hh : Accounted N C Dual.E₂ params1080 tab Dual.second catalog1080 Γ (3500/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.sources ss hi hl ht hp).bound1080
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
def FirstRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 972 ≤ h) (hi : h ≤ 5391), h ≤ 1485 →
    Accounted ((scale_first lo hi).net g w Γ) (3*h*1000) Dual.E₁ params880 d.first
      Dual.first catalog880 Γ (878/100*Census.scale)
def SecondRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1486 ≤ h) (hi : h ≤ 5391),
    Accounted ((scale_second lo hi).net g w Γ) (3*h*27) Dual.E₂ params1080 (d.second lo)
      Dual.second catalog1080 Γ (3500/100*Census.scale)
theorem high_ranges (h₁ : FirstRange) (h₂ : SecondRange) : GoalPacket7101.ExcludeAt 250500000000000000 972 5391 := by
  intro r g Γ B V F a w H hc hv lo hi
  obtain ⟨U,d⟩ := obtain_supply H hv lo hi
  have hl : 972 ≤ B.natDegree-a := by omega
  have hu : B.natDegree-a ≤ 5391 := by omega
  have hp : Packet g w Γ (B.natDegree-a) := ⟨r,B,V,F,a,H,hv,by omega,hc⟩
  rcases lt_or_ge (B.natDegree-a) 1486 with h|h
  · exact accounted_first (first_survey d hl hu) (h₁ hp d hl hu (by omega)) hc
  exact accounted_second (second_survey d h hu) (h₂ hp d h hu) hc
end Iris71.Geo
end
end

set_option autoImplicit false
set_option Elab.async true
/- AtlasFifthTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop (ha : b₀ < a) (hb : x₀ ≤ b₀) (hz : 0 ≤ x₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)) := by
  have h₀ := hz.trans hb
  have hp := h₀.trans_lt ha
  refine ⟨hb.trans_lt ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
  have h₁ := (min_le_right a _).trans (hq j hj hl hh)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
  rw [mul_sub,div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂]

theorem Focus.sharedFifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-b₀*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-b₀/rows.level i*v)*rows.level i = rows.level i-b₀*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

variable {U : Finset (Ideal R)} {ω : Ideal R → ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare (E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 d x)

theorem joint_nonneg (he : 0 < E) (ht : middle ≤ τ) : 0 ≤ jointShare E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (he : 0 < E) (hd : d ≤ 1) (ht : middle ≤ τ) (hu : τ ≤ minCut)
    (ha : minCut < a) : a*jointShare E P d τ ≤
      rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
  have hx : 2*lastAt ≤ minCut := by
    norm_num [lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
  interval_cases d <;> simp [markAt] <;> linarith

theorem Survey.common (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : ∀ i ∈ U, ∀ j ∈ U, i ≤ j → i = j)
    (hd : ∀ i ∈ U, dim i ≤ 1)
    (hl : ∀ i ∈ U, Late N C i (dim i) (ω i))
    (hp : ∀ i ∈ U, TwoLight i) :
    (∑ i ∈ U, jointShare E i (dim i) (ω i)) ≤ 2245/1000 := by
  have hh (i) (hi : i ∈ U) := joint_nonneg (E:=E) (P:=i) (d:=dim i)
    ss.scale.large (hl i hi).lower
  have hk := ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i => markAt (dim i))
    (q:=fun i => fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i => stair (ω i))
    (ℓ:=fun i => jointShare E i (dim i) (ω i)) hn
    (fun a _ i hi => (hl i hi).site ss.scale (by have := hd i hi; omega)
      ((hl i hi).both ss.weights (by have := hd i hi; omega) (hp i hi)) a)
    (fun _ ha i hi => reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (fun i hi => by
      refine ⟨?_,mark_le ((hd i hi).trans (by decide))⟩
      rcases (hd i hi).eq_or_lt with h|h
      · rw [h]; exact lastAt_pos.le
      rw [show dim i = 0 by omega];exact le_rfl)
    minCut_pos.le hh
    (fun _ ha i hi => joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  rcases max_choice (0:ℚ) (1-minCut*∑ i ∈ U, jointShare E i (dim i) (ω i)) with h|h <;>
    rw [h] at hu <;> norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
    linarith only [hu]

def jointPrice : ℚ := (495/100*Census.scale)/(2245/1000)
theorem joint_point (ss : Survey N G C E p tab) (sd : Schedule p c E) (hP : P.IsPrime) :
    1 ≤ jointPrice * jointShare E P 0 middle := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have he := ss.scale.large
  have hp : 0 < jointPrice := by norm_num [jointPrice,Census.scale]
  have hd : 0 < width5 0 middle := width5_pos le_rfl 0
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
  norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hP : dim P = 1) (ht : middle ≤ τ) :
    curveLoss P τ ≤ jointPrice * jointShare E P 1 τ := by
  apply (curve_debit hP ht).trans
  have hn := house_pos
  have he := ss.scale.large
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
    ← mul_assoc jointPrice]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
  have hh := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
  norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
def curveBill (I : Finset (Ideal R)) (t : Ideal R → ℚ) :=
  ∑ J ∈ curvePart I, curveLoss J (t J)

theorem Terminals.split_loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 2/1000*Census.scale + curveBill I₀ t₀ := by
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact add_le_add hs le_rfl
end Iris71.Geo
end
end

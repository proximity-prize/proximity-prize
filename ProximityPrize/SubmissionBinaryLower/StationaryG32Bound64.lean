import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG32Psi73skipex253a0n0sbH
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0xb3f4ec343a3d7615fc6291da11ba000
def w1:_I:=0x21bdec49caeb86241f527b58e352e000
def w2:_I:=0x5640b567904fd91e4177f6153cf7df
def w3:_I:=0xf12356e75c19f31a562ab898c834ca
def w4:_I:=0x12fe2ffa0474f6916d4346c1ce87e66
def w5:_I:=0x151e87504f5455312da25f9ab4d1f9
def w6:_I:=0x4d575a0ed3320c82744dfa9a0cf039d
def w7:_I:=0x102c22036b0ef8b5ac467e23fb6e79d
def w8:_I:=0x38fa8fee0d5ee3b447c9d4456b97b32
def w9:_I:=0x3f5b95f0edfcff9388e71ed01e75eb
def wa:_I:=0x1c1e44e829199a736f6f66ca12c51000
def wb:_I:=0x2d36a04b6144dd94f028029ca589e5e
def wc:_I:=0xe8060e2c799625875ce9efce26d0ad7
def wd:_I:=0x5efaeea4e7bee5328594b9d2a2e1b40
def we:_I:=0x167e9d868747aec2bf8c523b42374000
def wf:_I:=0x545aceb87b4ccf5a4e4e345e384f3000
def wg:_I:=0x8ff7235cfb645e77fd1ba7e1a7c800
def wh:_I:=-0x8ddf0fcf4da37b3c6b5827d95594c2b
def wi:_I:=0x59fa761a1d1ebb0afe3148ed08dd000
def wj:_I:=0x11cf0cbeeb73caf9790be2d77e8a51c0
def wk:_I:=0x10def624e575c3120fa93dac71a97000
def wl:_I:=0x11fee46b9f6c8bceffa374fc34f9000
def wm:_I:=0x437bd89395d70c483ea4f6b1c6a5c000
def wn:_I:=0xcb6b3140017e8ab244f9efdb23a45c0
def wo:_I:=0x35fcad42de45a36cfeea5ef49eeb000
def wp:_I:=0x2624193c0047ba016ceedcf916aed140
def wq:_I:=-0x1a99d2f6de8ea71b54208778c00be481
def wr:_I:=0x1c2908618435d950b57e7908a17a2800
def ws:_I:=0x329ce26eb06149362efbb90554fc5000
def wt:_I:=0x47fb91ae7db22f3bfe8dd3f0d3e400
def wu:_I:=0xd7a9b2bd805d242d5e1dd608ec87580
def wv:_I:=0x27685724c7d9b0b21544a2264295c800
def ww:_I:=0x383c89d0523334e6dedecd94258a2000
def wx:_I:=0x1e3a23acc5c852d5b1648e7fa0fa3e000
def wy:_I:=0xa59fba298c20e573c72963122efd640
def wz:_I:=0x182e82f09e39dbde2783a532e72e9800
def wA:_I:=0xcfdac207d796819e9891917e02c59b5f
def wB:_I:=0xff42615b2ed107f7c6ffb36615be93c0
def wC:_I:=0xe7cde78653d697814ff2655913da275
def wD:_I:=0x2880ef98dc785bd56c792d01a9a0ddee
def wE:_I:=0x330b20efebfa56a6d5a4ce28db0d3b22
def wF:_I:=0x38c20ba7d532a4f42aa460efc5f44d3
def wG:_I:=0x4b91592fee74cf163b7b643f12719b000
def wH:_I:=0x2cfd3b0d0e8f5d857f18a476846e800
def wI:_I:=0x23fdc8d73ed9179dff46e9f869f200
def wJ:_I:=0x275d93ab6cbd71d4cf358fe7b3e0b000
def wK:_I:=0x8dc3c202db428b87ddaf479f916d080
def wL:_I:=0x2e6d30dc753028e4e78912d4a15e5b40
def wM:_I:=0x86f7b1272bae18907d49ed638d4b800
def wN:_I:=0x5fa4e0f51a0ce598f4236fba681fe800
def wO:_I:=0x22e44fd95526749906228a67c90f1800
def wP:_I:=0x7639056e578d12163fcde672c7c15800
def wQ:_I:=0x817854319b30e9779f940f9068dcf800
def wR:_I:=0x39ac7f9fb8d40046474f3bf24279fb40
def wS:_I:=0x3de6f4ab4f215f74d4d0f46184cd0800
def wT:_I:=0x1ace7ef4bb2a10e0f8dd9d559906d1c0
def wU:_I:=0x5fba67e7d045635380419437858a1800
def wV:_I:=0x182b4c24a1ffa3e8c4585e50240b1211
def wW:_I:=0x1dae6a93886ba79fc9be7a11d2e68840
def wX:_I:=0x1af438b05d18f3d974757ce6a30d75b
def wY:_I:=0x4b5b0b284cc81bf83aed59afbe907f2
def wZ:_I:=0x5ef6efe21648d0d7225061c908a77fe
def w00:_I:=0x6998a4918ca5a9f5e42bde058819dd
def w01:_I:=0x8c975888cd8004412d2d01f25dd95000
def w02:_I:=-0x2c55b4f0c8431682e18b8c73eabe7cd7
def w03:_I:=0x459a75ec902089f1647f2b8025a9f7f
def w04:_I:=0x32a7a5e80b7d8813750acb43e3b16800
def w05:_I:=0x1afe56a16f22d1b67f752f7a4f75800
def w06:_I:=0x47e33b94801f0c0f1f5f47584ed7c80
def w07:_I:=0x1f0f44f9e0a4997498cfa4ebc8779b25
def w08:_I:=0xd6c7f03c62ec7f01b974d4e091b19300
def w09:_I:=0x768a2bbd6c1cb54e14e7785e09bcd75c0
def w0a:_I:=0x25e62f5ab049608b0aac1a07a2c20a40
def w0b:_I:=0x95c892414bbca65a67ec2c42b7b4ad440
def w0c:_I:=-0x1c913d932813a1c4875d51f275b83dfb9
def w0d:_I:=0x10e9b99e409201ef55b84feb005e8800
def w0e:_I:=0xa8b59d70f6999eb49c9c68bc709e6000
def w0f:_I:=0xaaefafca281cab1cd75d7cd042c7196
def w0g:_I:=0x16aa6ffd3ef9fe3c5ff58d3e3c2dcf80
def w0h:_I:=0xa5a6c534ae1887c32efe1a3ed7d33b7
def w0i:_I:=0x86f7b1272bae18907d49ed638d4b8000
def w0j:_I:=0x21b67dc875184039c33973d6ef241580
def w0k:_I:=0x149fd763531a08837d92a44a858a1480
def w0l:_I:=0x2d07fe8669ab9c62c527b6b513239800
def w0m:_I:=0x194e71375830a49b177ddc82aa7e2800
def w0n:_I:=0xf6791d42901b1c84b1fc7cc608aca40
def w0o:_I:=0x2337279e193c393cc5273cf771409f300
def w0p:_I:=0x68210ed33d72c959523193b01351725c0
def w0q:_I:=0x1aa6e0976ca58929aae5f0ea01a66a40
def w0r:_I:=0x8f74f5f375b07d33a20cb5220d1523440
def w0s:_I:=-0x1b2953babf9f26d85b648ccec194c9fb9
def w0t:_I:=0x6a9b825db29624a6ab97c3a80699a90
def w0u:_I:=0x91ba1c0d8bdbcf64d9a89b8c255b2a04
def w0v:_I:=0x11669d7b2408227c591fcae0096a7dfc
def w0w:_I:=0x652379595f48c0ad49ac5b84cd6c4080
def w0x:_I:=0x2cfd3b0d0e8f5d857f18a476846e8000
def w0y:_I:=0x2f4a022c23053a6f4cb8c2944fe6f000
def w0z:_I:=0x1d7af56d37916f75d3acdfbcd15c9e40
def w0A:_I:=0x2bc08bf982da9d5183fd7ee1c225e880
def w0B:_I:=0x845e90c9f79fa99b82e53b738fda6b25
def w0C:_I:=0x1a99d2f6de8ea71b54208778c00be481
def w0D:_I:=-0xcf9266d4c21300c5b49b7bb132df0ac
def w0E:_I:=0x1bc6cede269c51e69ae02839c4f5fa40
def w0F:_I:=0x37efd73faad22b37505ea14266702240
def w0G:_I:=0x2110b4db72b75f51b129566863900a60
def w0H:_I:=0x1cd63fcfdc6a002323a79df9213cfda0
def w0I:_I:=0xa8753db905371b1ab8df1ee92a3b260
def w0J:_I:=0x28cd897ad35e3d3437a5fe45d0d08b40
def w0K:_I:=0x13aec9d5b65eb8ea679ac7f3d9f05800
def w0L:_I:=0x8b4792955f907aaeb69b387de41b11c0
def w0M:_I:=0xa1c6301be6d8297176278ab9265251c0
def w0N:_I:=0x17ee9355ede87a2227fcc0995f271b40
def w0O:_I:=0x7170bb25e45fcfa746c8a6ee1ac75c0
def w0P:_I:=0x47cbba01c9b96e6677f641cc1d7551c0
def w0Q:_I:=0x5e4a578851011d29378294075fac91c0
def w0R:_I:=0x2c6d43e9b193f927071b88cea2c6b800
def w0S:_I:=0x17ddf4ca932c71dc41e4105589fe21d73
def w0T:_I:=0x1d4f6fa4e383e8ba9738e5580043a68c0
def w0U:_I:=0x6f1129c83bf1eee191c4d60496f0cc000
def w0V:_I:=0x378894e41df8f770c8e26b024b7866000
def w0W:_I:=0x1a9df7faf588a400563404f08dd07dd1
def w0X:_I:=0x4a69e7d1656c020520972ef725c84a56
def w0Y:_I:=0x5dc70ce27601816e0b7c2d5cebbf017a
def w0Z:_I:=0x6846bc1c87b064a2d151b80bdcccbd7
def w10:_I:=0x8ad5743a4aee6a99f6360b85bcacff000
def w11:_I:=0x46c09a4901c3d71f02a29cd0dddb99800
def w12:_I:=0x70c922fafc3beb0611f1cfb80866fe2c0
def w13:_I:=0xa51dfe9c6ce73060c11a8270ced980580
def w14:_I:=0x7bb86263e80a412f1d83c445ec2fe000
def w15:_I:=0x32c8131ec50876a86b58064d20b2dad80
def w16:_I:=0xe2e1764bc8bf9f4e8d914ddc358eb8
def w17:_I:=0x1ecf23a852036390963f8f98c115948
def w18:_I:=0x2dd7e22614c892e5927ec0df46f43660
def w19:_I:=0xa196793c0fe2829624387694e48e9b40
def w1a:_I:=0x61a9fff29abd5f5843e1dadddaf7d200
def w1b:_I:=0x1c5c2ec97917f3e9d1b229bb86b1d70
def w1c:_I:=0x4881e46de5feebba4d091af06c213633
def w1d:_I:=0x590b3fba9942f6df5d3b6e3578b398c0
def w1e:_I:=0x50dcaa11174adb8c5d6076b3e928611
def w1f:_I:=0xe2112178e65853e8b0c80d0f3bb17d6
def w1g:_I:=0x11ce4cfa642da728566f1255b19f67fa
def w1h:_I:=0xbeb47e2c0166a20720aa50dd716a1640
def w1i:_I:=0x13cc9edb4a5f0fde1ac839a10984d97
def w1j:_I:=0x1a5c6099a68800cc3878705d7198bf000
def w1k:_I:=-0x85011ed258c94388a4a2a55bc03b7685
def w1l:_I:=0x453634e3109e4aea7cbf755d6ba80a04
def w1m:_I:=0xe9583fdd648df1b2bff2a4b40b74d80
def w1n:_I:=0x29a833b23bc7422bf53910c5c934e800
def w1o:_I:=0x25cd38dfdc246f12b44958fbe1e3e1c0
def w1p:_I:=0x140ac8f29191236eefbbcca881bb29800
def w1q:_I:=0xf097a2f6c1ccdeda28ddc10e6aa01140
def w1r:_I:=0xde5906e414be64a68116846098b76b25
def w1s:_I:=0x1b2736685c499642a1a977b450ff3140
def w1t:_I:=0x7083d719ff82a8ab03ccad66d9c95800
def w1u:_I:=0x2b78c91bc4046a2d63c9c52531b55481
def w1v:_I:=0x37a8911061a6e4b987945df766440dfc
def w1w:_I:=0x78930fe311bd0cd37ebd4be1bf01380
def w1x:_I:=0x1dec623342da63f41f9adf0bcad2b80
def w1y:_I:=0x5dbf6dfcf0127c681f3a79ddd6762a3
def w1z:_I:=0x9e6df632f2ef2d2cc5e14b649f35dc0
def w1A:_I:=0x232de219318c518387c2e9b70042bb40
def w1B:_I:=0x8717fb933d02d5284f77241f396ac800
def w1C:_I:=0x874e91834fd1637f35ef7160c2166f80
def w1D:_I:=0x97f6f1b82278983a5f2061cbab143800
def w1E:_I:=0x16b533769a163d19a6049f7ccae2e780
def w1F:_I:=0x3f6c8bfd849e2359a9ae190ec814be40
def w1G:_I:=-0x3af7e803455ae1793c058b5cda432281
def w1H:_I:=0x1776450bc741149c48975e0111ea5c0
def w1I:_I:=0x6d69618a15401e3d480cdbd3c2179320
def w1J:_I:=0x25e62f5ab049608b0aac1a07a2c20a4
def w1K:_I:=0xe0f2274148ccd39b7b7b36509628800
def w1L:_I:=0x3084660a412cea2104d37a6bf24b6d7
def w1M:_I:=0x87a3e0e223ce98bed07807d5f09db1a
def w1N:_I:=0xbe12c1d2c9f6feba9ab55c705b61c1
def w1O:_I:=0x5a264890d4d10a849e9a83f002d38f80
def w1P:_I:=0x4a3616c08233dba20a1b27f4885abd5
def w1Q:_I:=0x171211a1058a18f8d43fd1c9ce8d58ac
def w1R:_I:=0x2f5a0d0e8e88b2a447443f151ca69a80
def w1S:_I:=0x2b13da68c808d7557c8c68e296c8bab7
def w1T:_I:=0x7a47818548b0352ccb39358477bcc49
def w1U:_I:=0x446c09bdb4788efa88562daedc744cc0
def w1V:_I:=0x131ed2b25963548bef9dac4bf8489000
def w1W:_I:=0x2fd2707a8d0672cc7a11b7dd340ff400
def w1X:_I:=0x2be6b744d9465686b0e01b097ce84b80
def w1Y:_I:=0x350ce0dd9dde3012e397f2f31beee4c0
def w1Z:_I:=0x12f5cc665f8d305b7ee9b268b775ebff
def w20:_I:=0x32749156c762a7c3222e0d2caaf11500
def w21:_I:=0x654f4bd016fb1026ea159687c762d000
def w22:_I:=-0x3962ed5fdc6e235bc5aedca30b465800
def w23:_I:=-0xe8060e2c799625875ce9efce26d0ad7
def w24:_I:=0xdea24441869b92e61e5177dd991037f
def w25:_I:=0x405f45468cb7e40ed9cf6a249a6bb640
def w26:_I:=0x1569b4ad7d20a2563040ad073a46a280
def w27:_I:=0xc65b252cddec5d64696382c86d7d800
def w28:_I:=0xe58bb57f71b88d6f16bb728c2d19600
def w29:_I:=0x3d62c24ecc53d64a9c6e80c0a0f85fb
def w2a:_I:=0x10db3ee43a8c201ce19cb9eb77920ac0
def w2b:_I:=0x5a35ea24cbb8ea5ddef984fcaa53540
def w2c:_I:=0x16860c07dd1af4ad1ba559bd36660a80
def w2d:_I:=0x92574a5680a6ac89af3d4d3cda8668000
def w2e:_I:=0x4ed0ae498fb361642a89444c852b9000
def w2f:_I:=0x15ceb1e7d53808dfa3d59680dda96f000
def w2g:_I:=0x82dcaba496d8012f7708be54c6bf6fa80
def w2h:_I:=0x48e0ff5f41377311022ff8af5afd74c0
def w2i:_I:=0x18f92c4655efe160db2643351be485800
def w2j:_I:=-0xa509ef5ff9e930fb583c6f24b92a9a2b
def w2k:_I:=0x15e1e04ed10cd2d90e68f8c3f39e50a0
def w2l:_I:=0x10d787a38fa27d27b390362a7d7aa580
def w2m:_I:=0x19f5f1e86987bf620eb0483887cc2f60
def w2n:_I:=0x1cd9f7108753a31851b421ba1b5462e0
def w2o:_I:=0x38b85d92f22fe7d3a36453770d63ae0
def w2p:_I:=0x154523171ad1f6ef5d459f4ca5056140
def w2q:_I:=0x4cad124c1413ae617964210220811d440
def w2r:_I:=0x469bbb9ebe958358eacab588ec3f662c0
def w2s:_I:=0x3901d0386c49aa896eb72ca0d96625300
def w2t:_I:=0x50c32fe3f19a610672cc4e12968a50580
def w2u:_I:=0x49906df9d2acccf75a942718462281800
def w2v:_I:=0x2c60bc65e61c61240564d942ab6eb05c0
def w2w:_I:=-0x19c169e2572aabec2f6bc7ab0d7155fb9
def w2x:_I:=0x437bd89395d70c483ea4f6b1c6a5c00
def w2y:_I:=0x124eebf44c168e717819ac0a8e994b40
def w2z:_I:=0xf7e3c198a026c1ec0baaab09416ab4840
def w2A:_I:=0xb3330560ed8b066b93e5c6c40bbf3c740
def w2B:_I:=0xb8249dc6756e966743d5380ac557f4c0
def w2C:_I:=0x3f86d67e090d97d3ace5f7514d6443e40
def w2D:_I:=0x580c960f6d441c14a94a2f033e45cd680
def w2E:_I:=0x2d844eb35c5ba231d7899699e9491c400
def w2F:_I:=-0x42cc6999c7a345d48d9adb4d6a13e6ac5
def w2G:_I:=0x528eff4e36739830608d4138676cc02c0
def w2H:_I:=0x5e5d64536b235941be77e59ff0fde6d80
def w2I:_I:=0x47fb91ae7db22f3bfe8dd3f0d3e4000
def w2J:_I:=0x1b0edeacac8c947adc9ae728df6a0bc0
def w2K:_I:=0x9aa67afce20cd17ae4e4b557673bd800
def w2L:_I:=0x352c0dea31326899aff59c49e8e527bf
def w2M:_I:=0x414c84115f533d92bbd63fc0cffb2bc0
def w2N:_I:=0x143d27ea4c2dd23b18426e6c3f9a24000
def w2O:_I:=0x7afabbb71b913c487fc2973a36d78f40
def w2P:_I:=0xf770c4c7d014825e3b07888bd85fc000
def w2Q:_I:=0x3b4c7cb73336e544cd02792e99ea695
def w2R:_I:=0xa5c84bbf0f51d7221b3d5ee909a44ae
def w2S:_I:=0xd0ec0fbe3106983fb1e40a53dfd6e62
def w2T:_I:=0xe84fd073689fa91cf5fa1ba5c505b3
def w2U:_I:=0x1354cf5f9c419a2f5c9c96aaece77b000
def w2V:_I:=-0x61895ade856064b989cc9b656ad645d9
def w2W:_I:=0x27b60b021b88a295060a4d0e1acbb867
def w2X:_I:=0x6fccdbf09a2bf786740990f49f801ee
def w2Y:_I:=0x22140821d008bf47c42c8072b91cf09
def w2Z:_I:=0xfe1b59f824365f4eb397dd4535910f9
def w30:_I:=0x38d5960904d45081d1570e8decccb4d3
def w31:_I:=0x60086b3020b63b19acc2be7350cf890
def w32:_I:=-0xd2072012edb4f9cbf3b128bec7cea3d
def w33:_I:=0x3d784ba017a06459ccf9b420d958f42c0
def w34:_I:=0x24144210b51c2905974db0fa48ff86c00
def w35:_I:=0x379e2d3c284c8e29e71091a63153ab6c0
def w36:_I:=0x2b308a9be50482bd98bb7f2a18bc00
def w37:_I:=0x64c698c1165fdbba646028b78f0c00
def w38:_I:=0x55fb7c6f18089f4b05c2ff548865340
def w39:_I:=0x1e20e95d49a5b89b597459d437456400
def w3a:_I:=0xee715292005e3c76bb35ce0dbde3400
def w3b:_I:=0x9f843b8b372c4d812c4afed031cee4740
def w3c:_I:=0x27a04f1f19516e24c160dff257098fe40
def w3d:_I:=0x9666b17caa8310432482bcb1e20514c0
def w3e:_I:=0x434ef74daf69137e81198643516ea2400
def w3f:_I:=0x1026f1b6faf905bd75574719508749a840
def w3g:_I:=0x24bbbeb488a895686452136c0f37c3680
def w3h:_I:=-0x3e94ac108e45d51009b08be24da98aac5
def w3i:_I:=0x16ff5cf66a0cb5f68706e5e1cefdb40
def w3j:_I:=0xf6791d42901b1c84b1fc7cc608aca4
def w3k:_I:=0x8211c76979d73942f42f21a91884050
def w3l:_I:=0x189a7c4b23f66725018179f0d06c6e000
def w3m:_I:=0x341446bf6cd55a7ff3852ee5661af5c0
def w3n:_I:=0x12565a75a1e9d45bd432b38c82c815c0
def w3o:_I:=0xf770c4c7d014825e3b07888bd85fc00
def w3p:_I:=0xb37e041edd0917703ad219bacecd580
def w3q:_I:=0x7170bb25e45fcfa746c8a6ee1ac75c
def w3r:_I:=0x3fa80ef305b50fc9f714d0a9191d9c38
def w3s:_I:=0x3c0e2ac6adcc68874457ab45f303557c
def w3t:_I:=0x7f22fec800ef16af6b1c35e8f646b980
def w3u:_I:=0x707913a0a46669cdbdbd9b284b144000
def w3v:_I:=0xc0ade0abc2e4e427c7d1e6fee25618a8
def w3w:_I:=0x3b231814858bcd3b2cca446f2e179328
def w3x:_I:=0x30e7943ca3eede76082f8033cff0e340
def w3y:_I:=0xd72653c5e51f150069459edbac998a0
def w3z:_I:=0x57de9755807002a8bc3c21377aa7d2000
def w3A:_I:=0x2db12ff942c99afb951507085e803a000
def w3B:_I:=0xb1acf6eaa05bf5084af2ee6b643577e0
def w3C:_I:=0x9bcb481ee554a3f8dcd1e5f4b1492bb0
def w3D:_I:=0x1a0dc36d3da2b34f2877355e54b327940
def w3E:_I:=0x1516b3ae1ed333d693938d178e13cc000
def w3F:_I:=0x23d9b3ab3cdc2ee5aceb1de7759f68060
def w3G:_I:=0x17d68fc5802cd440e4154a1bae2d42c80
def w3H:_I:=0x6666b39b1e972e44c0e81f666d5cc9d0
def w3I:_I:=0x1e4c36bb42fa787c26ca963beadabd1c0
def w3J:_I:=0x124fdffd7d0381e08cba5909990e77600
def w3K:_I:=0x42c7e3a7619cced228a8941fec9406000
def w3L:_I:=0x1192eb1119b0008825a5a03e4bbb2a000
def w3M:_I:=0xcdbb68b8956d1ea4c891c0f242a898e0
def w3N:_I:=0x62dfe32a64ac16378df7daa338aa060
def w3O:_I:=0x556130d682c4a900cbfbf00f21bc7140
def w3P:_I:=0x135708f4c4b4718e8516ac19ff9f2f20
def w3Q:_I:=-0x25d921ba22327e7cb3e6b09661278481
def w3R:_I:=0xcbc387bccffd3f5a249be026acdd5ce0
def w3S:_I:=0x5aba7cf8ce9b712deee12956802154e0
def w3T:_I:=0xe9f1997718831982fb4cf0ceb0a5000
def w3U:_I:=0x128edb8efc67f02d77a090a416a0c800
def w3V:_I:=0x1aee91522bf63c89d8efa17465f83b20
def w3W:_I:=0x12d536ce526313b1049e6beb88c9b460
def w3X:_I:=0xd666cd6a396339b031b16fc4cf1e9a000
def w3Y:_I:=0x2b8122a856cc2709616bdcf6a7472085
def w3Z:_I:=0x356d263cc25b60ec6b23a8867b9ef540
def w40:_I:=0xfd106c2971e66e0eeaea9d1aa8ed9000
def w41:_I:=0x7bcde9569e42bee9a9a1e8c3099a1000
def w42:_I:=0x4398ce07a1e2cfed26dc22b0d83eba80
def w43:_I:=0x7fc02c792c9f72e8058f196297c1d00
def w44:_I:=0x522a45c9420713561e419259d9577280
def w45:_I:=0x2cd1689656dd0e0bdeaf69738a77f080
def w46:_I:=0xfc3560eb657137a6ee840dc1aa25000
def w47:_I:=0x9d3a72467db2527468ef53ef07434c0
def w48:_I:=0x1320f9ca9ecf611e973a498bae6cc800
def w49:_I:=0xce0e5cb8c1ddcee5fccee46dbd51480
def w4a:_I:=0x57e2628c6f5dd7cf6c6dc8e4b6a9c2b
def w4b:_I:=0xee68f85aa855220cf6e6e793de99780
def w4c:_I:=-0x21b67dc875184039c33973d6ef241580
def w4d:_I:=0x184e86a70fcec92d4953f1281686d680
def w4e:_I:=0x711a2165684b83ea7f6e4367df98e15
def w4f:_I:=0x343d199cb21bd72f2c3e26604ffbf3ac
def w4g:_I:=0xeb02879049e1a30553958ad5b5bf940
def w4h:_I:=-0x57a8de2d8742ee6a73ca7e243ea3cb00
def w4i:_I:=0x81c2167e6647e107d8f6b85fd262f004
def w4j:_I:=0x48b75ccc88682036b3b1f406db57a80
def w4k:_I:=-0x1320f9ca9ecf611e973a498bae6cc800
def w4l:_I:=0x7618bb024638557e6da0afb71ba21000
def w4m:_I:=0x7df83ef15bf7d2a8fd7832e572cf000
def w4n:_I:=0x1f736a10f80d95469db9af36a27e6780
def w4o:_I:=0x21d637667c65e57912e21da365a9194b
def w4p:_I:=0x25bc4f5d4f22eefd3ca47ba94aac719
def w4q:_I:=0x84f34fd61f32bdf9fcd6ef4ca5b74ca
def w4r:_I:=0x93d5b3322b4e54583f709d3af1bdcf
def w4s:_I:=0xaf361ddc45affe6fa2637c835e86ac80
def w4t:_I:=0xdef2521f9574864fcfa7909ea6a97cc0
def w4u:_I:=0x50fb03e44d6875237e5f8e6eee60800
def w4v:_I:=0x2cbfd72e4975a60e0add2b7a97186c040
def w4w:_I:=0x6f92e88f9419afc268e212b92e2c6c44d
def w4x:_I:=0xa04772b6471222c5416af99372dcdfc0
def w4y:_I:=0x2c1b5011c31c506e08568389a333611c0
def w4z:_I:=0x828367f90464751c244396e3f5d5618f
def w4A:_I:=0x2f731447c55b34a2cc0bfd74ffac8b000
def w4B:_I:=0x547a595701a5f9b39b59506a0b49b9c0
def w4C:_I:=0x918d321ec386be630e7a6f43d6e2485
def w4D:_I:=0x196eba2a66b6bca3c71681781d1d914e
def w4E:_I:=0x200cf0f5e7856015686187670c8554c2
def w4F:_I:=0x64db2501cdb7136076d61de7310902c0
def w4G:_I:=0x23a3845785de4fc2fd0201551122543
def w4H:_I:=0x8743c90509172d947a23aa0d8d1b54b80
def w4I:_I:=0x15ec19007bd738106c2e82717482fb889
def w4J:_I:=0x43869c0cf0f34b2584b408f0555ad800
def w4K:_I:=0x13120c9e0023dd00b6776e7c8b5768a0
def w4L:_I:=0x21c34e067879a592c25a04782aad6c00
def w4M:_I:=-0x53b695c5d837ad42f28e145a4e1514db
def w4N:_I:=0xa1f607c89ad0ea46fcbf1cdddcc1000
def w4O:_I:=0x6539c4dd60c2926c5df7720aa9f8a000
def w4P:_I:=0x1ba1bddd9b6b70de1ddce0557993e344
def w4Q:_I:=0x21469892bfe7808197dd03c3598edaa4
def w4R:_I:=0xf778bd3d473b5881ed120ebdb0488e4
def w4S:_I:=0xf58b093b314f592a71ba030283e17ec
def w4T:_I:=0x9411f55090fd7e68b8c7a0fb629a8e
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[rCw,r4w,rCx],[1,1,1]⟩]
theorem Qg:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[rdl,r6z],[1,-1]⟩,⟨[rdm,r6z],[1,-1]⟩,⟨[r6z,r9p],[1,-1]⟩,⟨[r6z,raT],[1,-1]⟩,⟨[r6z,raU],[1,-1]⟩,⟨[r6z,rdn],[1,-1]⟩,⟨[r6z,r7x],[1,1]⟩,⟨[rdl,r9p],[1,-1]⟩,⟨[rdm,r9p],[1,-1]⟩,⟨[r9p,raT],[1,-1]⟩,⟨[r9p,raU],[1,-1]⟩,⟨[r9p,rdn],[1,-1]⟩,⟨[r9p,r7x],[1,1]⟩,⟨[rdl,raT],[1,-1]⟩,⟨[rdm,raT],[1,-1]⟩,⟨[raT,raU],[1,-1]⟩,⟨[raT,rdn],[1,-1]⟩,⟨[raT,r7x],[1,1]⟩,⟨[rdl,raU],[1,-1]⟩,⟨[rdm,raU],[1,-1]⟩,⟨[raU,rdn],[1,-1]⟩,⟨[raU,r7x],[1,1]⟩,⟨[rdl,r7x],[1,1]⟩,⟨[rdm,r7x],[1,1]⟩,⟨[rdn,r7x],[1,1]⟩,⟨[rdl,rbW],[1,1]⟩,⟨[rdm,rbW],[1,1]⟩,⟨[r6z,rbW],[1,1]⟩,⟨[r9p,rbW],[1,1]⟩]
theorem Q5:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C4:_L:=[⟨[rgh,rqU,rch,rqV,r3B,rqW,rco],[12,10,2,1,-6,-6,10]⟩,⟨[r44,r0w,r54,rhG,r9q,rjt,rhH],[-6,-6,10,2,12,10,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qe:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r1o,ra,rlI,r3B,rdK,rlJ,ra4,rlK],[22,2,2,-62,17,1,62,-4]⟩,⟨[r2,rju,r3B,rdK,rr,rjv,ra4,rjw],[2,2,-62,17,22,1,62,-4]⟩]
theorem Qb:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[rro,r1r,rrp,rrq,r3,r2O,rrr,rrs,rrt],[1,1,1,4,2,51,43,2,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy],[2,-6,14,6,10,2,6,12,1]⟩]
theorem Qc:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD],[6,-6,14,16,6,2,2,12,6,1]⟩,⟨[r2m,r7,r2,rap,r8Q,ro8,r7q,rbU,r27,ro9],[2,2,14,6,-6,10,10,12,6,1]⟩]
theorem Qf:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r1R,r0F,r2,r6,r7,r1,rl,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w0D,w0E,wr,w0j,w6,wd,we,wl,w0,w2,w3,w4,w5,wa]⟩,⟨[r1R,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w0D,w2a,wr,w2b,w6,wd,w0E,wl,wa,w2c,w2,w3,w4,w5,wk]⟩,⟨[r1R,r0F,r2,r6,r7,r1,rl,rc,r5,ry,ro,rh,rF,r0N,r0],[1,w0D,w0E,wr,w0j,w6,wd,we,wl,w0,w2,w3,w4,w5,wa]⟩,⟨[r1R,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,rN,ro,rh,rF,r0N],[1,w0D,w2a,wr,w2b,w6,wd,w0E,wl,wa,w2c,wk,w2,w3,w4,w5]⟩,⟨[r1R,r0J,r0n,r2,r1,rl,rk,r0b,r5,rb,rs,rS,r1T,ri,r3E,r0,r6X],[1,w1w,we,w0F,w6,wd,w04,w0k,wl,w0,w2,w3,w4,w1x,w5,wk,w1y]⟩,⟨[r1R,r0J,r0n,r2,r1,rl,rk,r0b,r5,rb,rs,r06,r1T,ri,r0N,r0,r6X],[1,w1w,we,w0F,w6,wd,w04,w0k,wl,w0,w2,w3,w4,w1x,w5,wk,w1y]⟩,⟨[r1R,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rs,r06,r1T,r0J,rrD,r0,r9r],[1,w04,we,w6,wd,w0F,w0k,wl,w1x,w0,w2,w3,w4,w1w,w5,wk,w1y]⟩]
theorem Q9:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r1R,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,r06,rQ,r21,rB,r0,rt],[1,w2d,w2e,w2f,w2g,w6,w2h,w2i,wl,we,w0,w2,w3,w4,w04,w5,wa,w2j]⟩,⟨[r1R,r2x,rc,r7,r6,r1,rl,ru,r0S,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[1,wg,w2k,w2l,w2m,w6,wd,w2n,w2o,w0,w2p,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r1x,r6,re,r1,rl,ru,r3,r4,r9,rs,r06,rQ,rn,rB,r0,rt],[1,wg,w0G,wn,w6,wd,w0H,w0I,we,w0,w2,w3,w4,wi,w5,wa,wh]⟩,⟨[r1R,rn,re,r7,r1,rl,rc,r6,r1a,r4,rs,r06,rQ,r3,rB,r0,rt],[1,wi,wn,wL,w6,wd,w0,wv,wg,w0,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,r3u,re,r7,rc,r6,r1,rl,r3,r0S,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wg,wn,w0J,wH,w0l,w6,wd,w0m,wM,w0K,wM,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r1k,r7,rc,rn,r1,rl,r3,r6,r4,rs,r06,rQ,re,rB,r0,rt],[3,wt,w0L,w1,w0,wc,wj,ww,wP,w1,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r1y,r7,rc,rn,r1,rl,r3,r6,r4,rs,r06,rQ,re,rB,r0,rt],[3,wI,w0M,w1,wi,wc,wj,wm,wQ,w1,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r00,r8,r4,r1,rl,rc,r6,rg,r21,r7,rs,r06,rQ,rK,rB,r0,rt],[43,wz,w2q,wx,wA,wB,w2r,w2s,w2t,w0n,w2u,wC,wD,wE,w2v,wF,wG,w2w]⟩,⟨[r1R,r1x,ru,rn,r9,r1,rl,re,r6,r4,rs,r06,rQ,r3,rB,r0,rt],[1,wg,w0H,wi,w0,w6,wd,wn,w0G,we,w2,w3,w4,w0I,w5,wa,wh]⟩,⟨[r1R,rn,r1a,re,r3,r1,rl,r6,r7,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[1,wi,wg,wn,wi,w6,wd,wv,w0N,we,w0,w2,w3,w4,w0,w5,wa,wh]⟩,⟨[r1R,r3u,r3,r00,r8,r1,rl,r6,r7,r4,r9,rs,r06,rQ,re,rB,r0,rt],[1,wt,w2x,wt,wk,w6,wd,wv,w2y,we,w0,w2,w3,w4,w0O,w5,wa,wh]⟩,⟨[r1R,r1k,r3,r7,r8,r1,rl,r6,rn,r4,r9,rs,r06,rQ,re,rB,r0,rt],[3,wt,we,w0P,w1,wc,wj,wP,w0,wm,w1,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r1y,r3,rn,r8,r1,rl,r6,r7,r4,r9,rs,r06,rQ,re,rB,r0,rt],[3,wI,w1,wi,w1,wc,wj,wQ,w0Q,wm,w1,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r00,r2N,rk,r21,r1,rl,re,r0S,r4,r9,rs,r06,rQ,r6,rB,r0,rt],[79,w0R,w2z,w2A,w2B,w0S,w0T,w2C,w2D,w0U,w0V,w0W,w0X,w0Y,w2E,w0Z,w10,w2F]⟩,⟨[r1R,r2y,re,rk,r7,r1,rl,r6,r0S,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[1,wg,w1z,wH,w1A,w6,wd,w0l,wM,we,w0,w2,w3,w4,wH,w5,wa,wh]⟩,⟨[r1R,r02,r6,rx,rK,r1,rl,rc,rr,r21,r4,rs,r06,rQ,r8,rB,r0,rt],[43,wz,w08,w2G,w09,wA,wB,wx,w2H,w0a,wx,wC,wD,wE,w0b,wF,wG,w0c]⟩,⟨[r1R,r1x,r3,r7,rn,r1,rl,r4,r6,r9,rs,r06,rQ,re,rB,r0,rt],[1,wg,wJ,wR,wi,w6,wd,we,wS,w0,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r02,rK,r21,r6,r7,r1,rl,rc,r4,rg,rs,r06,rQ,r8,rB,r0,rt],[43,wz,w09,w0a,w08,w11,wA,wB,w12,wx,w13,wC,wD,wE,w0b,wF,wG,w0c]⟩,⟨[r1R,r6,re,rn,r3,r1,rl,rc,r1a,r4,r7,rs,r06,rQ,rB,r0,rt],[1,wv,wn,wi,wk,w6,wd,w0,wg,w0,wL,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r02,r1p,r7,ru,r1,rl,r6,re,r8,r4,r9,rs,r06,rQ,rB,r0,rt],[11,w05,w2I,w2J,w2K,w2L,w2M,w2N,w2O,w14,w2P,w14,w2Q,w2R,w2S,w2T,w2U,w2V]⟩,⟨[r1R,r02,r6,r7,r8,r1,rl,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,wz,w08,w11,w0b,wA,wB,w12,w0a,wx,w13,wC,wD,wE,w09,wF,wG,w0c]⟩,⟨[r1R,r1k,ru,r7,re,r1,rl,r6,rn,r8,r4,r9,rs,r06,rQ,rB,r0,rt],[3,wt,we,wT,wp,wc,wj,wU,w0,w1,wm,w1,w7,wb,w8,w9,wf,wq]⟩,⟨[r1R,r02,r6,r4,rg,r1,rl,r7,r21,rc,r8,rs,r06,rQ,rK,rB,r0,rt],[43,wz,w08,wx,w13,wA,wB,w11,w0a,w12,w0b,wC,wD,wE,w09,wF,wG,w0c]⟩,⟨[r1R,r1y,ru,re,r1,rl,r6,rn,r8,r4,r9,rs,r06,rQ,r7,rB,r0,rt],[3,wI,w1,wp,wc,wj,wU,wi,w1,wm,w1,w7,wb,w8,wT,w9,wf,wq]⟩,⟨[r1R,r02,rk,r0S,r21,r1,rl,rr,r2N,r6,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wg,w2W,w2X,w2Y,w6,wd,w2Z,w30,w31,we,w0,w2,w3,w4,w5,wa,w32]⟩,⟨[r1R,r09,r6,rK,rr,r1,rl,r4,rx,r21,rc,rs,r06,rQ,r8,rB,r0,rt],[43,wz,w0o,w0p,w15,wA,wB,wx,w33,w0q,wx,wC,wD,wE,w0r,wF,wG,w0s]⟩,⟨[r1R,r1x,r9,rn,r1,rl,r4,r6,r7,r3,rs,r06,rQ,re,rB,r0,rt],[1,wg,w0,wi,w6,wd,we,wS,wR,wJ,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r09,r6,r8,rx,r1,rl,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,wz,w0o,w0r,w34,wA,wB,w35,w0q,wx,w15,wC,wD,wE,w0p,wF,wG,w0s]⟩,⟨[r1R,r1a,rn,r3,r1,rl,rc,re,r4,r7,rs,r06,rQ,r6,rB,r0,rt],[1,wg,wi,wk,w6,wd,w0,wn,w0,wL,w2,w3,w4,wv,w5,wa,wh]⟩,⟨[r1R,r09,r1p,r7,r1,rl,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[1,w36,w37,w38,w6,wd,w39,wn,w0,we,w0,w2,w3,w4,w3a,w5,wa,wh]⟩,⟨[r1R,r09,r6,r7,r8,r1,rl,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,wz,w0o,0x482884216a38520b2e9b61f491ff0d800,w0r,wA,wB,0x5bb26f4cdd68b72f7e5e42a07a53322c0,w0q,wx,0x7af097402f40c8b399f36841b2b1e8580,wC,wD,wE,w0p,wF,wG,w0s]⟩,⟨[r1R,rn,r1k,r7,r1,rl,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[3,w0,wt,wT,wc,wj,wU,wp,w1,wm,w1,w7,wb,w8,we,w9,wf,wq]⟩]
theorem Q0:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r1R,rn,r1y,r7,r1,rl,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[3,wi,wI,wT,wc,wj,wU,wp,w1,wm,w1,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,r09,rk,re,r21,r1,rl,r6,r2N,r0S,r4,r9,rs,r06,rQ,rB,r0,rt],[79,w0R,w3b,w3c,w3d,w0S,w0T,w3e,w3f,w3g,w0U,w0V,w0W,w0X,w0Y,w0Z,w10,w3h]⟩,⟨[r1R,r0t,rn,rk,rc,r4,r1,rl,r1H,r3,rs,r06,rQ,r2,rB,r0,rt],[3,wl,w1B,w1C,w1,w1,wc,wj,w1D,w1E,w7,wb,w8,w1F,w9,wf,w1G]⟩,⟨[r1R,r7K,rg,r6,r1,rl,rc,rn,re,r4,r8,rs,r06,rQ,r7,rB,r0,rt],[1,wg,w0,w0d,w6,wd,wk,wk,w1H,w0,wi,w2,w3,w4,w3i,w5,wa,wh]⟩,⟨[r1R,r1k,re,r1,rl,r3,r6,r7,rc,r4,rs,r06,rQ,rn,rB,r0,rt],[3,wt,wp,wc,wj,ww,wP,w0L,w1,w1,w7,wb,w8,w0,w9,wf,wq]⟩,⟨[r1R,r1y,r4,rc,rn,re,r1,rl,r3,r6,rs,r06,rQ,r7,rB,r0,rt],[3,wI,w1,w1,wi,wp,wc,wj,wm,wQ,w7,wb,w8,w0M,w9,wf,wq]⟩,⟨[r1R,r00,r8,r3,r6,r1,rl,rc,r1v,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[5,w16,0x46e674f7aebbe1c88c3d6854d0bc9980,0x8e48556670e0dd458fcaaa1622c6e028,0xee9c5260dceafb7f9bd75d92c7448e80,wV,wW,ww,w17,ww,0xd532c5a9ce4a14b67750355aaf08bee0,wX,wY,wZ,w18,w00,w01,w02]⟩,⟨[r1R,r00,r1K,r3,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[5,w16,w17,0x1abf8faf3d5427e75c5c4f994eb5f348,w1I,wV,wW,ww,w19,ww,w1a,wX,wY,wZ,w18,w00,w01,w02]⟩,⟨[r1R,r00,r1p,r3,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[5,0x1d95a938e58dabbd33f8dcaa23e3b5c,w3j,0x15ef321cf083a058c4e26129708a9414,0x5a27eb40e1fe0002ea252214496a1650,wV,wW,ww,w19,ww,w1a,wX,wY,wZ,0x1a966bdce18674ab3497071fce46b990,w00,w01,w02]⟩,⟨[r1R,r1w,r8,r3,r6,r1,rl,rc,r00,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[5,0x4bd67f282c571c779939ff01db48d0,0x6a7300928384b7209c1097ddaf86bb00,0x170b9679c729e7038560faa5b780e520,0x9ba9b74cec6bb45ccc3feea8bf6ceb00,wV,wW,ww,0x108ccb5dfdeeb2d8a5a2e4d5d233320,ww,0x55d07c1453cfc2e593f0cb0590b47180,wX,wY,wZ,0x2ae1812e830d2bc8e6827ce934635e40,w00,w01,w02]⟩,⟨[r1R,r1t,r3,r00,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[35,w3j,0xb19c32a613ac0836579250516aa2e890,w3k,0x2d75ebe342e3c97383c8a8f4b5d4a0c40,0xa92f15006dfd7b5d5e6a9430fc4d7e77,0xcfc4ea08baf1955e8435567cc44db9c0,w3l,0x46b1d50a46f31921afd8b3e123fe63ec0,w3l,0x2aba5ffa23b2d9b69db2cfc10fcc6be00,0xbcad8cd28baeaaf22f366a4e755e37d,0x20f7d4e1a1978c3c99c7d73ce35f379e,0x298c08f2e9bfdb5e1f032ac7f3c947f2,0x11a6442782af7c7d245a7d29bff528300,0x2e32c7ffad887a5b93d331226b8b50b,0x3d8236bbd9e801dc83c3b0da090f13000,-0x13657f29579d59d942ad0d72b6b3569e1]⟩,⟨[r1R,r1x,r6,rk,r1,rl,r3,r7,r4,r9,rs,r06,rQ,rn,rB,r0,rt],[1,wg,wS,wn,w6,wd,w3m,wR,we,w0,w2,w3,w4,wi,w5,wa,wh]⟩,⟨[r1R,rn,r1a,r6,rk,r1,rl,r3,r8,r7,r4,rs,r06,rQ,r9,rB,r0,rt],[1,wi,wg,wv,wn,w6,wd,w3n,w0,w0N,we,w2,w3,w4,w0,w5,wa,wh]⟩,⟨[r1R,r3u,r6,r3,r00,r1,rl,r7,re,rc,r4,rs,r06,rQ,r8,rB,r0,rt],[1,wt,wv,w3o,wt,w6,wd,w0J,w0O,w0,w0,w2,w3,w4,wi,w5,wa,wh]⟩,⟨[r1R,r1k,r6,r3,re,r1,rl,r9,rn,r7,r4,rs,r06,rQ,r8,rB,r0,rt],[3,wt,wP,we,wp,wc,wj,w1,w0,w0P,wm,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,r1y,r3,rn,r6,r1,rl,r9,re,r7,r4,rs,r06,rQ,r8,rB,r0,rt],[3,wI,w1,wi,wQ,wc,wj,w1,wp,w0Q,wm,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,r00,r2N,r7,r6,r1,rl,r2,r4,rg,rj,rs,r06,rQ,rc,rB,r0,rt],[1,wg,wk,w3p,w0d,w6,wd,w0n,w0,we,wM,w2,w3,w4,we,w5,wa,wh]⟩,⟨[r1R,r02,ru,r9,r3,r1,rl,r1v,r8,r4,r6,rs,r06,rQ,rK,rB,r0,rt],[5,w3q,w3r,ww,w3s,wV,wW,w1J,w3t,w3u,w3v,wX,wY,wZ,w3w,w00,w01,w02]⟩,⟨[r1R,r1x,rn,r7,r3,r1,rl,re,r6,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wg,wi,wR,wJ,w6,wd,wn,wS,we,w0,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,rK,r1K,r8,r7B,r6,r1,rl,rc,r4,r7,rs,r06,rQ,r3,rB,r0,rt],[5,w18,w17,w1I,w16,w19,wV,wW,ww,ww,w1a,wX,wY,wZ,w3x,w00,w01,w02]⟩,⟨[r1R,re,r1a,rn,r6,r1,rl,rc,r4,r7,rs,r06,rQ,r3,rB,r0,rt],[1,wn,wg,wi,wv,w6,wd,w0,w0,wL,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,r02,r1w,r3,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[125,w3y,0x9798bd6ac125822c2ab0681e8b08290,0x376719706cc5328b62826bcd810d649a0,0xb5d7af8d0b8f25ce0f22a3d2d75283100,0x25c3a6f93d1f701bb2ca135d38514c3a9,0x2e608686852835e9ab399ebbd98834e40,w3z,0xf0a32ea181bafddf2542712642422f600,w3z,0x80e9c252639a08a3036555b5e069f1b80,0x2a1d98939176fd03c5f793285ec507e3,0x75be416ef7f8abb3dc12dc2299c1c6a2,0x9461d6d142d1c650259d98ca1d85b7ce,0x5aebd7c685c792e7079151e96ba941880,0xa4fe81236bc2d99034848ae8a4a8695,0xdbac7a55c11806a5d696530ab2a38d000,-0x4545eab838e8d32c806a0b751ec9a30ff]⟩,⟨[r1R,r02,r1t,r4,r7,r1,rl,r3,r6,rc,r8,rs,r06,rQ,rK,rB,r0,rt],[65,w3k,w1J,w3A,0x4f5a1ff51db9dd77b72781d441e95aa00,0x13a32dddc39fb52d1f87cca11d48feadd,0x181db697ded77831d3eac32e7b5b4eb40,0x20f4635e23d7873e1678e1f1c6fd25c10,0x834a4280cce80a19fd6de058f9b3de240,w3A,0x5d230b6e433d71f54bf33d2c122f26540,0x15e66e0f4ba44620ae9f757b647aef9f,0x3d39f910be6296b9afe0d8decad5674a,0x4d28a2e7b21b29aecbe14f73570817e6,0x2e9185b7219eb8faa5f99e960917932a0,0x55cc05b642469a17c963a4647e95039,0x723af7ef26f80374f4b49194ec4091000,-0x2405a303a2b6824a5741621e2ebac56eb]⟩,⟨[r1R,r09,ru,r9,r3,r1,rl,r1v,r8,r4,r6,rs,r06,rQ,rK,rB,r0,rt],[15,w1b,w3B,w0e,w3C,w1c,w1d,w0t,w3D,w3E,w3F,w1e,w1f,w1g,w1h,w1i,w1j,w1k]⟩,⟨[r1R,r09,r1K,r8,r3,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[15,w1b,w0t,w3G,w3H,w1c,w1d,w0e,w3I,w0e,w3J,w1e,w1f,w1g,w1h,w1i,w1j,w1k]⟩,⟨[r1R,r1a,rn,r3,r1,rl,rc,r6,r4,r7,rs,r06,rQ,re,rB,r0,rt],[1,wg,wi,wk,w6,wd,w0,wv,w0,wL,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r09,r1w,r3,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[95,w3y,w0t,0x251041d9af4b9f1f1f709bba13130f620,0x96f98e8d811beaf04f318004a473fc480,0x1cb36a6b805f92a46928efff2acd25743,0x233f1e8f31ffd70dbf9230f52a71c1cc0,w3K,0xb78e89c800e94035459b3187aee557280,w3K,0x6351939173d96b7ec5cc7d5532fe46f80,0x200203516e8da1923a4b8451e19ffbc1,0x597c1d3fdb2da136c5f9da80b24b96f6,0x70c53cdc7a7677ff78bf741eba46e7da,0x4b7cc746c08df5782798c0025239fe240,0x7d65436cd704b9d3fef417a6919eb67,0xa6f3b9227408050d65a5724fcf720f000,-0x34a5c6ddedcfaabb6bd5b6c9a6c2343f5]⟩,⟨[r1R,r09,r1t,r3,r8,r1,rl,rc,r6,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[25,0x4108e3b4bceb9ca17a1790d48c42028,0xd53704bb652c494d572f87500d3352,0xb0389a2214491f05efc81bdb769d5128,0x27baef9e804ab716d178d0d8ccf619f80,0x78d87cb729fe338bd5b9d790b4375a55,0x946814e1aa1a461ef0b862591e80a940,w3L,0x327f05e2c4f6c8ceeb51a50e876c90840,w3L,0x1e851ffbd05b2dcb95369465546d71a00,0x86c51b71d17cc33f464b70812f434c7,0x178c737c97fe88bd926a2c06eb8d27ba,0x1dad2af6a6f6c1433ab91e8ed2b457f6,0x13dd77cf40255b8b68bc686c667b0cfc0,0x20ffb36d7bf3c51cd74db561ba88151,0x2bef4baac03801545e1e109bbd53e9000,-0xddac88b3e94f708e67b9be4395b87033]⟩,⟨[r1R,r14,ru,r3,r12,rk,r1,rl,rb,rc,r5,r6,rg,rs,r06,rQ,rB,rt],[3,wH,w3M,w3N,w1K,w3O,wc,wj,wf,wJ,wg,w3P,wJ,w7,wb,w8,w9,w3Q]⟩,⟨[r1R,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,r06,rQ,r21,r0N,r0,rt],[1,w2d,w2e,w2f,w2g,w6,w2h,w2i,wl,we,w0,w2,w3,w4,w04,w5,wa,w2j]⟩,⟨[r1R,rc,r7,r6,r1,rl,ru,r0S,r4,rg,r2x,rs,r06,rQ,rK,r0N,r0,rt],[1,w2k,w2l,w2m,w6,wd,w2n,w2o,w0,w2p,wg,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r6,re,r1,rl,ru,r3,r4,r9,r1x,rs,r06,rQ,rn,r0N,r0,rt],[1,w0G,wn,w6,wd,w0H,w0I,we,w0,wg,w2,w3,w4,wi,w5,wa,wh]⟩]
theorem Q2:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r1R,re,r7,r1,rl,rc,r6,r1a,r4,rn,rs,r06,rQ,r3,r0N,r0,rt],[1,wn,wL,w6,wd,w0,wv,wg,w0,wi,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,re,r7,rc,r6,r1,rl,r3,r0S,r4,r9,r3u,rs,r06,rQ,r0N,r0,rt],[1,wn,w0J,wH,w0l,w6,wd,w0m,wM,w0K,wM,wg,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r7,rc,rn,r1,rl,r3,r6,r4,r1k,rs,r06,rQ,re,r0N,r0,rt],[3,w0L,w1,w0,wc,wj,ww,wP,w1,wt,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r7,rc,rn,r1,rl,r3,r6,r4,r1y,rs,r06,rQ,re,r0N,r0,rt],[3,w0M,w1,wi,wc,wj,wm,wQ,w1,wI,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r8,r4,r1,rl,rc,r6,rg,r21,r7,r00,rs,r06,rQ,rK,r0N,r0,rt],[43,w2q,wx,wA,wB,w2r,w2s,w2t,w0n,w2u,wz,wC,wD,wE,w2v,wF,wG,w2w]⟩,⟨[r1R,ru,rn,r9,r1,rl,re,r6,r4,r1x,rs,r06,rQ,r3,r0N,r0,rt],[1,w0H,wi,w0,w6,wd,wn,w0G,we,wg,w2,w3,w4,w0I,w5,wa,wh]⟩,⟨[r1R,r1a,re,r3,r1,rl,r6,r7,r4,r9,rn,rs,r06,rQ,r8,r0N,r0,rt],[1,wg,wn,wi,w6,wd,wv,w0N,we,w0,wi,w2,w3,w4,w0,w5,wa,wh]⟩,⟨[r1R,r3,r00,r8,r1,rl,r6,r7,r4,r9,r3u,rs,r06,rQ,re,r0N,r0,rt],[1,w2x,wt,wk,w6,wd,wv,w2y,we,w0,wt,w2,w3,w4,w0O,w5,wa,wh]⟩,⟨[r1R,r3,r7,r8,r1,rl,r6,rn,r4,r9,r1k,rs,r06,rQ,re,r0N,r0,rt],[3,we,w0P,w1,wc,wj,wP,w0,wm,w1,wt,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r3,rn,r8,r1,rl,r6,r7,r4,r9,r1y,rs,r06,rQ,re,r0N,r0,rt],[3,w1,wi,w1,wc,wj,wQ,w0Q,wm,w1,wI,w7,wb,w8,wp,w9,wf,wq]⟩,⟨[r1R,r2N,rk,r21,r1,rl,re,r0S,r4,r9,r00,rs,r06,rQ,r6,r0N,r0,rt],[79,w2z,w2A,w2B,w0S,w0T,w2C,w2D,w0U,w0V,w0R,w0W,w0X,w0Y,w2E,w0Z,w10,w2F]⟩,⟨[r1R,re,rk,r7,r1,rl,r6,r0S,r4,r9,r2y,rs,r06,rQ,r8,r0N,r0,rt],[1,w1z,wH,w1A,w6,wd,w0l,wM,we,w0,wg,w2,w3,w4,wH,w5,wa,wh]⟩,⟨[r1R,r6,rx,rK,r1,rl,rc,rr,r21,r4,r02,rs,r06,rQ,r8,r0N,r0,rt],[43,w08,w2G,w09,wA,wB,wx,w2H,w0a,wx,wz,wC,wD,wE,w0b,wF,wG,w0c]⟩,⟨[r1R,r1x,r3,r7,rn,r1,rl,r4,r6,r9,rs,r06,rQ,re,r0N,r0,rt],[1,wg,wJ,wR,wi,w6,wd,we,wS,w0,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,rK,r21,r6,r7,r1,rl,rc,r4,rg,r02,rs,r06,rQ,r8,r0N,r0,rt],[43,w09,w0a,w08,w11,wA,wB,w12,wx,w13,wz,wC,wD,wE,w0b,wF,wG,w0c]⟩,⟨[r1R,r6,re,rn,r3,r1,rl,rc,r1a,r4,r7,rs,r06,rQ,r0N,r0,rt],[1,wv,wn,wi,wk,w6,wd,w0,wg,w0,wL,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r1p,r7,ru,r1,rl,r6,re,r8,r4,r9,r02,rs,r06,rQ,r0N,r0,rt],[11,w2I,w2J,w2K,w2L,w2M,w2N,w2O,w14,w2P,w14,w05,w2Q,w2R,w2S,w2T,w2U,w2V]⟩,⟨[r1R,r1w,r7,ru,r1,rl,r6,re,r8,r4,r9,rn,rs,r06,rQ,r0N,r0,rt],[3,wt,wT,we,wc,wj,wU,wp,w1,wm,w1,w0,w7,wb,w8,w9,wf,wq]⟩,⟨[r1R,r1t,r4,r7,r1,rl,re,r8,r6,ru,rn,rs,r06,rQ,r9,r0N,r0,rt],[3,wI,wm,wT,wc,wj,wp,w1,wU,w1,wi,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,rk,r0S,r21,r1,rl,rr,r2N,r6,r4,r9,r02,rs,r06,rQ,r0N,r0,rt],[1,w2W,w2X,w2Y,w6,wd,w2Z,w30,w31,we,w0,wg,w2,w3,w4,w5,wa,w32]⟩,⟨[r1R,r6,rK,rr,r1,rl,r4,rx,r21,rc,r09,rs,r06,rQ,r8,r0N,r0,rt],[43,w0o,w0p,w15,wA,wB,wx,w33,w0q,wx,wz,wC,wD,wE,w0r,wF,wG,w0s]⟩,⟨[r1R,r1x,r9,rn,r1,rl,r4,r6,r7,r3,rs,r06,rQ,re,r0N,r0,rt],[1,wg,w0,wi,w6,wd,we,wS,wR,wJ,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,r6,r8,rx,r1,rl,rc,r21,r4,rg,r09,rs,r06,rQ,rK,r0N,r0,rt],[43,w0o,w0r,w34,wA,wB,w35,w0q,wx,w15,wz,wC,wD,wE,w0p,wF,wG,w0s]⟩,⟨[r1R,rn,r3,r1,rl,rc,re,r4,r7,r1a,rs,r06,rQ,r6,r0N,r0,rt],[1,wi,wk,w6,wd,w0,wn,w0,wL,wg,w2,w3,w4,wv,w5,wa,wh]⟩,⟨[r1R,r1p,r7,r1,rl,r6,re,r8,r4,r9,r09,rs,r06,rQ,ru,r0N,r0,rt],[1,w37,w38,w6,wd,w39,wn,w0,we,w0,w36,w2,w3,w4,w3a,w5,wa,wh]⟩,⟨[r1R,r1w,r7,r1,rl,r6,re,r8,r4,r9,rn,rs,r06,rQ,ru,r0N,r0,rt],[3,wt,wT,wc,wj,wU,wp,w1,wm,w1,w0,w7,wb,w8,we,w9,wf,wq]⟩,⟨[r1R,r1t,r7,r1,rl,r6,re,r8,r4,r9,rn,rs,r06,rQ,ru,r0N,r0,rt],[3,wI,wT,wc,wj,wU,wp,w1,wm,w1,wi,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,rk,re,r21,r1,rl,r6,r2N,r0S,r4,r9,r09,rs,r06,rQ,r0N,r0,rt],[79,w3b,w3c,w3d,w0S,w0T,w3e,w3f,w3g,w0U,w0V,w0R,w0W,w0X,w0Y,w0Z,w10,w3h]⟩,⟨[r1R,rn,rk,rc,r4,r1,rl,r1H,r3,r0t,rs,r06,rQ,r2,r0N,r0,rt],[3,w1B,w1C,w1,w1,wc,wj,w1D,w1E,wl,w7,wb,w8,w1F,w9,wf,w1G]⟩,⟨[r1R,rg,r6,r1,rl,rc,rn,re,r4,r8,r7K,rs,r06,rQ,r7,r0N,r0,rt],[1,w0,w0d,w6,wd,wk,wk,w1H,w0,wi,wg,w2,w3,w4,w3i,w5,wa,wh]⟩,⟨[r1R,re,r1,rl,r3,r6,r7,rc,r4,r1k,rs,r06,rQ,rn,r0N,r0,rt],[3,wp,wc,wj,ww,wP,w0L,w1,w1,wt,w7,wb,w8,w0,w9,wf,wq]⟩,⟨[r1R,r4,rc,rn,re,r1,rl,r3,r6,r1y,rs,r06,rQ,r7,r0N,r0,rt],[3,w1,w1,wi,wp,wc,wj,wm,wQ,wI,w7,wb,w8,w0M,w9,wf,wq]⟩]
theorem Q1:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r1R,r8,r7,r6,r1,rl,rc,r2,r4,rg,r00,rs,r06,rQ,rK,r0N,r0,rt],[1,w0m,0x1c16d666d346548913565f481e964580,w0d,w6,wd,0x1eee1898fa02904bc760f1117b0bf800,w0n,w0,wJ,wg,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,r6,rk,r1,rl,r3,r7,r4,r9,r1x,rs,r06,rQ,rn,r0N,r0,rt],[1,wS,wn,w6,wd,w3m,wR,we,w0,wg,w2,w3,w4,wi,w5,wa,wh]⟩,⟨[r1R,r1a,r6,rk,r1,rl,r3,r8,r7,r4,rn,rs,r06,rQ,r9,r0N,r0,rt],[1,wg,wv,wn,w6,wd,w3n,w0,w0N,we,wi,w2,w3,w4,w0,w5,wa,wh]⟩,⟨[r1R,r6,r3,r00,r1,rl,r7,re,rc,r4,r3u,rs,r06,rQ,r8,r0N,r0,rt],[1,wv,w3o,wt,w6,wd,w0J,w0O,w0,w0,wt,w2,w3,w4,wi,w5,wa,wh]⟩,⟨[r1R,r6,r3,re,r1,rl,r9,rn,r7,r4,r1k,rs,r06,rQ,r8,r0N,r0,rt],[3,wP,we,wp,wc,wj,w1,w0,w0P,wm,wt,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,r3,rn,r6,r1,rl,r9,re,r7,r4,r1y,rs,r06,rQ,r8,r0N,r0,rt],[3,w1,wi,wQ,wc,wj,w1,wp,w0Q,wm,wI,w7,wb,w8,w1,w9,wf,wq]⟩,⟨[r1R,r2N,r7,r6,r1,rl,r2,r4,rg,rj,r00,rs,r06,rQ,rc,r0N,r0,rt],[1,wk,w3p,w0d,w6,wd,w0n,w0,we,wM,wg,w2,w3,w4,we,w5,wa,wh]⟩,⟨[r1R,ru,r9,r3,r1,rl,r1v,r8,r4,r6,r02,rs,r06,rQ,rK,r0N,r0,rt],[5,w3r,ww,w3s,wV,wW,w1J,w3t,w3u,w3v,w3q,wX,wY,wZ,w3w,w00,w01,w02]⟩,⟨[r1R,r1x,rn,r7,r3,r1,rl,re,r6,r4,r9,rs,r06,rQ,r0N,r0,rt],[1,wg,wi,wR,wJ,w6,wd,wn,wS,we,w0,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r1K,r8,r7B,r6,r1,rl,rc,r4,r7,rK,rs,r06,rQ,r3,r0N,r0,rt],[5,w17,w1I,w16,w19,wV,wW,ww,ww,w1a,w18,wX,wY,wZ,w3x,w00,w01,w02]⟩,⟨[r1R,r1a,rn,r6,r1,rl,rc,r4,r7,re,rs,r06,rQ,r3,r0N,r0,rt],[1,wg,wi,wv,w6,wd,w0,w0,wL,wn,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,ru,r9,r3,r1,rl,r1v,r8,r4,r6,r09,rs,r06,rQ,rK,r0N,r0,rt],[15,w3B,w0e,w3C,w1c,w1d,w0t,w3D,w3E,w3F,w1b,w1e,w1f,w1g,w1h,w1i,w1j,w1k]⟩,⟨[r1R,r1K,r8,r3,r1,rl,rc,r6,r4,r7,r09,rs,r06,rQ,rK,r0N,r0,rt],[15,w0t,w3G,w3H,w1c,w1d,w0e,w3I,w0e,w3J,w1b,w1e,w1f,w1g,w1h,w1i,w1j,w1k]⟩,⟨[r1R,r1a,rn,r3,r1,rl,rc,r6,r4,r7,rs,r06,rQ,re,r0N,r0,rt],[1,wg,wi,wk,w6,wd,w0,wv,w0,wL,w2,w3,w4,wn,w5,wa,wh]⟩,⟨[r1R,ru,r3,r12,rk,r1,rl,rb,rc,r5,r6,rg,r14,rs,r06,rQ,r0N,rt],[3,w3M,w3N,w1K,w3O,wc,wj,wf,wJ,wg,w3P,wJ,wH,w7,wb,w8,w9,w3Q]⟩,⟨[r1R,r7,rk,r12,ru,r1,rl,r21,re,r5,r0d,rb,rs,r06,r5T,r3E,r0,r4m],[1,0x184429de694060b87548c9d0f726f2b40,wv,w0,0x8ca21c02289c431e733c1430ec8e6800,w6,wd,w0,0x1a07314c96e0f2ac266241d9a08181dc0,wl,we,w0,w2,w3,w4,w5,wk,-0x19bce721da4ffac5d65ec02a0702bc2b]⟩,⟨[r1R,r14,ru,rk,r12,r8,r1,rl,r6,re,rb,rc,rs,r06,r5T,r3E,r20,r4m],[3,wH,w3R,w3S,w3T,w3U,wc,wj,w3V,w3W,wf,w0K,w7,wb,w8,w9,wg,-0x26f91000dc294739a3e0e7e624771481]⟩,⟨[r1R,r0t,rn,rk,rc,r4,r1,rl,r1H,r3,rs,r06,r5T,r2,r3E,r0,r4m],[3,wl,w1B,w1C,w1,w1,wc,wj,w1D,w1E,w7,wb,w8,w1F,w9,wf,w1G]⟩,⟨[r1R,r2x,r6,r7,re,r1,rl,ru,rn,r4,r9,rs,r06,r5T,r3E,r0,r4m],[1,wg,0x2fd7d2373a94923b1d1940fc7b6a8000,0x1d8e3ab78fba65d2d7dfd5282fb4eb40,wn,w6,wd,w1K,wi,we,w0,w2,w3,w4,w5,wa,wh]⟩,⟨[r1R,r00,rc,rk,r6,r1,rl,r7,r4,rg,rj,rs,r06,r5T,rn,r3E,r0,r4m],[1,wg,we,w1H,w0d,w6,wd,0xcaf4492aa44a2c0c836977bbe0b7b40,w0,we,0x6f816c1b646d03f434b28f627b61240,w2,w3,w4,wk,w5,wa,wh]⟩,⟨[r1R,r2y,re,r7,r6,r1,rl,r0S,rk,r4,r9,rs,r06,r5T,r8,r3E,r0,r4m],[1,wg,w1z,w1A,w0l,w6,wd,wM,wH,we,w0,w2,w3,w4,wH,w5,wa,wh]⟩,⟨[r1R,r02,r0t,rk,r6,r1,rl,rc,r2,r4,rs,r06,r5T,rn,r3E,r0,r4m],[305,0x8141be4188625b20b91bc24ee0315080,0x1c2d21ead4c0264827a175cdfb22a500,0x2204171a17de8b76b8d00ed1f258b60680,0x9dc0e57dc6a23866623044512b3197600,0x5c25124ba99ea0e76c90e791896a34e0d,0x7128f652781a6f1131263163f40ee7740,w3X,0x149db3344e276255a5235c2ea25526bbc0,w3X,0x66c3182062ef21ad0bffec2f4da350af,0x11f4b1a89a4baeaa260a8e5ee0686e4aa,0x16a0d728df4f59c3432d274ce70fe9786,0x26bde677b8277a3bff8636d19458617d00,0x19295f36ae83797f975e73e7516e29a9,0x2180101898f7810387c3b976c05cc81000,-0xa038a73c9903b9dc6f8192a9907b6863b]⟩,⟨[r1R,r09,r6,rk,r2,r1,rl,rc,r4,r3,rs,r06,r5T,rn,r3E,r0,r4m],[1,wg,0x5aa6adafcee2a8df5f226cd5f42e800,0x21c55acb20becc0e7b6b82dad781aa80,0x150ea7b720a6e363571be3dd254764c0,w6,wd,w0,w0,0x2d7423226bc3bc2b40a91c95c75b280,w2,w3,w4,wJ,w5,wa,wh]⟩,⟨[r1R,r14,ru,rk,r12,r8,r1,rl,r6,re,rb,rs,r06,r5T,rc,r3E,r0t,r4m],[9,wM,0x26a0a2cdecbc0727c0db0ec529a7576a0,0x115cf1e4c0da43f3a7c86909250f1cea0,ws,0x2a2d675c3da667ad27271a2f1c279800,w3Y,w3Z,0x4a0c1e4e281a012feaf1987e9e0b5160,0x405f285a0ce8b83d9db2c6f0f18a0d20,w40,w1L,w1M,w0f,0x3b0c5d81231c2abf36d057db8dd10800,w1N,wg,-0x772b0c9008696726cb972651f4045d83]⟩,⟨[r1R,r14,ru,rk,r12,r8,r1,rl,r6,re,rb,rc,rs,r06,r6t,r3E,r20,r9G],[3,wH,w3R,w3S,w3T,w3U,wc,wj,w3V,w3W,wf,w0K,w7,wb,w8,w9,wg,0x26f91000dc294739a3e0e7e624771481]⟩,⟨[r1R,r0t,rk,r12,ru,r1,rl,r6,r7,rb,rs,r06,r6t,rc,r3E,r0,r9G],[3,wl,0x58c0fbaab0a903379bea95fe6bab2140,wk,0x5e60a30c527aeee84bcdaa8d3c38f140,wc,wj,0x17d862620512232df4003be58b8866c0,0x1232eeb6afbe6144dfb9c68c0a57f40,w1,w7,wb,w8,w1,w9,ws,0x14fa2b953cbcbb6aa43d72e9ef7e1481]⟩,⟨[r4o,r2,r1c,rj,r2z,rd,r1,rl,re,r5,rb,rS,r23,rdj,ri,r2K,r0,r0H],[1,0x2e9d69f5e6fc02f1219a75834b2d0a90,0x176fdb7f3c049f1a07ce9e77759d8a8c,w06,0x19554e7765ff084adcb794540747485c,0xf13df8b4bcf05748424c3c33664a8c,w6,0x4fe70f199befdfbe016ff60f6c7d0b4,0x2955389e47a75fcd46469f84c86e5050,wl,w0,w2,w3,w4,we,w5,wk,0x1fafd50a3ff494efb5687ba15ceeddc4]⟩,⟨[r4o,rd,rt,re,r2,r1,ra,rj,r1c,r5,ri,rb,rS,rF,r6I,r2K,r0,r0H],[3,wr,w03,w0g,wr,wc,wy,wu,wN,wo,wm,w1,w7,wb,w8,w9,ws,w0u]⟩,⟨[r4o,rd,rt,re,r2,r33,rj,ra,r08,r5,ri,rb,rS,r23,r6I,r2K,r0,r4M],[3,wr,w03,w0g,w41,wN,wu,wy,wc,wo,wm,w1,w7,wb,w8,w9,ws,0x40959bfb39684c245b53cace9fa84cdb]⟩,⟨[r4o,r5,rd,r1c,rj,r2,r1,ra,r0H,re,ri,rb,rh,r23,r9Z,r2K,r0,raS],[3,wo,wr,wN,wu,wr,wc,wy,w0u,w0g,wm,w1,w7,wb,w8,w9,ws,0x655539dd97fc212b72de51501d1d217]⟩,⟨[r4o,r2z,rq,r3M,rr,r0Q,rl,r5F,r2,r5,ry,ra0,r08,rbh,r1n,rfq,r0,r7n],[1,0xeae6d35ac30070ddf9c9ba812b1b280,0xab1ae3af012b883683eccd8095ebad4,w06,w42,w0h,wd,0x23f19dca400f86078fafa3ac276be40,0x309177afb53aac36258dbc3c047fc00,wl,w0,w5,w6,w2,0x143f83a9e346b662469158007fc081c0,w3,wa,w4]⟩,⟨[r4o,rd,rq,r0Q,ra,r2,rj,r5,ri,ry,ra0,r08,rbh,r0Z,r0w,rfq,r0,r7n],[3,wr,w0v,w07,wy,w0w,wu,wo,w0i,w1,w9,wc,w7,wN,-0xec1b2a808af6d93dc6f648e85ab7c080,wb,wf,w8]⟩]
theorem Q3:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r4o,rd,rq,rx,rN,r2,r0Q,r2z,r3,r5,rb,rg,ra0,r08,rbh,r0Z,rfq,r7n],[1,wd,0x9403309e998baf131db75b0641e1c14,0x6814341a1ca11c5a52a23ba54a23480,wk,w0j,w0h,wy,0x2030f8859c82104b3342f44cfb4b800,wl,wa,w0,w5,w6,w2,0x15ed092f33f98b5042bb7a1e17c326c0,w3,w4]⟩,⟨[r4o,rdN,r0Q,rd,r2,r08,ra,r69,r5,ri,ry,rS,r23,r2j,rU,r1g,r0,rf],[3,wN,w07,wr,0xb74dbf22a14fd40367ededdea6c3b300,wc,wy,w03,wo,w43,w1,w7,wb,w8,0x7efbae5f98e42161fcf0fbcd63cf6300,w9,wf,w44]⟩,⟨[r4o,rj,rjH,ry,r08,ri,r0Q,ra,r69,rd,r2,r7,rS,r23,r2j,r5,r1g,r0],[3,wu,wN,w1,wc,w0i,w07,wy,w03,wr,w0w,w45,w7,wb,w8,wo,w9,wf]⟩,⟨[r4o,rN,r0Q,rj,r2,rb,ra,r69,r5,rg,rdN,rS,r23,r2j,rd,r1g,r08,rf],[3,ws,w07,w43,0xbf49c1ea3419cb31e846df74d03fd000,wf,wy,w03,wo,w1,wN,w7,wb,w8,wr,w9,wc,w1O]⟩,⟨[r4o,rx5,r2,rd,rU,r08,r0Q,ra,rr,r3,r5,ry,rh,r3X,r1i,r2K,r0,r86],[3,wN,w0w,wr,w0i,wc,w07,wy,w1O,w44,wo,w1,w7,wb,w8,w9,wf,w03]⟩,⟨[r4o,rx6,rj,r7,r5,r2,r0Q,ra,ri,rd,r08,ry,rh,r3X,r1i,r2K,r0,r86],[3,wN,wu,w45,wo,w0w,w07,wy,w0i,wr,wc,w1,w7,wb,w8,w9,wf,w03]⟩,⟨[r4o,rj,r2,rcz,rU,r0Q,ra,rr,r08,r5,rd,ry,rS,rF,r0N,r6f,r0,r5k],[3,wu,w0w,wN,w0i,w07,wy,w1O,wc,wo,wr,w1,w7,wb,w8,w9,wf,w03]⟩,⟨[r4o,r7,r5,rd,r0Q,ra,rdb,rf,r8O,r0d,ry,rS,rF,r0N,r08,r6f,r0,r5k],[1,0x961773afaad488f3567df5b227cf0b80,wl,0x27eff7fb9c49ebc623272552a6f40080,w0h,0x220049114dcdfd72facdd9b57cc5e540,0x5ba6df9150a7ea01b3f6f6ef5361d980,0x39f061c8db8fa9c7f0bd8318643dc400,0x3e6e958223919a88e2b3778de92b4080,w0x,w0,w2,w3,w4,w6,w5,wa,-0x6300581d90d50a0723c99014629f24b]⟩]
theorem Q8:WidePrice73.allOkay73 17 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r4o,r2i,r1O,rj,rd,rX,r1,ra,r2,r7,r5,rp,rb,rS,r23,rdj,r2K,r0,r0H],[3,0x33b294775e7ee7c946f3fb0d56491e9,0x3962ed5fdc6e235bc5aedca30b465800,wu,w0y,wO,wc,w0z,w0A,wK,wo,we,w1,w7,wb,w8,w9,ws,w1l]⟩,⟨[r4o,rd,rt,rj,r7,r2,r1,ra,rp,r1O,r5,rb,rg,rS,rF,r6I,r2K,r0,r0H],[1,w46,w1P,w06,w1m,w1m,w6,w47,w48,w48,wl,w0,wO,w2,w3,w4,w5,wk,w1Q]⟩,⟨[r4o,r5,rd,r1O,r3,r7m,r2,r1,ra,rp,r0H,rg,rb,rh,r23,r9Z,r2K,r0,r4m],[1,wl,0xdadfa0f05713cbfb1c3cd1a7f1a6980,w49,0x5ec98452c7b40e4bfc04e5284ba0400,0xa6acbfe747d31a5b1b642c809a78080,0x14d597fce8fa634b636c8590134f0100,w6,0x7be4b24b6f54e6c896a817d54ec4e40,w49,0xa91e9a2e027109865651b40295df1ac,0x102413dc1d11e8085fda78995147fd80,w0,w2,w3,w4,w5,wk,0x90a6d4eda64217d92db5a24083d63]⟩,⟨[r4o,r1q,r0q,rf,rj,r7m,r33,rl,rp,r08,r2,ri,rb,rS,r23,r9Z,r2K,r0,r9G],[1,w1n,wl,w1R,w1S,w1T,w0h,wd,wl,w6,w1U,w1V,w0,w2,w3,w4,w5,wk,0x90dcf27a7cbcbb83b4379d2a224175d]⟩,⟨[r4o,r1q,r0q,rf,rp,rj,r7m,r33,rl,rb,r08,ri,r2,rS,r23,r3E,r2K,r0,rgu],[1,w1n,wl,w1R,wl,w1S,w1T,w0h,wd,w0,w6,w1V,w1U,w2,w3,w4,w5,wk,w4a]⟩,⟨[r4o,r1q,r0q,rf,rp,rj,r7m,r33,rl,ri,r08,r2,rb,rS,r23,r6I,r2K,r0,r52],[1,w1n,wl,w1R,wl,w1S,w1T,w0h,wd,w1V,w6,w1U,w0,w2,w3,w4,w5,wk,w4a]⟩,⟨[r4o,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,rhJ,r3X,rgA,r2K,r61,r0,r0H],[3,wr,w0v,w0g,wr,w1W,wc,wy,wu,wo,wm,w1,0x2ecfae5a565583411f4d4ffaf4590c63,wb,w8,w9,w7,ws,w0u]⟩,⟨[r4o,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,rgB,rhK,r0H,r1g,raV,r0,rao],[3,wr,w0v,w0g,wr,w1W,wc,wy,wu,wo,wm,w1,w8,0x2cff0675d6f224f32b0f37b369b755a2,w0u,w9,wb,ws,w7]⟩,⟨[r4o,rd,rq,re,r2,rdh,r1,ra,rj,r5,ri,rb,r0H,rT,raV,r1g,r61,r0,r7n],[3,wr,w0v,w0g,wr,0x2bfc4455a0413567d04acfd12a006e05,wc,wy,wu,wo,wm,w1,w0u,w1W,wb,w9,w7,ws,w8]⟩,⟨[r4o,r5W,rm,rb,r7,rd,rX,r1,ra,rp,r0H,r1E,r5,rh,r23,rjN,r1g,r0,r4m],[3,0x193a48ab63b153e19117069655788a80,-0x3e6e958223919a88e2b3778de92b4080,w1,0x31397d3266cfe22165ffcbd0e83e1480,w1X,0x1a755ccfc44419834d4547f2182b8b00,wc,w1Y,we,0x4f4d85279ee53944b6c8ab332771db04,wu,wo,w7,wb,w8,w9,ws,w1Z]⟩,⟨[r4o,r0H,rep,rp,r5,r1E,r1,ra,rr,rU,r69,rm,ry,rS,r23,r2j,r1g,r0,req],[1,0x154d5687b574ca69efe22ff087acd4ec,0xc72f4664e635718bfdb62f76f9fd600,0x2c6bab37871337486dd7d6726d4f6c0,wl,0xf77e18a7e5386629e2dfb37e4278f60,w6,0x1900142aae2b1e721402aad29e210380,0x2f28d2a302382ee2746b86a20cb8640,0x24a90af2a53bc327ea802c410fef9bc0,0x47da729ec21772e38448fad2d484b85,-0x123e9c3df6c4b9d7250b789f0afc8620,w0,w2,w3,w4,w5,wa,0xaf9add1365195a1ac3806c25f3a12e0]⟩,⟨[r4o,r7,rm,rj,rd,r3w,r5,r1,roa,r69,r0H,ra,r0d,ry,rS,r23,r2j,r1g,r0],[1,w4b,w4c,w06,w0k,w0j,wl,w6,w4d,w4e,w4f,w4g,w0x,w0,w2,w3,w4,w5,wa]⟩,⟨[r4o,rN,rm,req,r7,rb,r1,ra,rg,r0H,r5,r1E,rd,rS,r23,r2j,r1g,rp,r69],[1,wk,-0x16e9b7e45429fa806cfdbdbbd4d87660,0x64e922ad8ec54f86445c1a5955e22a0,0xc9d2455b1d8a9f0c88b834b2abc4540,wa,w6,0x15e357111a9248abe40bd214c2390e00,0x2f9624c3dd56f5b6a40c3fffd0c225c0,0x1ea38dd4703f4bbc7fc6ba2a1b64b56c,wl,0xaccc5e420ee45b9563bb61b1a4b9f20,0x6397a332731ab8c5fedb17bb7cfeb00,w2,w3,w4,w5,0xc1cf200333bb4c716c207a0ba8cd740,0x544d6705107ac9fc44245dca44248e5]⟩,⟨[r4o,rlX,rm,ra,r7,rX,r1,rd,r5,r0H,r1E,rp,ry,rh,r3X,r1i,r2K,r0,r86],[3,w20,w4h,w1Y,0x47b81ab8ee1790e4258c1e0c2a755480,0x1d3107f4a0adbea21ecffc4d2b6cd580,wc,w1X,wo,w4i,wu,w0x,w1,w7,wb,w8,w9,wf,w1Z]⟩,⟨[r4o,rj,rd,r2,rU,r28,r5,r1,rp,ra,r0H,rm,ry,rh,r3X,r1i,r2K,r0,r86],[1,w06,w46,w1m,0x1f5ad9a6b4fbd77b3d6746b53b4e1080,-0xe9583fdd648df1b2bff2a4b40b74d80,wl,w6,w4j,w47,w1Q,w4k,w0,w2,w3,w4,w5,wa,w1P]⟩,⟨[r4o,r7,rm,rd,r3w,r1,rj,rx7,r0H,r5,r0d,ry,rh,r3X,r1i,ra,r2K,r0,r86],[1,w4b,w4c,w0k,w0j,w6,w06,w4d,w4f,wl,w0x,w0,w2,w3,w4,w4g,w5,wa,w4e]⟩,⟨[r4o,rb,rm,ra,rd,r1E,rN,r1,r3,r5,r0H,rg,rh,r3X,r1i,r2K,rp,r86],[1,wa,w4k,0x18692b223e240442728e1f8a312b8240,0x12dd210e00e345f42e91690d9eb0280,w1m,wk,w6,0xa1750448e46ee5a3a0935d5bbc9d100,wl,w1Q,0x18e1b0299d375d6ba17786deea3c0f80,w2,w3,w4,w5,w4j,w1P]⟩,⟨[r4o,rm,r0q,r0w,ri,r08,r2,r0Q,rl,r8O,rf,ry,rS,rF,r0N,r28,r6f,r0,r5k],[1,w1n,wl,-0x4b557362f59c75bb40565b27b1f4a900,w0x,w6,0x7703030caedfc479292bc7fbc59295c0,0x5daad3b7c2700cd41d62032f7fe703b7,wd,w21,0x61f1065d88efe822e819d96205c4e380,w0,w2,w3,w4,0x2888456b81d0796f053ed97605e55800,w5,wa,-0x57e2628c6f5dd7cf6c6dc8e4b6a9c2b]⟩,⟨[r4o,rdc,r8O,rm,r3w,r1,rl,ri,r0H,r2,r0I,ry,rS,rF,r0N,r5,r6f,r0,r5k],[1,0x25293d4823d8b8519c49a7eb801f09c0,w06,-0x90034e69fa2df00e6cb2ee2dea4e1c0,0x90034e69fa2df00e6cb2ee2dea4e1c0,w6,wd,w42,0x2d087d9073114bd73619c782efd8c2c,w0F,0xb4dc97d49a9b933d3e1bf1d29e81d40,0x168d18408d4d909533a7e83acb03bd40,w2,w3,w4,wl,w5,wa,0x60c05b6b5ede211503ffc0c1b3c4645]⟩,⟨[r4o,rN,r7,rb,rX,rm,r1,ra,r5,r0H,rd,rg,r1E,rS,rF,r0N,r6f,rCy,r5k],[3,ws,0x1abadfabdf88335ea6737995a606d480,wf,0x4a2e4301af3d1c279de8a0c3afdb5580,w4h,wc,w1Y,wo,w4i,w1X,w1,wu,w7,wb,w8,w9,w20,w1Z]⟩,⟨[r4o,rN,rm,rb,rd,r5,r1E,r1,ra,r0H,r2,rg,rcz,rS,rF,r0N,r6f,rp,r5k],[7,w4l,-0x67a0e3bcacd6dcc7747c6150919c0500,0xc4d3e2591fb339280c0bcf8683637000,0x44cca011760d04b83096e0f85c27f780,w4m,w4n,w4o,0x5a25abcb40c4aaff51992e1979e207c0,0x64f299cbd11d18b0718779823f2286b4,0x64e922ad8ec54f86445c1a5955e22a00,0x127439459f7d6ba2c22b3361d351a3880,w20,w4p,0x697f7605384b5a5b85b2b0c2d797186,w4q,w4r,0x482d79abb4c94780d6c2b219ef1d9d80,0x1b6c01d1f1d338e9c76746901dc2ca53]⟩,⟨[r4o,r1C,rH,re,r0q,rf,r0Q,rl,rE,r08,rb,rp,rS,r23,r8v,ri,r2K,rm,r52],[27,w0m,w4s,w4t,w4u,w4v,w4w,w4x,w4y,w4z,w4A,w4B,w4C,w4D,w4E,w4F,w4G,w4H,w4I]⟩,⟨[r4o,r13,r7,rm,rj,r1Q,r0Q,rl,r08,rf,r4,r9,rS,r23,r8v,rwf,r2K,r0,r52],[1,0x750a057db7a1f156ba8b62650974400,0xb7b1a922b5541e5f32731e55fa224b40,0xc4f42cc53107f5bfde3906422f82b800,0x17b96943a3d7b9df6f4e71e3f60e89240,w41,0x19442c5ddacf173fbef61ee284c82a3b7,wd,w6,0xfb4a772a5736ee4c594f4106d26105c0,we,w0,w2,w3,w4,0xd815268fcfd756de75734fcdddef800,w5,wa,0x4c648d09e5cd82d94b698b6deab4242b]⟩,⟨[r4o,r2,r1Q,r9f,rX,rm,r0Q,rl,r08,rf,r13,r4,r9,rS,r23,r8v,r2K,r0,r52],[3,0x12bbe4c6e22638aee571caf38ab782640,w21,0x13d945112d4a95231348bdbfadee77500,w4J,w04,w0B,wj,wc,0xcaca6a16e5a86fc77494681288bc2f80,w05,wm,w1,w7,wb,w8,w9,wf,w0C]⟩,⟨[r4o,rwg,rwh,rE,rH,rm,r8p,r0Q,rl,rp,r08,r4,re,rS,r23,r8v,r2K,r0,r52],[3,wo,0x9727258a2dcf4ceac7eaf35c4a529e40,0x4e8b6a3a3e259d9ef8221f7cba405cc0,we,0xd523a12833292a1a28da0c3aec89d640,0x4110cf0e661fcb5c2240421c2b77e740,0x8f28de614e60772d09fb3f6eb889d4a5,wj,we,wc,w1,0x5a515676414205f9b6d6ccea3da7ef80,w7,wb,w8,w9,wf,0x2f84a634848cb743f67206a360f71c11]⟩,⟨[r4o,rr,r8p,rwi,rX,rm,r0Q,rl,r08,r4O,r13,r4,r9,rS,r23,r8v,r2K,r0,r52],[1,0x3370284e6d18f611567016d527ca1160,0x1bd317b92191c2f6aee22341dbfbd5c0,0x1a6aad523c4ec149bc68b97a5b026a50,0xdb3fa3e3c36d89e98191a7ca8c82490,0x81452dc9a64ecede83605edd83a5490,0x1a83120c7fab6258035bed7f9df1dcd7,wd,w6,0x1028a5b934c9d9dbd06c0bdbb074a920,wg,we,w0,w2,w3,w4,w5,wa,0x24345a865c68761579b541efe98b197]⟩,⟨[r4o,rj,r0w,r08,rm,rH,re,r0Q,rl,r13,ri,r4,rS,r23,r8v,r28,r2K,r0,r52],[3,wu,-0x1124a0735e65ad21c79f43820001ba9c0,wc,w04,w21,0x45b6978da3ff500078d4f61a4a6d940,w0B,wj,w05,wm,w1,w7,wb,w8,0x21c8afc32607c50165618d977207f800,w9,wf,w0C]⟩,⟨[r4o,r29,r08,rE,r0Q,rl,rj,r40,rr,r4,r9,rS,r23,r8v,rm,r2K,r0,r52],[3,w05,wc,w4J,w0B,wj,0x46a5fd8c7d552a67b3391697a2199760,w4K,0xff9a62feb0b7d2ec4a5e51e7f7667820,wm,w1,w7,wb,w8,0xb9b4de01ed641e5e7e72dd248e671800,w9,wf,w0C]⟩,⟨[r4o,r0K,r7,r08,rm,rf,r0L,r0Q,rl,r3,rE,r4,r9,rS,r23,r8v,r2K,r0,r52],[3,wo,w1o,wc,w1p,w1q,w1,w1r,wj,w1s,w1t,wm,w1,w7,wb,w8,w9,wf,w1u]⟩,⟨[r4o,r0K,r08,r3,r0L,rm,r0Q,rl,r7,rE,r4,r9,rS,r23,r8v,rf,r2K,r0,r52],[3,wo,wc,w1s,w1,w1p,w1r,wj,w1o,w1t,wm,w1,w7,wb,w8,w1q,w9,wf,w1u]⟩,⟨[r4o,r1C,rp,re,rH,rf,r0Q,rl,r08,rm,rE,rb,rS,r23,r6I,ri,r2K,r0q,r8u],[27,w0m,w4B,w4t,w4s,w4v,w4w,w4x,w4z,w4H,w4y,w4A,w4C,w4D,w4E,w4F,w4G,w4u,w4I]⟩,⟨[r4o,r13,rm,r1Q,rE,r7,r0Q,rl,r08,rj,rH,r4,r9,rS,r23,r6I,r2K,r0,r8u],[3,w05,0x5014ec3257455814d2df0979b11286c0,w4K,0xeb6a32525e3e800aeea1f1ae6b08f60,0x875798846951ccbe2933f4331ecf300,w0B,wj,wc,0x11d604a4b245c742dd6f2cc2336f4ec0,0x34cff8e7cb0f6324d5c9e9d56eaa48a0,wm,w1,w7,wb,w8,w9,wf,w0C]⟩]
theorem Q4:WidePrice73.allOkay73 18 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r4o,r29,rj,r08,r5u,re,r0Q,rl,rH,r9,ri,r4,rS,r23,r6I,rm,r2K,r0,r8u],[3,w05,0xd6fd7b27ce993658fd2cb2200135d80,wc,w4L,wp,w0B,wj,w4L,0x21269c463b8b354908a81100dfd98e0,0x3f57050ace65a59f1d8ff491aaaa8e40,0x23d0560e2ea43978afdcfc68f15078e0,w7,wb,w8,-0x10def624e575c3120fa93dac71a97000,w9,wf,w0C]⟩,⟨[r4o,r0K,rE,r3,rm,rf,r0L,r0Q,rl,r7,r08,r4,r9,rS,r23,r6I,r2K,r0,r8u],[3,wo,w1t,w1s,w1p,w1q,w1,w1r,wj,w1o,wc,wm,w1,w7,wb,w8,w9,wf,w1u]⟩,⟨[r4o,r0K,r7,r08,r0L,r3,r0Q,rl,rm,rE,r4,r9,rS,r23,r6I,rf,r2K,r0,r8u],[3,wo,w1o,wc,w1,w1s,w1r,wj,w1p,w1t,wm,w1,w7,wb,w8,w1q,w9,wf,w1u]⟩,⟨[r4o,r7,rm,r1E,r0f,r2,rgx,ra,r3,rd,r5,rp,rb,rS,r23,r1i,r1g,r0,r4Y],[3,wK,w22,wO,w23,wK,w24,w25,w26,w27,wo,we,w1,w7,wb,w8,w9,ws,w4M]⟩,⟨[r4o,rd,r2,rp,r0f,rm,r1E,ra,r5,r4Y,r3,rb,r7,rh,r23,r1i,r1g,r0,rgy],[3,w27,wK,we,w23,w22,wO,w25,wo,w4M,w26,w1,wK,w7,wb,w8,w9,ws,w24]⟩,⟨[r4o,r5,r87,r2,rE,r0f,rm,rf,rl,r4Y,rH,rp,rb,rS,r23,r1i,ri,r1g,r0],[3,wo,0x9badcd1f918e409447749cc4e627481,0x4b843c4998bd4dfef0b0c21a1f5c6140,0x13c1992173a5a08bd67801c863d09300,w23,0x2d2d9d1de4396ba5a2e22a5e26e40e00,0x646fdf59b9fce4900962467d5081d80,wj,0x2a641aafda80ee9084b3f28686fd6b25,0x274d7c06a868204c7d9940bbbd8a6a00,0xe172e4676b775fde085dafb048dab00,w1,w7,wb,w8,0x19364dc031b0aa4e9d1365c0b8fcbf00,w9,ws]⟩,⟨[r4o,r7,r1Y,r1E,rjI,r2,rm,ra,r3,rd,r5,rp,rb,rS,r23,r1i,r1g,r0,r5C],[3,wK,w6,wO,w24,wK,w22,w25,w26,w27,wo,we,w1,w7,wb,w8,w9,ws,-0x4ee12024eb048c7acb4934b0ad46113e]⟩,⟨[r4o,r5,r1Y,r2,rp,r1E,rm,rE,ra,r3,r5C,ry,rd,rh,r3X,r1i,r1g,r0,r9H],[9,w4N,wc,0x7594b03126b0680e264349279e64bde0,w0i,0x196f0559e5bde0b49cbbee019e4a41d0,-0x659c5e687e13c53e06e436d15c6362e0,0x1398c808311d66ad06608c314510ca50,0x5a5bc26484b54d79a9b5183025e59030,0x497fbde8ec9d0992176e2113701aba0,-0xadedad215715f679e70d10a7913612ba,w4O,0x5ceadded7b94ecfcdb60e4b364f001d0,w1L,w1M,w0f,w1N,w40,0x1dfc5b2dc55ebabceea88bf59675c44d]⟩,⟨[r4o,rN,r1Y,rp,r1E,rm,rH,ra,rb,r5C,rg,r5,rh,r3X,r1i,r1g,r3,r9H],[1,wk,0x19c7c8af9bbb5980d16f5388aefabdf,0x33285b97f51b3dfb10c2a08993b2e80,0xf41fc077ae3462d0916a4e72af47380,-0x127481c0fa34fa0cba22ceefc42fa200,0xd7960c0dc100d6545d5942e4cc6f80,0x18944924a74a9e06e9d3fe312bbacbc0,wa,-0x18f21aa3afccb605343ec7030ff2646a,0x14d6dfefc198f30072eaa7376ccd2b80,wl,w2,w3,w4,w5,0xac3c84e32e1556c1720b071a606f700,0x462b4686a6957136db8e484d0aebd95]⟩,⟨[r4o,rjJ,r5C,ri,rE,rm,rf,r0q,rl,r08,rH,rp,rb,rS,r23,r1i,rj,r1g,r0],[9,0x316f576efea4c964acfdc100a6bf7d83,0xeb25aa954c0e128b8bf0957cd2ce416f,0x246e355c157b51a32a38e994789f3e40,0x7433a976da1105844c318a647d585340,0x12f6340c189322e1f7923e825b7645e80,0xe67faabec99376f0c0d0ea9415457f00,w4N,w3Z,w3Y,0x4786908290cf256c25ddaece5b77c980,0x37571c1f8eadf111db3ca8d59e70ab40,w4O,w1L,w1M,w0f,0x909c724eede6d99086790683667a7c40,w1N,0x97d6a74c1123dba28cf32b0ffef4f000]⟩,⟨[r4o,rp,r7,r1E,rH,rbi,rE,ra,r2,rd,r5,rb,rg,rS,r23,r1i,r1g,r0,r08],[1,0x9070d9bca3632f0e3cae6a5aa787f10,0x22dc76508a6081525c1c92b0b6aa1e0,0x11ce3640373e7d47c85bdaeb913fd9c,0x8b34ebd9204113e2c8fe57004b53efe,0x32ad501c7569b35a2d0f97741e8c7d9,0x3615055448e08ec757036c6cbd97ee4,0x1a9c7b05b08918781d14def187cdab2,0x1675a964a3fa3d9fe66311d3d2839b38,0x55fafd2a29cb031b11f1e2ed082faba,wl,w0,0x4968b4cd75aea0febd461b5bd323d30,w2,w3,w4,w5,wk,0x1aaa09f25dc85928473e6325ee63bc4]⟩]
theorem Q7:WidePrice73.allOkay73 18 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r4o,rq,rj,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,rlL,r3X,rgA,r2K,r7z,r0,r0H],[3,w1v,wu,w0y,wO,w28,wc,w0z,w0A,wK,wo,we,w1,0xd55f937c06a994b96a74f46831aae63,wb,w8,w9,w7,ws,w1l]⟩,⟨[r4o,rq,rj,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,rgB,rlN,r0H,r1g,rfr,r0,rao],[3,w1v,wu,w0y,wO,w28,wc,w0z,w0A,wK,wo,we,w1,w8,0xb85515341073afda26936fef878f7a2,w1l,w9,wb,ws,w7]⟩,⟨[r4o,rq,rj,rd,rX,roe,r1,ra,r2,r7,r5,rp,rb,r0H,r10,rfr,r1g,r7z,r0,r7n],[3,w1v,wu,w0y,wO,0xa828f330a564b7247a4cf1cb8c21005,wc,w0z,w0A,wK,wo,we,w1,w1l,w28,wb,w9,w7,ws,w8]⟩,⟨[r4o,rq,r1n,rd,rf,r10,r0Q,ra,r2,r3M,r5,rp,rb,ra0,r08,rfr,rx,r7z,r0,r7n],[3,w4P,0x23f1d9ae4995733446423df46ad4848,w4Q,0x3657573832f5782e6e04b8d4fa42ad04,w29,0x5de3d27a7aae4f4a98648b77fb6b4d,w4R,0x78ef76c0472a6eec0ba781e79832a5a4,0x10f38ba2b3657d29c089ce62c090e7ac,wo,w4S,w1,w9,wc,wb,0x32de66c15795cd47835cc7d2c87a3ad8,w7,ws,w8]⟩,⟨[r4o,rd,rq,r2,rT,r1n,ra,r08,r5,r3M,rb,rlO,r0Z,raV,r61,ri,rcB,r1I,r0,r4M],[3,wr,w0v,0x2917d6f19cb850c8bae2cfc5f679ab6f,w29,0x1186b8f8cbfc8d74ca6e2eac2bb2306f,wy,wc,wo,wu,w1,w8,0x23993e8d577c75b46559e3fb912d52ef,wb,w7,0x12f3cb7625d81f1bd3e6bbf8e078e9a2,w9,w0f,ws,0x1b05578c5c7786e544235a787078431f]⟩]
theorem Qa:WidePrice73.allOkay73 19 C16=true:=by decide +kernel
abbrev C17:_L:=[⟨[r4o,rq,rj,rd,rX,r10,r7,ra,r2,r08,r5,rp,rb,rlP,r3X,rfr,r7z,rog,r6b,r0,r4M],[3,w1v,wu,w0y,wO,0x3a9c05b5499be2523f5df5bbea5246a,wK,w0z,w0A,wc,wo,we,w1,w8,0x2c6bc9982b7f3f85d108b04b6a6191,0x2a6fe3b1de8ce99c93177797eee3ccd,w7,w9,w0f,ws,0x53b695c5d837ad42f28e145a4e1514db]⟩,⟨[r4o,r08,rq,rT,r0Z,r1D,rd,ra,r3M,r3,rru,rb,rgC,r2,rx,r5,r0g,rbX,rcC,r0,r4M],[3,wc,w4P,w0f,0x1b2bab9c197abc1737025c6a7d215682,w29,w4Q,w4R,0x1571c6d87c982b90495216214deb783c,0x80cd33db9107de6e07ad0afbb75bb9e,wb,w1,w8,0x2afb0bf3ea980a26be52f5994ee9cd2c,0x15a791147e24996d0a97eefc52b8e2,wo,w4S,w9,w7,ws,0x2a5e08200f8c7c77eb3efaa898b65b0b]⟩,⟨[r4o,r08,rq,rT,r7,r1D,rd,ra,rg,rj,rru,rb,raV,r2,rcC,rlP,r0g,rcB,r5,r0,r4M],[7,w4o,0x8168330ca366c25cd782196b25831c74,w4T,0x64780341fa6820c2a85b2c4c05223a8c,0x214d4958fdbf6ab602d4f80425d3fc6f,0x6e1c2004dc278959ab430fc455e25894,0x448e579cb6c4051390d1fe782e9f99d4,0xf229217e32033934e5256092f66d1534,w4n,0x603e56b02f3b8274fa2636b3216d6f8,0x4ebb2756d97ae3a99e6b1fcf67c16000,w4T,0x65a0272c9b8a1bbf79ccbb8dfbe76fa8,w4p,w4q,0x85352563f6fdaad80b53e010974ff1bc,w4r,w4m,w4l,0xc4419c562414904454fbb3299dbde3af]⟩]
theorem Qd:WidePrice73.allOkay73 20 C17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG32Psi73skipex253a0n0sbH
end
open ProximityPrize.SubmissionBinaryLower.GPayG32Psi73skipex253a0n0sbH
open ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.GPrice73
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G32Psi73skipex253a0n0sbH:JRulesB72 .e .skip 32 ⟨82243511110730871489925480376874974592,74352864479665750494591258726472098368,-89851683621163432849059317724548610688,17244397258189797572638291359372800172,50087481088505711557713136359972239188,-67331878346695509130351427719345039360,-20187040780313488505643651303360706388,0,6425257005846968656590867086453965725,61359687876995339423324960062838139776,1495022015409611152603474252830576640,-14950220154096111526034742528305766400,-20187040780313488505643651303360706388,0,447849976397462366504674710030972895,1252060312467378481427610491274409162,1577870025491729496479760331938758246⟩ 0 109657426973984531756069500491190777:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.hv.2
  have u3:=h.q.he.1
  have u4:=h.q.hr
  have u5:=h.limit
  have v0:=hz.hw
  have v6:=h.q.hi
  have v8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c2,c8⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨a9,a5,a6,b9⟩|⟨a9,a5,a6,b9,d6⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q9 0 l v6 erz d s h.bi ezr v8 j m c2 c8 b9 x;exact p16 Q9 1 l re erz ezr s h.bi v6 v8 v7 un m c2 c8 b9 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q9 2 l v6 erz d s h.bi ezr v8 j m c2 c8 d6 x;exact p16 Q9 3 l re erz ezr s h.bi v6 v8 v7 un j m c2 c8 d6
  ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨a9,a5⟩|⟨a9,a5,a6⟩
   ·rcases h.fix with j|⟨j,b6,c1⟩
    ·rcases h.noGPay with b1|⟨b1,c4⟩|b1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩
      ·exact vd1 Q6 0 j a8
      ·exact p17 Q0 0 d h.so u5 u0 s h.b0 b2 v8 j ut t y m b1 a5 x l
      ·rcases h.zero67plus with n|n|n|n|⟨n,b7⟩|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 0 n b2;exact p17 Q0 1 a7 ezr d erz s h.bi v0 b3 j un t y m n a5 x l;exact p17 Q0 2 n erz u0 s h.bi v0 u3 j ut t y m u5 a5 x l;exact p17 Q0 3 u5 u0 d s h.bi ezr erz b7 j t y m u3 a5 x l;exact p17 Q0 4 n u0 d ezr erz s h.bi u3 b3 j ut t y m a5 x l;exact p17 Q0 5 n d ezr u5 s h.bi u3 erz j t y m u0 a5 x l;exact p17 Q0 6 n d ezr u5 s h.bi u3 erz j t y m u0 a5 x l
      ·rcases h.zero66 with n|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 1 b2 n;rcases h.zero67plus with o|o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;exact p17 Q0 7 a7 u4 j s h.bi ezr erz un b1 d t y m o a5 x l;exact p17 Q0 8 o v0 u5 ut s h.bi u0 erz j t y m u3 a5 x l;exact p17 Q0 9 u5 b8 u0 u3 s h.bi erz d j ut t y m u4 a5 x l;exact p17 Q0 10 o u3 a7 u4 s h.bi erz d j ut t y m u0 a5 x l;exact p17 Q0 11 o u3 d u4 s h.bi erz u5 j ut t y m u0 a5 x l;exact p17 Q0 12 o u3 u5 u4 s h.bi erz d j ut t y m u0 a5 x l;exact p17 Q0 13 a7 n ez b1 s h.bi u0 b3 j ut t y m erz a5 x l
      ·exact p17 Q0 14 a7 u0 ez d s h.bi erz b3 j ut t y m u4 a5 x l
      ·rcases h.vCases with n|⟨n,b7,c9,c6,d0,d1⟩
       ·rcases h.zero66 with o|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;rcases h.alignedZero73 a8 b2 with ⟨b5,alignedPay⟩|⟨⟨b5,c7⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q0 15 a7 erz re b4 s h.bi ezr n b1 j t y m u4 a5 x l;exact p17 Q0 16 b4 u3 d u5 s h.bi j erz ut t y m u0 a5 x l;rcases alignedPay with b4|⟨b4,c5⟩;exact p17 Q0 17 a7 b4 b1 erz d s h.bi ezr j un t y m u4 a5 x l;exact p17 Q0 18 erz u0 u5 u3 s h.bi ezr c5 j d t y m a5 x l;exact p17 Q0 19 a7 b5 d v0 s h.bi erz u0 u4 j ut t y m a5 x l;rcases alignedPay with b4|b4;exact p17 Q0 20 a7 erz d u4 s h.bi ezr b1 j un t y m b4 a5 x l;exact p17 Q0 21 b4 v0 d u0 s h.bi erz u5 u4 j ut t y m a5 x l;rcases alignedPay with b4|b4;exact p17 Q0 22 a7 erz j un s h.bi d b1 ezr u4 t y m b4 a5 x l;exact p17 Q0 23 b4 v0 u0 s h.bi erz u5 u4 j ut t y m d a5 x l;exact p17 Q0 24 a7 ez b3 b1 s h.bi n o erz j ut t y m a5 x l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
        exact vd7 Qb 0 vw u3 b1 n vr b3 u0 l
      ·rcases h.zero66 with n|n|n|n
       ·exact vd1 Q6 1 n j
       ·exact vd3 Q5 1 b2 n
       ·rcases h.vCases with o|⟨o,b8,d7,d2,d8,d9⟩
        ·rcases h.alignedZero73 a8 b2 with ⟨b5,alignedPay⟩|⟨⟨b5,c7⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q0 25 a7 erz b4 o s h.bi j re b1 ezr t y m u4 a5 x l;exact p17 Q0 26 b4 ut u5 s h.bi j erz d u3 t y m u0 a5 x l;rcases alignedPay with b4|⟨b4,c5⟩;exact p17 Q0 27 a7 erz u4 re s h.bi ezr b1 j un t y m b4 a5 x l;exact p17 Q0 28 c5 u5 u3 s h.bi ezr u0 j d t y m erz a5 x l;exact p17 Q0 29 a7 b5 d s h.bi erz u0 u4 j ut t y m v0 a5 x l;rcases alignedPay with b4|b4;exact p17 Q0 30 a7 erz d u4 s h.bi ezr b1 j un t y m b4 a5 x l;exact p17 Q0 31 u5 b4 d s h.bi erz u0 u4 j ut t y m v0 a5 x l;rcases alignedPay with b4|b4;exact p17 Q0 30 a7 erz d u4 s h.bi ezr b1 j un t y m b4 a5 x l;exact p17 Q2 0 u5 b4 d s h.bi erz u0 u4 j ut t y m v0 a5 x l
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
         exact vd7 Qb 1 u3 b1 o vr vw b3 u0 l
       ·exact p17 Q2 1 a7 ez u0 b1 s h.bi erz n b3 j ut t y m a5 x l
     ·exact vd1 Q6 0 j b1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩;exact vd1 Q6 0 j a8;exact p17 Q2 2 b1 u5 ez ezr j s h.bi b2 u3 t y m v6 a5 x l;rcases h.zero67plus with n|n|n|n|⟨n,b7⟩|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 1 b2 n;exact p17 Q0 1 a7 ezr d erz s h.bi v0 b3 j un t y m n a5 x l;exact p17 Q0 2 n erz u0 s h.bi v0 u3 j ut t y m u5 a5 x l;exact p17 Q2 3 n un erz s h.bi ezr u5 u0 j u4 t y m d a5 x l;exact p17 Q0 4 n u0 d ezr erz s h.bi u3 b3 j ut t y m a5 x l;exact p17 Q2 4 n u0 s h.bi u3 erz d ezr j t y m u5 a5 x l;exact p17 Q2 5 n j ezr u5 u0 s h.bi u3 erz t y m d a5 x l;rcases h.zero66 with n|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 1 b2 n;rcases h.zero67plus with o|o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;rcases h.zero67 with b5|b5|b5|⟨b5,c7⟩|b5|b5|b5;exact vd1 Q6 1 b5 j;exact vd3 Q5 0 b5 b2;exact p17 Q2 6 a7 u4 u3 erz s h.bi ezr b5 j d t y m o a5 x l;exact p17 Q2 7 a7 c7 u3 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q2 8 a7 b5 u3 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q2 9 b5 u4 u3 erz s h.bi ezr a7 j d t y m o a5 x l;exact p17 Q2 10 b5 u3 a7 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q2 11 o erz ez s h.bi u3 d j ut t y m u5 a5 x l;exact p17 Q2 12 u5 b8 erz ez s h.bi u3 u4 d j t y m ut a5 x l;exact p17 Q2 13 o erz u3 a7 s h.bi d u0 ezr j t y m u4 a5 x l;exact p17 Q2 14 o erz u3 u0 s h.bi ut u5 d j t y m u4 a5 x l;exact p17 Q2 15 o u3 u5 erz s h.bi ut u0 d j t y m u4 a5 x l;exact p17 Q2 16 a7 n d erz s h.bi v6 j un h.q.he.2 t y m ezr a5 x l;exact p17 Q0 14 a7 u0 ez d s h.bi erz b3 j ut t y m u4 a5 x l;rcases h.alignedZero73 a8 b2 with ⟨n,alignedPay⟩|⟨⟨n,b7⟩,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q2 17 a7 v0 ut u3 s h.bi n u4 j erz t y m o a5 x l;exact p17 Q2 18 o u5 d u3 s h.bi u0 erz j ut t y m a5 x l;rcases alignedPay with o|⟨o,b8⟩;exact p17 Q2 19 o b7 u4 n erz s h.bi ezr j d t y m u3 a5 x l;exact p17 Q2 20 u0 b8 u5 erz s h.bi ezr j d t y m u3 a5 x l;exact p17 Q0 19 a7 n d v0 s h.bi erz u0 u4 j ut t y m a5 x l;rcases alignedPay with o|o;exact p17 Q2 21 a7 n u3 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q0 21 o v0 d u0 s h.bi erz u5 u4 j ut t y m a5 x l;rcases alignedPay with o|o;exact p17 Q2 22 a7 n j d s h.bi u3 erz ezr u4 t y m o a5 x l;exact p17 Q0 23 o v0 u0 s h.bi erz u5 u4 j ut t y m d a5 x l;rcases h.alignedZero73 a8 b2 with ⟨n,alignedPay⟩|⟨⟨n,b7⟩,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q2 23 a7 v0 ut u3 s h.bi n u4 j erz t y m o a5 x l;exact p17 Q2 18 o u5 d u3 s h.bi u0 erz j ut t y m a5 x l;rcases alignedPay with o|⟨o,b8⟩;exact p17 Q2 24 a7 b7 u4 u3 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q2 25 b8 u5 u3 s h.bi ezr erz j d t y m u0 a5 x l;exact p17 Q0 29 a7 n d s h.bi erz u0 u4 j ut t y m v0 a5 x l;rcases alignedPay with o|o;exact p17 Q2 26 a7 n u3 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q0 31 u5 o d s h.bi erz u0 u4 j ut t y m v0 a5 x l;rcases alignedPay with o|o;exact p17 Q2 27 a7 n u3 u4 s h.bi ezr erz j d t y m o a5 x l;exact p17 Q2 0 u5 o d s h.bi erz u0 u4 j ut t y m v0 a5 x l
    ·exact p17 Q2 28 c1 v0 u3 az ez s h.bi v7 ezr v8 erz un t y m a5 l
   ·rcases h.fix with j|⟨j,b6,c1⟩
    ·rcases h.noGPay with b1|⟨b1,c4⟩|b1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩
      ·exact vd1 Q6 0 j a8
      ·exact p17 Q2 29 d h.so u5 u0 s h.b0 b2 v8 j ut t y m b1 a6 x l
      ·rcases h.zero67plus with n|n|n|n|⟨n,b7⟩|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 0 n b2;exact p17 Q2 30 ezr d erz s h.bi v0 b3 j un a7 t y m n a6 x l;exact p17 Q2 31 erz u0 s h.bi v0 u3 j ut n t y m u5 a6 x l;exact p17 Q1 0 u0 d s h.bi ezr erz b7 j u5 t y m u3 a6 x l;exact p17 Q1 1 u0 d ezr erz s h.bi u3 b3 j ut n t y m a6 x l;exact p17 Q1 2 d ezr u5 s h.bi u3 erz j n t y m u0 a6 x l;exact p17 Q1 3 d ezr u5 s h.bi u3 erz j n t y m u0 a6 x l
      ·rcases h.zero66 with n|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 1 b2 n;rcases h.zero67plus with o|o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;exact p17 Q1 4 u4 j s h.bi ezr erz un b1 d a7 t y m o a6 x l;exact p17 Q1 5 v0 u5 ut s h.bi u0 erz j o t y m u3 a6 x l;exact p17 Q1 6 b8 u0 u3 s h.bi erz d j ut u5 t y m u4 a6 x l;exact p17 Q1 7 u3 a7 u4 s h.bi erz d j ut o t y m u0 a6 x l;exact p17 Q1 8 u3 d u4 s h.bi erz u5 j ut o t y m u0 a6 x l;exact p17 Q1 9 u3 u5 u4 s h.bi erz d j ut o t y m u0 a6 x l;exact p17 Q1 10 n ez b1 s h.bi u0 b3 j ut a7 t y m erz a6 x l
      ·exact p17 Q1 11 u0 ez d s h.bi erz b3 j ut a7 t y m u4 a6 x l
      ·rcases h.vCases with n|⟨n,b7,c9,c6,d0,d1⟩
       ·rcases h.zero66 with o|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;rcases h.alignedZero73 a8 b2 with ⟨b5,alignedPay⟩|⟨⟨b5,c7⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q1 12 erz re b4 s h.bi ezr n b1 j a7 t y m u4 a6 x l;exact p17 Q1 13 b4 u3 d u5 s h.bi j erz ut t y m u0 a6 x l;rcases alignedPay with b4|⟨b4,c5⟩;exact p17 Q1 14 b4 b1 erz d s h.bi ezr j un a7 t y m u4 a6 x l;exact p17 Q1 15 erz u0 u5 u3 s h.bi ezr c5 j d t y m a6 x l;exact p17 Q1 16 b5 d v0 s h.bi erz u0 u4 j ut a7 t y m a6 x l;exact p17 Q1 17 b5 d v0 s h.bi erz u0 u4 j ut u5 t y m a6 x l;exact p17 Q1 18 b5 j d s h.bi u0 u4 erz v0 u5 t y m ut a6 x l;exact p17 Q1 19 ez b3 b1 s h.bi n o erz j ut a7 t y m a6 x l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
        exact vd7 Qb 0 vw u3 b1 n vr b3 u0 l
      ·rcases h.zero66 with n|n|n|n
       ·exact vd1 Q6 1 n j
       ·exact vd3 Q5 1 b2 n
       ·rcases h.vCases with o|⟨o,b8,d7,d2,d8,d9⟩
        ·rcases h.alignedZero73 a8 b2 with ⟨b5,alignedPay⟩|⟨⟨b5,c7⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q1 20 erz b4 o s h.bi j re b1 ezr a7 t y m u4 a6 x l;exact p17 Q1 21 b4 ut u5 s h.bi j erz d u3 t y m u0 a6 x l;rcases alignedPay with b4|⟨b4,c5⟩;exact p17 Q1 22 erz u4 re s h.bi ezr b1 j un a7 t y m b4 a6 x l;exact p17 Q1 23 u5 u3 s h.bi ezr u0 j d c5 t y m erz a6 x l;exact p17 Q1 24 b5 d s h.bi erz u0 u4 j ut a7 t y m v0 a6 x l;exact p17 Q1 25 b5 d s h.bi erz u0 u4 j ut u5 t y m v0 a6 x l;exact p17 Q1 26 b5 d s h.bi erz u0 u4 j ut u5 t y m v0 a6 x l
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
         exact vd7 Qb 1 u3 b1 o vr vw b3 u0 l
       ·exact p17 Q1 27 ez u0 b1 s h.bi erz n b3 j ut a7 t y m a6 x l
     ·exact vd1 Q6 0 j b1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩;exact vd1 Q6 0 j a8;exact p17 Q1 28 u5 ez ezr j s h.bi b2 u3 b1 t y m v6 a6 x l;rcases h.zero67plus with n|n|n|n|⟨n,b7⟩|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 1 b2 n;exact p17 Q2 30 ezr d erz s h.bi v0 b3 j un a7 t y m n a6 x l;exact p17 Q2 31 erz u0 s h.bi v0 u3 j ut n t y m u5 a6 x l;exact p17 Q1 29 un erz s h.bi ezr u5 u0 j u4 n t y m d a6 x l;exact p17 Q1 1 u0 d ezr erz s h.bi u3 b3 j ut n t y m a6 x l;exact p17 Q1 30 u0 s h.bi u3 erz d ezr j n t y m u5 a6 x l;exact p17 Q1 31 j ezr u5 u0 s h.bi u3 erz n t y m d a6 x l;rcases h.zero66 with n|n|n|n;exact vd1 Q6 1 n j;exact vd3 Q5 0 n b2;rcases h.zero67plus with o|o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 1 o j;exact vd3 Q5 1 b2 o;exact p17 Q3 0 u4 d erz s h.bi ezr v6 j un a7 t y m o a6 x l;exact p17 Q3 1 erz ez s h.bi u3 d j ut o t y m u5 a6 x l;exact p17 Q3 2 b8 erz ez s h.bi u3 u4 d j u5 t y m ut a6 x l;exact p17 Q3 3 erz u3 a7 s h.bi d u0 ezr j o t y m u4 a6 x l;exact p17 Q3 4 erz u3 u0 s h.bi ut u5 d j o t y m u4 a6 x l;exact p17 Q3 5 u3 u5 erz s h.bi ut u0 d j o t y m u4 a6 x l;exact p17 Q3 6 n d erz s h.bi v6 j un h.q.he.2 a7 t y m ezr a6 x l;exact p17 Q1 11 u0 ez d s h.bi erz b3 j ut a7 t y m u4 a6 x l;rcases h.alignedZero73 a8 b2 with ⟨n,alignedPay⟩|⟨⟨n,b7⟩,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q3 7 v0 ut u3 s h.bi n u4 j erz a7 t y m o a6 x l;exact p17 Q3 8 o u5 d u3 s h.bi u0 erz j ut t y m a6 x l;rcases alignedPay with o|⟨o,b8⟩;exact p17 Q3 9 b7 u4 n erz s h.bi ezr j d o t y m u3 a6 x l;exact p17 Q3 10 b8 u5 erz s h.bi ezr j d u0 t y m u3 a6 x l;exact p17 Q1 16 n d v0 s h.bi erz u0 u4 j ut a7 t y m a6 x l;exact p17 Q1 17 n d v0 s h.bi erz u0 u4 j ut u5 t y m a6 x l;exact p17 Q1 18 n j d s h.bi u0 u4 erz v0 u5 t y m ut a6 x l;rcases h.alignedZero73 a8 b2 with ⟨n,alignedPay⟩|⟨⟨n,b7⟩,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩|⟨n,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q3 11 v0 ut u3 s h.bi n u4 j erz a7 t y m o a6 x l;exact p17 Q3 8 o u5 d u3 s h.bi u0 erz j ut t y m a6 x l;rcases alignedPay with o|⟨o,b8⟩;exact p17 Q3 12 b7 u4 u3 s h.bi ezr erz j d a7 t y m o a6 x l;exact p17 Q3 13 b8 u5 u3 s h.bi ezr erz j d t y m u0 a6 x l;exact p17 Q1 24 n d s h.bi erz u0 u4 j ut a7 t y m v0 a6 x l;exact p17 Q1 25 n d s h.bi erz u0 u4 j ut u5 t y m v0 a6 x l;exact p17 Q1 26 n d s h.bi erz u0 u4 j ut u5 t y m v0 a6 x l
    ·exact p17 Q3 14 v0 u3 az ez s h.bi v7 ezr v8 erz un c1 t y m a6 l
  ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨a9,a5⟩
   ·rcases h.noGPay with j|⟨j,b6⟩|j;exact p17 Q3 15 d ez az v0 s h.bi j u0 v8 um v7 t y m a5 x l;exact p17 Q3 16 b6 v0 ez az u4 s h.bi erz u0 v7 ezr t y m a5 h.pay.floor l;rcases h.fix with b1|⟨b1,c4,c3⟩;rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩|⟨a8,b2,b3,a7⟩;exact vd1 Q6 1 a8 b1;exact p17 Q3 17 j u5 ez ezr b1 s h.bi b2 u3 t y m v6 a5 x l;exact p17 Q3 18 a7 erz d u0 s h.bi v0 u5 b1 ut t y m a5 x l;exact p17 Q3 19 a7 ezr ez erz s h.bi d b1 un h.q.he.2 t y m u5 a5 x l;exact p17 Q3 20 a7 u0 d erz s h.bi b3 ez b1 ut t y m u4 a5 x l;exact p17 Q3 21 a7 j ez erz s h.bi ezr v6 b1 t y m u5 a5 x l;exact p17 Q3 22 a7 erz ez v6 s h.bi ezr b1 u3 t y m u5 a5 x l;exact p17 Q3 23 c3 v0 ez az u4 s h.bi erz u0 v7 t y m ezr a5 j l
  ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨a9,a5⟩
   ·rcases h.noGPay with j|⟨j,b6⟩|j;exact vd8 Qc 0 az u3 j v0 h.b0 d u0 h.so l;exact p17 Q3 24 b6 v0 ez az u4 s h.bi erz u0 v7 ezr t y m a5 h.pay.floor l;exact p17 Q3 25 j ez az v0 s h.bi erz d v7 t y m ezr a5 x l
  ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨a9,a5,a6⟩|⟨a9,a5,a6⟩|⟨a9,a5⟩;exact p16 Q9 4 kz kwz v6 s h.bi ez uk v8 v7 t a5 m uv a6 x l;exact p16 Q9 5 kz kwz v6 s h.bi ez uk v8 v7 t y m uv a6 x l;exact p16 Q9 6 ez kwz s h.bi v6 uk v8 uv v7 t y m kz a5 x a9
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.he.2
  have o:=h.q.hL
  have d:=h.q.hX
  have u1:=h.pay.pos
  have u2:=h.q.hc
  have u3:=h.q.hv.2
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,s⟩|⟨l,s⟩|⟨l,s,c2⟩|⟨l,s,c2⟩|⟨l,s⟩;rcases hf with j|j;exact p17 Q3 26 t j x h.q.hK h.so u2 h.bi u3 u1 n o d s uv jetCost m hg;exact p18 Q4 0 l j x h.so h.q.ha u2 h.b0 t h.q.hv.1 u1 av n o d s jetCost m hg;rcases h.far1 hg more l with j|j;rcases hf with y|y;exact p17 Q3 27 h.so l u3 t u2 h.b0 x y u1 uv n o j s jetCost m hg;exact p18 Q4 1 h.so l x h.q.hv.1 t u2 h.b0 av y u1 n un o j s jetCost m hg;exact p17 Q3 28 h.so l u3 t gr x h.b0 cm u1 uv n o d s jetCost m j;rcases id hp with j|⟨j,a5⟩|j;exact vd3 Q5 2 j l;rcases hf with y|y;exact p17 Q3 29 u1 h.so y x t u2 h.b0 hg u3 uv n a5 d c2 jetCost m l;exact p18 Q4 2 u1 h.so y h.q.he.1 her t u2 h.b0 av hg un n a5 d c2 jetCost m j;exact p18 Q4 3 hw u5 ie x her gr h.bi av cm t uv n o d c2 jetCost m j;exact p18 Q4 4 hw u5 ie av x her gr h.bi n cm uv t o d c2 jetCost m l;exact p18 Q4 5 hw u5 ie av x her gr h.bi uv cm t n o d s jetCost m l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.2
  have u2:=h.q.hc
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨l,a5⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 0 hk o h.so h.q.ha j u2 h.b0 s u5 x av n l hX wax1 a5 lmu m hg;exact p18 Q4 6 h.so hk h.q.hv.2 s j u2 h.b0 o x uv n l hX wax1 a5 lmu m hg
   ·obtain ⟨l,a5,d,b9⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 1 hk o h.so h.q.ha j u2 h.b0 s u5 x av n wax3 l hg b9 xmu m wax1;exact p18 Q4 7 h.so hk h.q.hv.2 s j u2 h.b0 o x uv n wax3 l hg b9 xmu m wax1
   ·obtain ⟨l,a5,d,b9⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 2 hk o h.so h.q.ha l u2 h.b0 s u5 x av n hg j xmu b9 lmu m wax3;exact p18 Q4 8 h.so hk h.q.hv.2 s l u2 h.b0 o x uv n hg j xmu b9 lmu m wax3
   ·obtain ⟨l,a5,d⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Qa 3 hk ur h.so ie j g0x0 h.b0 s ue x av n d cm xmu re lmu m wax2
    ·have b1:=j
     rcases splitGap53 h.modT (by decide) (0) with a8|a8
     ·rcases h.vCases with a1|⟨a1,b7,c9,c6,d0,d1⟩
      ·exact p17 Q3 30 h.q.hK hk ue a1 g0x0 h.bi h.q.hs s x a8 d cm wax0 ur wax1 m wax2
      ·have vr:=hv a1
       exact p17 Q3 31 h.so hk g0x0 h.b0 s o x uv a8 d cm wax0 rv a1 wax1 m wax2
     ·exact p17 Q8 0 h.so hk re a8 s g0x0 h.q.hK h.q.he.1 x n un d cm wax0 rv wax1 wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with l|l;rcases nu with j|j;exact p20 Qd 0 hk o h.so h.q.ha l u5 h.b0 s cm x av n y hX xmu3 lmu3 y3 j m g0x0;exact p20 Qd 1 cm hk j rv l h.so h.b0 ue h.q.he.1 xmu3 n y s re x av y3 lmu3 m g0x0;rcases nu with j|j;exact p20 Qd 2 cm hk l u5 j h.so h.b0 un o xmu n xmu3 s lmu y av y3 x m g0x0;exact p19 Qa 4 h.so hk s l ur h.b0 cm x ue n y rv xmu3 lmu3 uv y3 j m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.q.hv.1
  have u1:=h.pay.pos
  have u6:=h.q.he.2
  have u7:=h.q.hi
  have v0:=h.q.hc
  have v1:=h.q.he.1
  have v3:=high.w2
  have v4:=h.q.hv.2
  have v5:=h.q.ha
  have v9:=h.q.hp
  have y6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u8 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 Qc 1 hw l h.b0 v4 u0 h.so v5 wax0 hg
   ·exact vd8 Qc 2 u0 hw v4 v5 h.so h.b0 wax0 l hg
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨s,m,a6⟩
    ·exact p18 Q4 9 hw l u8 u0 h.so v5 v0 h.b0 av hg la u1 wax1 d wax2 a6 n wax0
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨s,m⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases h.uCases with o|⟨o,c4,c3,d3,d4⟩;rcases splitGap53 v9 (by decide) (14) with t|t;rcases step53 r (28) with a1|a1;exact vd8 Qc 3 h.so l u0 v5 a1 h.b0 v4 hg wax0;rcases h.vCases with a4|⟨a4,b8,d7,d2,d8,d9⟩;exact p18 Q4 10 hg a1 av u1 la v0 h.b0 a4 o wax0 l j x d wax1 m n t;exact vd6 Qe 0 hg t d2 wax0 b8 l u6;exact p17 Q8 1 t g0x0 h.so u7 cm h.b0 wax0 u1 uv j x d wax1 o m n ie;rcases step53 r (30) with t|t;exact p18 Q4 11 u0 l u6 h.so c3 u1 v0 t wax0 hg h.b0 um j x d wax1 m n;exact p17 Q8 2 u6 t j cm uv g0x0 h.b0 wax0 h.so u7 u0 x d wax1 u1 m n;rcases splitGap53 v9 (by decide) (14) with o|o;exact p18 Q4 12 j l o u0 u8 v0 h.b0 un hg u1 la h.so x d wax1 m av wax0;exact p17 Q8 3 j g0x0 u6 u7 u8 h.b0 wax0 u1 un o x d wax1 h.so m cm ie
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨s,m,a6,b9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases h.uCases with o|⟨o,c4,c3,d3,d4⟩;rcases step53 r (25) with t|t;exact p18 Q4 13 t l h.b0 u0 v5 v0 h.so u1 hg la av j wax1 wax2 wax3 b9 n wax0;rcases h.vCases with a1|⟨a1,b7,c9,c6,d0,d1⟩;rcases splitGap53 v9 (by decide) (12) with a4|a4;exact vd2 Qg 0 t u6 a4;exact p17 Q8 4 a4 u7 h.so o cm g0x0 h.b0 a1 v1 u1 j wax1 wax2 wax3 b9 n wax0;exact p18 Q4 14 u6 h.so u7 o b7 u1 v0 av h.b0 hg l j wax1 wax2 wax3 b9 n wax0;rcases step53 r (27) with t|t;exact p18 Q4 15 u0 l h.so c3 v0 u6 t hg u1 um j wax1 wax2 wax3 h.b0 b9 n wax0;exact p17 Q8 5 t u6 u0 u1 u7 g0x0 h.b0 uv h.so cm j wax1 wax2 wax3 b9 n wax0;exact p18 Q4 16 u8 l h.b0 h.so la j v0 v1 u1 hg un wax1 wax2 wax3 b9 av wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨s,m,a6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases h.uCases with o|⟨o,c4,c3,d3,d4⟩;rcases step53 r (22) with t|t;rcases splitGap53 v9 (by decide) (10) with a1|a1;exact vd9 Qf 0 v4 u0 a1 v5 l u6 h.b0 hg h.so wax0;exact vd9 Qf 1 ie l u0 t v5 h.so h.b0 hg a1 wax0;rcases h.vCases with a1|⟨a1,b7,c9,c6,d0,d1⟩;exact p17 Q8 6 u6 u7 t o g0x0 h.b0 a1 cm u1 h.so j x wax1 wax2 a6 n wax0;rcases splitGap53 v9 (by decide) (11) with a4|a4;exact vd6 Qe 1 l b7 u6 c6 hg a4 wax0;exact p18 Q4 17 l y6 a1 uv cm u7 g0x0 h.bi a4 ie j x wax1 wax2 b7 a6 n wax0;rcases splitGap53 v9 (by decide) (11) with t|t;exact vd9 Qf 2 h.so h.b0 u0 c3 l t u6 hg v4 wax0;rcases step53 k (21) with a1|a1;exact p17 Q8 7 u0 u1 h.so g0x0 h.b0 a1 ie t um j x wax1 wax2 cm a6 n wax0;exact p18 Q4 18 a1 t l c3 v0 h.bi uv hg u7 c4 j x wax1 wax2 u1 a6 n wax0;rcases step53 r (22) with o|o;exact p18 Q4 19 j u0 u8 v5 l v0 h.b0 u1 hg h.so un la x wax1 wax2 a6 o wax0;exact p18 Q4 20 j l u8 h.so u1 la v0 h.b0 hg u7 un o x wax1 wax2 a6 av wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨s,m,a6,b9⟩|⟨s,m,a6⟩|⟨s,m,a6⟩|⟨s,m⟩|⟨s,m,a6,b9⟩|⟨s,m,a6⟩|⟨s,m,a6,_⟩|⟨s,m⟩;exact vd3 Q5 25 s wax0;exact vd3 Q5 26 s wax0;exact vd3 Q5 9 s wax0;exact vd3 Q5 15 s wax0;exact vd3 Q5 20 s wax0;exact vd3 Q5 24 s wax0;exact vd3 Q5 27 s wax0;rcases h.mains60 high with ⟨j,b6⟩|⟨j,b6,c1,c0⟩|⟨j,b6,c1,c0⟩|⟨j,b6,c1,c0,d5⟩|⟨j,b6,c1,c0,d5⟩;exact p18 Q4 21 b6 v3 v4 y6 ie g0x0 h.bi lm cm u8 av x d y7 uv m l wax0;rcases step53 p (213) with o|o;exact p18 Q4 22 c0 u0 l u6 b6 g0x0 h.bi cm ie j ut x d y7 o m n wax0;rcases h.vCases with t|⟨t,b2,b3,a7,e0,e1⟩;rcases step53 e (0) with a1|a1;exact p18 Q4 23 u7 b6 a1 v5 l g0x0 h.bi cm ie c0 j ut x d y7 m n wax0;rcases step53 k (34) with a4|a4;exact p18 Q4 24 o a4 lm v3 l a1 g0x0 h.bi av cm j v4 x d y7 m n wax0;exact p18 Q4 25 t a1 a4 v5 l g0x0 h.bi cm c1 c0 j ut x d y7 m n wax0;exact p18 Q4 26 u6 t cm l v3 v4 g0x0 h.bi c0 uv j x d y7 b2 m n wax0;rcases h.vCases with o|⟨o,c4,c3,d3,d4,e2⟩;exact p18 Q4 27 c0 cm lm g0x0 h.bi u6 b6 o j ut x d y7 l m n wax0;exact vd6 Qe 2 u7 c1 v3 u6 o c4;exact p18 Q4 28 c0 u0 cm l ie b6 g0x0 h.bi v1 lm j ut x d y7 m n wax0;exact p18 Q4 29 c0 cm v1 b6 l g0x0 h.bi u0 lm j ut x d y7 ie m n wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨s,m⟩
     ·rcases h.mains60 high with ⟨j,b6⟩|⟨j,b6,c1,c0⟩|⟨j,b6,c1,c0⟩|⟨j,b6,c1,c0,d5⟩|⟨j,b6,c1,c0,d5⟩;exact p18 Q4 30 b6 av v4 v3 ie g0x0 h.bi cm l lm u8 x d wax1 uv m y6 ge8;exact p18 Q4 31 c0 l b6 lm u0 g0x0 h.bi cm u6 v3 j ut x d wax1 m n ge8;exact p18 Q7 0 c0 u6 cm high.w5 v4 g0x0 h.bi v3 ut uv j x d wax1 l m n ge8;exact p18 Q7 1 c0 lm v1 l ie b6 g0x0 h.bi u0 cm j ut x d wax1 m n ge8;exact p18 Q7 2 c0 u0 cm b6 v1 g0x0 h.bi l lm j ut x d wax1 ie m n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb2 g0x0 with s|⟨s,m⟩|s;exact p18 Q7 3 u0 l la g0x1 u7 s h.b0 v1 h.so u1 av u8 x d y y3 n g0x0;exact p18 Q7 4 h.so u7 av g0x1 l la h.b0 u1 g0x0 v1 u8 u0 m d y y3 n s;exact p18 Q7 5 u1 s u7 lm g0x1 l ie h.bi g0x0 v3 av u8 x d y uv y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb3 g0x0 with s|⟨s,m,a6⟩|s;exact p18 Q7 6 u0 g0x1 la s u7 l h.b0 v1 h.so u1 av u8 x d y y3 n g0x0;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p18 Q7 7 u1 g0x1 u7 av la l lm h.b0 v1 g0x0 j h.so m a6 y y3 n s;exact p18 Q7 8 j g0x1 av la l v3 h.b0 u8 g0x0 un u1 m a6 y y3 v1 s;exact p18 Q7 9 s g0x0 uv lm l ie y6 h.bi cm v3 av u8 x d y u6 y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   exact p18 Q7 10 av u0 la v3 g0x1 lm h.b0 u7 h.so u1 u8 un x d y y3 n cm

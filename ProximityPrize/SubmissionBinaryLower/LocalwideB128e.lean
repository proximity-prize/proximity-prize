import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0A
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0xe0d998cf7e3e250123516
def w1:_I:=0x1517f8c49d6d0ccf747ce
def w2:_I:=0x922f22d1b611ffb25c0ea
def w3:_I:=0x49bb5c36d972bd247a8e0
def w4:_I:=0xc5a2eb639a9194e830a000
def w5:_I:=0xbed5b5199d081eccd9fc1
def w6:_I:=0x3075bf6f45894167bf6600
def w7:_I:=0x3f47ea4dd847266e5d76a
def w8:_I:=0x7e7cbf9be80b40949a000
def w9:_I:=0x280a0cff63565f4dec400
def wa:_I:=0x2a28cca6e7aba6f0369f42
def wb:_I:=0x1b68d68752235ff17142be
def wc:_I:=0xdd3214a48c58376d6faa0
def wd:_I:=0x250e8c22acfb4beb891e000
def we:_I:=0x23c811f4cd7185c668df43
def wf:_I:=0x91613e4dd09bc4373e3200
def wg:_I:=0x629aed072616af69202400
def wh:_I:=0xc034986e5fc292e882c000
def wi:_I:=0x3f3e5fcdf405a04a4d000
def wj:_I:=0x781e26fe2a031de9c4c00
def wk:_I:=-0x3af16d81524214d9d67dac
def wl:_I:=0x17b763ed3b821c1bdce000
def wm:_I:=0x601a4c372fe14974416000
def wn:_I:=0x2786fbe0b883842e702000
def wo:_I:=0x2762a0c4490cc77c755800
def wp:_I:=0x52619370918126925cb000
def wq:_I:=0x2b57d898c3858411ed4800
def wr:_I:=0x51de6d68203bd55d21e00
def ws:_I:=0x1204ee4a58fa3dc5cc42000
def wt:_I:=0x1473d63d896bdeb08082000
def wu:_I:=0x820789ca4a908c35c7d800
def wv:_I:=0x127d0c71572440e3b606c00
def ww:_I:=0x7694f3a2298a8c8b506000
def wx:_I:=0x3ba2c898011289a0041ec5
def wy:_I:=0x4643ffc0d7736b905b096e
def wz:_I:=0x6977dbd71321400d46706
def wA:_I:=0x2daebae188e59fe7bcc492
def wB:_I:=0x170a8cd123f3db1b664c60
def wC:_I:=0x3dc2e98f204d7e888f32000
def wD:_I:=0x16277a6e691730360201800
def wE:_I:=0x905eaaf2010c576411950
def wF:_I:=0xc83240fcf0afdc859d400
def wG:_I:=0x25896c2f6d20f9590d7c00
def wH:_I:=0x13c6793853963c027d3512
def wI:_I:=0x890c30a49ab0dfb7364db6
def wJ:_I:=0x451fa6736bdb915232e520
def wK:_I:=0xb948bcad60e87b99ad96000
def wL:_I:=0x81670aed38efcdb42de3d1
def wM:_I:=0xd2cbff42865a42b1111c4a
def wN:_I:=0x2639f1c24181c6bc1b2a00
def wO:_I:=0x5eeb7fc56b80649b19ccb73
def wP:_I:=0xb2e859c803379ce00c5c4f
def wQ:_I:=-0xbed5b5199d081eccd9fc1
def wR:_I:=0x23c883fdc3853e1983700
def wS:_I:=0x13c5c3a223392de257bc800
def wT:_I:=0x245b1c6f76bcb1fac800
def wU:_I:=0x8934e8ce8baf946195e200
def wV:_I:=0x11fb667f7de3a66d9980000
def wW:_I:=0x5ab43b9e2486027b16900
def wX:_I:=0xd301842056272b43524e00
def wY:_I:=0xf724ba51b48373b7161000
def wZ:_I:=-0xb0d44883f6c63e8d837904
def w00:_I:=0x7846d95387d9717216c800
def w01:_I:=0x1245e45a36c23ff64b81d4
def w02:_I:=0xfb8e742f7ba8500e0557f
def w03:_I:=0x3b4a79d114c54645a83000
def w04:_I:=0xf24cbd2c5bae4706bcfe00
def w05:_I:=0x2b3b33622dec92a5d8b200
def w06:_I:=0x3da0d42477ce2da1b416800
def w07:_I:=0x127693c262050cb18d3d904
def w08:_I:=-0x627869620ac59908469dac
def w09:_I:=0x2719ea8b6a1f4e187fc800
def w0a:_I:=-0x126b723869b4a684130745c
def w0b:_I:=0x3af16d81524214d9d67dac
def w0c:_I:=0xf08db2a70fb2e2e42d9000
def w0d:_I:=0x49aee059810671fea58a800
def w0e:_I:=0x1c944eda2e14e773dcff800
def w0f:_I:=0x213b72f9e478e7406295e00
def w0g:_I:=0x2d1a917f52f18a8ac88b000
def w0h:_I:=0x2b551df7515aea10ce02200
def w0i:_I:=0x87789afdf63a33e893c2000
def w0j:_I:=0x32124210bee83e71f594800
def w0k:_I:=0x30e306bb61bac510ff54000
def w0l:_I:=0x770bba53023bdded1d94000
def w0m:_I:=0x7627e24cdb265675600800
def w0n:_I:=0x1f9f2fe6fa02d02526800
def w0o:_I:=0x16f31710e9da5a54c689800
def w0p:_I:=0xe66e8a30a14459a49dea00
def w0q:_I:=0x187314123282e40976fca00
def w0r:_I:=0x1276d6a190fef5798de43d1
def w0s:_I:=-0x4da9c68266fa42ad9976b0
def w0t:_I:=0x3d5b82b89c439c118186000
def w0u:_I:=0x1ed06a123be716d0da0b400
def w0v:_I:=0x138cf545b50fa70c3fe400
def w0w:_I:=0x24a7254c28f169747b72000
def w0x:_I:=0xd09f9e1bc4a164818b3200
def w0y:_I:=0xc535da0e4c2d5ed2404800
def w0z:_I:=0x132c98d9b0d520c57879e000
def w0A:_I:=0x55bcec8e8a3eb65b96fe800
def w0B:_I:=0x284e8916390e090a538ee00
def w0C:_I:=0x63b258edad6ab5c127c1a00
def w0D:_I:=0x1a0378942c6443c28237200
def w0E:_I:=0x66432f33af1b5972828a000
def w0F:_I:=0xd6f8307685a0303712fa00
def w0G:_I:=0x2e0ac30b0406fc33427ce26
def w0H:_I:=0x24fa18e2ae4881c76c0d800
def w0I:_I:=0x3e4bbf069897a24d550f800
def w0J:_I:=0x177b32347dc472c6fc78600
def w0K:_I:=0xc8eaa60343008c49c0ba00
def w0L:_I:=0xe637a17036a7831900200
def w0M:_I:=0x32f99208d98983d8e79800
def w0N:_I:=0x3add687bc661102fb7d800
def w0O:_I:=0xf89c7d6c741b18c1183800
def w0P:_I:=0x4f0df7c17107085ce04000
def w0Q:_I:=0xfcf97f37d01681293400
def w0R:_I:=0x3bb78b2663297c5b988800
def w0S:_I:=0xd115818bbb979492a81800
def w0T:_I:=0x2d6e63785130ad51436fa00
def w0U:_I:=0x153c6ff0f4ca576275f9c6e
def w0V:_I:=0x193cdec93af5a69ec530a00
def w0W:_I:=0x501419fec6acbe9bd8800
def w0X:_I:=0x838e3eae6fee6845e827a4
def w0Y:_I:=0x62aaaf02d3f2ce346e1dbb0
def w0Z:_I:=0x36d1ad0ea446bfe2e2857c
def w10:_I:=0xca371bae38982abbfdd000
def w11:_I:=0x3577010f31f40d517cee00
def w12:_I:=0xaf513a120b45670f2178be
def w13:_I:=0x2e9d578455c514a4348a800
def w14:_I:=0x24bb988c27a433989882800
def w15:_I:=0x137d81e7c49e6021db87b00
def w16:_I:=0x3606a6be785dbd6ce990800
def w17:_I:=0x200eaecdaf43e7c4b01e00
def w18:_I:=0x2a9f886a478d0142679d00
def w19:_I:=0x676ae72c72aaacbbd15800
def w1a:_I:=0x33f2691eb6d01bae9a9a800
def w1b:_I:=0x27554c73bea223e50f58600
def w1c:_I:=0x14de89138ac6afee1fa9600
def w1d:_I:=0x77dc27a214b72ecd216800
def w1e:_I:=0x2d5a74a29b54bd229b6200
def w1f:_I:=0x4bedb2b5d86c50d7d27300
def w1g:_I:=0x7948275873c10dfa6dd500
def w1h:_I:=0x17842af4cb201662a4d800
def w1i:_I:=0xafcca1b5ca5cee283a1600
def w1j:_I:=0x345dc347e39649882e6150
def w1k:_I:=0x8a2049210c14f499c776a72
def w1l:_I:=0xe0e5197f3898fca53b5800
def w1m:_I:=-0x2d1a917f52f18a8ac88b000
def w1n:_I:=0x3c106fa27deccde8a8dc000
def w1o:_I:=0xa7da7b30f56e4a3e639800
def w1p:_I:=0xbdd7bee988d5734b1863e
def w1q:_I:=0x21d3ed1f7e3527e81668400
def w1r:_I:=0x74525aaeaa54ff0b30f096
def w1s:_I:=-0x16167e79d1fb9b012b99b04
def w1t:_I:=0x13379e5e83a7c28f0d01000
def w1u:_I:=0xd6797aebe618062ac98600
def w1v:_I:=0x55b52f1fb1fb44c7d9200
def w1w:_I:=0xe682afe61220dcaba7e00
def w1x:_I:=0x130c5664b390baae2000800
def w1y:_I:=0x540b614821be35ad1ae800
def w1z:_I:=0x13ff88c0a32fa75beedc800
def w1A:_I:=0x4228c24101cf27035bf800
def w1B:_I:=0x37f6de21f44b28102bc000
def w1C:_I:=0x6307fe5c747ae57f107c00
def w1D:_I:=0x125f48402a583449d9a1e00
def w1E:_I:=0x28ce2fe0a3b02670412800
def w1F:_I:=0x3093d3ed1e85ddacad0c00
def w1G:_I:=0x12a2deaf8055cb0201499d9
def w1H:_I:=0x4bb7fb1ddca676321b0f600
def w1I:_I:=0x3e8fb44f0b36f4e9c12400
def w1J:_I:=0x15f53fec4354119d1c72f26
def w1K:_I:=0x20f574b335fa640426031e
def w1L:_I:=0xe469a667ac7c1f86afd6da
def w1M:_I:=0x7334c015b3c34788ff7de0
def w1N:_I:=0x134ce8fcba18378aacbfa000
def w1O:_I:=0x3828cb712efb0907f1500
def w1P:_I:=0xb209495e4455e8ea4ce2c80
def w1Q:_I:=0x5e39074d786b69b227b6680
def w1R:_I:=0x6443e23618076d31a07b4c0
def w1S:_I:=0xfa547fec8a4517e24b3180
def w1T:_I:=0xa8181f1f56c83dc698c340
def w1U:_I:=0x3606a6be785dbd6ce99080
def w1V:_I:=0xe912b595acd9673506b4800
def w1W:_I:=0x2417aabc804315d904654
def w1X:_I:=0x11bc8e6093d9f758a064200
def w1Y:_I:=0x5191ca5b05074ace087200
def w1Z:_I:=0x21ad6b7fde655c20bd86a00
def w20:_I:=0xe368ec18cc993f16638a00
def w21:_I:=0x1fe8ee4bd8b9bb51c3625d1
def w22:_I:=0x242f9f3a193ac0f8ebe42f
def w23:_I:=0x13a95de533e2c28e83ed200
def w24:_I:=0xa87d3481244076cca5e000
def w25:_I:=0x31c1b59f09558a574e21600
def w26:_I:=0x802dfb28c0a2b77185ed0
def w27:_I:=0x622c9ae39cf606201b70200
def w28:_I:=0x1685f17ae764cbbb1314700
def w29:_I:=0x1f6c42039246278db96b900
def w2a:_I:=0xfb4843aaf77f0a4c48130
def w2b:_I:=0xf2485abf02cfd927650600
def w2c:_I:=0x18964d9221bbe1fa4657ca0
def w2d:_I:=0xba30b4ab3b7e440b077d00
def w2e:_I:=0x3817a613c751951c5d8900
def w2f:_I:=-0x127693c262050cb18d3d904
def w2g:_I:=0x53032f95eb7fc4f2583000
def w2h:_I:=0x8e1720bc5912f02d083400
def w2i:_I:=0x1f027ffb089924002ab4a00
def w2j:_I:=0x32f7445b234866cf4e4a00
def w2k:_I:=0x215d328b043a9d918819400
def w2l:_I:=-0x874fb47df8d49fa059a1000
def w2m:_I:=0x4b3f44db7ae7d1b7b0c5000
def w2n:_I:=0x18aaabc0b4fcb38d1b876ec
def w2o:_I:=0x738dcdf1b3f5dac20453e00
def w2p:_I:=0xe78a48bf926a3a9fd6d9000
def w2q:_I:=-0x23c811f4cd7185c668df43
def w2r:_I:=0x620c76547392bf14e56ec2
def w2s:_I:=0xcfd30505b32e0b0b82495e
def w2t:_I:=0x5f39e5179c767631e5abc0
def w2u:_I:=0x4747623d121f90ec221688
def w2v:_I:=0x5671d5cd01b85c6fbf9138
def w2w:_I:=0x25fc165dbc2f1b08002b38
def w2x:_I:=0xbeb40cc7e39c3c7a244af8
def w2y:_I:=0x814df79cba98891976dba8
def w2z:_I:=0x9106dedfb2530e1a573127
def w2A:_I:=0xab22819c0b74f61a83aff0
def w2B:_I:=0xca0fea91a031df11a80a00
def w2C:_I:=0x38aeac43cf961ada69d800
def w2D:_I:=0x33764ce25d0071af211e4f8
def w2E:_I:=0x38a9d8d71e23cd4420ea00
def w2F:_I:=0xd819225600e3f893a09600
def w2G:_I:=0x10743d81ee813879641967d
def w2H:_I:=0x3aa6dfd11f2ef524bfac00
def w2I:_I:=0x2734084a332c6bdb7f84800
def w2J:_I:=0x2c24e7c64a3cdc614d88800
def w2K:_I:=0x32e6e11da99dfaefb0eec00
def w2L:_I:=0x307442fb80df0fd20359001
def w2M:_I:=0xc4de59b40a7d99b5798e600
def w2N:_I:=0x1909562ed0abc289b1292400
def w2O:_I:=0xa2a8d4cd838ee32c8fc400
def w2P:_I:=0x39173fccaf0dc76549f7a96
def w2Q:_I:=0x55b1629ebf8b040ac93b4e
def w2R:_I:=0x251df7d73f3a91ec495fb6a
def w2S:_I:=0x12b89269ed362206431e0e0
def w2T:_I:=0x322e5dc44a3ef6cef458a000
def w2U:_I:=-0xef74ccdd5e2c74b4f75e8ac
def w2V:_I:=0x1e0837d13ef666f4546e000
def w2W:_I:=0x1115d4775eb1e7f0f94700
def w2X:_I:=0xf4cba0b4691918dd9b100
def w2Y:_I:=0x6266a5d775ae9fd245d1c00
def w2Z:_I:=0x234b52fc08a60acc3f49c00
def w30:_I:=0x303cbde83ca1397ca850100
def w31:_I:=0x8daefd40898a7112869c700
def w32:_I:=0x476c3e515b030895e5f00
def w33:_I:=0x22d8a7ac017445579c89a00
def w34:_I:=0x4f49dca78e65f61b1b70600
def w35:_I:=0x113f8e7dfcbbb75a15000
def w36:_I:=0x2dfed14ff749e8f038000
def w37:_I:=0x1806603cca29fda821a600
def w38:_I:=0xb21d393752fc49cd329000
def w39:_I:=0x4799da61d38bd3fa0f9000
def w3a:_I:=0xab6a5e3f63f6898fb2400
def w3b:_I:=0x4d3b7a398869142936e5000
def w3c:_I:=-0x374256a93d1df38c3915d14
def w3d:_I:=-0x36298ab007330c5f115f414
def w3e:_I:=0x25ae3953831231959073000
def w3f:_I:=0x24041ced7e7d776841b5800
def w3g:_I:=0x32feb5cb4aef4733dcf000
def w3h:_I:=0x4615045ed83a22b5503200
def w3i:_I:=-0x894d4ca33e42ba5f135904
def w3j:_I:=0x4808de534b27a73be21600
def w3k:_I:=0x11db0f9456c0c225797c00
def w3l:_I:=0x12a9a6011f2843736ba07e00
def w3m:_I:=0xb56cb76ffb79c77132ba200
def w3n:_I:=0xa62bb0ca67bc872543dbe00
def w3o:_I:=0x18333cde78722a220347400
def w3p:_I:=0x1272a0cdaeaf5ff22230a00
def w3q:_I:=0x1576ef90566718e284889c00
def w3r:_I:=0x627869620ac59908469dac
def w3s:_I:=0xd39954254f97d703d04a00
def w3t:_I:=0x1b303f915804109559116
def w3u:_I:=0x74503a957ae7c6eacc5600
def w3v:_I:=0x962387716ffac47d27a00
def w3w:_I:=0x1040f13949521186b8fb000
def w3x:_I:=0x1dbfd7e779d620872890200
def w3y:_I:=0x13d1e3b62284f61c8787a00
def w3z:_I:=0x2db0b506c461854f45b2a00
def w3A:_I:=0x198cf2e339bc535d6109200
def w3B:_I:=0x8c0a0d0a2366240942e800
def w3C:_I:=0x7ce9a2f3c88ccedff5ba00
def w3D:_I:=0xf58ef446fc1daecdeb1800
def w3E:_I:=0x233a099416bff8bdf99dac
def w3F:_I:=0x6a393fc68ff58f220492ea
def w3G:_I:=0x1baf76820e9f20d048e3e6
def w3H:_I:=0x185761e81ce10e61fbd93d1
def w3I:_I:=-0x136a71a099be90ab665dac
def w3J:_I:=0x2930c9b848c093492e5800
def w3K:_I:=0x16bd759970b07235bc30800
def w3L:_I:=0x24b69fcea3bad7ab9b800
def w3M:_I:=0xf50dd571736ba073870e00
def w3N:_I:=0xa1a416020e229739481800
def w3O:_I:=-0xb2e859c803379ce00c5c4f
def w3P:_I:=-0x954ecebd8c486e67c83c6c1
def w3Q:_I:=0x14a72d2b55cf83bd05567b6
def w3R:_I:=0x8b7e8c751f5162e354f4a0
def w3S:_I:=0xba3deffe2a20157610ac58
def w3T:_I:=0x94e7699363702615edf7cc
def w3U:_I:=0x28dcb1b05984513ed27a58
def w3V:_I:=0xa8a3329b9eae9bc0da7d08
def w3W:_I:=0x46b43178433be576f8c8e8
def w3X:_I:=0x2f8fa3cd32c37a58ed2ec
def w3Y:_I:=0x3b536ba8fac2b407779f36
def w3Z:_I:=0x1361aa080791226c6c1acec
def w40:_I:=0x7175e637087ffe3c7aab84
def w41:_I:=0x1122c3581dabc441467314
def w42:_I:=0x5d887c8f4631e4755c3000
def w43:_I:=0x1aa4a14e530f2cc11d20108
def w44:_I:=0x9e535d63f432a626067b08
def w45:_I:=0x1fb517de21d7a6e5f3748
def w46:_I:=0x89161ac0ed5e220a3398a
def w47:_I:=0x20537de72ea622465db6ea
def w48:_I:=0x7dedecf99d32454db15584
def w49:_I:=0x360648958038fe24e82580
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rmV,rmW],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[ryW,ryX,r4w],[1,1,1]⟩]
theorem Qb:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q3:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[rc0,rth,rti,r5q,rkS,rtj],[2,10,1,-6,12,-6]⟩]
theorem Qf:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r2m,rpx,ryY,r7,r2,r27,ryZ],[4,12,4,4,28,12,-1]⟩,⟨[r75,r95,riD,rch,rcV,rfS,riE],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Qc:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r44,r8,rU,r7,rbp,r3,rtk,rb8,rkT],[-6,8,6,6,2,2,10,12,1]⟩,⟨[r44,r8,rg,r7,rk3,rhS,rtl,rb8,rkT],[-6,14,2,6,2,6,10,12,1]⟩]
theorem Qa:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,r27,r9g,r7q,r2,r7,rz0,rcV,riF,rtm],[2,2,-2,4,8,2,2,4,2,1]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,reU,r7f,r7q,reV],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,reY,r9z,reZ,rf0],[16,6,-6,2,6,14,2,12,6,1]⟩]
theorem Qe:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r3f,r0F,rx,r6,rc,r1,rl,r2,r5,rP,r7,ro,rh,rF,r1b,r0],[1,w0s,wg,wu,wg,w5,w6,w10,w8,w9,w11,w0,w1,w2,w3,w4]⟩,⟨[r3f,r0F,rx,r6,rc,r1,rl,r2,r5,rP,r7,ro,rh,rF,r0B,r0],[1,w0s,wg,wu,wg,w5,w6,w10,w8,w9,w11,w0,w1,w2,w3,w4]⟩,⟨[r3f,r0F,rx,r6,rc,r1,rl,r2,r5,rP,r7,ro,rh,r19,r1b,r0],[1,w0s,wg,wu,wg,w5,w6,w10,w8,w9,w11,w0,w1,w2,w3,w4]⟩,⟨[r3f,r0F,rx,r6,rc,r1,rl,r2,r5,rP,r7,ro,rh,r19,r0B,r0],[1,w0s,wg,wu,wg,w5,w6,w10,w8,w9,w11,w0,w1,w2,w3,w4]⟩,⟨[r3f,rk,r0n,r1,rl,r2,r0b,r5,ri,r9,rv,r1V,r0p,r0J,r0y,r0,r5I],[3,w0t,w0H,we,wf,w0I,w0J,wl,w0K,wj,wa,w7,wb,w0L,wc,wd,w12]⟩,⟨[r3f,rk,r0n,r1,rl,r2,r0b,r5,ri,r9,rv,r1V,r0p,r0J,r0B,r0,r5I],[3,w0t,w0H,we,wf,w0I,w0J,wl,w0K,wj,wa,w7,wb,w0L,wc,wd,w12]⟩,⟨[r3f,rk,r0n,r1,rl,r2,r0b,r5,ri,r9,rv,r1V,r19,r0J,r0y,r0,r5I],[3,w0t,w0H,we,wf,w0I,w0J,wl,w0K,wj,wa,w7,wb,w0L,wc,wd,w12]⟩,⟨[r3f,rk,r0n,r1,rl,r2,r0b,r5,ri,r9,rv,r1V,r19,r0J,r0B,r0,r5I],[3,w0t,w0H,we,wf,w0I,w0J,wl,w0K,wj,wa,w7,wb,w0L,wc,wd,w12]⟩,⟨[r3f,rk,r0n,r1,rl,r2,r0b,r5,ri,r9,rv,r1V,rci,r0J,rhe,r0,r8g],[3,w0t,w0H,we,wf,w0I,w0J,wl,w0K,wj,wa,w7,wb,w0L,wc,wd,0x93e8638ab922071db03600]⟩]
theorem Q9:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r3f,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,rL,rD,rA,rl,rz],[1,wR,wS,wo,wT,wU,w5,w4,wV,wW,wX,wo,w0,w1,w2,w3,w6,w08]⟩,⟨[r3f,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,rD,r0B,rl,rz],[1,wS,wo,wT,wU,w5,w4,wV,wW,wX,wo,wR,w0,w1,w2,w3,w6,w08]⟩,⟨[r3f,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,rA,rl,rz],[1,wS,wo,wT,wU,w5,w4,wV,wW,wX,wo,wR,w0,w1,w2,w3,w6,w08]⟩,⟨[r3f,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,r0B,rl,rz],[1,wS,wo,wT,wU,w5,w4,wV,wW,wX,wo,wR,w0,w1,w2,w3,w6,w08]⟩,⟨[r3f,r14,ru,r0I,r12,r01,r1,rl,r3n,r6,r7,r8,rv,rL,rD,rb,rA,rz],[1,wR,wS,wU,wT,wo,w5,w6,wW,wV,wX,wo,w0,w1,w2,w4,w3,w08]⟩,⟨[r3f,ru,r0I,r12,r01,r1,rl,r3n,r6,r7,r8,r14,rv,rL,rD,rb,r0B,rz],[1,wS,wU,wT,wo,w5,w6,wW,wV,wX,wo,wR,w0,w1,w2,w4,w3,w08]⟩,⟨[r3f,r0t,rn,rk,rc,rP,r1,rl,r1H,rg,rx,rv,rL,rD,r2,rA,r0,rz],[3,w8,w13,w14,w15,wj,we,wf,w16,w17,w18,wa,w7,wb,w19,wc,wd,w1s]⟩,⟨[r3f,rn,rk,rc,rP,r1,rl,r1H,rg,rx,r0t,rv,rL,rD,r2,r0B,r0,rz],[3,w13,w14,w15,wj,we,wf,w16,w17,w18,w8,wa,w7,wb,w19,wc,wd,w1s]⟩,⟨[r3f,r2x,rc,r7,r6,r1,rl,ru,r0S,rP,rg,rv,rL,rD,rK,rA,r0,rz],[1,wi,0xb66fc5a4a0a2ca0b42e000,0x8417e77b5496df986cd600,0x7d0a204399d95ee58d3000,w5,w6,0xc74cb93b2acea402eed800,0x156d4bc7ec7ed131f64800,w9,0xa7a9b13af5183544457800,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r1x,r6,re,r1,rl,ru,r8,r3,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,wi,0xc83d2872477025db6b4d00,wp,w5,w6,0xa6f4489c56357f70fd4b00,w09,0x46a2affd4b43cfbb93cd00,wm,wg,w0,w1,w2,wn,w3,w4,wk]⟩,⟨[r3f,r7K,rP,r6,r1,rl,rc,rn,re,r8,rg,rv,rL,rD,r7,rA,r0,rz],[1,wi,w9,w0M,w5,w6,0x9daede2d93a9daa3d02800,ww,0x3539baf207a1e357c7000,wn,w0m,w0,w1,w2,0x10d68f884b86714298e600,w3,w4,wk]⟩,⟨[r3f,r3u,re,r7,rc,r4,r1,rl,r6,r3,r0S,r9,rv,rL,rD,rA,r0,rz],[1,wi,wp,0x1258772ad571f0e87a9c600,w0N,0x253ce3bb69803944898800,w5,w6,w0O,0xb1df6d733e4fd2d0f89000,w03,0x27bd848b5fb59f39684c00,w0,w1,w2,w3,w4,wk]⟩,⟨[r3f,r1k,re,r8,r1,rl,r3,r6,rP,rc,r7,rv,rL,rD,rn,rA,r0,rz],[3,w0n,wY,w2H,we,wf,0x1509ef6f615f434aba19400,w2I,wj,wv,0x371dd8c07f089cdd8ce5a00,wa,w7,wb,w0P,wc,wd,wZ]⟩,⟨[r3f,r1y,re,rn,r6,r7,r1,rl,r3,rP,r8,rv,rL,rD,rc,rA,r0,rz],[3,w0Q,wY,wn,w2J,0x40ff97b8ad297de928eda00,we,wf,0x19faceeb786fb3d0881d400,wj,w2H,wa,w7,wb,wv,wc,wd,wZ]⟩,⟨[r3f,r6,r7,re,r1,rl,ru,rn,r4,r9,r2x,rv,rL,rD,r8,r0B,r0,rz],[1,w1t,w1u,wp,w5,w6,w0R,wn,wm,wg,wi,w0,w1,w2,w09,w3,w4,wk]⟩,⟨[r3f,r00,r8,r3,r6,r1,rl,rc,r1v,rP,r7,rv,rL,rD,rK,rA,r0,rz],[5,w1v,0x20e4ab5fb03369b247d1400,0x3f361fbfc4754ef9325e200,0x57f6d49aa9a53e296cd5800,wx,w04,w0u,w1w,wF,0x5d5bedadaae1d79d4ab0e00,wy,wz,wA,w1x,wB,wC,w0a]⟩,⟨[r3f,r00,r1K,r3,r8,r1,rl,rc,r6,rP,r7,rv,rL,rD,rK,rA,r0,rz],[5,w1v,w1w,0x92f7e85d8359b40f705a00,w2K,wx,w04,w0u,w1a,wF,w1b,wy,wz,wA,w1x,wB,wC,w0a]⟩,⟨[r3f,r00,r1p,r3,r8,r1,rl,rc,r6,rP,r7,rv,rL,rD,rK,rA,r0,rz],[5,0xc8f68712bb0bb31dad100,0x734157f309106e55d3f00,0x6ef37ce1908491949e1f00,0x29e5c63eace8b250fc60000,wx,w04,w0u,w1a,wF,w1b,wy,wz,wA,0xa0b3b85b6db720f6b71c00,wB,wC,w0a]⟩,⟨[r3f,r1w,r8,r3,r6,r1,rl,rc,r00,rP,r7,rv,rL,rD,rK,rA,r0,rz],[65,0x1cd055fcc2441b9574fc00,0x283b738c3a39b2cee9302400,0x60e6a99e82f3acbfc7e4400,0x27f4aeb1355bc4563079d800,w2L,w2M,w2N,w1y,w2O,0x1b74c0ae8c8918dac2306e00,w2P,w2Q,w2R,0xe59e2d5f24eee99a36e9000,w2S,w2T,w2U]⟩,⟨[r3f,r1t,r8,r00,r3,r1,rl,rc,r6,rP,r7,rv,rL,rD,rK,rA,r0,rz],[5,0x10770c906f0258e7b0900,0x3054472718459d0b7d58400,0x76a348408ffff6973a400,0x88ad80833df83c7ea20000,wx,w04,w0u,w1a,wF,w1b,wy,wz,wA,0x1079bc6e22385cc9ec6a000,wB,wC,w0a]⟩,⟨[r3f,r1x,r6,rk,r8,r3,r1,rl,r4,r7,r9,rv,rL,rD,rn,rA,r0,rz],[1,wi,w0o,wp,w09,w1z,w5,w6,wm,w1c,wg,w0,w1,w2,wn,w3,w4,wk]⟩,⟨[r3f,rn,r1a,r4,r8,r1,rl,r3,r6,r7,r9,rv,rL,rD,rk,rA,r0,rz],[1,wn,wi,wm,w0m,w5,w6,0x52cea4c5dfe55ca84d0800,w0S,0x60bea9f45955e5cb59d600,wg,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r3u,rx,r00,r1,rl,r4,re,r6,r7,r9,rv,rL,rD,r8,rA,r0,rz],[1,w0n,0x974ada2dfbcaaf5abb000,w0n,w5,w6,wm,0x2ada978fd8fda263ec9000,w0S,0x3937ae13a0d2619ce9b600,wg,w0,w1,w2,0x943a308ab3ed2fae247800,w3,w4,wk]⟩,⟨[r3f,r1k,r6,re,r1,rl,r7,rn,r3,rc,r9,rv,rL,rD,r8,rA,r0,rz],[3,w0n,w2I,wY,we,wf,0x362d9c7282b496a1b95c200,w0P,0x1491d1486335402cd054800,ws,wj,wa,w7,wb,w1A,wc,wd,wZ]⟩,⟨[r3f,r1y,r3,rn,r6,r1,rl,r4,re,r7,r9,rv,rL,rD,r8,rA,r0,rz],[3,w0Q,w1d,wn,w2J,we,wf,ws,wY,0x1c057ed5fee0fc21bce0200,wv,wa,w7,wb,wD,wc,wd,wZ]⟩,⟨[r3f,r00,r2N,rk,r6,r1,rl,r2,rP,rg,rx,rv,rL,rD,rc,rA,r0,rz],[1,wi,ww,w03,w0M,w5,w6,0xae8bd1c41dd5b49b7c2000,w9,w1e,w1f,w0,w1,w2,w1g,w3,w4,wk]⟩,⟨[r3f,rc,rk,r6,r1,rl,r2,rP,rg,rx,r00,rv,rL,rD,rn,r0B,r0,rz],[1,w1g,w03,w0M,w5,w6,w1B,w9,w1e,w1f,wi,w0,w1,w2,ww,w3,w4,wk]⟩,⟨[r3f,r2y,r4,r3,r0S,r1,rl,r6,rk,r7,r9,rv,rL,rD,r8,rA,r0,rz],[1,wi,wm,w1h,w03,w5,w6,w0O,wp,w1i,wg,w0,w1,w2,w0N,w3,w4,wk]⟩,⟨[r3f,r4,r3,r0S,r1,rl,r6,rk,r7,r9,r2y,rv,rL,rD,r8,r0B,r0,rz],[1,wm,w1h,w03,w5,w6,w0O,wp,w1i,wg,wi,w0,w1,w2,w0N,w3,w4,wk]⟩,⟨[r3f,r02,r8,rc,r3,r1,rl,ru,r1v,r9,r6,rv,rL,rD,rK,rA,r0,rz],[5,0x2ada978fd8fda263ec900,0x21acdda0ad24198ecd6e800,w2V,0x19bd1f78d6a2e10e04d8a00,wx,w04,0x32eb6258b3edf4f9d574100,w2W,wF,0x2bbd99f06f9eea8f3457f00,wy,wz,wA,0x1811f4278efe73b5d5b9600,wB,wC,w0a]⟩,⟨[r3f,rn,r1x,rk,r7,r3,r1,rl,r8,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,wn,wi,wp,w1c,w1z,w5,w6,w09,wm,wg,w0,w1,w2,w0o,w3,w4,wk]⟩,⟨[r3f,r7,re,r1,rl,r8,r1v,r3,r4,r9,rn,rv,rL,rD,r6,r0B,r0,rz],[1,w1c,wp,w5,w6,w09,wi,0xed96f899a1794f2c911800,wm,wg,wn,w0,w1,w2,w0o,w3,w4,wk]⟩]
theorem Q0:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r3f,r02,r2,rk,rc,r1,rl,r0j,r1v,rg,rP,rv,rL,rD,r0r,rA,r0,rz],[5,w2X,w2Y,w2Z,w30,wx,w04,w31,w32,w33,wF,wy,wz,wA,w34,wB,wC,w0a]⟩,⟨[r3f,r2,rk,rc,r1,rl,r0j,r1v,rg,rP,r02,rv,rL,rD,r0r,r0B,r0,rz],[5,w2Y,w2Z,w30,wx,w04,w31,w32,w33,wF,w2X,wy,wz,wA,w34,wB,wC,w0a]⟩,⟨[r3f,r1K,r6,r7B,r3,r1,rl,r8,rc,rP,r7,rv,rL,rD,rK,rA,r0,rz],[5,w1w,w1a,w1v,0x118e301ff09724f87b39c00,wx,w04,w2K,w0u,wF,w1b,wy,wz,wA,w1x,wB,wC,w0a]⟩,⟨[r3f,r1a,r6,r8,r3,r1,rl,rn,rc,rP,r7,rv,rL,rD,re,rA,r0,rz],[1,wi,w0S,w0v,w1C,w5,w6,wn,wg,w9,w1D,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r1K,r6,r8,r3,r1,rl,rn,rc,rP,r7,rv,rL,rD,re,r0B,r0,rz],[1,wi,w0S,w0v,w1C,w5,w6,wn,wg,w9,w1D,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r02,r1p,r7,ru,r1,rl,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,w35,w36,w37,w0R,w5,w6,w38,w0m,wm,wg,w0,w1,w2,w39,w3,w4,wk]⟩,⟨[r3f,r1p,r7,ru,r1,rl,r6,r8,r4,r9,r02,rv,rL,rD,re,r0B,r0,rz],[1,w36,w37,w0R,w5,w6,w38,w0m,wm,wg,w35,w0,w1,w2,w39,w3,w4,wk]⟩,⟨[r3f,r1w,r8,r3,r6,r1,rl,rc,r02,rP,r7,rv,rL,rD,rK,rA,r0,rz],[125,0x445751dd7ac79fc3e51c00,0x536e3a2554dde80a639c1400,0x13390eb1dca0968658e99400,0x4bd3f1dab00d92c583ab3800,0x5d2e596d81acf70a067013d,0x17a97e7954f404efa874ce00,0x3025a5bc7d9913a654b19400,w1y,0x138ce858b3812c890c5b400,0x32c7a2aa3eae271f4c2db600,0x6dca3f9d50a458118e3ebbe,0xa4cb47800de3f414be0f96,0x4761040065e6c9da16f3242,0x24f1333125baa1bcb434e000,0x24007c06c82d065acfd7560,0x60808cefa27915b55fbe2000,-0x1cc7e278252a442e5dbb5cfc]⟩,⟨[r3f,r1k,r8,ru,re,r1,rl,r6,rn,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w0n,wD,w1E,wY,we,wf,w0w,w0P,ws,wv,wa,w7,wb,w0x,wc,wd,wZ]⟩,⟨[r3f,r8,ru,re,r1,rl,r6,rn,r4,r9,r1w,rv,rL,rD,r7,r0B,r0,rz],[3,wD,w1E,wY,we,wf,w0w,w0P,ws,wv,w0n,wa,w7,wb,w0x,wc,wd,wZ]⟩,⟨[r3f,r1t,r8,r3,r6,r1,rl,rc,r02,rP,r7,rv,rL,rD,rK,rA,r0,rz],[65,w2W,0x2abe426da7f08f52c40c9400,0xbdd5666581f9aae7504e800,0x2a34f568f489167ddd9d8800,w2L,w2M,w2N,0x33e76f9c3efffbe2297c00,w2O,0x1ff54e1e0ae3bd2a1c77ce00,w2P,w2Q,w2R,0x12e3bc137a7bcaf453e9d800,w2S,w2T,w2U]⟩,⟨[r3f,r1y,r8,ru,r6,r1,rl,rn,re,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w0Q,wD,w1d,w0w,we,wf,wn,wY,ws,wv,wa,w7,wb,w0x,wc,wd,wZ]⟩,⟨[r3f,r8,ru,re,r1,rl,r6,rn,r4,r9,r1t,rv,rL,rD,r7,r0B,r0,rz],[3,wD,w1d,wY,we,wf,w0w,wn,ws,wv,w0Q,wa,w7,wb,w0x,wc,wd,wZ]⟩,⟨[r3f,r09,r8,rc,r3,r1,rl,ru,r1v,r9,r6,rv,rL,rD,rK,rA,r0,rz],[15,w3a,0x726ae83efb3b8f6ba238800,0x5a18a773bce334dcfd4a000,0x440267da9c4a254696b6f00,wP,w0T,0x93bc8947405c25e5caa3500,w1F,wG,0x818c43e5b062d755b5ca300,wM,wH,wI,w3b,wJ,wK,w3c]⟩,⟨[r3f,rn,r1x,rk,r6,r7,r1,rl,r8,r4,r9,rv,rL,rD,r3,rA,r0,rz],[1,wn,wi,wp,w0o,w1c,w5,w6,w09,wm,wg,w0,w1,w2,w1z,w3,w4,wk]⟩,⟨[r3f,r09,r1K,r8,r3,r1,rl,rc,r6,rP,r7,rv,rL,rD,rK,rA,r0,rz],[15,w3a,w1F,0xaccb1a646a90d4ede9afc00,0x23ed2d2ba1025b7a6945000,wP,w0T,0x5c713e36b3b544728e21c00,0x9bd73b5c2470530bcfcf800,wG,0x75ffe55b3be66baf2e09200,wM,wH,wI,w3b,wJ,wK,w3c]⟩,⟨[r3f,r1a,r3,r8,rn,r1,rl,rc,r6,rP,r7,rv,rL,rD,re,rA,r0,rz],[1,wi,w1C,w0v,wn,w5,w6,wg,w0S,w9,w1D,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r09,r1p,r7,ru,r1,rl,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,0x12f91cbdc934e3497d800,0x2c4543102ad0bd00cf800,0x2c81d9726648e7631a9600,0x41a56421b20a03628fc000,w5,w6,0xb6f7194ac211155e887800,w0m,wm,wg,w0,w1,w2,wp,w3,w4,wk]⟩,⟨[r3f,r1w,r6,r3,r8,r1,rl,rc,r09,rP,r7,rv,rL,rD,rK,rA,r0,rz],[95,w1F,0x39e45045f2b4ab8dda128800,0xca3bca5e267e8a92ab3ec00,0x4465ba726a2ea99e2c803c00,0x46d14e348146036e04e489f,0x11fbb20a4acdef458006da00,0x24977df5a7226b1802ed5c00,w1y,0xedbbad2c5dd0d5deaabc00,0x271e31ac659b9ffd072f1200,0x5370bfb4ffd90fbb6c1b32a,0x7d3e550f66b77c0fc3a572,0x363f7debd290ade330296d6,0x1e9235b6c5feed5050655000,0x1b5c87385ab19430897ab20,0x49577559f65c06422a0b6000,-0x15df97a2fd8685bcd698a2d4]⟩,⟨[r3f,r1k,r8,r7,ru,r1,rl,r6,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[3,w0n,wD,w0x,w1E,we,wf,w0w,w0P,ws,wv,wa,w7,wb,wY,wc,wd,wZ]⟩,⟨[r3f,r1t,r6,r3,r8,r1,rl,rc,r09,rP,r7,rv,rL,rD,rK,rA,r0,rz],[25,0x6127a7da3d0bbb595a180,0x103bc0d9992108a690504800,0x3e6853a7bb459157adcba00,0x11ffd2bfcb19c0d8c857a400,w1G,w1H,0x9a12125b2b8372144238400,0x19f3b7ce1f7ffdf114be00,w1I,0xc4aa7e42b92ab3794cb9e00,w1J,w1K,w1L,0x80b8765fe359cc44b0d3000,w1M,w1N,-0x5c193b1a108740945f245cc]⟩,⟨[r3f,r1y,r8,re,ru,r1,rl,r6,rn,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w0Q,wD,wY,w1d,we,wf,w0w,wn,ws,wv,wa,w7,wb,w0x,wc,wd,wZ]⟩,⟨[r3f,r0t,rk,r2,r1,rl,rc,rP,rg,rx,r09,rv,rL,rD,rn,r0B,r0,rz],[15,w1O,w1P,w1Q,wP,w0T,w1R,wG,w1S,w1T,w1U,wM,wH,wI,w1V,wJ,wK,w3d]⟩,⟨[r3f,r8,rk,r12,ru,r1,rl,r6,r7,r9,r0t,rv,rL,r19,rc,rA,r0,rz],[3,w1A,w3e,ww,w3f,we,wf,w3g,w3h,wj,w8,wa,w7,wb,ws,wc,wd,w3i]⟩,⟨[r3f,r8,rk,r12,ru,r1,rl,r6,r7,r9,r0t,rv,rL,r19,rc,r0B,r0,rz],[3,w1A,w3e,ww,w3f,we,wf,w3g,w3h,wj,w8,wa,w7,wb,ws,wc,wd,w3i]⟩,⟨[r3f,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,r38,r0l,r0y,rl,r1L],[1,wR,wS,wo,wT,wU,w5,w4,wV,wW,wX,wo,w0,w1,w2,w3,w6,w08]⟩,⟨[r3f,r14,ru,rb,r12,r01,r1,rl,r3n,r6,r0I,r8,rv,r38,r0l,r7,r0y,r1L],[1,wR,wS,w4,wT,wo,w5,w6,wW,wV,wU,wo,w0,w1,w2,wX,w3,w08]⟩,⟨[r3f,r0t,rn,rk,rc,rP,r1,rl,r1H,rg,rx,rv,r38,r0l,r2,r0y,r0,r1L],[3,w8,w13,w14,w15,wj,we,wf,w16,w17,w18,wa,w7,wb,w19,wc,wd,w1s]⟩,⟨[r3f,r2x,r6,r7,re,r1,rl,ru,rn,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,wi,w1t,w1u,wp,w5,w6,w0R,wn,wm,wg,w0,w1,w2,w09,w3,w4,wk]⟩,⟨[r3f,r00,rc,rk,r6,r1,rl,r2,rP,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[1,wi,w1g,w03,w0M,w5,w6,w1B,w9,w1e,w1f,w0,w1,w2,ww,w3,w4,wk]⟩,⟨[r3f,r2y,r4,r3,r0S,r1,rl,r6,rk,r7,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,wi,wm,w1h,w03,w5,w6,w0O,wp,w1i,wg,w0,w1,w2,w0N,w3,w4,wk]⟩,⟨[r3f,r02,r0t,rk,r2,r1,rl,rc,rP,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[25,w3j,w3k,w3l,w3m,w1G,w1H,w3n,w1I,w3o,w3p,w1J,w1K,w1L,w3q,w1M,w1N,-0x5684c63bb56b03e8a92d9cc]⟩]
theorem Q1:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r3f,r09,r0t,rk,r2,r1,rl,rc,rP,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[15,w1U,w1O,w1P,w1Q,wP,w0T,w1R,wG,w1S,w1T,wM,wH,wI,w1V,wJ,wK,w3d]⟩,⟨[r3f,r14,ru,r8,r12,r0I,r1,rl,rb,r3n,r7,r01,rv,r2V,r0l,r0y,r6,r1Z],[1,wR,wS,wo,wT,wU,w5,w6,w4,wW,wX,wo,w0,w1,w2,w3,wV,w3r]⟩,⟨[r3f,r14,ru,r0I,r12,r7,r1,rl,r3n,r6,r8,r01,rv,r2V,r0l,rb,r0y,r1Z],[1,wR,wS,wU,wT,wX,w5,w6,wW,wV,wo,wo,w0,w1,w2,w4,w3,w3r]⟩,⟨[r3f,r0t,rn,rk,rc,rP,r1,rl,r1H,rg,rx,rv,r2V,r0l,r2,r0y,r0,r1Z],[3,w8,w13,w14,w15,wj,we,wf,w16,w17,w18,wa,w7,wb,w19,wc,wd,0x16167e79d1fb9b012b99b04]⟩,⟨[r3f,r2x,r6,r7,re,r1,rl,ru,rn,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,wi,w1t,w1u,wp,w5,w6,w0R,wn,wm,wg,w0,w1,w2,w09,w3,w4,w0b]⟩,⟨[r3f,r00,rc,rk,r6,r1,rl,r2,rP,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[1,wi,w1g,w03,w0M,w5,w6,w1B,w9,w1e,w1f,w0,w1,w2,ww,w3,w4,w0b]⟩,⟨[r3f,r2y,r4,r3,r0S,r1,rl,r6,rk,r7,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,wi,wm,w1h,w03,w5,w6,w0O,wp,w1i,wg,w0,w1,w2,w0N,w3,w4,w0b]⟩,⟨[r3f,r02,r0t,rk,r2,r1,rl,rc,rP,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[25,w3j,w3k,w3l,w3m,w1G,w1H,w3n,w1I,w3o,w3p,w1J,w1K,w1L,w3q,w1M,w1N,0x5684c63bb56b03e8a92d9cc]⟩,⟨[r3f,r09,r0t,rk,r2,r1,rl,rc,rP,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[15,w1U,w1O,w1P,w1Q,wP,w0T,w1R,wG,w1S,w1T,wM,wH,wI,w1V,wJ,wK,0x36298ab007330c5f115f414]⟩,⟨[r30,r2,r1c,rj,r2z,r1,rl,re,r5,r9,rG,r7D,r6l,ri,r0G,r0,r0v],[1,0xd89a95c53c02a2ed8dd200,w0y,wt,wu,w5,w6,w3s,w8,w9,w0,w1,w2,wh,w3,w4,0xfd174dddc59a6e03850c6e]⟩,⟨[r30,rd,r6Y,rj,r2,re,r1,rl,r1c,r5,ri,r9,rG,r7D,r17,r0G,r0,r0v],[1,wq,w3t,wt,w05,wN,w5,wr,w0c,w8,wh,w9,w0,w1,w2,w3,w4,w0U]⟩,⟨[r30,rd,rz,re,r2,r1,rl,rj,r1c,r5,ri,r9,rG,r4P,r17,r0G,r0,r0v],[1,wq,w1W,wN,w05,w5,wr,wt,w0c,w8,wh,w9,w0,w1,w2,w3,w4,w0U]⟩,⟨[r30,r5,rd,rf,rj,r67,r33,rl,rY,r2,ri,r9,rh,r9k,r17,r0G,r0,reb],[1,w8,wq,wN,0xfe50ade1017c9c94239dd1,0x6f26a7b9d6c3152fffac2f,wL,wr,w5,w1X,wh,w9,w0,w1,w2,w3,w4,w3t]⟩,⟨[r30,rx,r7,r1o,r0z,rq,rd,rU,r5,r9,r7t,rY,r7P,r9l,r6a,ra,r0,r62],[1,wt,w3u,w3v,wL,w0s,wu,wh,w8,w9,w3,w5,w2,w0,w3w,w1Y,w4,w1]⟩,⟨[r30,rd,rx,rU,rf,r0z,rl,rq,r5,r9,r7t,rY,r7P,r9l,r6h,rj,r0,r62],[1,wq,w0c,wh,w0p,wL,wr,wE,w8,w9,w3,w5,w2,w0,w3x,w3y,w4,w1]⟩,⟨[r30,r0d,r8k,r0I,r0z,rl,rj,rf,r5,rfx,r6a,r7t,rY,r7P,r9l,rq,r0,r62],[1,w0y,w1Z,w9,wL,w6,w3z,w0V,w8,w0y,w3A,w3,w5,w2,w0,w1j,w4,w1]⟩,⟨[r30,rq,rx,rr,r0z,rl,r2,r5,r9,r7t,rY,r7P,r9l,r7X,rj,r3M,r0,r62],[1,w1j,w0W,w0V,wL,w6,w3B,w8,w9,w3,w5,w2,w0,wu,wu,wh,w4,w1]⟩,⟨[r30,rb3,rf,r2,r0z,rl,rd,r5,ri,r9,r7t,rY,r7P,r9l,rq,rj,r0,r62],[1,w0c,wN,w1X,wL,wr,wq,w8,wh,w9,w3,w5,w2,w0,wE,w3C,w4,w1]⟩,⟨[r30,rd,rl,rj,r0z,r8A,rY,r2,r5,rU,rb,rG,r0l,r0y,r0I,r07,rr,r4l],[1,wq,wr,0x56afb131870b0823da9000,wL,w0c,w5,w3D,w8,w0y,w4,w0,w1,w2,0xc8238c3390c6fadd0f6400,w3,w0p,w1W]⟩,⟨[r30,rj,rf1,r2,rd,rU,r0z,rl,rr,rY,r5,r9,rh,rD,rA,r0G,r0,r5s],[1,wt,w0c,w3D,wq,wh,wL,wr,w0p,w5,w8,w9,w0,w1,w2,w3,w4,w1W]⟩]
theorem Q4:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r30,r2i,r1O,rj,rd,rX,r1,ra,r2,rp,r5,rP,r7,rG,r7D,r6l,r0G,r0,r0v],[15,0xc64b1fbdba57a5130a8a00,0x874fb47df8d49fa059a1000,w0z,w0A,w0d,wP,w0B,w0C,w06,ww,wG,w0D,wM,wH,wI,wJ,wK,w1k]⟩,⟨[r30,rd,r2i,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,rG,r7D,r17,r0G,r0,r0v],[5,w0e,0x6fc7c5761c582c436af292,w0E,w0f,w0f,wx,w0F,w0g,w0g,wn,wF,w0d,wy,wz,wA,wB,wC,w0G]⟩,⟨[r30,rd,rz,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,rG,r4P,r17,r0G,r0,r0v],[5,w0e,w0X,w0E,w0f,w0f,wx,w0F,w0g,w0g,wn,wF,w0d,wy,wz,wA,wB,wC,w0G]⟩,⟨[r30,r1q,r0q,rf,rj,r67,r33,rl,rp,rY,r2,ri,r9,rG,r9k,r17,r0G,r0,r1Z],[1,w1l,w8,w20,w21,w22,wL,w6,w8,w5,w23,w24,w9,w0,w1,w2,w3,w4,0x272e8838f4446b24df7516]⟩,⟨[r30,r1q,r0q,rf,rp,rj,r67,r33,rl,r9,rY,ri,r2,rG,r2Q,r17,r0G,r0,rbc],[1,w1l,w8,w20,w8,w21,w22,wL,w6,w9,w5,w24,w23,w0,w1,w2,w3,w4,w3E]⟩,⟨[r30,r1q,r0q,rf,rp,rj,r67,r33,rl,ri,rY,r2,r9,rG,r4P,r17,r0G,r0,r3W],[1,w1l,w8,w20,w8,w21,w22,wL,w6,w24,w5,w23,w9,w0,w1,w2,w3,w4,w3E]⟩,⟨[r30,rd,rq,re,r2,rT,r1,rl,rj,r5,ri,r9,rf2,rbF,r0y,r79,r0G,r0,r0v],[1,wq,wE,wN,w05,w00,w5,wr,wt,w8,wh,w9,w3F,w1,w2,w0,w3,w4,w0U]⟩,⟨[r30,rd,rq,re,r2,r1,rl,rj,r5,ri,r9,r9m,rf3,r0v,r0B,rT,r07,r0,r9A],[1,wq,wE,wN,w05,w5,wr,wt,w8,wh,w9,w1,w00,w0U,w2,w00,w3,w4,w0]⟩,⟨[r30,rd,rq,re,r2,red,r1,rl,rj,r5,ri,r9,r0v,rT,r0B,r79,r07,r0,r62],[1,wq,wE,wN,w05,w3F,w5,wr,wt,w8,wh,w9,w0U,w00,w2,w0,w3,w4,w1]⟩,⟨[r30,rd,rq,r2,rr,rT,r0z,rl,rj,r5,r9,r7t,rY,r7P,r9l,r81,r0d,r0,r62],[1,wq,wE,w0W,w0p,w00,wL,wr,wt,w8,w9,w3,w5,w2,w0,w00,wh,w4,w1]⟩,⟨[r30,rd,rq,re,rT,r0z,rl,r2,rj,r5,ri,r9,r7t,rY,r7P,r9l,r81,r0,r62],[1,wq,wE,wN,w00,wL,wr,w05,wt,w8,wh,w9,w3,w5,w2,w0,w00,w4,w1]⟩,⟨[r30,r5W,r7,r9,rp,r1E,rj,r1,ra,rd,r0v,rm,r5,rh,rhf,r17,r07,r0,r1L],[21,w0q,0x49593c369788ac1c64f5e00,0x348d310f32615d16461400,0x541702b049e52045b934000,0x6e3c646a1c91eccfdc13200,0x13f442ea2294757aaae96e00,0xfa787db19e1aa86cde1ad5,0xb071f92a1a4054aee70d000,0x1393bb97ec60a0e75a1ca00,0xcb2808025851b1a7e071906,-0xc253671a66770d159547200,0xa603bb7ca08ec4c30a2000,0x1271d989055b190917e5ace,w3G,0xbfddddb33ef79f9a18d332,0x60c5e907fd66983fe0da60,0x10365d4f2badf1370bfd2000,0x276c5ade3aaf28faa4bcee4]⟩,⟨[r30,r5,r6h,rcj,re,r1E,r0z,rtn,r4l,rU,rY,rm,r9,rG,r0l,r0y,r07,r0,rj],[1,w8,0x24eab53be61e75ca6da8000,w1Y,0x132e26db52447e71cd43e00,0x183adfb7a2c4a0b3dfb300,0x50f14b7df3668c4c6e7dd1,0xacfafa56a968be1e609500,0xd1770d1f8e592620b9854,wh,w5,-0x183adfb7a2c4a0b3dfb300,w9,w0,w1,w2,w3,w4,0x12f028420f3f94a54286d00]⟩,⟨[r30,r5,r2,rU,r8A,r0z,rl,r3,rr,r4l,rm,r9,rG,r0l,r0y,r3G,r07,r0,rY],[1,w8,0x14c3ea5788328b6f1c5a800,wh,w0e,w3H,w6,wu,w0V,w3I,wu,w9,w0,w1,w2,wu,w3,w4,w5]⟩,⟨[r30,r2,rj,rd,r4l,r1,ra,rm,r0v,r5,rU,r9,rG,r0l,r0y,rr,r07,r0,r9s],[5,w0f,w0E,w0e,w0X,wx,w0F,w1m,w0G,wn,w1n,wF,wy,wz,wA,0xbdf1e856e78a34a65f5200,wB,wC,w0g]⟩,⟨[r30,rY,rpy,r2,ri,r5,rj,r0z,rl,r4l,rm,r9,rG,r0l,r0y,r28,r07,r0,rf],[1,w5,w0e,0x21fd7f99dd2c08df595f200,wh,w8,w1Z,w3H,w6,w3I,wu,w9,w0,w1,w2,wu,w3,w4,w3s]⟩,⟨[r30,rj,rm,rd,r3w,r2,r1,r5,r0v,ri,r0I,r7,rG,r0l,r0y,ra,r07,r0,r4l],[5,w0E,w1m,w0e,w0g,w0f,wx,wn,w0G,w06,wF,w25,wy,wz,wA,w0F,wB,wC,w0X]⟩,⟨[r30,rm,r0q,r8K,ri,rp,r0z,rl,r2,rf,rY,r9,rh,rD,rA,r28,r0G,r0,r5s],[1,w1l,w8,0x26760dd25c35c87f7907800,0x4189aebbf6775bf9003b00,0x2a38f890cdc3bcfa80d700,0x243313debaa21c6fea493d1,w6,0x17f3837815cb23acaad4000,0x1280b4546eb1f50f8d1f800,w5,w9,w0,w1,w2,0x10336461647dc0596728f00,w3,w4,-0x233a099416bff8bdf99dac]⟩,⟨[r30,rj,rm,ri,rd,r3w,r1,r5,r0v,r2,r0I,r7,rh,rD,rA,ra,r0G,r0,r5s],[5,w0E,w1m,w06,w0e,w0g,wx,wn,w0G,w0f,wF,w25,wy,wz,wA,w0F,wB,wC,w0X]⟩,⟨[r30,r1E,r7,rj,re,rm,r1,ra,r5,r0v,rto,rp,r9,rG,r19,r0B,r2R,r0,r42],[3,0x123259ae69fba1bc4ed2400,w1o,0x3067fce3b9f36ca725d0800,0x16793ce324d28607256600,-0x1e35a3354ff7caead6fe400,we,0x1b4e9f77f6ed873529c1600,wl,0x21eb733ed86b86e77ed3d4a,0x53ed3d987ab7251f31cc00,wh,wj,wa,w7,wb,wc,wd,0x5753789182a15be04378fc]⟩,⟨[r30,r0v,rm,rtp,rj,rp,r1E,r1,r2,ra,r5,rU,r9,rG,r19,r0B,r2R,r0,r42],[3,0x18d55f59fb61caa40af0b4a,-0x19aa9942e172ecc91d0cb00,0x253920fdb31ffe642cb300,0x2a5944f5d142447a2de3c00,0x8fbed8ff1a395180c35a00,0x10aeabb2efcf57b110d7100,we,0x4a7241fb663ffcc8596600,0x184743810294f31eadcb000,wl,wf,wj,wa,w7,wb,wc,wd,0x4b3608b5b13f0b86539f7c]⟩,⟨[r30,ri,rd,r5,r2,r3w,rm,r1,r0v,rj,r0I,r7,rG,r19,r0B,ra,r2R,r0,r42],[5,w06,w0e,wn,w0f,w0g,w1m,wx,w0G,w0E,wF,w25,wy,wz,wA,w0F,wB,wC,w0X]⟩,⟨[r30,r1C,rY,rm,rj,rb,r0z,rl,rE,r6c,rH,r0I,rh,r2Q,r1d,ri,r07,rp,r2a],[3,w26,we,w27,w28,wd,wO,wf,w29,w2a,w2b,w2c,wa,w7,wb,w2d,wc,w2e,w2f]⟩,⟨[r30,r13,r7,r1Q,rj,rm,r0z,rl,rY,rf,r4,r9,rh,r2Q,r1d,rpz,r07,r0,r2a],[5,0x106399ef37175a4ed243400,0x1ca53539b3a0bd6a91750e00,0x10a27328bd604e086b92a800,0x3b8ee0f48e5f851bc2cf8800,0x1ae0b35e3fcee679aefcb000,0x384869f321ba7bf7e2ded315,w04,wx,0x24883ad8960d817c2f144000,w2V,w0u,wy,wz,wA,0x1e4ec42062a67c5abd84800,wB,wC,-0xa9f546da56f51449c69dc5c]⟩,⟨[r30,rhg,rE,rH,re,rj,r0z,rl,rY,ree,rm,rp,r9,rh,r2Q,r1d,r07,r0,r2a],[3,0x25cc472b06446bd90ffae00,0x1469d190fd4e7ff7c5f8a00,0xcf385d4e2502f6a5bb5800,0xbe53b8141a40d04588fe00,0x28f1b1279ef51c19bb8d600,0x29106220a951a4244433f73,wf,we,wl,0x313a2b2c11ef56b8c9bde00,wh,wj,wa,w7,wb,wc,wd,-0xd170718de64d6166730484]⟩,⟨[r30,r13,rr,r4O,ref,rX,rm,r0z,rl,rY,rj,r4,r9,rh,r2Q,r1d,r07,r0,r2a],[1,wi,0x140b07795be0d70d4f54600,0x531d74fdf14cf9175dc400,0xb7043f15f7bace58bb9600,0x64a2aba56639a7c65ee600,0x1601c5394396d57f6efe00,0xad6a955fc01d78b30bdfd1,w6,w5,0xa10279dcb423f8d94c9800,wm,wg,w0,w1,w2,w3,w4,-0xd305dbbd4536143a7982c]⟩,⟨[r30,r13,r0w,rY,rm,rH,re,r0z,rl,rj,ri,r9,rh,r2Q,r1d,r28,r07,r0,r2a],[1,wi,-0x287cd327313686ebf64f600,w5,w2g,0xcd2049b7411ed7fd302800,0x26e55fbb5e84e5ce74a000,w0r,w6,wt,wh,w9,w0,w1,w2,0x2b7c33b532fc40c3e81000,w3,w4,wk]⟩,⟨[r30,r29,rY,rX,rE,r0z,rl,rj,r40,rr,r4,r9,rh,r2Q,r1d,rm,r07,r0,r2a],[1,wi,w5,w0v,w2h,w0r,w6,w2i,w2j,w2k,wm,wg,w0,w1,w2,w0o,w3,w4,wk]⟩,⟨[r30,r0K,r7,rY,rm,rE,r0L,r0z,rl,rj,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[3,wl,w0h,we,w0i,w0j,wD,wO,wf,w0k,ws,wv,wa,w7,wb,w0l,wc,wd,w2f]⟩,⟨[r30,r0K,rj,r7,r0L,rm,r0z,rl,rY,rE,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[3,wl,w0k,w0h,wD,w0i,wO,wf,we,w0j,ws,wv,wa,w7,wb,w0l,wc,wd,w2f]⟩,⟨[r30,r1C,rY,rm,rj,rb,r0z,rl,rE,r6c,rH,r0I,rG,r6F,r17,ri,r0G,rp,r3W],[3,w26,we,w27,w28,wd,wO,wf,w29,w2a,w2b,w2c,wa,w7,wb,w2d,wc,w2e,w07]⟩,⟨[r30,r13,rm,r1Q,rj,r4O,r0z,rl,rY,r7,r4,r9,rG,r6F,r17,rH,r0G,r0,r3W],[1,wi,w2g,w3J,w3K,w3L,w0r,w6,w5,w3M,wm,wg,w0,w1,w2,w3N,w3,w4,w0b]⟩]
theorem Q2:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r30,r29,rY,rX,rE,r0z,rl,rj,r40,rr,r4,r9,rG,r6F,r17,rm,r0G,r0,r3W],[1,wi,w5,w0v,w2h,w0r,w6,w2i,w2j,w2k,wm,wg,w0,w1,w2,w0o,w3,w4,w0b]⟩,⟨[r30,r0K,r7,rj,rm,rE,r0z,rl,r0L,rY,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[3,wl,w0h,w0k,w0i,w0j,wO,wf,wD,we,ws,wv,wa,w7,wb,w0l,wc,wd,w07]⟩,⟨[r30,r0K,r7,rY,r0L,rj,r0z,rl,rm,rE,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[3,wl,w0h,we,wD,w0k,wO,wf,w0i,w0j,ws,wv,wa,w7,wb,w0l,wc,wd,w07]⟩,⟨[r30,r1C,rY,r0I,rj,rm,r0z,rl,rb,r6c,rH,rE,rG,r4P,r17,ri,r0G,rp,r4T],[3,w26,we,w2c,w28,w27,wO,wf,wd,w2a,w2b,w29,wa,w7,wb,w2d,wc,w2e,w07]⟩,⟨[r30,r13,rm,rH,r1Q,rj,r4O,r0z,rl,rY,r7,rp,r9,rG,r4P,r17,r0G,r0,r4T],[3,0xbdbb1f69dc10e0dee7000,0xf9098ec1c27f4ed7089000,0x124b7a997caa532c3558800,0xdbaca9600a23034fcc6800,0x3e36bc08df134209f07b800,0x66fc8a2dee9451e46e8800,0x376483e4b2fce06ca9acb73,wf,we,0xfea603406adc72154e4a00,wh,wj,wa,w7,wb,wc,wd,0xb0d44883f6c63e8d837904]⟩,⟨[r30,r29,rj,rY,rX,r0z,rl,rE,r40,rr,r4,r9,rG,r4P,r17,rm,r0G,r0,r4T],[1,wi,w2i,w5,w0v,w0r,w6,w2h,w2j,w2k,wm,wg,w0,w1,w2,w0o,w3,w4,w0b]⟩,⟨[r30,r0K,rE,rj,rm,r0L,r0z,rl,r7,rY,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[3,wl,w0j,w0k,w0i,wD,wO,wf,w0h,we,ws,wv,wa,w7,wb,w0l,wc,wd,w07]⟩,⟨[r30,r0K,r7,rY,r0L,rj,r0z,rl,rm,rE,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[3,wl,w0h,we,wD,w0k,wO,wf,w0i,w0j,ws,wv,wa,w7,wb,w0l,wc,wd,w07]⟩,⟨[r30,rp,rm,r1E,r0f,r9,rfT,ra,rj,rd,r5,r2,r7,rG,rD,rA,r07,r0,r5a],[15,w1n,w2l,w2m,w3O,wG,w2n,w2o,w2p,w1o,ww,w0q,w0q,wM,wH,wI,wJ,wK,w3P]⟩,⟨[r30,rd,r2,rp,r0f,rm,r1E,ra,r5,r5a,rj,r7,r9,rh,rD,rA,r07,r0,rfU],[15,w1o,w0q,w1n,w3O,w2l,w2m,w2o,ww,w3P,w2p,w0q,wG,wM,wH,wI,wJ,wK,w2n]⟩,⟨[r30,r1C,r0f,re,r0I,r7,rE,rH,rl,rj,r5a,rb,rp,rG,rD,rA,r07,rm,r5J],[3,wl,w2q,0x32fe90739fa51e03ddab800,0xad859dec832ef6a1a66c00,0xc346acff340252c3c1c200,0x234d45c7238373a34993800,w0m,wf,0x12a4edb756277fa582ec800,wO,wd,w0m,wa,w7,wb,wc,0x69eea26abf709e4b3bc0000,w07]⟩,⟨[r30,r13,r4O,r0f,rj,rm,r1Q,rl,r5a,r7,r4,r9,rG,rD,rA,rH,r07,r0,r5J],[1,wi,w3L,wQ,w3K,w2g,w3J,w6,w0r,w3M,wm,wg,w0,w1,w2,w3N,w3,w4,w0b]⟩,⟨[r30,r29,r0f,r5a,r5u,rH,re,rl,rj,r4,rE,r9,rG,rD,rA,rm,r07,r0,r5J],[1,wi,wQ,w0r,0x3d04a9adb998c4d535de80,0x641e943923b812edb5a680,wp,w6,0x16acf27e4d4c8b2a1005000,wm,0x80d81b30d1bf765c9300,wg,w0,w1,w2,-0x2604738f260e45cb5a6700,w3,w4,w0b]⟩,⟨[r30,r0K,rE,r7,rm,r0L,r5a,rl,r0f,rf,rj,r4,r9,rG,rD,rA,r07,r0,r5J],[3,wl,w0j,w0h,w0i,wD,wO,wf,w2q,w0l,w0k,ws,wv,wa,w7,wb,wc,wd,w07]⟩,⟨[r30,r0K,r0f,rj,r0L,rf,rm,r5a,rl,r7,rE,r4,r9,rG,rD,rA,r07,r0,r5J],[3,wl,w2q,w0k,wD,w0l,w0i,wO,wf,w0h,w0j,ws,wv,wa,w7,wb,wc,wd,w07]⟩,⟨[r30,rp,r1Y,r1E,rfV,r9,rm,ra,rj,rd,r5,r2,r7,rG,rD,rA,r07,r0,r7Q],[15,w1n,wx,w2m,w2n,wG,w2l,w2o,w2p,w1o,ww,w0q,w0q,wM,wH,wI,wJ,wK,-0x9194a2340c3745cdc7fa7fc]⟩,⟨[r30,r5,r1Y,r2,rp,r1E,rm,rE,ra,rj,r7Q,rd,r9,rh,rD,rA,r07,r0,rpA],[9,0x47262bc7b286545396a000,we,0x12564f0da5e22b07193d780,0x2409dc94b1f47b8b9884000,0x2b5087cf1f8e1320b456740,-0x462f3cdcfe917928c03bb80,0x30e628246505c812edf940,0x3fd4ca40209c7658ae397c0,0x89b39dd86eec6492a15bf80,-0x4d918c7e598668447b97a64,0x475f650789d84e1a135f40,0x1685a74fa7e0959bd4e400,0x7e7a65f4b702f4d0a3ddc6,w1p,0x523a8395f66a1fd453c83a,0x297963deda508a6484efe0,0x6f2ba46806f1e3c29b5a000,0xcf75f25759a9aa0c131834]⟩,⟨[r30,rfW,r7Q,r7,rE,rj,r9,r0q,rl,rp,rY,rH,rm,re,rG,rD,rA,r07,r0],[3,0x69ae1cbc443fea39ecd904,0x1fad1ff7777ac450ccccb73,0xc996d2d18300fe22561200,0xe3cba3d90aaee4c4c77000,0x2da3523c37e08c037741000,wj,wl,wf,wh,we,0x9fc99573adfebe6e019800,0x202e5b709fbcc3781b07000,0x245a5aa4f7952af46c61000,wa,w7,wb,wc,wd]⟩,⟨[r30,rp,rm,r1E,rH,raa,rE,ra,rj,rd,r5,r2,r9,rG,rD,rA,r07,r0,rbG],[3,wh,-0x61b4017b80d04e1e927390,0x5cb432c1172f49fbb51248,0x8a4ea18f911bc6b2b76578,we,0x3e66ede6a76084ec8c74e8,0x3fd19e36e10ae9c8dd1250,0x33a9d0ae205a9f22fd6d8d0,0x17ca770283481a08b11fc0,wl,0x176699367ec431d8b4abd70,wj,wa,w7,wb,wc,wd,0x150687d526e1c10c64300a]⟩]
theorem Q5:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r30,rq,r2,rd,rX,r10,r1,ra,rj,rp,r5,rP,r7,rf4,rbF,r0y,r7E,r0G,r0,r0v],[15,w0Y,w0C,w0A,w0d,w1q,wP,w0B,w0z,w06,ww,wG,w0D,w3Q,wH,wI,wM,wJ,wK,w1k]⟩,⟨[r30,rq,r2,rd,rX,r1,ra,rj,rp,r5,rP,r7,r9m,rf5,r0v,r0B,r10,r07,r0,r9A],[15,w0Y,w0C,w0A,w0d,wP,w0B,w0z,w06,ww,wG,w0D,wH,w1q,w1k,wI,w1q,wJ,wK,wM]⟩,⟨[r30,rq,r2,rd,rX,rf6,r1,ra,rj,rp,r5,rP,r7,r0v,r10,r0B,r7E,r07,r0,r62],[15,w0Y,w0C,w0A,w0d,w3Q,wP,w0B,w0z,w06,ww,wG,w0D,w1k,w1q,wI,wM,wJ,wK,wH]⟩,⟨[r30,rq,r2,rd,r0Z,r10,r0z,ra,rj,rp,r5,r3M,r9,r7t,rY,r7P,r7E,rx,r0,r62],[3,w3R,0x200af2d449879c333645c10,w3S,w3T,wa,0x32eebb906d72319ad4b163,w3U,0x2b2067c2b565eecc2e9cd84,w3V,wl,w3W,wj,wc,we,wb,wa,0xdcfd7de62a9eeede35c994,wd,w7]⟩]
theorem Qd:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r30,rd,rq,re,r2,rT,rj,rl,rY,r5,ri,r9,rhh,r81,r7F,r79,r5Y,r7G,r1I,r0,r2I],[1,wq,wE,wN,w05,w2r,wt,wr,w5,w8,wh,w9,w2,0x53fedcc77baedcc4d339ac,w1,w0,w7,w3,w01,w4,w02]⟩,⟨[r30,rd,r2v,r2,rr,rq,rl,rj,r5,r9,r0f,r4L,r81,r7g,r1I,r0d,r56,rT,r0,r2I],[1,wq,w0,w0W,w0p,wE,wr,wt,w8,w9,wQ,w2,w2r,w1,w7,wh,w3,w1r,w4,w02]⟩,⟨[r30,rd,r2v,r2,rr,r7R,rq,rl,rj,r5,r9,r0f,rkU,r7g,r1I,r0d,r56,r4L,r0,r2I],[1,wq,w0,w0W,w0p,w01,wE,wr,wt,w8,w9,wQ,w1r,w1,w00,wh,w3,w2,w4,w02]⟩,⟨[r30,r2v,rx,r6a,r7,r7R,rq,rd,rU,r5,ra,r9,r0f,r4L,r7g,r1o,r56,rab,r0,r2I],[1,w0,wt,w3w,w3u,w01,w0s,wu,wh,w8,w1Y,w9,wQ,w2,w1,w3v,w3,w7,w4,w02]⟩,⟨[r30,rd,r2v,rx,rU,r7R,r6h,rl,rj,rq,r5,r9,r0f,r4L,r7g,rf,r56,rab,r0,r2I],[1,wq,w0,w0c,wh,w01,w3x,wr,w3y,wE,w8,w9,wQ,w2,w1,w0p,w3,w7,w4,w02]⟩,⟨[r30,r0d,r2v,r8k,r0I,r7R,rl,rj,rf,r5,rfx,r6a,r0f,r4L,r7g,rq,r56,rab,r0,r2I],[1,w0y,w0,w1Z,w9,w01,w6,w3z,w0V,w8,w0y,w3A,wQ,w2,w1,w1j,w3,w7,w4,w02]⟩,⟨[r30,rq,r2v,rx,rr,r7R,r7X,rl,r2,r5,r3M,r9,r0f,r4L,r7g,rj,r56,rab,r0,r2I],[1,w1j,w0,w0W,w0V,w01,wu,w6,w3B,w8,wh,w9,wQ,w2,w1,wu,w3,w7,w4,w02]⟩,⟨[r30,rd,r2v,re,rq,rl,r2,rj,r5,ri,r9,r0f,r4L,r81,r7g,r1I,r56,rT,r0,r2I],[1,wq,w0,wN,wE,wr,w05,wt,w8,wh,w9,wQ,w2,w2r,w1,w7,w3,w1r,w4,w02]⟩,⟨[r30,rd,r2v,re,r7R,rq,rl,r2,rj,r5,ri,r9,r0f,rkU,r7g,r1I,r56,r4L,r0,r2I],[1,wq,w0,wN,w01,wE,wr,w05,wt,w8,wh,w9,wQ,w1r,w1,w00,w3,w2,w4,w02]⟩,⟨[r30,r2v,rb3,rf,r2,r7R,rq,rl,rd,r5,ri,r9,r0f,r4L,r7g,rj,r56,rab,r0,r2I],[1,w0,w0c,wN,w1X,w01,wE,wr,wq,w8,wh,w9,wQ,w2,w1,w3C,w3,w7,w4,w02]⟩,⟨[r30,rd,r2v,r2,r1Y,rl,rj,r5,ri,r9,rq,r4L,r0Z,r7g,r1I,r3M,r56,rT,r0,r7Q],[3,wu,wa,0xf956a34aede7a8a31e9f84,w5,0xf59b483860b3801765a00,0x273c043fa37708b809dcef8,wl,0xdea5e1bb927e83220daef8,wj,0x1b11c00d60325062c34bf0,wb,0xea52de6b28a744e5e60784,w7,w1p,0x161f7e78f8cc935977a9108,wc,w0Z,wd,-0x233d5a774d5f0d15d360bc]⟩,⟨[r30,rd,r2v,r2,raa,rl,rj,r5,ri,r9,rq,r4L,r0Z,r7g,r1I,r3M,r56,rT,r0,rbG],[1,wq,w0,0x531ce118f9f7e2e10a352c,w5,wr,0xd14016a8bd2583d589efa8,w8,0x4a374b3e862a2bb6048fa8,w9,wE,w2,0x4e1b9f790d8d16f74cad2c,w1,w7,0x75fd4d2fd99867327e3058,w3,w01,w4,0x3cb8bf15dea031412b5be]⟩]
theorem Q7:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r30,rq,r2,rd,rX,r10,rp,ra,rj,rY,r5,rP,r7,r7H,rh,r6G,r7E,rb7,rhi,r6b,r0,r2I],[15,w0Y,w0C,w0A,w0d,w2s,w06,w0B,w0z,wP,ww,wG,w0D,wI,w3X,wH,w2s,w3Y,wJ,0x1121861493561bf6e6c9b6c,wK,0x954ecebd8c486e67c83c6c1]⟩,⟨[r30,rY,rq,rT,r7,r1D,rd,ra,rP,rj,r2,rg,rbH,r5,rx,r4Q,rbI,r0g,r56,r5r,r0,r2I],[1,w5,w2t,w7,w2u,w0,w2v,w2w,w9,w3Z,w40,w2x,w1,w8,w41,w0,w2,w2y,w3,w01,w4,w2z]⟩,⟨[r30,rY,rq,rT,r0Z,r1D,rd,ra,rP,rj,r2,rg,r4L,r5,r4Q,rx,r6G,r0g,r56,r5r,r0,r2I],[3,we,w2A,w0Z,w42,wa,w2B,w2C,wj,w2D,w43,w2E,wb,wl,wa,w44,w7,w2F,wc,w1p,wd,w2G]⟩,⟨[r30,rY,rq,rT,r0Z,r1D,rd,ra,r3M,rj,r2,r9,r4L,r5,rx,r6G,r7e,r0g,r56,r4Q,r0,r2I],[3,we,w3R,w0Z,w3T,wa,w3S,w3U,w3W,w2D,0x17b50db4a1ed195043c449c,wj,wb,wl,0x579f2bebb0f6c0af0db220,w7,w1p,w3V,wc,wa,wd,0xd7cde86485de2ac37b7d85]⟩,⟨[r30,rY,rq,rT,r7,r1D,rd,ra,r2,rj,rP,rg,r5,r4Q,r6G,r7H,r5r,r0g,r7G,r79,r0,r2I],[7,0x537d7f3b34b38d799f5e47,0x2df205105bdec4c62617e90,w45,0x2e2da5e7d1e41b206c8e8d0,0xe04d1fd4646d757e30c91e,0x27f625f4b47620f90c9deb0,0x12c2a234060a145ba8e14b0,0x2e6d10178e27ca6e3875760,0x8f2adbaec1f316d3838e000,0x118465afbb75c9b2175c00,0x66b5e15a94f5973edf22430,0x375693d43584ec41036000,0x6063e15ce51db5c2203c52,0x93a7cd604dfb59ac2f6a2,0x3ff49f3bbfa7dfde084666,w3G,0x3eff25959cc325939e6b410,0x2041f857ff2232bff59e20,w45,0x567746fb939fb1259546000,0x45e00ac2e924bfc40090a89]⟩,⟨[r30,rY,rq,rT,r7,r1D,rd,ra,rP,rj,r2,rg,r6G,r5,r81,r4Q,r7H,r0g,r7G,r7e,r0,r2I],[1,w5,w2t,w46,w2u,w47,w2v,w2w,w9,wt,0x605322deead439fb343870,w2x,w1,w8,w46,w0,w2,w2y,w3,w7,w4,w2z]⟩,⟨[r30,rY,rq,rT,re,r1D,rd,ra,rP,rj,r2,rg,rbI,r5,r4Q,r81,r7F,r0g,r7G,r7e,r0,r2I],[3,we,w2A,w48,0xbb10f91e8c63c8eab86000,w49,w2B,w2C,wj,w0t,0x1697f341082f20a6127b600,w2E,wb,wl,wa,w48,w7,w2F,wc,w0Z,wd,w2G]⟩,⟨[r30,r2v,r2,r79,r2g,raG,r0g,ra,rj,rY,r5,rP,r7,rd,r7F,r4L,r1D,r98,rq,r0,r2I],[15,w3X,w0C,w2s,w0d,0x1e1eb664ee88fca79eee4ca,w06,w0B,w0z,wP,ww,wG,w0D,w0A,wH,wI,w3Y,wJ,w0Y,wK,0x960d0d4cc1137c512bf1271]⟩,⟨[r30,rY,rx,rT,r7,r1D,rd,ra,rP,r4Q,r2,rg,rj,r5,rbH,r7H,r0g,r98,rq,r0,r2I],[1,w5,w41,w7,w2u,w47,w2v,w2w,w9,w0,w40,w2x,w3Z,w8,w1,w2,w2y,w3,w2t,w4,w2z]⟩,⟨[r30,rY,rx,rT,r0Z,r1D,rd,ra,rP,r4Q,r2,rg,rj,r5,r7F,r4L,r0g,r98,rq,r0,r2I],[3,we,w44,w0Z,w42,w49,w2B,w2C,wj,wa,w43,w2E,w2D,wl,w7,wb,w2F,wc,w2A,wd,w2G]⟩]
theorem Q8:WidePrice73.allOkay73 21 C15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0A
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0A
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
theorem G128Boost73psiex301a0n0A:JRulesB72 .e .psi 128 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hv.1
  have u0:=h.q.hr
  have u6:=h.pay.pole.1
  have u7:=h.limit
  have u8:=h.q.he.1
  have u9:=hz.hw
  have v4:=h.q.hv.2
  have v5:=h.q.hi
  have y4:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,d5,d6⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a2,b2,b7,b9⟩|⟨a2,b2,b7,b9,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6,d1⟩;exact p16 Q9 0 j re erz ezr s h.bi v5 y4 u6 y m d6 b9 b6 x;exact p16 Q9 1 j re erz ezr s h.bi v5 y4 u6 y m d6 b9 d1 x
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6,d1⟩;exact p16 Q9 2 j re erz ezr s h.bi v5 y4 u6 y m d6 c9 b6 x;exact p16 Q9 3 j re erz ezr s h.bi v5 y4 u6 y m d6 c9 d1 x
  ·rcases h.noGPay with a2|⟨a2,b2⟩|a2
   ·exact vd8 Qa 0 u9 u8 az a2 h.b0 y v4 h.so j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q6 0 a2 a3
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩|⟨o,d,b8⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;exact p17 Q0 0 b2 u9 u0 az a2 s y1 erz l y av t m d n h.bi j;exact p17 Q0 1 u9 u0 az a2 s y1 erz l y av b2 t m d c1 h.bi j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;exact p17 Q0 2 u9 u0 az a2 s y1 erz l y av b2 t m b8 n h.bi j;exact p17 Q0 3 u9 u0 az a2 s y1 erz l y av b2 t m b8 c1 h.bi j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a3,l⟩|⟨a3,l,b3⟩
    ·rcases h.zeros60 with ⟨o,d⟩|⟨o,d⟩|⟨o,d,b8,c0⟩|⟨o,d,b8,c0⟩|⟨o,d,b8,c0⟩|⟨o,d,b8,c0⟩|⟨o,d,b8,c0⟩
     ·rcases h.cash67 with a5|⟨a5,n⟩
      ·exact vd1 Q6 0 o a5
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c2⟩;exact p17 Q0 4 d u9 o az av s h.bi n erz y u0 t m l y1 b4 j;exact p17 Q0 5 u9 o az av s h.bi n erz y u0 d t m l y1 c2 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;exact p17 Q0 6 a2 u7 ez ezr u6 s h.bi d un re t m l v5 n x j;exact p17 Q0 7 u7 ez ezr u6 s h.bi d un re a2 t m l v5 c1 x j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;rcases h.zero67plus with b1|b1|b1|b1|⟨b1,b4⟩|b1|b1|b1;exact vd1 Q6 0 b1 o;exact vd3 Q3 0 b1 d;exact p17 Q0 8 c0 ezr y erz s h.bi u9 b8 u6 un t m l b1 n x j;exact p17 Q0 9 b1 erz v4 s h.bi u9 u0 u8 o ut t m l u7 n x j;exact p17 Q0 10 b1 u6 erz s h.bi ezr u7 v4 u0 un t m l y n x j;exact p17 Q0 11 b1 v4 y ezr o s h.bi erz u8 b8 ut t m l n x j;exact p17 Q0 12 b1 v4 u0 s h.bi u8 erz u6 ezr y t m l u7 n x j;exact p17 Q0 13 b1 v4 u7 erz y s h.bi u8 u6 u0 t m l ezr n x j;exact p17 Q0 14 erz y v4 s h.bi u9 u7 o ut c0 t m l u0 c1 x j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;rcases h.zero66 with b1|b1|b1|b1;exact vd1 Q6 0 b1 o;exact vd3 Q3 1 d b1;rcases h.zero67plus with a8|a8|a8|a8|⟨a8,c3⟩|a8|a8|a8;exact vd1 Q6 0 a8 o;exact vd3 Q3 1 d a8;rcases h.zero67 with b5|b5|b5|⟨b5,c4⟩|b5|b5|b5;exact vd1 Q6 0 b5 o;exact vd3 Q3 0 b5 d;exact p17 Q0 15 c0 u0 u8 erz s h.bi ezr b5 u6 y t m l a8 n x j;exact p17 Q0 16 c0 c4 u8 u0 s h.bi ezr erz u6 y t m l a8 n x j;exact p17 Q0 17 c0 b5 u8 u0 s h.bi ezr erz u6 y t m l a8 n x j;exact p17 Q0 18 b5 u0 u8 erz s h.bi ezr c0 u6 y t m l a8 n x j;exact p17 Q0 19 b5 u0 c0 u8 s h.bi ezr erz u6 y t m l a8 n x j;exact p17 Q0 20 a8 erz ez u0 u8 s h.bi o y ut t m l u7 n x j;exact p17 Q0 21 u7 c3 o u0 s h.bi u8 erz y ut t m l ez n x j;exact p17 Q0 22 a8 re c0 s h.bi o v4 erz y ut t m l u0 n x j;exact p17 Q0 23 a8 erz v4 s h.bi y u7 u8 ezr ut t m l u0 n x j;exact p17 Q0 24 a8 u8 u7 erz s h.bi o v4 y ut t m l u0 n x j;exact p17 Q0 25 c0 b1 ez erz s h.bi v5 u6 un re t m l ezr n x j;exact p17 Q0 26 ezr ez erz s h.bi v5 u6 un re c0 t m l u7 c1 x j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;exact p17 Q0 27 c0 o u8 b8 s h.bi erz ez y ut t m l u0 n x j;exact p17 Q0 28 o u8 b8 s h.bi erz ez y ut c0 t m l u0 c1 x j
     ·rcases h.alignedZero73 o d with ⟨a5,alignedPay⟩|⟨⟨a5,n⟩,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩
      ·rcases h.vCases with b1|⟨b1,b4,c2,c5,d7,d8⟩
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨a8,c3⟩|⟨a8,c3,c6⟩;rcases alignedPay with b5|b5;exact p17 Q0 29 c0 u0 ezr u8 s h.bi u9 a5 ut erz t m l b5 c3 x j;exact p17 Q0 30 u7 b5 ez y u8 s h.bi u0 o ut t m l erz c3 x j;exact p17 Q0 31 y v4 s h.bi u0 a5 u8 o ut u7 t m l erz c6 x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨a8,c3⟩|⟨a8,c3,c6⟩;exact p17 Q1 0 c0 v5 ez ezr s h.bi vr a5 un u6 t m l b4 c3 x j;exact p17 Q1 1 v5 ez ezr s h.bi vr a5 un u6 c0 t m l b4 c6 x j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c2⟩;rcases alignedPay with a8|⟨a8,c3⟩;exact p17 Q1 2 n erz a5 u8 s h.bi u0 ezr u6 y t m l a8 b4 x j;exact p17 Q1 3 c3 erz u0 u8 s h.bi u7 ezr u6 y t m l v4 b4 x j;exact p17 Q1 4 n erz u0 u8 s h.bi u7 ezr u6 y t m l v4 c2 x j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c2⟩;exact p17 Q1 5 c0 a5 y u9 s h.bi erz u0 o ut t m l v4 b4 x j;exact p17 Q1 6 a5 y u9 s h.bi erz u0 o ut c0 t m l v4 c2 x j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c2⟩;rcases alignedPay with a8|a8;exact p17 Q1 7 a5 u0 u8 erz s h.bi ezr c0 u6 y t m l a8 b4 x j;exact p17 Q1 8 a8 u0 u9 v4 s h.bi erz u7 o ut t m l y b4 x j;exact p17 Q1 9 u0 u9 v4 s h.bi erz u7 o ut a5 t m l y c2 x j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c2⟩;rcases alignedPay with a8|a8;exact p17 Q1 10 a5 u0 u8 erz s h.bi ezr c0 u6 y t m l a8 b4 x j;exact p17 Q1 11 a8 u0 u9 erz s h.bi u7 v4 o ut t m l y b4 x j;exact p17 Q1 12 u0 u9 v4 s h.bi erz u7 o ut a5 t m l y c2 x j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,c1⟩;rcases h.alignedZero73 o d with ⟨b1,alignedPay⟩|⟨⟨b1,b4⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with a8|a8;exact p17 Q1 13 c0 u0 ezr u8 s h.bi u9 b1 ut erz t m l a8 n x j;exact p17 Q1 14 u7 a8 ez erz y s h.bi u0 o ut t m l u8 n x j;rcases alignedPay with a8|⟨a8,c3⟩;exact p17 Q1 15 c0 b4 u0 u8 s h.bi ezr erz u6 y t m l a8 n x j;exact p17 Q1 16 c3 u8 u0 u7 s h.bi ezr erz u6 y t m l v4 n x j;exact p17 Q1 17 c0 b1 y u9 s h.bi erz u0 o ut t m l v4 n x j;rcases alignedPay with a8|a8;exact p17 Q1 18 b1 erz u8 u0 s h.bi ezr c0 u6 y t m l a8 n x j;exact p17 Q1 19 a8 u0 y u9 s h.bi erz u7 o ut t m l v4 n x j;rcases alignedPay with a8|a8;exact p17 Q1 20 b1 erz u8 u0 s h.bi ezr c0 u6 y t m l a8 n x j;exact p17 Q1 21 a8 u0 v4 u9 s h.bi erz u7 o ut t m l y n x j;exact p17 Q1 22 a2 ez v5 s h.bi ezr u6 un re c0 t m l u7 c1 x j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨o,d⟩|⟨o,d,b8⟩;exact p17 Q1 23 u0 ez az u9 s h.bi erz y ut a2 t m b3 ezr d x j;exact p17 Q1 24 u0 ez az u9 s h.bi erz y ut a2 t m b3 ezr b8 x j
  ·rcases h.noGPay with a2|⟨a2,b2⟩|a2
   ·exact vd8 Qa 1 h.so u9 u8 az a2 h.b0 y v4 j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q6 0 a2 a3
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 25 b2 u9 u0 az a2 s y1 erz l y av t m d n h.bi j
   ·rcases h.zeros60 with ⟨a3,l⟩|⟨a3,l⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩
    ·rcases h.cash67 with o|⟨o,d⟩
     ·exact vd1 Q6 0 a3 o
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩
       ·exact p17 Q1 26 l u9 y1 az av s h.bi d erz a3 u0 t m n y b4 j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 27 a2 u7 ez ezr u6 s h.bi l un re t m d v5 n x j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 28 b6 erz y v4 s h.bi u9 u7 a3 ut t m d u0 n x j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 29 b6 ezr ez erz s h.bi v5 u6 un re t m d u7 n x j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 30 b6 a3 u8 b3 s h.bi erz ez y ut t m d u0 n x j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q1 31 b6 a2 ez v5 s h.bi ezr u6 un re t m d u7 n x j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 0 b6 a2 ez v5 s h.bi ezr u6 un re t m d u7 n x j
  ·rcases h.noGPay with a2|⟨a2,b2⟩|a2
   ·exact vd8 Qa 2 h.so u9 u8 az a2 h.b0 y v4 j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q6 0 a2 a3
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 1 b2 u9 u0 az a2 s h.bi y1 l y av t m d n erz j
   ·rcases h.zeros60 with ⟨a3,l⟩|⟨a3,l⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩|⟨a3,l,b3,b6⟩
    ·rcases h.cash67 with o|⟨o,d⟩
     ·exact vd1 Q6 0 a3 o
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨b1,b4⟩
       ·exact p17 Q4 2 l u9 a3 az y s h.bi d erz u0 av t m n y1 b4 j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 3 a2 u7 ez ezr u6 s h.bi l un re t m d v5 n x j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 4 b6 erz y v4 s h.bi u9 u7 a3 ut t m d u0 n x j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 5 b6 ezr ez erz s h.bi v5 u6 un re t m d u7 n x j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 6 b6 a3 u8 b3 s h.bi erz ez y ut t m d u0 n x j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 7 b6 a2 ez v5 s h.bi ezr u6 un re t m d u7 n x j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨o,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,n⟩
      ·exact p17 Q4 8 b6 a2 ez v5 s h.bi ezr u6 un re t m d u7 n x j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a2,b2,b7⟩|⟨a2,b2,b7⟩|⟨a2,b2⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b3⟩|⟨a3,l,b3⟩|⟨a3,l⟩;exact p16 Q9 4 ez kwz s h.bi v5 uk y4 uv ut t m b7 kz b3 x j;exact p16 Q9 5 ez kwz s h.bi v5 uk y4 uv ut t m b7 kz b3 x j;exact vd3 Q3 2 a2 a3
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b3⟩|⟨a3,l,b3⟩|⟨a3,l⟩;exact p16 Q9 6 ez kwz s h.bi v5 uk y4 uv ut t m b7 kz b3 x j;exact p16 Q9 7 ez kwz s h.bi v5 uk y4 uv ut t m b7 kz b3 x j;exact vd3 Q3 2 a2 a3
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b3⟩|⟨a3,l,b3⟩|⟨a3,l⟩;exact vd3 Q3 2 a3 a2;exact vd3 Q3 2 a3 a2;exact p16 Q9 8 ez kwz s h.bi v5 uk y4 uv ut t m b2 kz l x a2
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.he.2
  have u0:=h.q.hL
  have u1:=h.pay.pos
  have u3:=h.q.hc
  have u5:=h.pay.pole.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,x⟩|⟨l,x⟩|⟨l,x,d5⟩|⟨l,x,d5⟩|⟨l,x⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p17 Q4 9 o m d h.q.hK u3 h.bi h.q.hv.2 u1 ut u0 x n uv jetCost y hg;exact p17 Q4 10 h.so j d o h.q.hv.2 u3 h.bi m u1 uv ut u0 x s jetCost y hg;exact vd3 Q3 3 l j;exact vd3 Q3 4 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p18 Q2 0 l m d h.so h.q.ha u3 h.b0 o av u1 u5 h.q.hv.1 u0 x n jetCost y hg;exact p18 Q2 1 h.so l d h.q.hv.1 o u3 h.b0 av m u1 u5 un u0 x s jetCost y hg;exact vd3 Q3 3 l j;exact vd3 Q3 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q3 5 l j;exact p17 Q4 11 h.so l h.q.hv.2 o u3 h.bi d m u1 uv ut u0 x s jetCost y hg;exact vd3 Q3 6 l j;exact vd3 Q3 7 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q3 5 l j;exact p18 Q2 2 h.so l d h.q.hv.1 o u3 h.b0 av m u1 u5 un u0 x s jetCost y hg;exact vd3 Q3 6 l j;exact vd3 Q3 7 l j;rcases id hp with m|⟨m,t⟩|m;exact vd3 Q3 8 m l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q3 9 j l;exact vd3 Q3 8 n l;exact p17 Q4 12 u1 h.so ie d her gr h.bi cm o uv ut t d5 s jetCost y l;exact vd3 Q3 10 m j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q3 4 j m;exact vd3 Q3 11 n m;exact vd3 Q3 10 j m;exact p18 Q2 3 hw u6 ie d her gr h.bi av cm o uv ut u0 d5 n jetCost y m;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,b7⟩|⟨m,t,b7⟩|⟨m,t⟩;exact vd3 Q3 12 m l;exact vd3 Q3 13 t l;exact vd3 Q3 14 m l;exact p18 Q2 4 hw u6 ie av d her gr h.bi ut cm uv o u0 d5 t jetCost y l;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,b7⟩|⟨m,t,b7⟩|⟨m,t⟩;exact vd3 Q3 15 m l;exact vd3 Q3 16 t l;exact vd3 Q3 17 m l;exact p18 Q2 5 hw u6 ie av d her gr h.bi uv cm o ut u0 x t jetCost y l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have d:=h.q.hi
  have u8:=h.pay.pole.1
  have v0:=h.q.hv.1
  have v8:=h.q.hv.2
  have y1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have l : 0 ≤ max (T-2) 0:=le_max_right _ _
  have w5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have x:=j
     have m:=j
     obtain ⟨o,a7⟩:=mixCell
     obtain ⟨b1,b4⟩:=jetCell
     exact p19 Qd 0 hk d h.so h.q.ha j y1 h.b0 n av s u8 v0 wax0 wax1 a7 lmu b4 l hg
    ·rcases nearDiv53 nuq with x|⟨x,a0⟩
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4⟩:=mixCell
      obtain ⟨a8,c3⟩:=jetCell
      exact p18 Q2 6 h.so hk v8 d j y1 h.bi n s uv ut wax0 wax1 b4 lmu c3 l hg
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4⟩:=mixCell
      obtain ⟨a8,c3⟩:=jetCell
      exact vd2 Qb 0 a8 a0 hg
   ·rcases nu with j|j
    ·have x:=j
     have m:=j
     obtain ⟨o,a7,c1,d9⟩:=mixCell
     obtain ⟨b1,b4,c2,c5⟩:=jetCell
     exact p19 Qd 1 hk d h.so h.q.ha y1 h.b0 n av s u8 v0 wax3 wax0 hg d9 m c5 l wax1
    ·rcases nearDiv53 nuq with x|⟨x,a0⟩
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4,c2,c5⟩:=mixCell
      obtain ⟨a8,c3,c6,d0⟩:=jetCell
      exact p18 Q2 7 h.so hk v8 d y1 h.bi n s uv ut wax3 wax0 hg c5 o d0 l wax1
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4,c2,c5⟩:=mixCell
      obtain ⟨a8,c3,c6,d0⟩:=jetCell
      exact vd2 Qb 1 a0 a8 hg
   ·rcases nu with j|j
    ·have x:=j
     have m:=j
     obtain ⟨o,a7,c1,d9⟩:=mixCell
     obtain ⟨b1,b4,c2,c5⟩:=jetCell
     exact p19 Qd 2 hk d h.so h.q.ha wax0 y1 h.b0 n av s u8 v0 hg j d9 lmu c5 l wax3
    ·rcases nearDiv53 nuq with x|⟨x,a0⟩
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4,c2,c5⟩:=mixCell
      obtain ⟨a8,c3,c6,d0⟩:=jetCell
      exact p18 Q2 8 h.so hk v8 d wax0 y1 h.bi n s uv ut hg j c5 lmu d0 l wax3
     ·have m:=j
      have o:=j
      obtain ⟨b1,b4,c2,c5⟩:=mixCell
      obtain ⟨a8,c3,c6,d0⟩:=jetCell
      exact vd2 Qb 2 a0 hg a8
   ·rcases nu with j|j
    ·have x:=j
     have m:=j
     obtain ⟨o,a7,c1⟩:=mixCell
     obtain ⟨b1,b4,c2⟩:=jetCell
     exact p19 Qd 3 hk d h.so rv j g0x0 h.b0 n av s ue ut c2 cm c1 lmu re l wax2
    ·have x:=j
     have m:=j
     obtain ⟨o,a7,c1⟩:=mixCell
     obtain ⟨b1,b4,c2⟩:=jetCell
     rcases h.vCases with a8|⟨a8,c3,c6,d0,e2,e3⟩
     ·rcases nearDiv53 nuq with b5|⟨b5,c4⟩
      ·exact p18 Q2 9 h.so hk d a8 j g0x0 h.bi n s ut c2 cm c1 wax0 b5 um l wax2
      ·have d3:=b5
       have d2:=c4
       have c8:=b5
       have e4:=c4
       rcases step53 k (0) with c7|c7;rcases h.uCases with d4|⟨d4,e5,g2,e6,e7⟩;rcases step53 i (0) with e0|e0;exact p17 Q4 13 re v0 e0 g0x0 hk h.so d4 s ut c2 cm c1 wax0 c7 h.b0 l wax2;exact p17 Q4 14 h.so re d4 ie g0x0 h.bi hk s ut c2 cm c1 wax0 e0 n l wax2;exact p17 Q4 15 um e7 e5 g0x0 h.bi n ie s e6 c7 c2 cm c1 wax0 hk l wax2;exact p17 Q4 16 hk re a8 g0x0 h.bi d s ut c2 cm c1 wax0 c7 n ue l wax2
     ·have vr:=hv a8
      rcases nearDiv53 nuq with b5|⟨b5,c4⟩
      ·exact p18 Q2 10 h.so hk v8 j g0x0 h.bi d n s uv ut c2 cm c1 wax0 b5 l wax2
      ·have d3:=b5
       have d2:=c4
       have c8:=b5
       have e4:=c4
       rcases splitGap53 h.q.hp (by decide) (0) with c7|c7;exact vd2 Qb 3 vr n c7;exact p17 Q4 17 c7 ie d g0x0 h.bi h.so s uv ut c2 cm c1 wax0 hk n l wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j
   ·rcases nu2 with x|x;rcases nu with m|m;exact p21 Q8 0 hk d h.so h.q.ha j av h.b0 n cm s u8 v0 y2 hL y lmu3 m y3 x l g0x0;exact p21 Q8 1 cm hk m v0 j h.so h.b0 u8 n d un y s re lmu3 y2 av y3 x l g0x0;rcases nu with m|m;exact p21 Q8 2 cm hk x rv j h.so h.b0 u8 n d un y2 s lmu3 re y av y3 m l g0x0;exact p21 Q8 3 cm hk x rv j h.so h.b0 ue n d ut y2 s re y m av y3 lmu3 l g0x0
   ·rcases nearDiv53 nuq3 with x|⟨x,a0⟩
    ·rcases nu2 with m|m;rcases nu with o|o;exact p21 Q8 4 cm hk j v0 m h.so h.b0 d n u8 un s lmu2 y y2 o av y3 lmu3 l g0x0;exact p21 Q8 5 cm hk j v0 m h.so h.b0 u8 n d un y s x lmu2 y2 av y3 o l g0x0;rcases nu with o|o;exact p21 Q8 6 cm hk j v8 o h.so h.b0 u8 n d un y2 s lmu x y av y3 m l g0x0;exact p20 Q7 0 h.so hk v8 d j n h.bi cm s uv ut y2 x y lmu3 o y3 m l g0x0
    ·rcases nu2 with m|m
     ·rcases nu with o|o;exact p21 Q8 7 x d lmu2 h.q.ha m av h.b0 n cm s u8 v0 h.so y y2 o y3 hk l g0x0;exact p21 Q8 8 cm re o v0 m h.so h.b0 u8 lmu2 d un n s y y2 av y3 hk l g0x0
     ·rcases nu with o|o
      ·exact p21 Q8 9 cm re m rv o h.so h.b0 u8 lmu d un n s y y2 av y3 hk l g0x0
      ·rcases h.bucket hg with b1|⟨b1,b4⟩|⟨b1,b4⟩|⟨b1,b4⟩
       ·exact vd1 Q6 1 b1 g0x0
       ·rcases h.vCases with a8|⟨a8,c3,c6,d0,e2,e3⟩
        ·rcases nearDiv53 nuq2 with b5|⟨b5,c4⟩;exact p20 Q7 1 h.so x d a8 hk h.bi n s ut b4 y2 b5 y o um y3 m l g0x0;rcases nearDiv53 nuq with d3|⟨d3,d2⟩;exact p20 Q7 2 h.so x d a8 c4 hk h.bi n s ut b4 d3 y o um y3 y2 l g0x0;rcases step53 k (0) with c8|c8;rcases h.uCases with c7|⟨c7,e8,g3,e9,g0⟩;rcases step53 i (0) with d4|d4;exact p20 Q7 3 x re c8 v0 c4 hk h.so c7 s h.b0 ut b4 y2 y d4 y3 d2 l g0x0;exact p20 Q7 4 h.so x re c7 c4 d4 h.bi n hk s ut b4 y2 y ie y3 d2 l g0x0;exact p20 Q7 5 um x g0 e8 c4 h.bi n ie s e9 c8 b4 y2 y hk y3 d2 l g0x0;exact p20 Q7 6 hk x re a8 c4 c8 h.bi d s ue ut b4 y2 y n y3 d2 l g0x0
        ·have vr:=hv a8
         rcases nearDiv53 nuq2 with b5|⟨b5,c4⟩;exact p20 Q7 7 h.so x v8 hk h.bi d n s uv ut b4 y2 b5 y o y3 m l g0x0;rcases nearDiv53 nuq with d3|⟨d3,d2⟩;exact p20 Q7 8 h.so x v8 c4 hk h.bi d n s uv ut b4 d3 y o y3 y2 l g0x0;rcases splitGap53 h.q.hp (by decide) (0) with c8|c8;exact vd2 Qb 3 vr n c8;exact p20 Q7 9 x c8 ie d c4 hk h.bi h.so s uv ut b4 y2 y n y3 d2 l g0x0
       ·exact p20 Q7 10 h.so x d b4 h.bi n s uv ut hk y2 rv y o ue y3 m l b1
       ·exact p20 Q7 11 h.so x d b4 h.bi n s uv ut hk y2 rv y o ue y3 m l b1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.he.2
  have u0:=h.q.hv.1
  have u1:=h.q.hL
  have u9:=h.q.hi
  have v0:=h.pay.pos
  have v2:=high.w2
  have v3:=h.q.hv.2
  have v6:=h.q.ha
  have y0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v9 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qa 3 hw l h.b0 v3 u0 h.so v6 wax0 hg
   ·exact vd8 Qa 4 u0 v6 v3 wax0 h.b0 hw h.so l hg
   ·obtain ⟨j,s,b7⟩:=mixCell
    obtain ⟨t,m,b3⟩:=jetCell
    exact p18 Q2 11 hw u0 ut av la n y0 h.b0 h.so hg l v0 wax1 wax2 b7 b3 x wax0
   ·obtain ⟨j,s⟩:=mixCell
    obtain ⟨t,m⟩:=jetCell
    rcases h.uCases with a4|⟨a4,o,b8,c0,g1⟩;rcases step53 r (115) with a5|a5;rcases step53 i (0) with b1|b1;exact vd8 Qa 5 l u0 b1 v6 h.so h.b0 a5 hg wax0;rcases step53 r (114) with a8|a8;exact vd8 Qa 6 l u0 h.b0 v6 h.so v3 a8 hg wax0;rcases step53 k (69) with b5|b5;exact vd6 Qc 0 h.so b5 a8 h.b0 u0 v3 wax0;exact p18 Q2 12 v0 b1 b5 v3 la g0x0 a8 wax0 a4 cm l ut u1 wax1 s m x n;rcases h.vCases with b1|⟨b1,b4,c2,c5,d7,d8⟩;rcases h.highCash64 high with ⟨a8,c3⟩|a8|⟨a8,c3,c6,d0⟩|⟨a8,c3,c6,d0⟩;rcases splitGap53 h.q.hp (by decide) (57) with b5|b5;exact vd2 Qb 4 b5 a5 n;exact p17 Q4 18 h.so h.bi n g0x0 b5 cm u9 v0 a4 v9 u1 wax1 s a8 m b1 wax0;rcases splitGap53 h.q.hp (by decide) (57) with b5|b5;exact vd2 Qb 4 b5 a5 n;exact p18 Q2 13 v0 u9 a4 b5 g0x0 h.bi h.q.he.1 b1 wax0 l ut u1 wax1 s a8 m x cm;exact p18 Q2 14 u9 n h.so wax0 y0 h.b0 l hg v0 a4 ut u1 wax1 s b1 m x c3;exact vd9 Qe 0 h.so v3 l n u0 h.b0 c6 hg hw wax0;rcases step53 r (116) with a8|a8;exact vd5 Qf 0 c5 a8 wax0 b4 hg l;exact p18 Q2 15 cm a8 u9 uv v0 n g0x0 h.bi wax0 l ut u1 wax1 s b4 m x ie;exact p18 Q2 16 n l h.so b8 u9 y0 v0 hg uv o u0 u1 wax1 s h.b0 m x wax0
   ·obtain ⟨j,s,b7,d⟩:=mixCell
    obtain ⟨t,m,b3,b6⟩:=jetCell
    rcases h.uCases with a4|⟨a4,o,b8,c0,g1⟩;rcases step53 r (102) with a5|a5;rcases splitGap53 h.q.hp (by decide) (50) with b1|b1;exact vd9 Qe 1 h.b0 l v3 u0 v6 h.so b1 hg n wax0;exact vd9 Qe 2 a5 b1 l h.b0 v6 u0 h.so hg ie wax0;rcases h.vCases with b1|⟨b1,b4,c2,c5,d7,d8⟩;exact p17 Q4 19 n a5 u9 h.so a4 g0x0 h.bi b1 cm v0 ut wax1 wax3 d b6 x wax0;rcases splitGap53 h.q.hp (by decide) (51) with a8|a8;exact vd6 Qc 1 n b4 a8 c5 hg l wax0;exact p18 Q2 17 l h.pay.floor a8 uv av g0x0 h.bi u9 ie cm ut wax1 wax3 d b4 b6 x wax0;exact p18 Q2 18 n l uv h.so b8 y0 v0 hg u9 o u0 wax1 wax3 d h.b0 b6 x wax0
   ·rcases h.uCases with j|⟨j,s,b7,d,c9⟩
    ·obtain ⟨t,m,b3⟩:=mixCell
     obtain ⟨a4,o,b8⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (44) with a5|a5;exact p18 Q2 19 la u0 n v3 l y0 h.b0 v0 hg a5 av ut u1 wax2 b3 b8 x wax0;exact p18 Q2 20 hg l a5 n av la y0 u9 h.b0 v0 j ut u1 wax2 b3 b8 x wax0
    ·obtain ⟨t,m,b3⟩:=mixCell
     obtain ⟨a4,o,b8⟩:=jetCell
     exact p18 Q2 21 uv h.so v0 u9 b7 l y0 hg n s u0 u1 wax2 b3 h.b0 b8 x wax0
   ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d,c9⟩|⟨j,s,b7,d,c9⟩
    ·rcases h.cash67 with t|⟨t,m⟩
     ·exact vd1 Q6 0 j t
     ·obtain ⟨a4,o,b8,_⟩:=mixCell
      obtain ⟨a5,a7,c1,_⟩:=jetCell
      exact p18 Q2 22 s cm l n v9 g0x0 h.bi lm m v2 j wax1 wax2 b8 uv c1 av wax0
    ·obtain ⟨t,m,b3,_⟩:=mixCell
     obtain ⟨a4,o,b8,_⟩:=jetCell
     rcases step53 p (373) with a5|a5;exact p18 Q2 23 d u0 s n l g0x0 h.bi cm ie j ut wax1 wax2 b3 a5 b8 x wax0;rcases h.vCases with b1|⟨b1,b4,c2,c5,d7,d8⟩;rcases step53 k (106) with a8|a8;exact p18 Q2 24 a8 lm v2 v3 n g0x0 h.bi cm a5 l av ut wax1 wax2 b3 b8 x wax0;exact p18 Q2 25 d b1 b7 a8 v6 l g0x0 h.bi cm n j ut wax1 wax2 b3 b8 x wax0;exact p18 Q2 26 d b1 cm l v2 v3 g0x0 h.bi n uv ut wax1 wax2 b3 b4 b8 x wax0
    ·rcases h.vCases with t|⟨t,m,b3,b6,d1,e1⟩
     ·obtain ⟨a4,o,b8,_⟩:=mixCell
      obtain ⟨a5,a7,c1,_⟩:=jetCell
      exact p18 Q2 27 d cm v6 lm g0x0 h.bi n s t j ut wax1 wax2 b8 l c1 x wax0
     ·exact vd6 Qc 2 u9 b7 v2 n t m
    ·obtain ⟨t,m,b3,_⟩:=mixCell
     obtain ⟨a4,o,b8,_⟩:=jetCell
     exact p18 Q2 28 d u0 cm l lm s g0x0 h.bi n j ut wax1 wax2 b3 ie b8 x wax0
    ·obtain ⟨t,m,b3,_⟩:=mixCell
     obtain ⟨a4,o,b8,_⟩:=jetCell
     exact p18 Q2 29 d n u0 s l g0x0 h.bi cm lm j ut wax1 wax2 b3 ie b8 x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d,c9⟩|⟨j,s,b7,d,c9⟩
     ·rcases h.cash67 with t|⟨t,m⟩
      ·exact vd1 Q6 0 j t
      ·obtain ⟨a4,o⟩:=mixCell
       obtain ⟨a5,a7⟩:=jetCell
       exact p18 Q2 30 s cm l n v9 g0x0 h.bi lm m v2 j u1 y7 o uv a7 av wax0
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q2 31 d l s n b7 g0x0 h.bi cm u0 j ut u1 y7 m v2 o x wax0
     ·rcases h.vCases with t|⟨t,m,b3,b6,d1,e1⟩
      ·obtain ⟨a4,o⟩:=mixCell
       obtain ⟨a5,a7⟩:=jetCell
       exact p18 Q5 0 d cm v6 lm g0x0 h.bi n s t j ut u1 y7 o l a7 x wax0
      ·exact vd6 Qc 2 u9 b7 v2 n t m
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q5 1 d u0 n l lm g0x0 h.bi s cm j ut u1 y7 m ie o x wax0
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q5 2 d u0 cm s n g0x0 h.bi l lm j ut u1 y7 m ie o x wax0
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d⟩|⟨j,s,b7,d,c9⟩|⟨j,s,b7,d,c9⟩
     ·rcases h.cash67 with t|⟨t,m⟩
      ·exact vd1 Q6 0 j t
      ·obtain ⟨a4,o⟩:=mixCell
       obtain ⟨a5,a7⟩:=jetCell
       exact p18 Q5 3 s cm j n l g0x0 h.bi v9 m v2 lm u1 wax1 o uv a7 av ge8
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q5 4 d l v2 s n b7 g0x0 h.bi cm u0 av ut u1 wax1 m o x ge8
     ·rcases h.vCases with t|⟨t,m,b3,b6,d1,e1⟩
      ·obtain ⟨a4,o⟩:=mixCell
       obtain ⟨a5,a7⟩:=jetCell
       exact p18 Q5 5 d n cm v6 g0x0 h.bi lm s t j ut u1 wax1 o l a7 x ge8
      ·exact vd6 Qc 3 v2 b7 u9 n t m
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q5 6 d lm n l s g0x0 h.bi u0 cm j ut u1 wax1 m ie o x ge8
     ·obtain ⟨t,m⟩:=mixCell
      obtain ⟨a4,o⟩:=jetCell
      exact p18 Q5 7 d u0 cm s n g0x0 h.bi l lm j ut u1 wax1 m ie o x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,s⟩|j;exact p18 Q5 8 av l la g0x1 ut j h.b0 n h.so v0 u9 u0 u1 y y2 y3 x g0x0;exact p18 Q5 9 h.so u9 av g0x1 l la h.b0 v0 g0x0 n u0 ut s y y2 y3 x j;rcases h.mains60 high with ⟨t,m⟩|⟨t,m,b3,b6⟩|⟨t,m,b3,b6⟩|⟨t,m,b3,b6,d1⟩|⟨t,m,b3,b6,d1⟩;exact p18 Q5 10 m g0x1 v3 t u0 lm v2 h.bi n g0x0 v9 av u1 y y2 y3 l j;exact p18 Q5 11 b6 b3 g0x1 n l m h.bi g0x0 u0 t ut u1 y y2 v2 y3 x j;exact p18 Q5 12 b6 g0x1 g0x0 high.w5 v2 v3 h.bi n t lm ut u1 y y2 l y3 x j;exact p18 Q5 13 b6 lm u0 l m g0x0 h.bi g0x1 ie n t ut u1 y y2 y3 x j;exact p18 Q5 14 b6 g0x1 n m ie l g0x0 h.bi u0 lm t ut u1 y y2 y3 x j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,s,b7⟩|j;exact p18 Q5 15 av g0x1 la j ut l h.b0 n h.so v0 u9 u0 u1 y y2 y3 x g0x0;exact p18 Q5 16 v0 g0x1 u9 av la l lm h.b0 n g0x0 h.so ut s y y2 y3 x j;exact p18 Q5 17 j g0x0 u0 lm n ut h.pay.floor h.bi av cm v2 l v3 u1 y y2 y3 x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q5 18 av l la v2 g0x1 lm h.b0 n h.so v0 u9 ut u1 y y2 y3 x g0x0

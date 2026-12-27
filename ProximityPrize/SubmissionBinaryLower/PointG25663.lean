import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex351a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x2845e458812ec9cdcb6ac7dde9e89c6e
def w1:_I:=0xb9a8a5d3c868b8f71ab96f8e7f0972
def w2:_I:=0x1ee7a647413dc94e52f27e4f73529d89
def w3:_I:=0xd08e5776c186affc75a96bb6d2c9bc6
def w4:_I:=0x26f722db0188adbd02bd97d9f46f17600
def w5:_I:=0x212e57bde0e980ff8dda0c2455eb43f6
def w6:_I:=0x18f0164eb94d3bfe163be64e0d13e600
def w7:_I:=0x1e90995cbf5473a7984d7bbb1fc5cc0
def w8:_I:=0x644b453be3c13d0f3aa28282c4c9e200
def w9:_I:=0x1294ae8a71993873ae17ed3e6b0ccbf40
def wa:_I:=0x12761df114d9e400067f9fc2afed06280
def wb:_I:=0x24ec3be229b3c8000cff3f855fda0c500
def wc:_I:=-0xa6d44342b3ffe056b7199f3ca33800a1
def wd:_I:=0xc780b275ca69dff0b1df3270689f300
def we:_I:=0x3a04b3d22ea0b9cd3859f2dc87b2f3a
def wf:_I:=0x9a863f644634ee879ebc778d409d13ad
def wg:_I:=0x412c7b551c7a16fee4c4f1a921df0ade
def wh:_I:=0xc2d3ae4707ab64b10db3f741c62b74e00
def wi:_I:=0xc95d75ba85e9f104f915e755918b0e26
def wj:_I:=0x12b5b3e9843cad2d06a650bb5113a2000
def wk:_I:=0xa5e7b6b5648f84fdc5423cb5ad9853ce
def wl:_I:=0x98d2fecfbca64245f9836aa79edcfc0
def wm:_I:=0x7cb06f899e822bf66f2b7f8641637e00
def wn:_I:=0x37f784f7b2ac9fcc613874b5b752d8c80
def wo:_I:=0x20073b93718ba89d558c862c0241b97c
def wp:_I:=0x22cf9f17b593a2ae5502c4eab7d1c56
def wq:_I:=0x17401a253546559563c3a46edb70b6caa
def wr:_I:=0x4ac5970b589ae7cd122ccb6ddfe54ca80
def ws:_I:=0x38b6432c2b29f2e069544356768b0f680
def wt:_I:=0x15934f23af622b688e4a6a8c0ded28280
def wu:_I:=-0x212e57bde0e980ff8dda0c2455eb43f6
def wv:_I:=0x25295d14e33270e75c2fda7cd61997e80
def ww:_I:=0x2b6e1168a16e84b84fda02a5026636080
def wx:_I:=0x3dcf4c8e827b929ca5e4fc9ee6a53b12
def wy:_I:=0x12ce1cfb3ab43b72dafe787884e5da600
def wz:_I:=0xc8968a77c7827a1e754505058993c400
def wA:_I:=0x31fa38dda254c67076c9585a153eb9e00
def wB:_I:=-0x34225504d83ff61b193801c2f30180325
def wC:_I:=0x5e238f1a83f3a496ad150d70263b371aa
def wD:_I:=0x2d07090ea7a900ff1e457c40392062ae
def wE:_I:=0x15b708b450b7425c27ed015281331b040
def wF:_I:=0x4a8875d89f1c3ee5c2fc307669a5c1100
def wG:_I:=0x12384b2cc52820c4d26451ec2e49b7ea1
def wH:_I:=0x5fd41327b91e5e9c064fa9b45c0b8680
def wI:_I:=0x38349b42d7655541865eedecd13efde00
def wJ:_I:=0x681d58677babcb842dac31fa28c29b80
def wK:_I:=0x4993f10db9219b488639c49890a792b00
def wL:_I:=0x22ed01c0bb689d54c5be09598376c0880
def wM:_I:=0x31ac141d1325db1397d4b52023f9f0400
def wN:_I:=0x2f06855f297ac8382a28c8e8c71772800
def wO:_I:=0x85e5bfc620f807d43ca982a943dda1080
def wP:_I:=0x313a02a5bcd0b029cc0067144f3c30700
def wQ:_I:=0x7c3489f5b24219f95ad0e5968d9fb1500
def wR:_I:=0x25667e479cb119ceab6075744c5923800
def wS:_I:=0x3d2132b97ea8e74f309af7763f8b980
def wT:_I:=0xb079a5bcdd11eb2d152823de0d87a6c0
def wU:_I:=0x9e2c4aec885f74973de569777cbd4580
def wV:_I:=0x5ce768b437fe1a426677a238173ffbc40
def wW:_I:=0x845280cf554ce5ac902f08aec70b9b7c
def wX:_I:=0x12ce27e2cf7a2ee505089a38e13940e00
def wY:_I:=0x117d598d67d5f1efde61a478c949e3be80
def wZ:_I:=0x85f56a4e67ee78170ff5b5e86a582cfe0
def w00:_I:=0x349369eca472eb4488068d98bb1a0d1aa
def w01:_I:=0x850076f9319beaa07694cc4af06a200
def w02:_I:=0xac9a791d7b115b44725354606f694140
def w03:_I:=-0x12384b2cc52820c4d26451ec2e49b7ea1
def w04:_I:=0x22642aec6e8480f1a8e3e8694d124a200
def w05:_I:=0xa6d44342b3ffe056b7199f3ca33800a1
def w06:_I:=0x159439153901aeb97997fe8d967b493ea
def w07:_I:=0x37f77a101de6ac5a372e52f55aff72480
def w08:_I:=0x12a7d35ab4a2397367ba1ba71e5526180
def w09:_I:=0x1244688775118e8ca54523de4184e6380
def w0a:_I:=0x2649a0861201ff73445cd16690b4480
def w0b:_I:=0xbb08a74e6dc341f1a6c13f4962153d00
def w0c:_I:=0x801cee4dc62ea275563218b00906e5f
def w0d:_I:=0x31efe6ef1929417092b4c5c4a4f25fc00
def w0e:_I:=0xc89738f113e1b14115e7210b4eca2c00
def w0f:_I:=0x824a3439e44b8e28ef8e07ef0732a2180
def w0g:_I:=0x1837995bd5962b88729bfbcdf1603d81b
def w0h:_I:=0x607932104bd6ae9a4798d30b60d12880
def w0i:_I:=-0xa88f4ee455f6d1811fb87ed987520a84
def w0j:_I:=0xb38d1a95e6c3c2ddaf7affd05eac2a29
def w0k:_I:=0x176114e9cdb8683e34d827e92c42a7a00
def w0l:_I:=0x3380f0a06e3f5f40d190887bcb96aa00
def w0m:_I:=0x2a2f31e5086ca3b10fd6a061b12882000
def w0n:_I:=0x21401dbe4c66faa81da53312bc1a880
def w0o:_I:=0x53204a5bbf0172a44a1cffaed6425400
def w0p:_I:=0x10a00edf26337d540ed299895e0d440
def w0q:_I:=0x2990252ddf80b952250e7fd76b212a00
def w0r:_I:=0x2fea0993dc8f2f4e0327d4da2e05c340
def w0s:_I:=0x755f75e994efd0942df18e3fe06860000
def w0t:_I:=0x2fe370007e4e9b3059e56e9fdf13f2380
def w0u:_I:=0x42803b7c98cdf5503b4a662578351000
def w0v:_I:=0x1dfd62d372363886e005430eb80ab8080
def w0w:_I:=0x3d8923302f881bcb4312c018e3fd01060
def w0x:_I:=0x3175a489a62befa1f4538fd5b87348900
def w0y:_I:=-0x824a3439e44b8e28ef8e07ef0732a2180
def w0z:_I:=0xc4ebea0b89142aaaeffbfd71ff359700
def w0A:_I:=0x8787b6adff83e2b0d530b6cd967e9300
def w0B:_I:=0x3a56bc968566879bf4ec998af86248e80
def w0C:_I:=0x18b72c4a525e506268c1be61e5f1c980
def w0D:_I:=0x25aaa1b1928ca7f2719523db39160e100
def w0E:_I:=0xa81dc4d8637d51a88b098e21a2692d80
def w0F:_I:=0x6ec6fdddcc6ff76587d2fc3717915c480
def w0G:_I:=0xa03ee2f851e233133df2752f7c705c80
def w0H:_I:=0xea9a7e3b7964ad792217494efd4ab280
def w0I:_I:=0x60de656f5658ae21ca6fef37c580f606c
def w0J:_I:=0x20928d0e7912e38a3be381fbc1cca8860
def w0K:_I:=0x99fdcb073aaa4a219f30e255520007e8
def w0L:_I:=0x11b7444c50d9f58faf39aec3a810f58d8
def w0M:_I:=0xec67866fe8a462f27c6233293031ac00
def w0N:_I:=0x9ce46d9e89cbed057b9bc8138bfc2db0
def w0O:_I:=0xbbef2300400652bd60446dec56bad200
def w0P:_I:=0x1852acc609a411cda16d29c48e5143800
def w0Q:_I:=0x1f6ae0439a61f41360f4ded9cddd20980
def w0R:_I:=0xc597a8dffe7498b6385a5ab4b6a2d340
def w0S:_I:=0x1a9da84d01a164319f37f22ea904ea2c0
def w0T:_I:=0x60bc62b13dc596ece079a82c6dc409200
def w0U:_I:=0x2562cb85ac4d73e6891665b6eff2a6540
def w0V:_I:=0x328aeaaaa7673acf34e644608f8e2180
def w0W:_I:=0x12bb09d9ede313439ee9c47974bed4ac0
def w0X:_I:=0x37d9b1f5a454f90661cb7bc977f490700
def w0Y:_I:=0x5df791802003295eb02236f62b5d6900
def w0Z:_I:=0x127333ae07a3df37b66b06552b9b6cf00
def w10:_I:=0x21ee63c7cf18762aff023887950e94100
def w11:_I:=0x1594e939cf312c9f9b7c92dc49a466dc0
def w12:_I:=0x1dc81a7991b353d562d72be30ae1d80
def w13:_I:=-0x1452d018b5dd240c66d3080cd8d11be21
def w14:_I:=0x4ad042ec2be7b3fa42b3b2ea273bb200
def w15:_I:=0x31fa5f8506c67ae38c0e0ca88e732400
def w16:_I:=0x15d559e1d4a914db3f673185d9fad440
def w17:_I:=0x2882dde2fa98011ff82e8e3d46b6eac0
def w18:_I:=0x4241d3354b5c07cf11fe95c144e8a0b00
def w19:_I:=0x63c0593ae534eff858ef9938344f980
def w1a:_I:=0x466c818fc4e486ac8dea55a950792180
def w1b:_I:=0x998ccbeb83e5f950d807555826bb7580
def w1c:_I:=0x8d2ef3abbb6b5e392c7fa23d947cda80
def w1d:_I:=0x1c8ba1daf5f9b5a96357610849bee4f00
def w1e:_I:=0x5c4e95b568417400207e1ecd6fa11ec80
def w1f:_I:=0x33d86918af6cd98f4da4b2f8c63f9a306
def w1g:_I:=0x3eed34ca49d91b518dd6d84abd7b746be
def w1h:_I:=0x12217831ae923a10219c1be4ea67ec22
def w1i:_I:=0x3049f3cf55f08a8a619ae55c243116261
def w1j:_I:=0x145de68a98e6272fa77d8b84da95b3656
def w1k:_I:=0x3ce2267632658f7754483d448ded948600
def w1l:_I:=0x31fa38dda254c67076c9585a153eb9e0
def w1m:_I:=0x83ea9ef734835072b32ef9b5cf758c0
def w1n:_I:=-0x318ebfea04396588dbb816e265f434765
def w1o:_I:=0x5d93b406934f233fed2b43e664cb27080
def w1p:_I:=0x25822db645ae28716bab65330eb4c6e00
def w1q:_I:=0x28ba3cc04c921e6578c46dbacb6e31800
def w1r:_I:=0x577582f714111e1f85bbe7912a8be44aa
def w1s:_I:=0x7ad3d5bff98cc5272dd3c7a7763e79d6
def w1t:_I:=0x309dacca9cf1cf6ab40f4d706356a1c00
def w1u:_I:=0x203f37b366f54cc068d40456bd6651300
def w1v:_I:=0x5c04005688182c5c7465ec527bfc4ea1
def w1w:_I:=0x1f1cdb9bf3457e1d89fe384fa4d933d00
def w1x:_I:=0x6dea0eb1dae28182b2ebc9c8bbe73480
def w1y:_I:=0xb3a576e28bf36cb7c8a1646a9f571840
def w1z:_I:=0x113798a0a4511cb53cef10e1efb629ec0
def w1A:_I:=0x40aef1fdc8cebd3303ef2809f3c0d5400
def w1B:_I:=0x1130e742362431cebb4019b09efa12980
def w1C:_I:=0x28a6d5dbd6b6462967f0c2421e5e7200
def w1D:_I:=0x114f77db92e3864262d8672c5a19d8640
def w1E:_I:=-0x7cb06f899e822bf66f2b7f8641637e00
def w1F:_I:=0x837bda3783c4daad7b810ec456705c100
def w1G:_I:=0xdf1f55aa52352c1d7cc604361e132c800
def w1H:_I:=0x120f53df2d70f4eca8d88817695a3d400
def w1I:_I:=-0x7d441e14d47f2704920b1f653816d6a1
def w1J:_I:=0x27962f922a74981bed85b8643a766f600
def w1K:_I:=0xaec779c315782878943a9bee08ac97b40
def w1L:_I:=0x14416ef17d4c008ffc17471ea35b7560
def w1M:_I:=0xc158530fcb37931eb400e8e63c92b880
def w1N:_I:=0x3bb7bdbd5d9a40a6ff2240e9da17c4700
def w1O:_I:=0x419046ced6250bef44aec84add6b29a00
def w1P:_I:=0xcf593e9c229702a9571f117819275300
def w1Q:_I:=0x336d8ad3e4ec8b8d97e2270033b454e0
def w1R:_I:=0x146274508fef754954a5aa9b89624b6c0
def w1S:_I:=0x321ef0fea55be111f1a1cb9457ac0d180
def w1T:_I:=0x144586e5ac72e1042306c12095873b200
def w1U:_I:=0x86cc447361b49c0e3045d1539d0bc4176
def w1V:_I:=0x7c2b6f08c94715d8dabac6a831138cc0
def w1W:_I:=0xa39befa78cce13d40a61cbf58640fb7ee
def w1X:_I:=0x2f23d21ac5e296f6bdc915532e4165f2
def w1Y:_I:=0x7d8d1381790b01ce30f92122c47f9ffc9
def w1Z:_I:=0x34f42435272332af19e004596b8538d46
def w20:_I:=0x9e4bfd99b63b41cfdb2238e571034ef600
def w21:_I:=-0x2a5be513efb3f7f6047d816e65713828e1
def w22:_I:=0x2bb58489e418b29f831f3031e8f21bc0
def w23:_I:=0x12a2b33aeb28635bb4768f9137bfa340
def w24:_I:=0x22642aec6e8480f1a8e3e8694d124a20
def w25:_I:=0x1bf40cd860bc95098eb1d759d39f74e0
def w26:_I:=0x1db1598f8640a5eae01ef5c4ece083a180
def w27:_I:=0xe8e3bebe31b633cd4ef76593bfc8d80
def w28:_I:=0x2fc9fbd8ec25b2be62a64969e4b53180
def w29:_I:=0x5d8c838f952f61e1213f93a895622a000
def w2a:_I:=0x3411f693d0f29afa83b4f6f928f456580
def w2b:_I:=0x20bb1d4753355ebd7d2e9e46712a1de00
def w2c:_I:=0xd7e503b053270f4c0f9d151b476d3480
def w2d:_I:=0x95a085d857cf67f4856765d44e776400
def w2e:_I:=0x890e47c966fcc70e1ab332a0d3a21900
def w2f:_I:=0x4a8accebaca18d6ed1da3e44defe8d00
def w2g:_I:=0x3a913aa3ba3b588bcb33f38990e581d280
def w2h:_I:=0x18f9e7a423ce754061bcb32ec3a0ba3880
def w2i:_I:=0x7f02e3676c3df3a71fcb1d1ecec076580
def w2j:_I:=0x3e78c7150ae9f80c947bae709a8e685800
def w2k:_I:=0xc9aeb282b00ed92a50249bd816373ec00
def w2l:_I:=0x5cda9e1b3bcbc44f733ccf860dd3bc2c0
def w2m:_I:=0xc7e8e376895319c1db25616854fae780
def w2n:_I:=0xdec94f97296221423a604fe1940443400
def w2o:_I:=-0xed60490e934d5254dc83d5593957f4eb9
def w2p:_I:=0xabcc2379de036a2298541fb5a9079ef20
def w2q:_I:=0x5c6b0d1174c3759d56749378f75202600
def w2r:_I:=0x10080f9e5402e51f89afaba87891219e0
def w2s:_I:=0xdaa6b8c9a632e42c07b0e28a1cf26d340
def w2t:_I:=0xf590744eba561d03b090c97c69ee2d00
def w2u:_I:=0x393db5c8e75b887c036289962cabaac0
def w2v:_I:=0x27249f1749e40ac10fdf95568e80750c0
def w2w:_I:=0x5d4d4f36109affc7012f53c55135209
def w2x:_I:=0x259c39f6756876e5b5fcf0f109cbb4c00
def w2y:_I:=0xb029b29ecc7cae5126386d1b3f42700
def w2z:_I:=0x35dc659709376d88bae0bdd26cc4c00
def w2A:_I:=-0xa88ffd5da25608a3c05a9adf4c887284
def w2B:_I:=0x259c5aad33ba513c341b56321ec5e8400
def w2C:_I:=0x56dc22d142dd09709fb4054a04cc6c100
def w2D:_I:=0x3dff1818b76a0ab605b201e66d5feb500
def w2E:_I:=0x13485f60adb18d41795fae677164f1900
def w2F:_I:=0x1912dc368db642b5f8b2c2610d85df000
def w2G:_I:=0x4e743ca0e1436e8726d0cd300
def w2H:_I:=0xcd0fcb453ce675f601bad35ce717eec00
def w2I:_I:=0x958b38fe45fbc30c4e63b89c1c1dffd00
def w2J:_I:=0x3eda2a48332ddd76c7f6e2b3bed3d5b12
def w2K:_I:=0xec272295d9ae3aa93614f79554fa12d60
def w2L:_I:=0x415e888dbb40ca13a4ad8f319d725f780
def w2M:_I:=0x907a9ef96b87a76546c440bb4ad1ea00
def w2N:_I:=0x483d4f7cb5c3d3b2a362205da568f500
def w2O:_I:=0x464562cc994cf622c4cfbc2340a9791f
def w2P:_I:=0x3cdc541baaaecc7b19c0955fe53c6b8aa
def w2Q:_I:=-0x2a23d3b9157db46047ee1fb661d482a1
def w2R:_I:=0xc8bdfd3720feb91fe305ace9632e5080
def w2S:_I:=0x3e39b737e68afc3b13fc709f49b267a00
def w2T:_I:=0x5bb1cc163dfd5af6c8e873315f51640
def w2U:_I:=0x78d1ad09838c5d6962405799bdb9d54a
def w2V:_I:=0x5cb6f2d5c3b95beaf8d77aee59f7d89b
def w2W:_I:=0x271ab066444940ff560fc4324785d352
def w2X:_I:=0x74e56891049a09370838c78ddd4d46200
def w2Y:_I:=0x3ceff70afb8cfcc911814c37f0e994380
def w2Z:_I:=0x40d39f37370fe46254bd7983d9dac1f80
def w30:_I:=0x1c71f00ecd105380b979272899ab9b700
def w31:_I:=-0xa5e7b6b5648f84fdc5423cb5ad9853ce
def w32:_I:=-0x9053e5b9be377066ec49d9b3c531b23ae
def w33:_I:=0xb0f7294a04dd5aa849e040c1ca3c152
def w34:_I:=0x18146fd43c969be636760ac9e1cda700
def w35:_I:=0x13fcb5b2d0b44479ec52238668b3f7a3a
def w36:_I:=0x8b6c472a1f5dc2c21ea945d11cae054c
def w37:_I:=0xa117916204bb27372dab1f77a7a271b8
def w38:_I:=0x9f5bd49affbf0ac1d73acc1d786a5410
def w39:_I:=0x24864cc9c5b21042c4b25120f4c4a5760
def w3a:_I:=0x117b03b43cb9387670791bf09d4bd8fe0
def w3b:_I:=0xffd506ab4b95b95c1ed39f28d93b7c90
def w3c:_I:=0x1371382decfa8f899c862394c28e33520
def w3d:_I:=0xc93b70679c0638be062e5318421ed358
def w3e:_I:=0x1303fbdfb7b51f463d90be778d9114d7c
def w3f:_I:=0xa16b7fd1bf770f178704d73168a1fd00
def w3g:_I:=0x3757e72d82303e3072945ece8becb56ac
def w3h:_I:=0xb9b92cfac5b5b6eb2627ecb42c60a154
def w3i:_I:=0x276687985f8d546878cbf8e0c650c9b80
def w3j:_I:=0x9f9dca307c619beea415e72b66235d4
def w3k:_I:=0x19854c39c0ea971a9c53f11f342375e00
def w3l:_I:=0x1c55bccaab65272a8e3848e337b57c0ae
def w3m:_I:=0x91398c58bda10889d77f114d90a650dc
def w3n:_I:=0xc59516f3ec3a1531bf340b330a6a3b98
def w3o:_I:=0x516152aac4dc50588730863efcdc1bd0
def w3p:_I:=0x324c8b2ef43485b7b65c381500a7a582c
def w3q:_I:=0xdf9c7f8a0f1e177620210715a5d4c2fc
def w3r:_I:=0x94e49e122a550f2269343cc6dd71884
def w3s:_I:=0xa9cb7927f2200fe2c2ebd0b25596e310
def w3t:_I:=0xd6d2823699c910e1e1314cf28eb745be
def w3u:_I:=0x9b860d51c7dcb20d4737f3b437e84
def w3v:_I:=0xef413330c64ab3722d0729931b292918
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rqr,rqs],[1,1]⟩]
theorem Q7:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[ru4,ru5,r4w],[1,1,1]⟩,⟨[r75,ru6,ru7],[1,1,1]⟩]
theorem Qe:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩,⟨[r6h,r4w,rl2,rr],[2,3,1,1]⟩]
theorem Q3:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r92,rnr,ru8,r9B,rns,ru9],[-6,-6,10,12,2,1]⟩]
theorem Qg:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[rc0,rmS,r5q,r8,rt8,rAs,rAt],[1,-1,-1,1,1,3,1]⟩,⟨[rhA,r8f,r47,r4w,rua,r9S,rub],[10,-6,-6,10,2,12,1]⟩,⟨[r75,r4D,r5q,rc4,r9B,rAu,rAv],[10,-6,-6,2,12,10,1]⟩,⟨[r5m,r7L,r7,ruc,rud,ra,rue],[12,4,4,12,4,28,-1]⟩,⟨[r2,r27,r7,rjZ,ruf,r0d,rug],[3,3,3,1,4,5,6]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qb:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,rnt],[22,2,17,62,1,-62,2,-4]⟩]
theorem Qf:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rhp],[2,4,1,1,43,2,1,51,-1]⟩,⟨[rt9,rAw,rAx,r8,r48,rbM,rAy,rAz,r3],[-2,6,1,2,8,4,2,1,16]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,ra,rl5,r1r,rui,ruj,rfe,ruk,rul],[2,14,6,6,-6,2,12,10,1]⟩,⟨[r2m,r9g,r3,r5y,r7,r2,rum,rfe,ruo],[2,-6,6,6,2,8,10,12,1]⟩,⟨[rnu,r5t,rup,ruq,r3,rU,r9B,r8,rur],[10,-6,2,6,2,6,12,8,1]⟩,⟨[r5m,rck,reg,rus,r3,ra,rut,r9S,ruu],[6,-6,2,6,2,14,10,12,1]⟩,⟨[r1o,ruv,ruw,r9v,rux,riT,ruy,ruz],[4,12,24,28,4,36,36,-9]⟩]
theorem Q8:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[rlc,r8f,r4w,rg,r8,rd4,r2O,r9S,ra7,rek],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[rhA,rld,rnv,rhj,ruA,r8,r7,rbM,rnw,r4w],[10,2,-6,6,1,2,14,12,6,10]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,rAA,r9B,r7q,rnZ],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[rAB,rld,rnv,rhj,r4w,r7,rbM,rnw,r8,rvv],[10,2,-6,6,10,14,12,6,2,1]⟩,⟨[r2,r4w,ruB,ruC,r7,ruD,rnx,ruE,ruF],[2,6,2,1,5,3,6,-3,1]⟩]
theorem Qd:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r45,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,rF,r1b,r0],[1,w0i,w9,wy,w9,w5,wR,w6,w7,wS,w0,w1,w2,w3,w4]⟩,⟨[r45,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,rF,r1F,r0],[1,w0i,w9,wy,w9,w5,wR,w6,w7,wS,w0,w1,w2,w3,w4]⟩,⟨[r45,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,r5B,r1b,r0],[1,w0i,w9,wy,w9,w5,wR,w6,w7,wS,w0,w1,w2,w3,w4]⟩,⟨[r45,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,r5B,r1F,r0],[1,w0i,w9,wy,w9,w5,wR,w6,w7,wS,w0,w1,w2,w3,w4]⟩,⟨[r45,ru,rk,rc,r1,r7,re,r0d,rb,r1e,r0o,r1B,r5B,r0e,r0,rV],[1,wA,wA,wH,w5,w0O,w0P,w0Q,w0R,w01,w0,w1,w2,w3,w0S,w1I]⟩,⟨[r45,ru,rk,rc,r1,r7,re,r0d,rb,r1e,r0o,r1B,r5B,r1F,r0,rV],[1,wA,wA,wH,w5,w0O,w0P,w0Q,w0R,w01,w0,w1,w2,w3,w0S,w1I]⟩,⟨[r45,r1e,ru,rc,r1,r7,re,r0d,rb,r0o,rqx,r60,rk,r3D,r0,r6p],[1,w01,wA,wH,w5,w0O,w0P,w0Q,w0R,w0,w1,w2,wA,w3,w0S,0x7d441e14d47f2704920b1f653816d6a1]⟩,⟨[r45,rk,r0n,r1,r2,r0b,r5,ri,r9,r0o,r1V,r0u,r0J,r3D,r0,r7i],[1,w07,wv,w5,wI,w08,w6,w09,w7,w0,w1,w2,w0a,w3,w4,w0j]⟩,⟨[r45,rk,r0n,r1,r2,r0b,r5,ri,r9,r0o,r1V,r0u,r0J,r1F,r0,r7i],[1,w07,wv,w5,wI,w08,w6,w09,w7,w0,w1,w2,w0a,w3,w4,w0j]⟩,⟨[r45,rk,r0n,r1,r2,r0b,r5,ri,r9,r0o,r1V,r5B,r0J,r3D,r0,r7i],[1,w07,wv,w5,wI,w08,w6,w09,w7,w0,w1,w2,w0a,w3,w4,w0j]⟩,⟨[r45,rk,r0n,r1,r2,r0b,r5,ri,r9,r0o,r1V,r5B,r0J,r1F,r0,r7i],[1,w07,wv,w5,wI,w08,w6,w09,w7,w0,w1,w2,w0a,w3,w4,w0j]⟩,⟨[r45,rk,r0n,r1,r2,r0b,r5,ri,r9,r0o,r1V,rqy,r0J,rqz,r0,r8s],[1,w07,wv,w5,wI,w08,w6,w09,w7,w0,w1,w2,w0a,w3,w4,0x94a5744ea585f98f5c888180eb598ca0]⟩]
theorem Q6:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r45,r14,ru,rk,r12,r8,r1,r7,re,rb,rc,r0o,r1B,r0Y,r0e,r0I,rV],[1,w6,w0T,w0U,wm,w02,w5,w0V,w0W,w4,w02,w0,w1,w2,w3,wT,w03]⟩,⟨[r45,r1e,rn,rk,r8,re,r1,r1H,r4,r9,r0o,r1B,r0Y,rc,r0e,r0,rV],[1,w01,wA,w0X,w0Y,w0Z,w5,wA,w10,w11,w0,w1,w2,w12,w3,w4,w13]⟩,⟨[r45,r2x,rc,r7,r6,r1,ru,r0S,rP,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[1,wd,0x25f3528d0ee0fb0cfdd7cfb0716947580,0xe05695dcef8b19076884d8b20167be00,0xe1ea406c2119fed85dd2748b78b0f000,w5,0x2886f5d729bee1941f1e083f38e2b0800,0x5755678752a4536cfd9cc61767eb5100,w7,0x26bd48053a8f85329f7fc4e40cb8f6c80,w0,w1,w2,wj,w3,w4,wc]⟩,⟨[r45,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,wd,0x23b467f02757eb9bc51da7d5f05f47680,wj,w5,0x1ddbdedeaecd20537f912074ed0be2380,wH,0x12b410bb0af9ecfe90acecba89ceec800,wa,w9,w0,w1,w2,wm,w3,w4,wc]⟩,⟨[r45,r7K,r8,re,r1,rc,rn,r6,rP,rg,r0o,r1B,r0Y,r3,r0e,r0,rV],[1,wd,w14,w15,w5,0x207c58e62073f5a7b8049f4e33a5dcc80,w0k,w0l,w7,0x1bcf54b75db57a6813d9641f913221a80,w0,w1,w2,0x31e02c9d729a77fc2c77cc9c1a27cc00,w3,w4,wc]⟩,⟨[r45,r3u,r7,rc,r0S,r1,r6,r3,r4,r9,r0o,r1B,r0Y,re,r0e,r0,rV],[1,wd,0x30512b388705a43c4b140e3739568da00,wU,w0b,w5,w0m,0x23119f5eb4949c5d4f443bddc263fb700,0x89359424c53ecb692a1492b382131d00,0x8b1e9dba913412a3a3996a6f340f79c0,w0,w1,w2,wj,w3,w4,wc]⟩,⟨[r45,r1k,re,r7,r8,r1,r3,r6,rc,r9,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,w0n,wj,0x31e1cfcbebdd382aa271309ce16c81800,0x31d31329a88476887cacac95e0022000,w5,0x16dce60a11282c6acf5e451d44f498400,w04,wa,w7,w0,w1,w2,w0o,w3,w4,wc]⟩,⟨[r45,r1y,re,rn,r6,r7,r1,r3,rP,r8,r0o,r1B,r0Y,rc,r0e,r0,rV],[1,w0p,wj,w0q,w1J,0x3c82fa4a1d3c0f667ae56b8a327457980,w5,0x1c2d7b4929d79808bb986293ed78834c0,w7,w0r,w0,w1,w2,w9,w3,w4,wc]⟩,⟨[r45,r00,r8,r3,r6,r1,rc,r1v,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,w16,0x7c23e4675c3a27109e006a217047f2440,0xa52448808b7869ebd857b13fb28e6b280,0xdaa6a0a1076bd3641a65f1d91131aae00,wk,wV,w17,wl,0xc7ce3013aa089f683c940405a841e2880,wi,we,wf,w18,wg,wh,wB]⟩,⟨[r45,r00,r1K,r3,r8,r1,rc,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,w16,w17,0xd39886d5fbe65b3f5a91bd9e9607ad80,w1K,wk,wV,w0s,wl,w0t,wi,we,wf,w18,wg,wh,wB]⟩,⟨[r45,r00,r1p,r3,r8,r1,rc,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,0x2a16c8d351f5156b3b7e78a47d5649a0,w1L,0x6e515c1e896a586f6e1d5a05653e62a0,0x9575af1538d927c4991d8307bc7a44fc0,wk,wV,w0s,wl,w0t,wi,we,wf,0x28f008876ebd071b16e17cdaf8b64df80,wg,wh,wB]⟩,⟨[r45,r1w,r8,r3,r6,r1,rc,r00,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,0x63b849912dc4ef139dfc71d1e924b80,0xaae246e369ae7721d00ebf7bd59128840,0x85b08d5c90248078072484b297e2fdc0,0x6d95102a3d5c6de6a599d55b7a3181a00,wk,wV,0x18f31c2e5e173c53dc5715146943fa00,wl,0x204ea481cf27d5d54935fcd712a635780,wi,we,wf,0x3e5ca0559f9256784dd2b94f11cd31800,wg,wh,wB]⟩,⟨[r45,r1t,r8,r00,r3,r1,rc,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[35,w1L,0x494d0bef9dd0b19e4176011b5a453807c0,w1M,0x4fe9d5a6afe54791ba1136823b8a328c0,0x48955fef5bfeca2f064cfa8f7bf2a4aa2,0x28a53dced87f2b7d0cd456f88a2bfe25c0,0x3359c3963128eb40d419ae3bf22daa0000,0x42dc4f7ae288bcfe9d297ea95580ae40,0x14f38100374263e527546065f198b9f880,0x5818e3819a9659722cf995356facd630a,0x19620eabf4665149c8a75a407b5e4a96,0x439abbbbdeb7285b5572744dcc44b89bb,0x19d2931195646354187bbe67c49f7bf600,0x1c8375f53c756a0f841629b9fed194c12,0x553c9c3f135afc0d75febc2cc6b3032200,-0x16cf05321e9bfbabdb0880c54a50a81603]⟩,⟨[r45,r1x,r3,r7,r8,r1,re,rn,r4,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wd,0x308fef99b9c70d52103e0d2f76daceb80,w1N,wH,w5,wj,wm,wa,w9,w0,w1,w2,w1O,w3,w4,wc]⟩,⟨[r45,rn,r1a,r6,r1,r4,re,r3,r7,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,wm,wd,w04,w5,wa,wj,0x1cdc5c61e563cd5a68dbd5d1e557f780,w1P,w9,w0,w1,w2,wt,w3,w4,wc]⟩,⟨[r45,r3u,rx,r00,r1,r4,re,r6,r7,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w19,0x24fbf80823cbda332ef0a0fab00e800,w19,w5,wa,0xaeaacf0ea548a6d9fb398c2ecfd6a200,w04,0x52a8cf128414d6b2e7f391f1d7c3d500,w9,w0,w1,w2,0x1d395a244126824dc20e31e3775351880,w3,w4,wc]⟩,⟨[r45,r1k,r6,r3,re,r1,r4,rn,r7,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w0n,w04,w1a,wj,w5,wa,w0o,w1P,w9,w0,w1,w2,wt,w3,w4,wc]⟩,⟨[r45,r1y,r6,rn,r3,r1,r4,re,r7,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w0p,w1J,w0q,w1b,w5,wa,wj,0x17599d353a099e7f1eb5910d5c5abfb00,w9,w0,w1,w2,wt,w3,w4,wc]⟩,⟨[r45,r00,r2N,r6,rc,r1,r2,rP,rg,rx,r0o,r1B,r0Y,rk,r0e,r0,rV],[1,wd,w0k,w0l,0x1c33e6a7d53c0f6f472f05b92d08cc000,w5,0x1ff1f966642834af16835b13397cc9300,w7,0x133e703ac745adf7322e30f583f800180,0x8f5766d0df661781500d4c3a910cbe80,w0,w1,w2,w0b,w3,w4,wc]⟩,⟨[r45,r2y,re,r4,r0S,r1,r6,rk,r7,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,wd,w1c,wa,w0b,w5,w0m,wU,w1d,w9,w0,w1,w2,wU,w3,w4,wc]⟩,⟨[r45,r02,r8,r3,rc,r1,ru,r1v,r6,r9,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,0xaeaacf0ea548a6d9fb398c2ecfd6a20,0x7cbcb7662bf6cd52e3f9ed8c17e6cf400,0x66c3e2f2dbf6b6108f070c5aed1496b20,w1e,wk,0x77c6494ebca62cff63c13d05a8dd3b440,w1Q,0x7e2b07ac94990076c5e5b2bab8cdf8ec0,wl,wi,we,wf,0x56b9d77902ba8b5c9d6f542ec143c7ac0,wg,wh,wB]⟩,⟨[r45,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wm,wd,wj,w1N,w5,0x4345a3833e03ba7f16e45deac7ee70b80,wH,wa,w9,w0,w1,w2,w1O,w3,w4,wc]⟩,⟨[r45,r1K,r6,r7B,r3,r1,r8,rc,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,w17,w0s,w16,0x2f56e4de3c06964a88ba593b0df8667c0,wk,w1K,wV,wl,w0t,wi,we,wf,w18,wg,wh,wB]⟩,⟨[r45,r1a,r6,r8,r3,r1,rn,rc,rP,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,wd,w04,w0r,w1R,w5,wm,w9,w7,w1S,w0,w1,w2,wj,w3,w4,wc]⟩,⟨[r45,r02,r1p,r3,re,r1,r6,r8,ru,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[11,0x2568217615f3d9fd2159d975139dd900,0x63c0593ae534eff858ef9938344f9800,0x1a7f17b3a4e20fbdf79fa4b2ede524600,0xb66da61ee0e308b1144d50234f954e600,0x16cfdc528aa088afb185e858fb11beb92,0x13eb7b517faa9d597264462799d44fea80,0xed5466888937dd7e1d3294049930b9b80,0x79ee5ad59448cac6531c59cfd335efb80,0xcb13495be55ccc00477bdd5d8f2f43b80,0xcc637ff2e1956cf87b0731ae998cc37c0,0x1bb00cfcd8d02abd7bd9696890cfeb8ba,0x7fa3f20199c7ff29e25f7cb1f7567e6,0x153f4250fcda7a65d906b6d69f48cc4e3,0x8f61dc21a50c98fd90e47a0db0eab182,0x1ac9e7f6910df771f1e25865d80c601200,-0x72b1ee3ddbbfea3b9de19d79b036806eb]⟩,⟨[r45,r1w,r8,r3,r6,r1,rc,r02,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[125,0xcdb62b4f93b22e365f889c00ced15380,0x12265792ecd5662b373a8aef4a06289ae40,0x2a4b22d46056cb3dfee89da95c30d3bfc0,0xa752ecdac12cca4b4852c213be7abb7a00,0x1033a0d7b6d203fcc84377edbdf3e02f1e,0x91299399977d0907c01aed77a453f96240,w1T,0xeec9ae2496c3c78d55dd56a5e83949c0,0x2aaee83c5646fb430d892479ac3e756b80,0x13aa207f3713d8897c5323975b369461b6,0x5aa758f868db2250a80c8b7894079caa,0xf171c30cadb2b4b3e8067accb4f56ebe5,0x85801940cd523c4d2e0f1e030bf4dcac00,0x65d580b4fc7ec3ee4573b99844ec80fae,0x1306ac04efbfbcd54a5693256c5a3e69e00,-0x5175a4d791e3f08a576782c09bb2584e9d]⟩,⟨[r45,r1k,r8,r7,re,r1,r6,rn,ru,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,w0n,wt,w0u,wj,w5,w0v,w0o,w1a,wa,w9,w0,w1,w2,w3,w4,wc]⟩,⟨[r45,r1t,r8,r3,rc,r1,r02,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[65,w1Q,0x9513dbbaa18d02923ec45acb5bb3846940,0x1b9e178921b1e28caf3ea7d98783ac8340,0x4b7c05126d7e7555f34133cd92e3fc8f40,w1U,w1M,0x5f5d8fcdc902d97865544393e654ce0000,w1V,0x26e8cb00669fde17490a69e1e54034cd80,w1W,w1X,w1Y,0x4474b7a60b4653c7b7fb9edffb0206eb00,w1Z,w20,w21]⟩,⟨[r45,r1y,r8,rn,r7,r1,r6,re,ru,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,w0p,wt,w0q,w0u,w5,w0v,wj,w1b,wa,w9,w0,w1,w2,w3,w4,wc]⟩,⟨[r45,r02,r2,rk,rc,r1,r0j,r1v,rg,rP,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,w22,0xb7e0fa52de0bf12f4e8f8d9015d08fe80,0x13eac455fd372835dd7598652a0917c80,0xbc0574776224473cc985c6b035f19ccc0,wk,0x164f2449df3bd8c091d262fff2925417c0,w23,0xbe3c1786544c59f4c61c48f03d6342100,wl,wi,we,wf,0xe63146b64774bb36e0660ab44f9250c80,wg,wh,wB]⟩,⟨[r45,r02,r1K,r0j,rk,r1,r2,r01,ri,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,w24,w25,0x1e6bb48fd37039cc752b9760990e000200,0xd8ac7cd0fd965e05a392f261721c891a0,wk,0x14e0bf2ba92862e99d18480a15284e91a0,0xe4fad80594605c48ad11ed6209100ad0,0x8dae22e9c4b0d6b2a088e1187d8f3b890,wl,wi,we,wf,0xcbbd0c25be5267a2d073cf7cc6301c590,wg,wh,wB]⟩,⟨[r45,r02,r1p,rk,r0j,r1,r2,r01,ri,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,w22,w23,0xcff038cd5f5b6f72a6fb5f155ffab4940,w26,wk,0x1454faeb6f44b4006d4eced55406314940,0x9f18b7e8a288e7b0c8555301780166a0,0x9ac888ef32093c8f1b6c3e0a98c1fa520,wl,wi,we,wf,0xc18c122185b8514ca9c2f8f95bb34f120,wg,wh,wB]⟩]
theorem Q0:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r45,r1w,r0j,rk,r01,r1,r2,r02,ri,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,0x4a8accebaca18d6ed1da3e44defe8d0,w26,0xd2d9a4ce9419bef8fb2de58410b0a6160,0xb66417f2487b63e369e98676fdb0f2b0,wk,0x1426642b5bf8cf08080ba66e68fad23120,w24,0x966a66ed62ebc5459d2074648fb1100f0,wl,wi,we,wf,0xc300c8222017790fd3dc3c30b40e47d30,wg,wh,wB]⟩,⟨[r45,r1t,r0j,rk,r2,r1,r02,r01,ri,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[65,w25,0x189491a4cd52433bd3410cb14c12d8af880,0xae68d8a9205f1fa9058af950e950d78c00,0x10dc66876e961f9216adf3ce4cfa5a58c00,w1U,0x1db0a3ad9fd77214f2244a4b2bd8d3880,0xacf1697f1b35e51e91bb33ed8c2a4a000,0x75926f7ef450418a7979d8514b1de42500,w1V,w1W,w1X,w1Y,0xa3a06afde0061004221cf05cbd0fb08b00,w1Z,w20,w21]⟩,⟨[r45,r09,r8,r3,rc,r1,r6,r1v,r9,ru,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,w27,0x8eee824d07d9095eee25417ba2e280200,0x5a41a77424cb2cc8480942a63d878d180,w1e,wk,0x7be4ce4fb91cb8f544a0483cc76e82d00,w28,wl,0x70f39d382a31567adff0fd8bd4bed8f00,wi,we,wf,w29,wg,wh,wB]⟩,⟨[r45,r09,r1K,r3,r8,r1,rc,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,w27,w28,0x1898a73da92bcb3b7c04304fa03dc9640,0xca122a1d5f4b828aa37b99d5592621040,wk,wV,w0s,wl,w0t,wi,we,wf,w29,wg,wh,wB]⟩,⟨[r45,r1a,r3,r8,rn,r1,rc,r6,rP,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,wd,w1R,w0r,wm,w5,w9,w04,w7,w1S,w0,w1,w2,wj,w3,w4,wc]⟩,⟨[r45,r09,r1p,ru,r8,r1,r6,re,r4,r9,r0o,r1B,r0Y,r3,r0e,r0,rV],[1,0x3bd9cf235652f661cef628bb5296280,0x8ba6e3527416e98ee2e909b51609080,0xe45d0ed7afcdad4b1abb08424df72780,wt,w5,0x1be960f78d6fc8dc5e2aefdd8c490f880,wj,wa,w9,w0,w1,w2,w19,w3,w4,wc]⟩,⟨[r45,r1w,r6,r3,r8,r1,rc,r09,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[95,0x8f5df38ac471183b27f2dc3dae1f9480,0x802e04fe8983f1cb576fdfb708e17a6600,0x188a8d0109d452e20ba2bc3336f3ad5140,0xeff59202e129ab04a222c6ad59dd4734c0,0xc50328f7676a6ded5a3ea817be24e384a,0x6e52cc56027dbf2ed9ae10a29b9bfaf8c0,w1T,0xb57a8e96b0056eb3184c0ea70ca66b40,0x227766f2e74bac802c8280f435b2c06e80,0xef1efbcd7f05ce35e7ca02b59cd520cd2,0x44e59589975edca3b2ead065e124814e,0xb77f6b47135edb410c7fcdf7bcba875d7,0x6f16dc3a8128443b577b7f58316491e000,0x4d64d27511d0fb4eafa9def8d838dce7a,0xe75b5ef4591b87924045b59e1b539aca00,-0x3de8c4f5c0cbf4402df282178091c83bbf]⟩,⟨[r45,r1k,re,ru,r8,r1,r6,rn,r4,r9,r0o,r1B,r0Y,r7,r0e,r0,rV],[1,w0n,wj,w1a,wt,w5,w0v,w0o,wa,w9,w0,w1,w2,w0u,w3,w4,wc]⟩,⟨[r45,r1t,rc,r3,r8,r1,r09,r6,rP,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[25,0x11ebbe71588e230764fe5b87b5c3f290,0x1d0850b8517f6834c00562b18743fead40,0x8272d38e32c0dc172b7eed06acf13eb00,0x3f25ad292dc798cb5316a012abdbea5140,w1f,0x60ac2987e59bc98f5a0074731e495c40,0x24add4d8fe8af12e4e5b7c73f6209e0000,0x2fc1efa0eaf3f4b5ddf9115461a50ec0,0xef713002778907f1c17b291f5b63bb180,w1g,w1h,w1i,0x1d3be91cde9ece965a63de24aeaead2000,w1j,w1k,-0x104aba918393fce877e1808cebf0780fb9]⟩,⟨[r45,r1y,r6,r7,r8,r1,rn,re,r4,r9,r0o,r1B,r0Y,ru,r0e,r0,rV],[1,w0p,w0v,w0u,wt,w5,w0q,wj,wa,w9,w0,w1,w2,w1b,w3,w4,wc]⟩,⟨[r45,r09,r0t,rk,r2,r1,r0j,r01,ri,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,w1l,w1m,0x105a39b707ec04f2db148c84e134c55960,0x16b8d92b91b88bc546e3ad54aa564ef2e0,wk,0x211b87ea4c1293df565d6588d3136dcc80,0x24cb3cd019dafe5891ac09cc7128e6eb0,0x4a3b74fa82f1ecf68bf820358bc788cf0,wl,wi,we,wf,0xf7b7364943fa30cde0dd2bb4e6f370eb0,wg,wh,w1n]⟩,⟨[r45,ru,rk,r12,r8,r1,r7,re,rb,rc,r14,r0o,r1B,r0Y,r1F,r0I,rV],[1,w0T,w0U,wm,w02,w5,w0V,w0W,w4,w02,w6,w0,w1,w2,w3,wT,w03]⟩,⟨[r45,rn,rk,r8,re,r1,r1H,r4,r9,r1e,r0o,r1B,r0Y,rc,r1F,r0,rV],[1,wA,w0X,w0Y,w0Z,w5,wA,w10,w11,w01,w0,w1,w2,w12,w3,w4,w13]⟩,⟨[r45,r6,r7,re,r1,ru,r8,r4,r9,r2x,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,w2a,w2b,wj,w5,w2c,wH,wa,w9,wd,w0,w1,w2,wm,w3,w4,wc]⟩,⟨[r45,rc,r7,r6,r1,rk,rj,rP,rg,r00,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,wv,w2d,w0l,w5,w15,w2e,w7,wv,wd,w0,w1,w2,w0k,w3,w4,wc]⟩,⟨[r45,re,r4,r0S,r1,r6,rk,r7,r9,r2y,r0o,r1B,r0Y,r8,r1F,r0,rV],[1,w1c,wa,w0b,w5,w0m,wU,w1d,w9,wd,w0,w1,w2,wU,w3,w4,wc]⟩,⟨[r45,r1e,rk,rc,re,r1,rn,r4,r9,r02,r0o,r1B,r0Y,r2,r1F,r0,rV],[25,w2f,w2g,w2h,w2i,w1f,w2j,w2k,w2l,w2m,w1g,w1h,w1i,w2n,w1j,w1k,w2o]⟩,⟨[r45,r1e,rk,rc,re,r1,rn,r4,r9,r09,r0o,r1B,r0Y,r2,r1F,r0,rV],[5,w1m,w2p,w2q,w2r,wk,w2s,w2t,w2u,w1l,wi,we,wf,w2v,wg,wh,w1n]⟩,⟨[r45,r14,ru,rk,r12,r8,r1,r7,re,rb,rc,r0o,r9d,r60,r3D,r0I,r3j],[1,w6,w0T,w0U,wm,w02,w5,w0V,w0W,w4,w02,w0,w1,w2,w3,wT,w03]⟩,⟨[r45,r1e,rn,rk,r8,re,r1,r1H,r4,r9,r0o,r9d,r60,rc,r3D,r0,r3j],[1,w01,wA,w0X,w0Y,w0Z,w5,wA,w10,w11,w0,w1,w2,w12,w3,w4,w13]⟩,⟨[r45,r2x,r6,r7,re,r1,ru,r8,r4,r9,r0o,r9d,r60,rn,r3D,r0,r3j],[1,wd,w2a,w2b,wj,w5,w2c,wH,wa,w9,w0,w1,w2,wm,w3,w4,wc]⟩,⟨[r45,r00,rc,r7,r6,r1,rk,rj,rP,rg,r0o,r9d,r60,rn,r3D,r0,r3j],[1,wd,wv,w2d,w0l,w5,w15,w2e,w7,wv,w0,w1,w2,w0k,w3,w4,wc]⟩,⟨[r45,r2y,re,r4,r0S,r1,r6,rk,r7,r9,r0o,r9d,r60,r8,r3D,r0,r3j],[1,wd,w1c,wa,w0b,w5,w0m,wU,w1d,w9,w0,w1,w2,wU,w3,w4,wc]⟩,⟨[r45,r02,r1e,rk,rc,re,r1,rn,r4,r9,r0o,r9d,r60,r2,r3D,r0,r3j],[25,w2m,w2f,w2g,w2h,w2i,w1f,w2j,w2k,w2l,w1g,w1h,w1i,w2n,w1j,w1k,w2o]⟩,⟨[r45,r09,r1e,rk,rc,re,r1,rn,r4,r9,r0o,r9d,r60,r2,r3D,r0,r3j],[5,w1l,w1m,w2p,w2q,w2r,wk,w2s,w2t,w2u,wi,we,wf,w2v,wg,wh,w1n]⟩,⟨[r2Y,rd,r2i,rj,r2,re,r1,ra,r1c,r5,ri,r9,rI,rdd,r1P,r2F,r0,r0i],[1,w8,w2w,wn,wJ,wz,w5,w8,ww,w6,wb,w7,w0,w1,w2,w3,w4,w0w]⟩,⟨[r2Y,rd,rV,re,r2,r1,ra,rj,r1c,r5,ri,r9,rI,r6s,r1P,r2F,r0,r0i],[1,w8,w0c,wz,wJ,w5,w8,wn,ww,w6,wb,w7,w0,w1,w2,w3,w4,w0w]⟩,⟨[r2Y,r5,rd,rf,rj,r7u,r33,ra,r04,r2,ri,r9,rh,rjk,r1P,r2F,r0,r3j],[1,w6,w8,wz,0x3052f65bc2fc984b5c7666cfe8f695caa,0x142df7436c282f22ec165e3626f57f3d6,wq,w8,w5,w0d,wb,w7,w0,w1,w2,w3,w4,w2w]⟩,⟨[r2Y,rq,raI,r9,rcw,r0M,ra,rd,r5,rj,r04,rr,r1F,r2,ri,r0R,r0,r84],[1,wo,ww,w7,w0,wq,w8,w8,w6,w0e,w5,wz,w2,wR,wb,w3,w4,w1]⟩,⟨[r2Y,rAC,rq,re,r2,r0M,rj,r5,ri,r9,r04,rcw,r1F,raI,r0R,r0,r84],[1,wy,wW,w2x,0x5dd0d5394ccdcc273c5bdedddb0ab2a00,wq,wX,w6,wb,w7,w5,w0,w2,wv,w3,w4,w1]⟩,⟨[r2Y,rx,r7,r1o,r0M,rq,rd,rU,r5,r9,raf,r04,raQ,rcv,r6a,ra,r0,r84],[1,wn,w2y,w2z,wq,w2A,wX,wb,w6,w7,w3,w5,w2,w0,w2B,wX,w4,w1]⟩,⟨[r2Y,rd,rx,rU,rf,r0M,ra,rq,r5,r9,raf,r04,raQ,rcv,r6h,rj,r0,r84],[1,w8,ww,wb,w0x,wq,w8,wo,w6,w7,w3,w5,w2,w0,w2C,w2D,w4,w1]⟩]
theorem Q1:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r2Y,r0d,r8k,r0I,r0M,rj,rf,r5,rfx,r6a,raf,r04,raQ,rcv,rq,r0,r84],[1,wv,w1o,w7,wq,0x827ffad051c8deb22434a52c20f899d80,wF,w6,wv,wr,w3,w5,w2,w0,wW,w4,w1]⟩,⟨[r2Y,rq,rx,rr,r0M,r2,r5,r9,raf,r04,raQ,rcv,r7X,rj,r3M,r0,r84],[1,wW,wS,wF,wq,w2E,w6,w7,w3,w5,w2,w0,wy,wX,wb,w4,w1]⟩,⟨[r2Y,rb3,rf,r2,r0M,ra,rd,r5,ri,r9,raf,r04,raQ,rcv,rq,rj,r0,r84],[1,ww,wz,w0d,wq,w8,w8,w6,wb,w7,w3,w5,w2,w0,wo,w2F,w4,w1]⟩,⟨[r2Y,r5,r2,rd,r7j,r0M,ra,rr,rj,r04,rU,r9,rI,r60,r3D,r0R,r0,ruJ],[1,w6,wR,w8,w0c,wq,w8,w0x,w0e,w5,wb,w7,w0,w1,w2,w3,w4,ww]⟩,⟨[r2Y,rbQ,rd,r2,r04,r0M,ra,r7j,r5,ri,r9,rI,r60,r3D,re,r0R,r0,rj],[1,ww,w8,w0d,w5,wq,w8,w0c,w6,wb,w7,w0,w1,w2,wz,w3,w4,w0e]⟩,⟨[r2Y,ro0,r5,r0M,ra,re,r04,ri,r2,rj,r9,rh,r0Y,r0e,rd,r2F,r0,raJ],[1,ww,w6,wq,w8,wz,w5,wb,w0d,w0e,w7,w0,w1,w2,w8,w3,w4,w0c]⟩,⟨[r2Y,rae,ra,r0I,r0M,rU,rr,r2,r5,r04,rni,rI,r5B,r1F,rb,r35,rd,r4W],[1,wn,w8,0x2715b3745e480230aa55e555af8edd2c0,wq,wv,w0x,wR,w6,w5,w0e,w0,w1,w2,w4,w3,w8,w0c]⟩]
theorem Q9:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r2Y,r2,r1c,rj,r2z,r0q,r1,rp,re,r5,r9,rI,rdd,r51,ri,r2F,r0,r0i],[1,0x25d95b1dd81a5c8c766e925fe3dd98680,0x25295d13a9617e63d72220603ad663280,0x37f784f76438632b7ff5062e90820b980,0x12ce1cfee82712fd6a27a6ce56af78a00,w2G,w5,w2G,0x259c39f71250f0277883cdff576d4f200,0x18f01649d20971f00204fddba0071300,w7,w0,w1,w2,0x24ec3be13e57121d6934f3efeb67a4c00,w3,w4,0x30ffba863f6e0f2251a2fb8f54dd5b460]⟩,⟨[r2Y,r2i,r1O,rj,rd,rX,r1,ra,r2,rp,r5,rP,rg,rI,rdd,r51,r2F,r0,r0i],[5,0xde1274a1aa6fa729107267c87bf536c0,w0f,wY,wr,ws,wk,wr,ws,wK,wm,wl,wL,wi,we,wf,wg,wh,wZ]⟩,⟨[r2Y,rd,r2i,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,rI,rdd,r1P,r2F,r0,r0i],[5,wr,0x17898b405f0a495b0af2edf55bc924a6d,wY,ws,ws,wk,wr,w0f,w0f,wm,wl,w2H,wi,we,wf,wg,wh,wZ]⟩,⟨[r2Y,rd,rV,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,rI,r6s,r1P,r2F,r0,r0i],[5,wr,w0g,wY,ws,ws,wk,wr,w0f,w0f,wm,wl,w2H,wi,we,wf,wg,wh,wZ]⟩,⟨[r2Y,r1q,r0q,rf,rj,r7u,r33,rp,r04,r2,ri,r9,rI,rjk,r1P,r2F,r0,r6p],[1,w1p,w6,w1q,w1r,w1s,wq,w6,w5,w1t,w1u,w7,w0,w1,w2,w3,w4,0x5e30fa480371668759b618a127796af7]⟩,⟨[r2Y,r1q,r0q,rf,rp,rj,r7u,r33,r9,r04,ri,r2,rI,r1W,r1P,r2F,r0,rfc],[1,w1p,w6,w1q,w6,w1r,w1s,wq,w7,w5,w1u,w1t,w0,w1,w2,w3,w4,w1v]⟩,⟨[r2Y,r1q,r0q,rf,rp,rj,r7u,r33,ri,r04,r2,r9,rI,r6s,r1P,r2F,r0,r5i],[1,w1p,w6,w1q,w6,w1r,w1s,wq,w1u,w5,w1t,w7,w0,w1,w2,w3,w4,w1v]⟩,⟨[r2Y,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,r9,rht,rjl,r3D,r2F,r9F,r0,r0i],[1,w8,wo,wz,wJ,wE,w5,w8,wn,w6,wb,w7,0x1332aa6ec8a455bf4b3654d4a294913d2,w1,w2,w3,w0,w4,w0w]⟩,⟨[r2Y,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,r9,rd0,rhu,r0i,r1F,r0R,r0,rcw],[1,w8,wo,wz,wJ,wE,w5,w8,wn,w6,wb,w7,w1,wE,w0w,w2,w3,w4,w0]⟩,⟨[r2Y,rqG,rq,rj,r9F,rcs,r1,rqH,r5,r4,r9,r0i,rT,r1F,re,r0R,r0,r84],[1,wy,wW,w2I,w0,w2J,w5,w1o,w6,wa,w9,w2K,w2L,w2,wF,w3,w4,w1]⟩,⟨[r2Y,rq,rj,rqH,r9F,rcs,r1,re,r5,rqG,rU,r0i,rT,r1F,r0I,r0R,r0,r84],[1,wW,w2I,w1o,w0,w2J,w5,wF,w6,wy,wv,w2K,w2L,w2,w7,w3,w4,w1]⟩,⟨[r2Y,rd,rq,re,rr,rT,r0M,ra,rj,r5,r9,raf,r04,raQ,rcv,rd3,r0d,r0,r84],[1,w8,wo,w0h,ww,wE,wq,w8,wn,w6,w7,w3,w5,w2,w0,wE,wb,w4,w1]⟩,⟨[r2Y,rd,rq,re,rT,r0M,ra,r2,rj,r5,ri,r9,raf,r04,raQ,rcv,rd3,r0,r84],[1,w8,wo,wz,wE,wq,w8,wJ,wn,w6,wb,w7,w3,w5,w2,w0,wE,w4,w1]⟩,⟨[r2Y,rP,rd,rp,r1E,rj,r1,ra,re,r0i,rm,r5,rh,rqA,r1P,r0R,r0,r3j],[5,wl,0x66afdf4444e15d066ee84f992dd52680,0x3def9b22cffebc2c444fc17aba2aa7d80,0x445a9917144cd1fcab3e46744d07fa400,0xd37affbf69124d013adc0118479641a80,wk,0x8f2030226ce7b9c9bd6b11e22ced46e80,0xba455eae922df1c41ea031dd67cead80,wZ,w0y,wm,wi,we,wf,wg,wh,w0g]⟩,⟨[r2Y,ra,rm,rj,rU,r1E,r1,rr,r0i,rp,r5,rAD,r9,rh,r0Y,r0e,r2F,r0,raJ],[1,0x1c1a4da16bb2aaa0c32f76f6689f7ef00,-0x17595776e6d7c47e49c8b9f9180964080,0x2566892f31770d40d56a9734a8ac8a000,w2M,0xe0d26d0b5d955506197bb7b344fbf780,w5,w2M,0x155faf4cba5a9b5736f02ec10f435d060,0x94c30a630fe6f2de830fe7de3b9a4900,w6,w2N,w7,w0,w1,w2,w3,w4,w2O]⟩,⟨[r2Y,rae,rm,r2,r04,r0M,rr,r3,r5,rU,r9,rI,r5B,r1F,r3G,r35,r0,r4W],[1,wr,wy,wI,w5,w2P,wF,0x12ce1213a5ee4800b0f456b8289273e00,w6,wb,w7,w0,w1,w2,wy,w3,w4,w2Q]⟩,⟨[r2Y,r04,rm,r6h,rg6,rj,r1,ruK,rr,r5,rp,r9,rI,r5B,r1F,r35,r0,r4W],[1,0xb5825fa232684ffea1c582e0e8b82a0,-0xc4ebea0b89142aaaeffbfd71ff359700,wI,w1w,wn,0x15d631c3bdc2fbffa3bdb3f6475fc156,w2R,w2S,w6,w0z,w7,w0,w1,w2,w3,w4,0x524f9ab6b7984415e00ac18831904c9f]⟩,⟨[r2Y,rj,r5,r2,riV,r1,ra,rr,rm,r04,rp,r9,rI,r5B,r1F,rd,r35,r0,r4W],[3,0xa7e68ee71805df6523a95e2125f88a580,w14,0x4b473ef4ac5f856bf52220d785315e300,0x44c07b16497540d3848f48bb6771e2e80,0x4182954b3948f3feeb391be2d61f4402,w1w,w2S,-0x24ec3be229b3c8000cff3f855fda0c500,0x220871ee69738effbe55088a2ba287e0,wb,w2T,w2U,wp,w2V,w1w,w2W,w2X,0x7a7b61b459b2d3cb7827635a014c169d]⟩,⟨[r2Y,rj,rm,r2,riV,r0M,r0w,r04,r5,ri,r9,rI,r5B,r1F,r28,r35,r0,r4W],[1,wn,wy,wI,wr,w2P,w2x,w5,w6,wb,w7,w0,w1,w2,wy,w3,w4,w2Q]⟩,⟨[r2Y,r1C,rg,re,rH,rE,r0M,rj,r04,rm,rb,rp,rh,r1W,r0E,r0R,r0I,r4r],[1,w6,w0A,w0B,w0C,w0D,wC,w0E,w5,w0F,w4,w0G,w0,w1,w2,w3,wT,w03]⟩,⟨[r2Y,r13,rE,rp,roG,rm,r0M,r1Q,r04,rpS,rP,rg,rh,r1W,r0E,r0R,r0,r4r],[1,wd,0x7d329fe8165522c03101a8ccab1a0000,wF,0x57d0fbc3600ed001aaeb2844d8ffc9600,0x2f43a1de40afb867e76dabe3a461ed080,0x567ab5e7b1107db5265e9202f96e10daa,0x2b696ff61a50e088f5bac7670dcccd80,w5,0x32daf1f892ec5ba8ed84069f5d7e05a00,w7,0xba700474fa224bc9ecc4b6e666d7ab480,w0,w1,w2,w3,w4,wc]⟩,⟨[r2Y,r13,rj,r7,re,rm,r0M,r1Q,r04,r4,r9,rh,r1W,r0E,rq0,r0R,r0,r4r],[5,0x2e906b92808c8ea0c9af16b9188c85180,0x4014f2ee0185e0f08dad8c9925118aa400,0x51600507fc687819ca7f2226de0961b400,0x68aaa9dbae214bc1976df14bdf0d2e0900,0x4bb1dc9c2a07c8252d5956540b1f7a1480,0x9ea7c163f4b58b0909dfd00abad22d4852,0x2e97996099afef00af4be8205bc7a6e580,wk,w1e,wV,wi,we,wf,0x5555d02c6730fa822c6b7579cd02d2500,wg,wh,-0x1decf65e2dc34daa5f7514d23f40f9bc25]⟩,⟨[r2Y,rm,re,riW,r04,r1Q,r0M,rdT,rhx,r4O,r4,r9,rh,r1W,r0E,r0R,r0,r4r],[1,0x12ce1787705141b9c5f9679856bc27200,0x1ef41acf779bb82dffddd10000aed6c00,0x4ac586aff971faa1d31d98cd556832e80,w5,0x1f31311a9c546da325044a371a9afbd80,0x3cdc493415e8d908efb6739f88e9050aa,0x37f7749c5383b2a1222942152cd5bf080,w6,0x2b945b09278086b7c31e5f7668f6ea500,wa,w9,w0,w1,w2,w3,w4,-0x15539ee78fb459ee7946482ebb7754e41]⟩,⟨[r2Y,r13,rm,r4O,rr,rbO,r04,r0M,rdT,rj,r4,r9,rh,r1W,r0E,r0R,r0,r4r],[1,wd,0x2dfbee5a3430aac2219969bf524dbcc0,0xbbcbefdc217fb42049827d3300a70000,0x3ecbb6dadd0443a3be6408a3399b51100,0x235dbafa3cf9c082501799eaf00f6e140,w5,0x1cff97f07bcc6aeda7f6d1a6c5ba6e62a,0x10a80710b8bd13554971492f9efbcc140,0x207e06fc2e7ca9485808250f573df8c80,wa,w9,w0,w1,w2,w3,w4,-0x195d5759c018de4d76bb3790e2fa4851]⟩,⟨[r2Y,r13,rj,rH,r0w,rm,r0M,re,r04,ri,r9,rh,r1W,r0E,r28,r0R,r0,r4r],[1,wd,wn,0x235090f9eabe7b98e4a7e3c5256a0eb80,-0x737d1cef9c1ffc92b81a32425131b4d80,w0H,w00,0xbd712fe668e8514db77941ec5552eb80,w5,wb,w7,w0,w1,w2,w1x,w3,w4,wc]⟩,⟨[r2Y,r29,r2,rm,rX,rbO,r0M,rr,rj,r4,r9,rh,r1W,r0E,r04,r0R,r0,r4r],[1,wd,0x36a599ddebd08181a4fb2f87f06dbf800,-0xac9a791d7b115b44725354606f694140,w0r,0x4c59ee60add621a38bd3fd90e461bdb40,0x1accb0185e42a2cd57939e2cd838ea2a,0x5a1e83c9d2ec846490e1a06731d230d00,0x5723a0da1a4d2ac9fd03549747abb8480,wa,w9,w0,w1,w2,w5,w3,w4,0x8a9376400358a63778365706ee4ef62f]⟩,⟨[r2Y,r0K,r7,rj,rm,rE,r0M,r0L,r04,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[1,w6,wM,wN,wO,wP,wC,wt,w5,wa,w9,w0,w1,w2,wQ,w3,w4,w03]⟩,⟨[r2Y,r0K,rj,r04,r0L,rm,r0M,r7,rE,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[1,w6,wN,w5,wt,wO,wC,wM,wP,wa,w9,w0,w1,w2,wQ,w3,w4,w03]⟩,⟨[r2Y,r1C,rg,re,rH,rj,r0M,rE,r04,rm,rb,rp,rI,r6O,r1P,r2F,r0I,r5i],[1,w6,w0A,w0B,w0C,w0E,wC,w0D,w5,w0F,w4,w0G,w0,w1,w2,w3,wT,wG]⟩,⟨[r2Y,r13,rm,rj,r7,r4O,r0M,r04,rf,r4,r9,rI,r6O,r1P,rH,r2F,r0,r5i],[1,wd,w0H,w2Y,w2Z,w1x,w00,w5,wj,wa,w9,w0,w1,w2,w30,w3,w4,w05]⟩,⟨[r2Y,r29,re,r04,r5u,rH,r0M,rj,r4,ri,r9,rI,r6O,r1P,rm,r2F,r0,r5i],[1,wd,wj,w5,w1y,w1z,w00,w1A,w1B,w1C,w1D,w0,w1,w2,w1E,w3,w4,w05]⟩,⟨[r2Y,r0K,r7,rj,rm,rE,r0M,r0L,r04,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[1,w6,wM,wN,wO,wP,wC,wt,w5,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩]
theorem Q2:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r2Y,r0K,r7,r04,r0L,rj,r0M,rm,rE,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[1,w6,wM,w5,wt,wN,wC,wO,wP,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩,⟨[r2Y,r1C,rg,re,rH,rj,r0M,r04,rm,rE,rb,rp,rI,r6s,r1P,r2F,r0I,r7a],[1,w6,w0A,w0B,w0C,w0E,wC,w5,w0F,w0D,w4,w0G,w0,w1,w2,w3,wT,wG]⟩,⟨[r2Y,r13,rm,rH,r1Q,rj,r4O,r0M,r04,r7,rp,r9,rI,r6s,r1P,r2F,r0,r7a],[1,wd,w0H,0x1023316e147f10d60a79675179b842000,0xf8239451e66f7ebdad3084938837db80,0x402371af6162b20a3d5494aa0979b8800,0x3ab2646b7d872d6ff5b742a732e4f000,w00,w5,0x5fe34c72349b9f41544a0d1105cef600,w0z,w7,w0,w1,w2,w3,w4,w05]⟩,⟨[r2Y,r29,rj,r04,r5u,re,r0M,rH,r4,ri,r9,rI,r6s,r1P,rm,r2F,r0,r7a],[1,wd,w1A,w5,w1y,wj,w00,w1z,w1B,w1C,w1D,w0,w1,w2,w1E,w3,w4,w05]⟩,⟨[r2Y,r0K,rE,rj,rm,r0L,r0M,r7,r04,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[1,w6,wP,wN,wO,wt,wC,wM,w5,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩,⟨[r2Y,r0K,r7,r04,r0L,rj,r0M,rm,rE,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[1,w6,wM,w5,wt,wN,wC,wO,wP,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩,⟨[r2Y,rp,rm,r1E,r0f,riX,ra,rj,rd,r5,rP,rg,rI,r0Y,r0e,r0R,r0,r5b],[5,wK,w0y,ws,w31,w0g,w1F,w1G,w1H,wm,wl,wL,wi,we,wf,wg,wh,w32]⟩,⟨[r2Y,rd,rp,r0f,rm,r1E,ra,r5,r5b,rj,rP,rg,rh,r0Y,r0e,r0R,r0,riY],[5,w1H,wK,w31,w0y,ws,w1F,wm,w32,w1G,wl,wL,wi,we,wf,wg,wh,w0g]⟩,⟨[r2Y,r1C,r0f,re,rH,rE,rg,rj,r5b,rm,rb,rp,rI,r0Y,r0e,r0R,r0I,r6H],[1,w6,wu,w0B,w0C,w0D,w0A,w0E,wC,w0F,w4,w0G,w0,w1,w2,w3,wT,wG]⟩,⟨[r2Y,r13,r4O,r0f,r7,rm,rj,r5b,rf,r4,r9,rI,r0Y,r0e,rH,r0R,r0,r6H],[1,wd,w1x,wu,w2Z,w0H,w2Y,w00,wj,wa,w9,w0,w1,w2,w30,w3,w4,w05]⟩,⟨[r2Y,r29,r0f,r5b,r5u,rH,re,rj,r4,ri,r9,rI,r0Y,r0e,rm,r0R,r0,r6H],[1,wd,wu,w00,w1y,w1z,wj,w1A,w1B,w1C,w1D,w0,w1,w2,w1E,w3,w4,w05]⟩,⟨[r2Y,r0K,r7,r5b,rm,rE,r0L,rj,r0f,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[1,w6,wM,wC,wO,wP,wt,wN,wu,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩,⟨[r2Y,r0K,r0f,r7,r0L,rm,rj,r5b,rE,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[1,w6,wu,wM,wt,wO,wN,wC,wP,wa,w9,w0,w1,w2,wQ,w3,w4,wG]⟩,⟨[r2Y,rp,r1Y,r1E,riZ,rm,ra,rj,rd,r5,rP,rg,rI,r0Y,r0e,r0R,r0,r82],[5,wK,0x374d3ce721852c549716143c8f32c69a,ws,w0g,w0y,w1F,w1G,w1H,wm,wl,wL,wi,we,wf,wg,wh,-0x8cdf11eb4c1f1da1a2d8786ffc3e85d14]⟩,⟨[r2Y,r5,r1Y,rp,r1E,rm,rH,ra,rj,r82,rd,r9,rh,r0Y,r0e,r0R,r0,rnB],[1,w6,w33,w0z,w2R,-0x18da9e742aa12e3cad301aa5b6263e780,w34,0x1a9906a427e940e25fc81649ca82a4800,0x2b6ba524409cb43a630819e7211ff3c00,-0x19c42b99d5f729894e52b09bcf118a104,w34,w7,w0,w1,w2,w3,w4,w2O]⟩,⟨[r2Y,rj0,r82,r7,rE,rj,r9,r0q,rp,r04,rH,rm,re,rI,r0Y,r0e,r0R,r0],[1,w1v,0x1ba3539deb25af4671caa74aae06271aa,0xfdc37d64758fa64d7a38e63be7dab300,0xcf159f827ec1bc3549f82e0286cd3380,0x2977299a9f2bb0492b353370ae14c7300,w7,w6,w0z,w5,0x96ddd099ae644123b68de04d49068480,0x1c1450acaac7e45f3042872e3a245e980,0x285e7ae7c24ae656fdfc86efb5ee71b00,w0,w1,w2,w3,w4]⟩,⟨[r2Y,rp,rm,r1E,rH,rd1,rE,ra,rj,rd,r5,r2,r9,rI,r0Y,r0e,r0R,r0,rd2],[3,wb,-0x15dbd1430ce9d21bf3f482d6b1f3a090c,0xb499a6d9cb2e668f0c329de8a5921ac6,0x1eddda0484d919883404089312961cbba,0x638b0739a2bc82fea98e246d01c1cbe2,0x8c8ac5993299ec45899f78468152f23e,0x1b1709d304c20a0d0bbc75c2ef08d2a8c,0x93d4481fe8295a37da4c3cbe338a3987c,w2N,w14,0x34b40a1972f9b89a139bcd1a707f1ad74,w2T,w2U,wp,w2V,w2W,w2X,0x2e155092c7b5659346d142ba1cdbc930]⟩]
theorem Q4:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r2Y,rq,r2,rd,rX,r10,r1,ra,rj,rp,r5,rP,rg,rhy,rjl,r3D,r2F,r8N,r0,r0i],[5,w0I,ws,wr,ws,w0J,wk,wr,wY,wK,wm,wl,wL,w35,we,wf,wg,wi,wh,wZ]⟩,⟨[r2Y,rq,r2,rd,rX,r10,r1,ra,rj,rp,r5,rP,rg,rd0,rhz,r0i,r1F,r0R,r0,rcw],[5,w0I,ws,wr,ws,w0J,wk,wr,wY,wK,wm,wl,wL,we,w0J,wZ,wf,wg,wh,wi]⟩,⟨[r2Y,rq,r2,rd,rX,rlf,r1,ra,rj,rp,r5,rP,rg,r0i,r10,r1F,r0R,r8N,r0,r84],[5,w0I,ws,wr,ws,w35,wk,wr,wY,wK,wm,wl,wL,wZ,w0J,wf,wg,wi,wh,we]⟩,⟨[r2Y,r6c,rq,rj,rqH,rb,rlf,r1,r8N,rqG,ri,r9,r0i,r1I,r1F,r3w,r63,r0R,r84],[1,w6,0x277143ef5cf5595864cdd06c7cc99937c,0xad341afba07fa05f02f362f905f698600,0x7d079cfc87bb235208ada63bb2b9f7780,w4,0x3efe10d1f993980107d2a3ed9d9ece292,w5,w0,0x705270a27195dc6bae5f181d35f078e00,wF,0x20d9ade0aff4b33124c6ebc22c49e3ac0,0xecb6bcbcf34524d23583fc7cd025f4b60,0x41826f1781a6849de489506b7c3d57f00,w2,wm,0x76a882764fa379df7e3f9d6eb44c60400,w3,w1]⟩,⟨[r2Y,rq,r2,rd,r0Z,r10,r0M,ra,rj,rp,r5,r3M,r9,raf,r04,raQ,rx,r8N,r0,r84],[1,w36,0x149d3491b394b6b5841699dde17365670,w0K,0xcfbc5005812fcf4f42aa2f4cd55cbfd4,w0,0x31d27f8f4aef0ae7e0e407fe67c6893a,w0K,0x2a4d025ef479ec1ec4f592f74e635a95c,w37,w6,0x6b7d09fc8d0b0a5b46f299ef06b96fd8,w7,w3,w5,w2,0x6f2b1f8f5620307e7d3b81f7883e734c,w0,w4,w1]⟩]
theorem Qc:WidePrice73.allOkay73 19 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r2Y,rd,rq,re,r2,rT,rj,ra,r04,r5,ri,r9,rjm,rd3,rjn,r9F,r5Y,rjo,r1I,r0,r4d],[1,w8,wo,wz,wJ,w0L,wn,w8,w5,w6,wb,w7,w2,0xf32e606c8c708f2d2830245c9726bc6a,w1,w0,wp,w3,wx,w4,wD]⟩,⟨[r2Y,rd,r2v,re,rr,rq,ra,rj,r5,rU,r9,r0f,r7w,rd3,r85,r1I,r73,rT,r0,r4d],[1,w8,w0,w0h,ww,wo,w8,wn,w6,wb,w7,wu,w2,w0L,w1,wp,w3,w06,w4,wD]⟩,⟨[r2Y,rd,r2v,re,rr,r7R,rq,ra,rj,r5,rU,r9,r0f,rlg,r85,r1I,r73,r7w,r0,r4d],[1,w8,w0,w0h,ww,wx,wo,w8,wn,w6,wb,w7,wu,w06,w1,wE,w3,w2,w4,wD]⟩,⟨[r2Y,r2v,rx,r6a,r7,r7R,rU,rd,ra,r5,r1o,r9,r0f,r7w,r85,rq,r73,rab,r0,r4d],[1,w0,wn,w2B,w2y,wx,wb,wX,wX,w6,w2z,w7,wu,w2,w1,w2A,w3,wp,w4,wD]⟩,⟨[r2Y,rd,r2v,rx,rU,r7R,r6h,ra,rj,rq,r5,r9,r0f,r7w,r85,rf,r73,rab,r0,r4d],[1,w8,w0,ww,wb,wx,w2C,w8,w2D,wo,w6,w7,wu,w2,w1,w0x,w3,wp,w4,wD]⟩,⟨[r2Y,rq,r2v,rx,rr,r7R,r7X,r2,r5,r3M,r9,r0f,r7w,r85,rj,r73,rab,r0,r4d],[1,wW,w0,wS,wF,wx,wy,w2E,w6,wb,w7,wu,w2,w1,wX,w3,wp,w4,wD]⟩,⟨[r2Y,rd,r2v,re,r0I,rq,ra,ri,rj,r5,r0f,r7w,rd3,r85,r1I,r63,r73,rT,r0,r4d],[1,w8,w0,w0h,w7,wo,w8,ww,wn,w6,wu,w2,w0L,w1,wp,w8,w3,w06,w4,wD]⟩,⟨[r2Y,rd,r2v,re,r0I,r7R,rq,ra,ri,rj,r5,r0f,rlg,r85,r1I,r63,r73,r7w,r0,r4d],[1,w8,w0,w0h,w7,wx,wo,w8,ww,wn,w6,wu,w06,w1,wE,w8,w3,w2,w4,wD]⟩,⟨[r2Y,r63,r2v,rj,r0b,r0I,r7R,ri,r2,r5,rfx,r0f,r7w,r85,rq,r73,rab,r0,r4d],[1,0x382d35bef69e097141cace72187203880,w0,wn,wy,w7,wx,wF,wS,w6,wv,wu,w2,w1,wW,w3,wp,w4,wD]⟩,⟨[r2Y,rd,r2v,re,rq,ra,r2,rj,r5,ri,r9,r0f,r7w,rd3,r85,r1I,r73,rT,r0,r4d],[1,w8,w0,wz,wo,w8,wJ,wn,w6,wb,w7,wu,w2,w0L,w1,wp,w3,w06,w4,wD]⟩,⟨[r2Y,rd,r2v,re,r7R,rq,ra,r2,rj,r5,ri,r9,r0f,rlg,r85,r1I,r73,r7w,r0,r4d],[1,w8,w0,wz,wx,wo,w8,wJ,wn,w6,wb,w7,wu,w06,w1,wE,w3,w2,w4,wD]⟩,⟨[r2Y,r2v,rb3,rf,r2,r7R,rq,ra,rd,r5,ri,r9,r0f,r7w,r85,rj,r73,rab,r0,r4d],[1,w0,ww,wz,w0d,wx,wo,w8,w8,w6,wb,w7,wu,w2,w1,w2F,w3,wp,w4,wD]⟩,⟨[r2Y,rd,r2v,r2,r1Y,ra,rj,r5,ri,r9,rq,r7w,r0Z,r85,r1I,r3M,r73,rT,r0,r82],[1,w8,w0,w38,w33,w8,w39,w6,w3a,w7,wo,w2,w3b,w1,wp,w3c,w3,wx,w4,-0x21f7967a075b2b5499a778341c7ca15c]⟩,⟨[r2Y,rd,r2v,r2,rd1,ra,rj,r5,ri,r9,rq,r7w,r0Z,r85,r1I,r3M,r73,rT,r0,rd2],[1,w8,w0,w38,w5,w8,w39,w6,w3a,w7,wo,w2,w3b,w1,wp,w3c,w3,wx,w4,0xbd8b150c6bf7fff906b701be3351eb8]⟩]
theorem Q5:WidePrice73.allOkay73 20 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r2Y,rq,r2,rd,rX,r10,rp,ra,rj,r04,r5,rP,rg,rfk,rh,rde,r8N,rb7,rqD,r6b,r0,r4d],[5,w0I,ws,wr,ws,w3d,wK,wr,wY,wk,wm,wl,wL,wf,0x220552e9e3b846f2e7943d4f6c3ace,we,w3d,0xae0e1b768be22d67a90dd8959718dae,wg,0x1350c7ec88c69dd0f3d78ef1a813a275a,wh,0x9053e5b9be377066ec49d9b3c531b23ae]⟩,⟨[r2Y,r04,rq,rT,r7,r1D,rd,ra,rP,rj,r2,rg,rqE,r5,rx,rbT,rqF,r0g,r73,r5r,r0,r4d],[1,w5,w3e,wp,w3f,w0,w0M,w0M,w7,w3g,w3h,w3i,w1,w6,w3j,w0,w2,w3k,w3,wx,w4,w3l]⟩,⟨[r2Y,r04,rq,rT,r0Z,r1D,rd,ra,r3M,rj,r2,r9,r7w,r5,rbT,rx,rde,r0g,r73,r5r,r0,r4d],[1,w5,w3m,wx,w3n,w0,w0N,w0N,w3o,w3p,w3q,w7,w2,w6,w0,w3r,w1,w3s,w3,wp,w4,w3t]⟩,⟨[r2Y,r04,rq,r3M,rT,r1D,rd,ra,ri,rj,r2,r9,r7w,r5,r0Z,rde,r7e,r0g,r73,rbT,r0,r4d],[1,w5,w36,0x60496bb17404c4503628ba01f40a9d80,wx,w0,w0K,w0K,0xb339e4b1906460b10c9dfed12aed258,0x31f2ee3c9b6c53875dd5e91598122ef00,0xd50e5a6656a817d43bc92bf005a079f8,w7,w2,w6,0xca2280dff4acac49ba453f564c0556a8,w1,wp,w37,w3,w0,w4,0xce1e9a70ac6428364bf09bb7e0c2d466]⟩,⟨[r2Y,r04,rq,rT,r7,r1D,rd,ra,r2,rj,rP,rg,r5,rbT,rde,rfk,r5r,r0g,rjo,r9F,r0,r4d],[1,w5,0x135f3177d369e95633a55d44caf0047ac,w3u,0xb55f3917cf0342955b879416d56668a8,0x660b78862e8dde9f507b50fd954a58fc,w3v,w3v,0xb572a9d9793c3e2b9d307b154bed65b0,wn,w7,0x2900f8c4dc3ae1b04c28c37c5a7c00158,w6,0x283c2bf7ac124c02aa96545eaea51dea,w1,w2,wp,0x1a0e1c9dea79c6328d72df531031dd548,w3,w3u,w4,0x1cde8d2ed4f456427f57371713c3e37f6]⟩,⟨[r2Y,r04,rq,r7,r10,rd,ra,rP,rj,r2,rg,rjn,r5,rx,r8N,rjm,rp,rjp,r5Y,r0,r4d],[1,w5,w3e,w3f,0x661530e703aa5c6a714fc47cd08dd780,w0M,w0M,w7,w3g,w3h,w3i,w1,w6,w3j,w0,w2,w3k,w3,wp,w4,w3l]⟩,⟨[r2Y,r04,rq,r0Z,r10,rd,ra,r3M,rj,r2,r9,rfk,r5,r8N,rx,r85,rp,rjp,r5Y,r0,r4d],[1,w5,w3m,w3n,0x2a72de49fc8803f8b0baf42c9565b8c4,w0N,w0N,w3o,w3p,w3q,w7,w2,w6,w0,w3r,w1,w3s,w3,wx,w4,w3t]⟩]
theorem Qa:WidePrice73.allOkay73 21 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex351a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex351a0n0R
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
theorem G256Psi73psiex351a0n0R:JRulesB72 .e .psi 256 ⟨1195358660316930769582414209062045474304,1195358660316930769582414209062045474304,-1585142628244696079816287304954584764672,224054401861211096024231637482397108868,966225803308463356784186644451935197692,-1190280205169674452808418281934332306560,-175886476361066847757633312665568516988,0,44105149129759989861027270168115102710,-3538749514668684844931775238400000,33148075595042393441663123208889689600,2539227573628158386997963563856583872,-538586448211019773877571615042278174880,0,53532019716083601705198381272926821486,0,963995501832788219872679200949209458⟩ 41079632973253986813233095775771336073 17326156453476660968268894500536753094:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u3:=h.q.hv.2
  have u6:=h.q.he.1
  have u8:=h.limit
  have v1:=h.pay.pole.1
  have v3:=h.q.hi
  have v4:=hz.hw
  have v8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,d4,d7⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,n,b5,c3⟩|⟨a6,n,b5,c3,e2⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b4,b8⟩|⟨a7,m,b4,b8,d5⟩;exact p16 Q6 0 j re erz ezr s v3 v8 v1 d l d7 c3 b8 t;exact p16 Q6 1 j re erz ezr s v3 v8 v1 d l d7 c3 d5 t
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b4,b8⟩|⟨a7,m,b4,b8,d5⟩;exact p16 Q6 2 j re erz ezr s v3 v8 v1 d l d7 e2 b8 t;exact p16 Q6 3 j re erz ezr s v3 v8 v1 d l d7 e2 d5 t
  ·have mixZ:=pickZero73_1 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,n⟩|⟨a6,n,b5⟩
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩|⟨a7,m,b4⟩
    ·rcases h.zeros60 with ⟨y,b3⟩|⟨y,b3⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩
     ·exact p17 Q0 0 b3 v4 ez az u1 s d u3 y0 ezr x l n m y j
     ·exact p17 Q0 1 rb u8 ez u1 u3 s b3 y ut x l n ezr m t j
     ·rcases h.zero67plus with a9|a9|a9|a9|⟨a9,c2⟩|a9|a9|a9;exact vd1 Q7 0 a9 y;exact vd3 Q3 0 b3 a9;exact p17 Q0 2 o ezr d erz s v4 b6 v1 un x l n a9 m t j;exact p17 Q0 3 a9 erz u3 s v4 u1 u6 y ut x l n u8 m t j;exact p17 Q0 4 a9 u1 u3 s ezr u8 erz v1 un x l n u6 m t j;exact p17 Q0 5 a9 d ezr b6 s erz u6 y ut x l n u3 m t j;exact p17 Q0 6 a9 u3 d u1 s u6 erz ezr ut x l n u8 m t j;exact p17 Q0 7 a9 u3 u8 erz d s u6 v1 u1 x l n ezr m t j
     ·rcases h.zero66 with a9|a9|a9|a9;exact vd1 Q7 0 a9 y;exact vd3 Q3 0 b3 a9;rcases h.zero67plus with b1|b1|b1|b1|⟨b1,b9⟩|b1|b1|b1;exact vd1 Q7 0 b1 y;exact vd3 Q3 0 b3 b1;rcases h.zero67 with a5|a5|a5|⟨a5,c6⟩|a5|a5|a5;exact vd1 Q7 0 a5 y;exact vd3 Q3 0 b3 a5;exact p17 Q0 8 o u1 u6 erz s ezr a5 v1 d x l n b1 m t j;exact p17 Q0 9 o c6 u6 u1 s ezr erz v1 d x l n b1 m t j;exact p17 Q0 10 o a5 u6 u1 s ezr erz v1 d x l n b1 m t j;exact p17 Q0 11 a5 u1 u6 erz s ezr o v1 d x l n b1 m t j;exact p17 Q0 12 a5 u1 o u6 s ezr erz v1 d x l n b1 m t j;exact p17 Q0 13 b1 u6 d u1 s u3 u8 y ut x l n erz m t j;exact p17 Q0 14 u8 b9 erz s y u3 u6 d ut x l n u1 m t j;exact p17 Q0 15 b1 re o s y u3 erz d ut x l n u1 m t j;exact p17 Q0 16 b1 erz u6 u3 s y u8 d ut x l n u1 m t j;exact p17 Q0 17 b1 erz u8 u6 s y u3 d ut x l n u1 m t j;exact p17 Q0 18 o a9 erz ezr s v3 v1 un re x l n ez m t j
     ·exact p17 Q0 19 o u3 y b6 s erz ez d ut x l n u1 m t j
     ·rcases h.vCases with a9|⟨a9,c2,d1,c8,d2,d3⟩
      ·rcases h.noGPay with b1|⟨b1,b9⟩|b1;exact vd8 Q8 0 h.so v4 u6 b1 u3 h.b0 az d j;exact vd1 Q7 0 b1 y;rcases h.alignedZero73 y b3 with ⟨a5,alignedPay⟩|⟨⟨a5,c6⟩,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩;rcases alignedPay with b2|b2;exact p17 Q0 20 o u1 u6 ezr s v4 a5 erz ut x l n b2 m t j;exact p17 Q0 21 u8 b2 ez d s u6 u1 y ut x l n erz m t j;rcases alignedPay with b2|⟨b2,c4⟩;exact p17 Q0 22 c6 erz a5 u6 s u1 ezr v1 d x l n b2 m t j;exact p17 Q0 23 c4 erz u1 u6 s u8 ezr v1 d x l n u3 m t j;exact p17 Q0 24 o a5 u6 u3 s erz u1 v4 y ut x l n m t j;rcases alignedPay with b2|b2;exact p17 Q0 25 a5 u1 u6 erz s ezr o v1 d x l n b2 m t j;exact p17 Q0 26 b2 u1 d u3 s erz u8 v4 y ut x l n m t j;rcases alignedPay with b2|b2;exact p17 Q0 27 a5 u1 u6 ezr s o erz v1 d x l n b2 m t j;exact p17 Q0 28 b2 u1 u8 d s erz u3 v4 y ut x l n m t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a9
       rcases h.noGPay with b1|⟨b1,b9⟩|b1;exact vd7 Qf 0 vw u6 vr u3 b6 a9 b1 j;exact vd1 Q7 0 b1 y;rcases h.zero67 with a5|a5|a5|⟨a5,c6⟩|a5|a5|a5;exact vd1 Q7 0 a5 y;exact vd3 Q3 1 a5 b3;exact p17 Q0 29 o v3 ez ezr s vr a5 un v1 x l n c2 m t j;exact p17 Q0 30 o c6 vr ez s v3 av uv ut x l n c2 m t j;exact p17 Q0 31 o a5 ez vr s v3 av uv ut x l n c2 m t j;exact p17 Q1 0 a5 vr ez av s v3 o uv ut x l n c2 m t j;exact p17 Q1 1 a5 vr ez v3 s o av uv ut x l n c2 m t j
     ·rcases h.vCases with a9|⟨a9,c2,d1,c8,d2,d3⟩
      ·rcases h.noGPay with b1|⟨b1,b9⟩|b1;exact vd8 Q8 0 h.so v4 u6 b1 u3 h.b0 az d j;exact vd1 Q7 0 b1 y;rcases h.alignedZero73 y b3 with ⟨a5,alignedPay⟩|⟨⟨a5,c6⟩,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩|⟨a5,alignedPay⟩;rcases alignedPay with b2|b2;exact p17 Q1 2 o u1 u6 ezr s erz a5 ut v4 x l n b2 m t j;exact p17 Q0 21 u8 b2 ez d s u6 u1 y ut x l n erz m t j;rcases alignedPay with b2|⟨b2,c4⟩;exact p17 Q1 3 o c6 u6 u1 s ezr erz v1 d x l n b2 m t j;exact p17 Q1 4 c4 u6 u1 u8 s ezr erz v1 d x l n u3 m t j;exact p17 Q1 5 o a5 v4 u1 s erz u3 y ut x l n u6 m t j;rcases alignedPay with b2|b2;exact p17 Q1 6 a5 erz u6 u1 s ezr o v1 d x l n b2 m t j;exact p17 Q1 7 b2 u3 v4 u1 s erz u8 y ut x l n d m t j;rcases alignedPay with b2|b2;exact p17 Q1 8 a5 ezr u6 u1 s o erz v1 d x l n b2 m t j;exact p17 Q1 9 b2 erz d u1 s u8 u3 y ut x l n v4 m t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a9
       rcases h.noGPay with b1|⟨b1,b9⟩|b1;exact vd7 Qf 0 vw u6 vr u3 b6 a9 b1 j;exact vd1 Q7 0 b1 y;exact p17 Q1 10 o b1 ez v3 s vr av uv ut x l n c2 m t j
    ·rcases h.zeros60 with ⟨y,b3⟩|⟨y,b3⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩;exact p17 Q1 11 v4 ez az u1 s d u3 y0 ezr b3 x l n b4 y j;exact p17 Q1 12 u8 ez u1 u3 s b3 y ut rb x l n ezr b4 t j;exact p17 Q1 13 erz d u3 s v4 u1 y ut o x l n u8 b4 t j;exact p17 Q1 14 ezr d erz s ez h.q.he.2 v1 un o x l n u8 b4 t j;exact p17 Q1 15 u3 y b6 s erz ez d ut o x l n u1 b4 t j;exact p17 Q1 16 rb ez ezr u3 s u8 y ut o x l n v3 b4 t j;exact p17 Q1 17 rb ez ezr u3 s u8 y ut o x l n v3 b4 t j
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩|⟨a7,m,b4⟩;exact p16 Q6 4 v4 ez ezr s d u3 um y0 rb x l b5 m t j;exact p16 Q6 5 v4 ez ezr s d u3 um y0 rb x l b5 b4 t j
  ·have mixZ:=pickZero73_2 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,n⟩
   ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩
    ·rcases h.zeros60 with ⟨y,b3⟩|⟨y,b3⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩|⟨y,b3,b6,o⟩;exact p17 Q1 18 b3 v4 ez az u1 s d u3 y0 ezr x l n m y j;exact p17 Q1 19 rb u8 ez u1 u3 s b3 y ut x l n ezr m t j;exact p17 Q1 20 o erz d u3 s v4 u1 y ut x l n u8 m t j;exact p17 Q1 21 o ezr d erz s ez h.q.he.2 v1 un x l n u8 m t j;exact p17 Q1 22 o u3 y b6 s erz ez d ut x l n u1 m t j;exact p17 Q1 23 o rb ez ezr u3 s u8 y ut x l n v3 m t j;exact p17 Q1 24 o rb ez ezr u3 s u8 y ut x l n v3 m t j
  ·have mixZ:=pickZero73_3 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,n⟩
   ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩
    ·exact p16 Q6 6 rb v4 ezr s d u3 um y0 x l n ez m t j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,n,b5⟩|⟨a6,n,b5⟩|⟨a6,n⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b4⟩|⟨a7,m,b4⟩|⟨a7,m⟩;exact p16 Q6 7 ez kwz s v3 uk v8 uv ut x l b5 kz b4 t j;exact p16 Q6 8 ez kwz s v3 uk v8 uv ut x l b5 kz b4 t j;exact vd3 Q3 2 a6 a7
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b4⟩|⟨a7,m,b4⟩|⟨a7,m⟩;exact p16 Q6 9 ez kwz s v3 uk v8 uv ut x l b5 kz b4 t j;exact p16 Q6 10 ez kwz s v3 uk v8 uv ut x l b5 kz b4 t j;exact vd3 Q3 2 a6 a7
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b4⟩|⟨a7,m,b4⟩|⟨a7,m⟩;exact vd3 Q3 2 a7 a6;exact vd3 Q3 2 a7 a6;exact p16 Q6 11 ez kwz s v3 uk v8 uv ut x l n kz m t a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.he.2
  have d:=h.q.hL
  have u0:=h.pay.pos
  have u2:=h.q.hc
  have u3:=h.pay.floor
  have u4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d4⟩|⟨m,s,d4⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p18 Q2 0 y t o h.q.hK u3 u2 av h.q.hv.2 u0 ut d s l uv jetCost x hg;exact p18 Q2 1 m t o h.so h.q.ha u2 h.b0 y av u0 u4 un d s l jetCost x hg;rcases hf with t|t;exact p17 Q1 25 h.so m o y h.q.hv.2 u2 h.b0 t u0 uv ut d s n jetCost x hg;exact p18 Q2 2 h.so m o h.q.hv.1 y u2 h.b0 av t u0 u4 un d s n jetCost x hg;exact vd3 Q3 3 m j;exact vd3 Q3 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 5 m j;rcases hf with t|t;exact p17 Q1 26 h.so m h.q.hv.2 y u2 h.b0 o t u0 uv ut d s n jetCost x hg;exact p18 Q2 3 h.so m o h.q.hv.1 y u2 h.b0 av t u0 u4 un d s n jetCost x hg;exact vd3 Q3 6 m j;exact vd3 Q3 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 8 j m;exact vd3 Q3 9 l m;exact p17 Q1 27 u0 h.so ie o her gr h.b0 cm y uv ut l d4 n jetCost x j;exact p18 Q2 4 hw u3 ie o her gr av cm y uv ut d d4 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 10 j m;exact vd3 Q3 11 l m;exact vd3 Q3 12 j m;exact p18 Q2 5 hw u3 ie av o her gr ut cm uv y d d4 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 13 j m;exact vd3 Q3 14 l m;exact vd3 Q3 15 j m;exact p18 Q2 6 hw u3 ie av o her gr uv cm y ut d s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have o:=h.q.hi
  have u5:=h.q.hv.2
  have v6:=h.q.hc
  have v9:=h.pay.pole.1
  have y0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have l : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a6,a1⟩:=mixCell
    obtain ⟨x,a3⟩:=jetCell
    rcases nu with j|j;exact p19 Qc 0 hk o h.so h.q.ha j v6 h.b0 m av n v9 un x wax1 a1 a3 lmu l hg;exact p18 Q2 7 h.so hk u5 o j v6 h.b0 m n uv ut x wax1 a1 a3 lmu l hg
   ·obtain ⟨a6,a1,b5,c3⟩:=mixCell
    obtain ⟨x,a3,b4,b8⟩:=jetCell
    rcases nu with j|j;exact p19 Qc 1 hk o h.so h.q.ha j v6 h.b0 m av n v9 un wax3 x hg c3 b8 l wax1;exact p18 Q2 8 h.so hk u5 o j v6 h.b0 m n uv ut wax3 x hg c3 b8 l wax1
   ·obtain ⟨a6,a1,b5,c3⟩:=mixCell
    obtain ⟨x,a3,b4,b8⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Qc 2 hk o h.so h.q.ha x v6 h.b0 m av n v9 un hg j c3 b8 lmu l wax3
    ·have a9:=j
     have b1:=j
     rcases splitGap53 h.q.hp (by decide) (63) with a5|a5
     ·rcases step53 k (41) with s|s;exact vd8 Q8 1 hk s wax0 h.b0 u5 hg h.so b1 y0;rcases h.cash67 with d|⟨d,c5⟩;exact p18 Q2 9 s hk m lmu wax0 v6 a5 n d ut hg j c3 u5 b8 l wax3;rcases h.uCases with c0|⟨c0,c7,d8,e3,g0⟩;exact p18 Q2 10 hk m a5 lmu wax0 v6 u5 n s c0 hg j c3 d b8 l wax3;exact p19 Qc 3 c5 hk m a5 y4 wax0 v6 lmu s uv ut hg j c3 d8 c0 b8 wax3
     ·rcases step53 k (44) with s|s
      ·rcases h.vCases with d|⟨d,c5,g1,e4,g2,g3⟩
       ·exact p17 Q1 28 hk a5 ut wax1 g0x0 h.b0 h.so n m cm d c3 o uv b8 l wax3
       ·have vr:=hv d
        exact vd6 Qb 0 e4 hk d o ie s a5
      ·exact p17 Q1 29 s hk u5 o g0x0 m n uv ut cm wax1 c3 a5 b8 l wax3
   ·obtain ⟨a6,a1,b5⟩:=mixCell
    obtain ⟨x,a3,b4⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Qc 4 hk o h.so rv j g0x0 h.b0 m av n ue ut b4 cm b5 re lmu l wax2
    ·have a9:=j
     have b1:=j
     rcases h.vCases with a5|⟨a5,c6,c9,d9,e0,e5⟩
     ·rcases nearDiv53 nuq with s|⟨s,c4⟩
      ·exact p18 Q2 11 h.so hk u5 a5 j g0x0 h.b0 m n ut b4 cm b5 wax0 s um l wax2
      ·have d:=s
       have c5:=c4
       have c0:=s
       have c7:=c4
       rcases step53 k (0) with c1|c1;rcases h.uCases with d0|⟨d0,e6,g4,e7,e8⟩;rcases step53 i (0) with e1|e1;exact p17 Q1 30 re y0 e1 g0x0 hk h.so d0 n ut b4 cm b5 wax0 c1 h.b0 l wax2;exact p17 Q1 31 h.so re d0 ie g0x0 h.b0 hk n ut b4 cm b5 wax0 e1 m l wax2;exact p17 Q9 0 um e8 e6 g0x0 m ie n e7 c1 b4 cm b5 wax0 hk l wax2;exact p17 Q9 1 hk re a5 g0x0 o n ut b4 cm b5 wax0 c1 m ue l wax2
     ·have vr:=hv a5
      rcases nearDiv53 nuq with s|⟨s,c4⟩
      ·exact p18 Q2 12 h.so hk u5 j g0x0 h.b0 o m n uv ut b4 cm b5 wax0 s l wax2
      ·have d:=s
       have c5:=c4
       have c0:=s
       have c7:=c4
       rcases splitGap53 h.q.hp (by decide) (0) with c1|c1;exact vd2 Qe 0 vr m c1;exact p17 Q9 2 c1 ie o g0x0 h.b0 h.so n uv ut b4 cm b5 wax0 hk m l wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with a6|a6
   ·rcases nu2 with x|x;rcases nu with j|j;exact p21 Qa 0 hk o h.so h.q.ha a6 av h.b0 m cm n v9 un y2 hL y lmu3 j y3 x l g0x0;exact p21 Qa 1 cm hk j y0 a6 h.so h.b0 v9 m o un y n re lmu3 y2 av y3 x l g0x0;rcases nu with j|j;exact p21 Qa 2 cm hk x rv a6 h.so h.b0 ue m o ut y2 n lmu3 re y av y3 j l g0x0;exact p21 Qa 3 cm hk ue x a6 h.so h.b0 uv m o ut y2 n rv y j av y3 lmu3 l g0x0
   ·rcases nu2 with x|x
    ·rcases nu with j|j;exact p21 Qa 4 cm hk a6 y0 x h.so h.b0 o m v9 un n lmu2 y y2 j av y3 lmu3 l g0x0;exact p21 Qa 5 cm hk y0 x h.so h.b0 v9 m o un y n re lmu2 y2 av y3 j l g0x0
    ·rcases nu with j|j
     ·exact p21 Qa 6 cm hk rv j h.so h.b0 ue m o ut y2 n lmu re y av y3 x l g0x0
     ·rcases nearDiv53 nuq3 with a9|⟨a9,c2⟩
      ·exact p20 Q5 0 h.so hk u5 o a6 m h.b0 cm n uv ut y2 a9 y lmu3 j y3 x l g0x0
      ·rcases h.bucket hg with b1|⟨b1,b9⟩|⟨b1,b9⟩|⟨b1,b9⟩
       ·exact vd1 Q7 1 b1 g0x0
       ·rcases h.vCases with a5|⟨a5,c6,c9,d9,e0,e5⟩
        ·rcases h.uCases with s|⟨s,c4,g5,e9,g6⟩;rcases nearDiv53 nuq2 with d|⟨d,c5⟩;exact p20 Q5 1 h.so a9 u5 a5 hk h.b0 m n s ut b9 y2 d y j y3 x l g0x0;rcases nearDiv53 nuq with c0|⟨c0,c7⟩;exact p20 Q5 2 h.so a9 u5 a5 c5 hk h.b0 m n s ut b9 c0 y j y3 y2 l g0x0;rcases step53 k (0) with c1|c1;rcases step53 i (0) with d0|d0;exact p20 Q5 3 a9 re c1 y0 c5 s h.so h.b0 n d0 ut b9 y2 y hk y3 c7 l g0x0;exact p20 Q5 4 h.so a9 re s c5 d0 h.b0 m hk n ut b9 y2 y ie y3 c7 l g0x0;exact p20 Q5 5 hk a9 re a5 c5 c1 o n ue ut b9 y2 y m y3 c7 l g0x0;rcases nearDiv53 nuq2 with d|⟨d,c5⟩;exact p20 Q5 6 h.so a9 u5 c4 hk h.b0 uv m n b9 y2 d y j s y3 x l g0x0;rcases nearDiv53 nuq with c0|⟨c0,c7⟩;exact p20 Q5 7 h.so a9 u5 c4 c5 hk h.b0 uv m n b9 c0 y j s y3 y2 l g0x0;exact p20 Q5 8 s a9 m uk c4 c5 uv o n e9 b9 y2 y hk y3 c7 l g0x0
        ·have vr:=hv a5
         rcases nearDiv53 nuq2 with s|⟨s,c4⟩;exact p20 Q5 9 h.so a9 u5 hk h.b0 o m n uv ut b9 y2 s y j y3 x l g0x0;rcases nearDiv53 nuq with d|⟨d,c5⟩;exact p20 Q5 10 h.so a9 u5 c4 hk h.b0 o m n uv ut b9 d y j y3 y2 l g0x0;rcases splitGap53 h.q.hp (by decide) (0) with c0|c0;exact vd2 Qe 0 vr m c0;exact p20 Q5 11 a9 c0 ie o c4 hk h.b0 h.so n uv ut b9 y2 y m y3 c5 l g0x0
       ·exact p20 Q5 12 h.so a9 o b9 h.b0 m n uv ut hk y2 rv y j ue y3 x l b1
       ·exact p20 Q5 13 h.so a9 o b9 h.b0 m n uv ut hk y2 rv y j ue y3 x l b1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.he.2
  have o:=h.q.hv.1
  have u0:=h.q.hL
  have u2:=h.q.hv.2
  have v0:=h.pay.pos
  have v1:=high.w2
  have v5:=h.q.hi
  have v9:=h.q.ha
  have y1:=h.q.hp
  have w1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q8 2 hw j h.b0 u2 o h.so v9 wax0 hg
   ·exact vd8 Q8 3 o v9 u2 wax0 h.b0 hw h.so j hg
   ·obtain ⟨a6,a1,b5⟩:=mixCell
    obtain ⟨a7,t,b4⟩:=jetCell
    exact p18 Q2 13 w1 h.so av la m h.q.hc h.b0 u2 hg j v0 wax1 wax2 b5 b4 n wax0
   ·obtain ⟨a6,a1⟩:=mixCell
    obtain ⟨a7,t⟩:=jetCell
    rcases splitGap53 y1 (by decide) (115) with l|l;rcases h.vCases with d|⟨d,c2,d1,c8,d2,d3⟩;rcases splitGap53 y1 (by decide) (114) with b1|b1;exact vd9 Qd 0 b1 j m o v9 h.so h.b0 hg u2 wax0;rcases h.uCases with a5|⟨a5,c6,c9,d9,e0⟩;exact p17 Q9 3 v0 v5 h.so wax0 g0x0 h.b0 d m cm a5 ut u0 wax1 a1 t n b1;exact vd9 Qd 1 l h.so j c9 wax0 h.b0 o hg u2 m;exact vd6 Qb 1 l j c2 m c8 hg wax0;exact p17 Q9 4 l h.so v5 cm g0x0 h.b0 wax0 v0 uv ut u0 wax1 a1 u2 t n m
   ·obtain ⟨a6,a1,b5,c3⟩:=mixCell
    obtain ⟨a7,t,b4,b8⟩:=jetCell
    rcases splitGap53 y1 (by decide) (102) with l|l;rcases h.vCases with d|⟨d,c2,d1,c8,d2,d3⟩;rcases splitGap53 y1 (by decide) (101) with b1|b1;exact vd9 Qd 2 h.b0 j u2 o v9 h.so b1 hg m wax0;rcases h.uCases with a5|⟨a5,c6,c9,d9,e0⟩;exact p18 Q2 14 h.b0 j m a5 la h.q.hc d hg av v0 b1 ut wax1 wax3 c3 b8 n wax0;exact vd9 Qd 3 l h.so j c9 m o hg u2 h.b0 wax0;exact vd6 Qb 2 m j c2 c8 hg l wax0;exact p17 Q9 5 l v0 g0x0 h.b0 u2 cm uv v5 m ut wax1 wax3 c3 h.so b8 n wax0
   ·obtain ⟨a6,a1,b5⟩:=mixCell
    obtain ⟨a7,t,b4⟩:=jetCell
    rcases step53 r (180) with l|l;rcases h.vCases with d|⟨d,c2,d1,c8,d2,d3⟩;rcases step53 r (178) with b1|b1;exact vd8 Q8 4 h.b0 o u2 v9 j h.so hg b1 wax0;rcases h.uCases with a5|⟨a5,c6,c9,d9,e0⟩;rcases step53 i (0) with b2|b2;rcases step53 r (179) with b7|b7;exact vd8 Q8 5 h.so j v9 b2 h.b0 o b7 hg wax0;rcases h.highCash64 high with ⟨c0,c7⟩|c0|⟨c0,c7,d8,e3⟩|⟨c0,c7,d8,e3⟩;rcases splitGap53 y1 (by decide) (89) with c1|c1;exact vd2 Qe 1 c1 b7 m;exact p17 Q9 6 c1 h.b0 c0 g0x0 a5 d v5 v0 cm l u0 wax2 b5 y0 b4 h.so wax0;rcases splitGap53 y1 (by decide) (89) with c1|c1;exact vd2 Qe 2 m b7 c1;exact p18 Q2 15 c1 j v5 cm g0x0 d h.q.he.1 v0 a5 ut u0 wax2 b5 c0 b4 n wax0;exact vd8 Q8 6 l j h.so c7 h.b0 b2 hg o wax0;exact vd9 Qd 4 h.b0 m h.so l o d8 hg j wax0;rcases step53 k (165) with b7|b7;exact vd6 Qb 3 u2 h.so h.b0 b7 b1 o wax0;exact p18 Q2 16 cm j b2 b7 m h.q.hc b1 d v0 av ut u0 wax2 b5 b4 n wax0;exact vd8 Q8 7 u2 j h.so c9 h.b0 o l hg wax0;exact vd5 Qg 0 c2 j l hg c8 wax0;rcases h.vCases with d|⟨d,c2,d1,c8,d2,d3⟩;exact p18 Q2 17 m v0 v5 l h.q.hc h.b0 d j cm av ut u0 wax2 b5 h.so b4 n wax0;exact p18 Q2 18 m j v5 l g0x0 d cm v0 uv ut u0 wax2 b5 c2 b4 n wax0
   ·obtain ⟨a6,a1,b5,_⟩:=mixCell
    obtain ⟨a7,t,b4,_⟩:=jetCell
    rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x,d6⟩|⟨l,s,b6,x,d6⟩;exact p18 Q2 19 s un u2 v1 lm g0x0 m cm j y0 av wax1 wax2 b5 b4 l wax0;rcases splitGap53 y1 (by decide) (84) with d|d;exact vd6 Qb 4 o u2 v9 lm hg m d;rcases h.vCases with b1|⟨b1,b9,g7,g8,g9,h0⟩;rcases step53 a (0) with a5|a5;exact p18 Q2 20 x lm av a5 j g0x0 s cm d w1 un wax1 wax2 b5 b4 n wax0;rcases step53 p (798) with b2|b2;exact p18 Q2 21 x m o u2 j g0x0 s cm l ut wax1 wax2 b5 b2 b4 n wax0;rcases step53 k (213) with b7|b7;exact p18 Q2 22 j u2 b7 cm s g0x0 a5 b2 b6 l ut wax1 wax2 b5 b4 n wax0;exact p18 Q2 23 x j b6 b1 b7 cm g0x0 a5 m l ut wax1 wax2 b5 b4 n wax0;exact p18 Q2 24 x m v1 b1 j g0x0 u2 cm uv ut wax1 wax2 b5 b9 b4 n wax0;rcases h.vCases with d|⟨d,c2,d1,c8,d2,d3⟩;rcases step53 i (0) with b1|b1;rcases step53 k (213) with a5|a5;exact vd8 Q8 8 d lm g0x0 b1 s a5 j wax0;exact p18 Q2 25 x v5 j v9 a5 g0x0 d m l ut wax1 wax2 b5 cm b4 n wax0;exact vd3 Q3 16 b1 m s d;exact vd6 Qb 5 v5 b6 v1 m d c2;exact p18 Q2 26 x o m j lm g0x0 s cm l ut wax1 wax2 b5 ie b4 n wax0;exact p18 Q2 27 x m cm s j g0x0 o lm l ut wax1 wax2 b5 ie b4 n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a6,a1⟩:=mixCell
     obtain ⟨a7,t⟩:=jetCell
     rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x,d6⟩|⟨l,s,b6,x,d6⟩;exact p18 Q2 28 s un u2 v1 m g0x0 lm cm j y0 av u0 y7 a1 t l wax0;exact p18 Q2 29 x j m o b6 g0x0 cm ie l ut u0 y7 a1 v1 t n wax0;exact p18 Q2 30 x u2 cm high.w5 v1 g0x0 m l uv ut u0 y7 a1 j t n wax0;exact p18 Q2 31 x o m j lm g0x0 s cm l ut u0 y7 a1 ie t n wax0;exact p18 Q4 0 x o cm s m g0x0 j lm l ut u0 y7 a1 ie t n wax0
    ·obtain ⟨a6,a1⟩:=mixCell
     obtain ⟨a7,t⟩:=jetCell
     rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x⟩|⟨l,s,b6,x,d6⟩|⟨l,s,b6,x,d6⟩;exact p18 Q4 1 s un u2 v1 m g0x0 cm j lm y0 av u0 wax1 a1 t l ge8;exact p18 Q4 2 x j v1 s m b6 g0x0 cm o av ut u0 wax1 a1 t n ge8;exact p18 Q4 3 x m cm high.w5 u2 g0x0 v1 l uv ut u0 wax1 a1 j t n ge8;exact p18 Q4 4 x lm m j s g0x0 o cm l ut u0 wax1 a1 ie t n ge8;exact p18 Q4 5 x o cm s m g0x0 j lm l ut u0 wax1 a1 ie t n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a6|⟨a6,a1⟩|a6;exact p18 Q4 6 av j la g0x1 a6 h.b0 m h.so v0 w1 un u0 y y2 y3 n g0x0;exact p18 Q4 7 h.so av g0x1 j la h.b0 v0 g0x0 m w1 un a1 y y2 y3 n a6;rcases h.mains60 high with ⟨a7,t⟩|⟨a7,t,b4,b8⟩|⟨a7,t,b4,b8⟩|⟨a7,t,b4,b8,d5⟩|⟨a7,t,b4,b8,d5⟩;exact p18 Q4 8 t g0x1 u2 v1 lm un m g0x0 j y0 av u0 y y2 y3 a7 a6;exact p18 Q4 9 b8 b4 g0x1 o j m g0x0 ie a7 ut u0 y y2 v1 y3 n a6;exact p18 Q4 10 b8 g0x1 g0x0 high.w5 v1 u2 m a7 uv ut u0 y y2 j y3 n a6;exact p18 Q4 11 b8 o g0x0 j lm t m g0x1 a7 ut u0 y y2 ie y3 n a6;exact p18 Q4 12 b8 g0x1 o t j m g0x0 lm a7 ut u0 y y2 ie y3 n a6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a6|⟨a6,a1,b5⟩|a6;exact p18 Q4 13 av g0x1 la a6 j h.b0 m h.so v0 w1 un u0 y y2 y3 n g0x0;exact p18 Q4 14 v0 g0x1 av la j v1 h.b0 m g0x0 h.so ut a1 y y2 y3 n a6;exact p18 Q4 15 a6 g0x0 o lm m ut h.pay.floor av cm v1 j u2 u0 y y2 y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 16 av j la v1 g0x1 lm h.b0 m h.so v0 v5 ut u0 y y2 y3 n g0x0

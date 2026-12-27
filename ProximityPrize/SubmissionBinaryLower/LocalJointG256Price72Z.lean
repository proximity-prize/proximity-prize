import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psizx279a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x8216ee80fb14d103ceb329
def w1:_I:=0x1d7b8e1f56e1b21ac1753e
def w2:_I:=0x2112ba30a4dacfc4a6615
def w3:_I:=0xa195f775e0027f458fbb93
def w4:_I:=0x986b8e26ae1e69464e86000
def w5:_I:=0xe82352dc507d819ce311dbe
def w6:_I:=0x18644cb82f13e730b6c197b
def w7:_I:=0x63382e91ee906f4df323f
def w8:_I:=0x1e4c1e661a0077dd0af32b9
def w9:_I:=0x618c83efcb98954bb76000
def wa:_I:=0x5872aa5e04a51650445fba
def wb:_I:=0x5edf14faac95e5e48a65600
def wc:_I:=0x2b869f894f17884d6a93593a
def wd:_I:=0x1c942aa740a5b3bd2eb92000
def we:_I:=0x2725347485ba8104212db00
def wf:_I:=0x124a58bcf62c9bfe3262000
def wg:_I:=0x756f9d5d912f830c6389100
def wh:_I:=0xa3311c4a7e996a72fe58a00
def wi:_I:=0x51988e253f4cb5397f2c500
def wj:_I:=0x153d30d16792bb8c68808f00
def wk:_I:=0x30c641f7e5cc4aa5dbb000
def wl:_I:=0x78bdc299c507363da05a000
def wm:_I:=-0x2bb716d3aad66fbd24f87ae
def wn:_I:=0x1e7be93aef9faea7a94e000
def wo:_I:=0x2e1f1f7a317eeade7e6bc00
def wp:_I:=0x15c34fc4a78bc426b549ac9d
def wq:_I:=0x7411a96e283ec0ce7188edf
def wr:_I:=0x714659b22863e8422d58500
def ws:_I:=-0x8325447b00834f376ee970a
def wt:_I:=0x20420628a565ea0af117c000
def wu:_I:=0x1e99354df7bcc3f58fb09e00
def wv:_I:=0x8a5d5e6e947cc09b7b43400
def ww:_I:=0x16a3947cd4f15a2b8e10e000
def wx:_I:=0xf17b85338a0e6c7b40b4000
def wy:_I:=0xa38c097bf2662dcef9bf921
def wz:_I:=0x3063093cf818df1069a3a000
def wA:_I:=0x28a6c2db3413de1898ed8200
def wB:_I:=0xf4c9aa6fbde61fac7d84f00
def wC:_I:=0x663949d49f5a0d23abbca00
def wD:_I:=0xd3c2c3bfe7dcba240b7ba00
def wE:_I:=0x38845446358404cff0c500
def wF:_I:=0x488b09e4d927388106f594b6
def wG:_I:=0xc3ba06469ca48514a5e4700
def wH:_I:=0x28a72a884e7681513097fcd
def wI:_I:=0x9369c69cb2687a85c74a36
def wJ:_I:=0xa55da2f338460ed73fe69
def wK:_I:=0x327edd54d600c7c5bcea9df
def wL:_I:=0x2fa19c6c166980e5f889e000
def wM:_I:=-0xda93722256302eb1b8da666
def wN:_I:=0xad5d09615898650bde2c400
def wO:_I:=0x7bc4661c40500f7d0b61e00
def wP:_I:=0xbdbe29f5592bcbc914cac00
def wQ:_I:=0x2941775ec01aafd45920a00
def wR:_I:=0xba52d0ab7b74f1db864f600
def wS:_I:=0x186320fbf2e62552edd800
def wT:_I:=0x2a7517ed4d4f80b220fd4a00
def wU:_I:=0x7be01b324a6afb1d2333f6
def wV:_I:=0x74e3aec53b46d43f8116400
def wW:_I:=0x4696413ff7f43e0c03d3e00
def wX:_I:=0xbb79f005333b124b84ea200
def wY:_I:=0x2213189c351e0461393ee00
def wZ:_I:=0x15af658f692e264bf127000
def w00:_I:=0x12b949c75ae3507d42581800
def w01:_I:=0x232e74d92876c22e425ca000
def w02:_I:=0xd38c3a0ebd0cd5cab812e00
def w03:_I:=0x4a33000e9a761e64ce467ae
def w04:_I:=0x4f63119463488680e5fee14
def w05:_I:=-0x4a33000e9a761e64ce467ae
def w06:_I:=0x2db9ddd8676f85fb7df5000
def w07:_I:=0x9252c5e7b164dff1931000
def w08:_I:=0x2487269da2862253d856f400
def w09:_I:=0x1ef806cc929abec748ccfd8
def w0a:_I:=0x490e4d3b450c44a7b0ade800
def w0b:_I:=-0x34ecb662ecdb0455eea9eb8
def w0c:_I:=0x228f67e2e84f3dbaec1b1b00
def w0d:_I:=0x324b45b140f8ae0d139b4e00
def w0e:_I:=0x18ab43fe4cf36597470a4800
def w0f:_I:=0x331ca4ea4fad0691d5de500
def w0g:_I:=0xfa3363f41df3c36d51dc00
def w0h:_I:=0x1d384b651a37fc99b9704200
def w0i:_I:=0x132abdd7dde0e276b0335e00
def w0j:_I:=0x3cf7d275df3f5d4f529c000
def w0k:_I:=0xc31907df97312a976ec00
def w0l:_I:=0x2107c88c782bf26eae9a0200
def w0m:_I:=0x9bd6e7708bd54333dd01600
def w0n:_I:=0x1dadeeb2b9643f0dab85b600
def w0o:_I:=0x54ea2fda9a9f016441fa9400
def w0p:_I:=0x208171c2409c92f239a84c00
def w0q:_I:=0x158beb5f5d77b82dd77d4200
def w0r:_I:=0xa80877ee854855dd53ed600
def w0s:_I:=0x6de772bc21045a30808e600
def w0t:_I:=0x2e588c4dd379ef2585eb63
def w0u:_I:=0x186c56454ba290c22ddc8a00
def w0v:_I:=0x129a88bb5cbb14de9d96bd
def w0w:_I:=0x2bb716d3aad66fbd24f87ae
def w0x:_I:=0x108bf6457092867464af97d8
def w0y:_I:=0xec0b977a9c7e61fc920d200
def w0z:_I:=0x21a24fc54e50f8f0a082ce00
def w0A:_I:=0x2c3910c293d04416f1f6ee00
def w0B:_I:=0x1919222907622e115164b00
def w0C:_I:=0x387f6bfc37ea87282dc7a00
def w0D:_I:=0x403e569d8d1caf157292600
def w0E:_I:=0x130d71c4d5c3cd28c9d0c000
def w0F:_I:=0x1f466c7e83be786daa3b80
def w0G:_I:=0x197fac6ba3c7f8a1f7bdd900
def w0H:_I:=0xd498dd58f93efccfa03480
def w0I:_I:=0xbf8395c4d2cc7fcf6350600
def w0J:_I:=0x115c68c5c4a53fdd28239600
def w0K:_I:=0x189403329088e8851ec6800
def w0L:_I:=0x24d4e8063661e6ec48443e00
def w0M:_I:=0x2bd0275f671ce22f12772200
def w0N:_I:=0x16aa77352533dc94a10cca00
def w0O:_I:=0x5b73bbb0cedf0bf6fbea000
def w0P:_I:=0x21e74284cd56889537c9600
def w0Q:_I:=0x14a0bbaf600d57ea2c90500
def w0R:_I:=0x160ef463fd7c5363c1323600
def w0S:_I:=0x1a5414d8fa9c8baca8716a00
def w0T:_I:=0xbe12c54d768b32341508000
def w0U:_I:=0x75b5b41c4e4ee7b090a3921
def w0V:_I:=0x192f6f4d2b39c1ecc54b4a00
def w0W:_I:=0x8acdfb4e8bb345201080a00
def w0X:_I:=0x6b10a578a608f88e0151600
def w0Y:_I:=0x1e232d38e1e52c87a09fc400
def w0Z:_I:=0x25d61e14e263d5e6caa5400
def w10:_I:=0x1243934ed1431129ec2b7a00
def w11:_I:=0x334afd769d808080fb643b63
def w12:_I:=0x1021031452b2f505788be000
def w13:_I:=0x56313bd920d7413e845f800
def w14:_I:=0x8f6608d652d0cd084595200
def w15:_I:=0x159c0e77d4cc88ac8f341a00
def w16:_I:=0x1aa9aeb21b2f4115f40ce800
def w17:_I:=0x95b7d2ba24666a3f51d5000
def w18:_I:=0x1dd5af3f23b908d439e2400
def w19:_I:=0x541986d6dc1ae4b7da92c00
def w1a:_I:=0x2b2170cf8a5730c4ebfa7400
def w1b:_I:=0xaf8d4287aaf9f0aed67cc00
def w1c:_I:=0xeb469b3e5884e7e42ae800
def w1d:_I:=0xd8ceb9e66b14a0832f9d600
def w1e:_I:=-0xae2b7415abb98d3a5147170
def w1f:_I:=0x24d0ac7eea8b44104f604720
def w1g:_I:=0xdc9f7e4887a1ab653e7a934
def w1h:_I:=0xafa57cb2d2022c752ee770
def w1i:_I:=0x2131173ef36e951eaed73370
def w1j:_I:=0xb925cbe0d8d9b001a4358e0
def w1k:_I:=0x57aac313ec751f2fa0d0b00
def w1l:_I:=0x161211c54eaecb711b1eab63
def w1m:_I:=0x54e6b3617324686abbfd400
def w1n:_I:=0x185bdcfaecf613af75909400
def w1o:_I:=0x13b33eb9ad3de9057adce200
def w1p:_I:=0xedc29293b1154b5713e3900
def w1q:_I:=0x6175af84bc4a05dacd26700
def w1r:_I:=0x107c26345429462fdf699100
def w1s:_I:=0xc180472ec7c6d8d4f4f8f00
def w1t:_I:=0x98b0f39df8f387b349b5a39
def w1u:_I:=0xdf3e8e281cf01d531ddfb00
def w1v:_I:=0x837a12ec03a46d80bedfc00
def w1w:_I:=0xb077a31febe29b1e0991b00
def w1x:_I:=0xc071e561e2e3cad0117bc00
def w1y:_I:=0x1a55c5912ac83ab29cd80200
def w1z:_I:=0x9d99f5cd69ef482bd6e7100
def w1A:_I:=0x1fe1f4aa44c729c0d481b000
def w1B:_I:=-0x1074466ace13318f2295178a
def w1C:_I:=0x1097c8ac3020f898ff2d6200
def w1D:_I:=0xc4a0199484474428f63400
def w1E:_I:=0xd9a11dae8b75a98314e0be22
def w1F:_I:=0x79f57f98eb6383f391c7f67
def w1G:_I:=0x1ba3d53d617396f9155dea2
def w1H:_I:=0x1f018e8d9a8d22c85bfb3b
def w1I:_I:=0x977c97fe8202575136bfd9d
def w1J:_I:=0x8ee4d544433c82b1e99da000
def w1K:_I:=0x10383c8e572fb11b731fb100
def w1L:_I:=0xac21e93dcd4316c14801600
def w1M:_I:=0x157ef23eb80eae915b1d6600
def w1N:_I:=0xeba86d1611fe723edf6a600
def w1O:_I:=0x1af85d4ce937447cf47d500
def w1P:_I:=0xe43c13983b1e3906755240
def w1Q:_I:=0x46d300016ed1b40ccf59b00
def w1R:_I:=0x4dda81b71643b0a254b200
def w1S:_I:=0x26b2c5fc5a9eb1a61453a00
def w1T:_I:=0x1d4c13081d154de6629e00
def w1U:_I:=0x1dafa5c8d279f8e3a8b28800
def w1V:_I:=0x3b2311455d6e0870ec72200
def w1W:_I:=0x1610ab7a16920d39be5f0800
def w1X:_I:=0x6f1c3824ea87ff2100e3c0
def w1Y:_I:=0x2756d47434ad132c081288c0
def w1Z:_I:=0x23368dc2c6dce0d0922c40
def w20:_I:=0x119b46e1636e7068491620
def w21:_I:=0x505b97b549da1d3a6e7f5700
def w22:_I:=0x1e986ceeb5fc9d61df25fc80
def w23:_I:=0x14d99da9ad29a59e717d00
def w24:_I:=0xdf05ac2dcfd3cf9ed8f300
def w25:_I:=0xe69b9d62f77a9658781ac00
def w26:_I:=0x2b5c8b947bd0ece70985e0
def w27:_I:=0x39bceecf1523e7f36c6c0
def w28:_I:=0xbdb4e2a99db20c72c9a9b40
def w29:_I:=-0x2a9666299f6cbc3563da5ee
def w2a:_I:=0x4452074fd203848e73f3400
def w2b:_I:=0xd2508f26d4f414178b28521
def w2c:_I:=0x4af689af8dec13a45aa59600
def w2d:_I:=0x2d4728f9a9e2b4571c21c000
def w2e:_I:=0xde39220cd94c8284a461400
def w2f:_I:=0x29f25e97bfbae18e9bbb748
def w2g:_I:=0x10c3c1e5c052e4af06891a00
def w2h:_I:=0x8d2c827fefe87c1807a7c00
def w2i:_I:=0x196cbe16b4a9d3bef2967ae
def w2j:_I:=0x266f6311eb65f150824ea200
def w2k:_I:=0x5ac6ccd5ac710c353cbdc00
def w2l:_I:=0x7efbf49015853b541d8b300
def w2m:_I:=0x20e4c4fa1305d9b47f14fa00
def w2n:_I:=0x59695f7401ba18facd85e00
def w2o:_I:=0x1208c1a801acefeff320c000
def w2p:_I:=-0x74e3aec53b46d43f8116400
def w2q:_I:=0x160ff30740c35df0863f752
def w2r:_I:=0x149b65834630d0e9181ab200
def w2s:_I:=0x1cfeec74892db7c1ba750a00
def w2t:_I:=-0xead74339b67728acf745c00
def w2u:_I:=0x3d7a39d85ddec3a11919800
def w2v:_I:=0xc495f76ccd508cb66fa4800
def w2w:_I:=0x1619cdd0544af908b7d02921
def w2x:_I:=0x29b88bc5554b6c02c49cb52
def w2y:_I:=0x1b6f851b7142e9fd4b93000
def w2z:_I:=0x8293de9bed4698e83fba0bae
def w2A:_I:=0xb9a6992a6078173b9112d00
def w2B:_I:=0x3daa993d3ce030d2d0847100
def w2C:_I:=0x8b09a4e97a6dcd7091c229
def w2D:_I:=0x369caf82fa23732100276d00
def w2E:_I:=0x492ce6288d3bb5922444c71
def w2F:_I:=0x172b1eb354c2a0b3808781b00
def w2G:_I:=0x43eabd767ed40e82aa32a000
def w2H:_I:=0x2de5cff4f39b25f05788ed00
def w2I:_I:=0x2e144d652e012c58f02a9b00
def w2J:_I:=0x10957ff1a0def42f0cd1f2e
def w2K:_I:=0x5ae45b324e01679720d982b
def w2L:_I:=0x9c3faef3e9cf3ec669404600
def w2M:_I:=0x55bc7ff5c1f11b378c2b6000
def w2N:_I:=-0x1896fcd710189eda64cbc51e
def w2O:_I:=0x7ba55190ad5a27956c75b00
def w2P:_I:=0x8338f9b332758e5c6762721
def w2Q:_I:=0x13d8bca5eadea8037edb1d21
def w2R:_I:=0x27c38e0e8448c6a82cda4e00
def w2S:_I:=0x17c64aded26519aa48035600
def w2T:_I:=0x8325447b00834f376ee970a
def w2U:_I:=0x1e6ad1c57ffbaa3009670d0
def w2V:_I:=0xd17822d1052bbd52d813410
def w2W:_I:=0xfff82d3b62c0caf098ee768
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rbC,rvw],[1,1]⟩,⟨[rAE,rvw],[1,1]⟩,⟨[rbC,r2],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q5:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r5X,rtN,rg3],[1,1,4]⟩,⟨[r5X,rtO,rg3],[1,1,4]⟩,⟨[r5X,rtP,rg3],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r24,rfu,rbm],[1,1,1]⟩]
theorem Q8:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩]
theorem Q3:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[reB,rvx,rdW,rvy,r9S,rvz],[4,8,-4,4,8,1]⟩]
theorem Qe:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[rhA,rqt,r4w,rqu,r47,rfe,rqv],[10,1,10,2,-6,12,-6]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qd:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,rnt],[22,2,17,62,1,-62,2,-4]⟩,⟨[rb2,rqI,rqJ,rAF,rg,rcq,rqK,r7],[1,3,1,9,3,6,-1,5]⟩,⟨[r5m,rck,r47,r95,r9S,rqL,rAG,rj],[1,-1,-1,-5,2,1,3,3]⟩]
theorem Qb:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rhp],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rb2,rU,rl8,r54,rc1,rAH,rcE,rAI],[4,6,8,14,6,12,12,3]⟩]
theorem Q9:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[rlc,r8f,r4w,rg,r8,rd4,r2O,r9S,ra7,rek],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[rlu,r8f,rd4,r8,rlv,r2O,rek,r9S,rg,rlw],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[r2m,r2,riK,rhF,r7,rg5,rc6,rvA,rU,rvB],[8,56,24,20,8,8,4,-4,24,-1]⟩,⟨[r44,r54,r7,rlz,r2O,rcq,ra7,rvC,rg,rvD],[-6,10,6,2,2,12,6,10,14,1]⟩,⟨[rlu,r8f,rd4,r8,r2O,rek,r9S,rg,rlv,rlw],[6,-6,2,6,2,1,12,14,16,6]⟩]
theorem Qa:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r4B,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w0b,wb,wh,w5,wN,w9,we,w1m,w0,w1,w2,w3,w4]⟩,⟨[r4B,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w0b,wb,wh,w5,wN,w9,w4,w1n,w0,w1,w2,w3,wr]⟩,⟨[r4B,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1F,r0],[1,w0b,wb,wh,w5,wN,w9,we,w1m,w0,w1,w2,w3,w4]⟩,⟨[r4B,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1F],[1,w0b,wb,wh,w5,wN,w9,w4,w1n,wr,w0,w1,w2,w3]⟩,⟨[r4B,ru,rk,rc,r1,ri,re,r6,rb,r1e,r0o,r4U,r1W,r1F,r0,rV],[3,w0c,w0c,wO,wc,w1o,w1p,w1q,w1r,w9,w6,wa,w7,w8,w1s,-0x64a95b4010e3a08fc59b70a]⟩,⟨[r4B,r1e,ru,rc,r1,ri,re,r6,rb,r0o,r4U,r6s,r1P,rk,r0,r6p],[3,w9,w0c,wO,wc,w1o,w1p,w1q,w1r,w6,wa,w7,w8,w0c,w1s,0x64a95b4010e3a08fc59b70a]⟩,⟨[r4B,rk,r0n,r1,r2,r0J,r5,ri,rb,r0o,rI,r1T,r0e,r0b,r0,r7i],[3,wz,wu,wc,w0d,wP,wf,w0e,wg,w6,wa,w7,w8,wb,wj,w1t]⟩,⟨[r4B,rk,r0n,r1,r2,r0J,r5,ri,rb,r0o,r4U,r1T,r1F,r0b,r0,r7i],[3,wz,wu,wc,w0d,wP,wf,w0e,wg,w6,wa,w7,w8,wb,wj,w1t]⟩,⟨[r4B,rk,r0n,r1,r2,r0J,r5,ri,rb,r0o,r4U,r1T,r51,r0b,r0,r8s],[3,wz,wu,wc,w0d,wP,wf,w0e,wg,w6,wa,w7,w8,wb,wj,0x7a64d537def30fd63ec2780]⟩]
theorem Q6:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r4B,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r4U,r1W,r0E,r0I,rV],[1,w9,w1u,w1v,wn,w0f,w5,w1w,w1x,w4,w0f,w0,w1,w2,w3,wE,w05]⟩,⟨[r4B,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0o,r4U,r1W,r0E,r2,r0,rV],[3,w9,wA,wA,wO,wA,wc,wA,w1y,w1z,w6,wa,w7,w8,w1A,wd,w1B]⟩,⟨[r4B,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[1,wk,0x7dae1b338228e775eb69400,w06,0xa2ddff4c98a6178946a2c00,w5,0x634556d06fceaa126678e00,0x7d19b1fa0ef9e1b6a8ee00,we,0x582b1a1c85b86478d879e00,w0,w1,w2,w3,wo,w4,wm]⟩,⟨[r4B,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0o,r4U,r1W,r0E,rn,r0,rV],[1,wk,w1C,wo,w5,w1D,wQ,0x9fd7e7a484fea27eb89e200,wl,wi,w0,w1,w2,w3,wn,w4,wm]⟩,⟨[r4B,r7K,r6,re,r1,rg,rn,r1a,rc,r4,r0o,r4U,r1W,r0E,r3,r0,rV],[15,0xb87c7de8c5fbab79f9af00,0x7546054d24289c35902df200,0x1cd373ac5eef52cb0f035800,w1E,0x4380d395330857a22291ee00,0x2afde47d701d5d22b63acc00,0x223215f9db0fcb43de5a100,0x6e3f6f0d84dc15b6f8828200,0x24b2e12d3d5ed8f3df1ad500,w1F,w1G,w1H,w1I,0x4752c61f927971d204a9b400,w1J,-0x28fba566702908c152a8f332]⟩,⟨[r4B,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,r0o,r4U,r1W,r0E,re,r0,rV],[1,wk,w0B,w0g,w0C,w06,w5,wR,0x892d9989364e91f279df000,w0D,w0,w1,w2,w3,wo,w4,wm]⟩,⟨[r4B,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0o,r4U,r1W,r0E,rn,r0,rV],[3,wS,wv,w0h,wO,wc,w0E,wv,w0i,wg,w6,wa,w7,w8,w0j,wd,ws]⟩,⟨[r4B,r1y,re,rn,r6,r1,r3,r7,rg,r4,r0o,r4U,r1W,r0E,rc,r0,rV],[3,w0k,wv,wn,w0l,wc,0x16dceeec33b7c2fdbefa8000,0x1044d035a52fb7b3a207b400,wO,wg,w6,wa,w7,w8,w0i,wd,ws]⟩,⟨[r4B,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0o,r4U,r1W,r0E,rK,r0,rV],[5,w0F,w1K,0x4004e2552d98eef0d21f3980,0x4d0809f54e0eb9af837f5600,wF,w0G,w0H,wG,0x1b295cabb536e6ac087f8400,wH,wI,wJ,wK,w0I,wL,wM]⟩,⟨[r4B,r1x,r6,r3,r8,r1,rn,r7,r4,r9,r0o,r4U,r1W,r0E,re,r0,rV],[1,wk,w0J,w1L,wQ,w5,wn,w0K,wl,wi,w0,w1,w2,w3,wo,w4,wm]⟩,⟨[r4B,r00,r1K,r3,r8,r1,rc,r6,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[5,w0F,w0H,0x19864a0ee5c819fa79195080,w1M,wF,w0L,w0M,wG,w0N,wH,wI,wJ,wK,w0I,wL,wM]⟩,⟨[r4B,rn,r1a,r6,r1,rc,re,r3,r4,r9,r0o,r4U,r1W,r0E,r8,r0,rV],[1,wn,wk,w0m,w5,0x4f29ba17869a97b46c86c00,wo,0x44642bf3b61f9687bcb4200,0x299408823e6c9e8933d3400,0x26ed40db8b21d8512a5900,w0,w1,w2,w3,0x170f8fbd18bf756f3f35e00,w4,wm]⟩,⟨[r4B,r00,r1p,r3,r1,rc,r8,r6,r4,rg,r0o,r4U,r1W,r0E,re,r0,rV],[1,wS,wS,0x4c03264272078231a707a00,w5,0x5e67aeb4fe6a6f08412dc00,0x264d845a908f4cc313dce00,w0m,we,0x199e411f7e3b739d8402e00,w0,w1,w2,w3,w0g,w4,wm]⟩,⟨[r4B,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[5,0x20b50e5c751d61f88ecd00,0x11a9ba8fe2553d163a616000,0x1a7b97fa9b36765941485200,0x294202402df69687a74f1e00,wF,0x27630d256f883293b36c4200,0x2fa0f3acbe4d2969f1a200,wG,0x1bc6c173978073e3775cd200,wH,wI,wJ,wK,0xab126ccb099a22940a10400,wL,wM]⟩,⟨[r4B,r1k,r6,r3,re,r1,rc,rn,r4,r9,r0o,r4U,r1W,r0E,r8,r0,rV],[3,wS,w0h,w1N,wv,wc,0xed7d2e4693cfc71d4594400,w0j,0x7cbc1986bb45db9b9b79c00,0x74c7c292a16588f37f0b00,w6,wa,w7,w8,0x452eaf374a3e604dbda1a00,wd,ws]⟩,⟨[r4B,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[35,0x6a4c6eac7c9f7e67d01a40,0x85dcae6c14edda394549b000,w1O,0xae850a158b9a7ae941902d00,0x1fbcd4541f0128b8730b710fa,0x101d2582b7cad5075f9ddb200,0x132b1139bd1ca2f498141ee00,0x55a162bee487fa390893f100,0x9ea94274046b081067598600,0x11c9229ba253d89385427e9b,0x407e46e48e0db59a873077a,0x4858f74a689ea67e2bf4df,0x161780d51da0576682a6a519,0x432da03b28c08c2a82ef1000,0x14d6b46f49ce28649cbc52000,-0x5fa081ef05b5146dc0df8cca]⟩,⟨[r4B,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0o,r4U,r1W,r0E,r8,r0,rV],[3,w0k,w0l,wn,w1N,wc,0xb0855bd0b49069cdf2f8400,wv,0xb9b3ebfc9a8538eaee15c00,0x44444e9f0955b5de8a8cb00,w6,wa,w7,w8,0x822681ad297dbd9d103da00,wd,ws]⟩,⟨[r4B,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r0o,r4U,r1W,r0E,r2,r0,rV],[1,wk,w0O,w0P,wh,w5,0x1c051dd80bbb18f84a1e9400,w06,wl,wi,w0,w1,w2,w3,0x6a4c6eac7c9f7e67d01a400,w4,wm]⟩,⟨[r4B,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0o,r4U,r1W,r0E,r0r,r0,rV],[1,wk,0x15a1893ac1c578260f62ca00,0xd0eafa22e608f06e7c4da00,w0P,w5,0x22a9e4c2d38510dec7203800,0xef66e35dd5a89f16259ba00,wl,wi,w0,w1,w2,w3,w0O,w4,wm]⟩,⟨[r4B,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0o,r4U,r1W,r0E,r7,r0,rV],[1,wk,w0B,wo,w0C,w06,w5,wR,wo,w0D,w0,w1,w2,w3,w0g,w4,wm]⟩,⟨[r4B,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0o,r4U,r1W,r0E,rK,r0,rV],[5,0xfa3363f41df3c36d51dc0,wG,0x35cc44a6ea24718a95a8dbc0,w0G,wF,0xf69ceb144539c6471393e80,w1P,0x400fbbbdec05feb3a392bd80,w1K,wH,wI,wJ,wK,0xdcd59b7b6e4f10b632e8280,wL,wM]⟩,⟨[r4B,rn,r1x,r8,r7,r1,r3,re,r4,r9,r0o,r4U,r1W,r0E,r6,r0,rV],[1,wn,wk,wQ,w0K,w5,w1L,wo,wl,wi,w0,w1,w2,w3,w0J,w4,wm]⟩,⟨[r4B,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[5,w0H,w0M,w0F,wd,wF,w1M,w0L,wG,w0N,wH,wI,wJ,wK,w0I,wL,wM]⟩,⟨[r4B,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0o,r4U,r1W,r0E,re,r0,rV],[1,wk,w0m,w0Q,w1Q,w5,wn,wi,we,w1R,w0,w1,w2,w3,wo,w4,wm]⟩,⟨[r4B,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0o,r4U,r1W,r0E,r0,rV],[11,w07,0x186320fbf2e62552edd8000,0x1807f6cc27c81b4e2db7a200,0x19fe29e8f51950b9872b7400,0x9f9848f77756491bdc1c472a,0x7a61b3bad7f275877c97f200,0x464762c22d8de9088611ae00,0x5414b2607662d2afdba9e800,0x530275c9b774f54a5e3de000,0x3818e1b99b84bc97876e7700,0x596fc3f8ac9e4fb29e1b2c3,0x1444f1b58bbb2a7265009aa,0x16bce00171566ed73262e7,0x6f171a210a01b77fd2d0f51,0x68c9f1ba97b4e86055fc2000,-0x1e0ddfb185736cd2096ad47a]⟩,⟨[r4B,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[125,0x390f04e60ec78e419d54900,0x1dec8f66c0eff3f867848f000,0x2d5539b1a951009b814fb2a00,0x4000112317f58a4c6c8f89e00,0x71593f75934d48499adfb85c6,0x3e01d6ebae208fee51353c200,w1S,0x131d2a9ce54c10ff04334ef00,0x2c54b306fc7036e27c3932200,0x3f853274fa992a0edbed7b05,0xe6554654d6c33f710763f46,0x102624e9c07ed773053d841,0x4ee639d48e613824f72e96c7,0x150236a2cea0c5be26ef58800,0x4a6c8468e304d96754576e000,-0x155866255a6ab48f5b0d53ff6]⟩,⟨[r4B,r1k,re,rx,r8,r1,r6,rn,rr,r4,r9,r0o,r4U,r1W,r0E,r0,rV],[3,wS,wv,w1T,w0E,wc,w0h,w0j,w1U,ww,wB,w6,wa,w7,w8,wd,ws]⟩,⟨[r4B,r1t,r8,r3,rc,r1,r02,r6,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[65,w1P,0x1157f5ebfb3073a14cfc5f800,0x16d0b7bc5e5407e8123b7ad00,0x1decfc850c2f8b9ffab772600,0x3af0f809f06fdde8d5a788d3e,w1O,0x23991ffd83c777c63f00cba00,0x9f0725195f45ac20c6c99b00,0x126a80db2e3a2338c2da64200,0x2107d28ebfc04911f77b7d69,0x77c5f15f50f4e38cb1ec4be,0x865c14659db8ec0ee3eb55,0x290713d4ede0a250a97ea053,0xaa83359057510f59c8c76a00,0x26b34f17d235b8bad9f006000,-0xb197ccbbe60725f06631732e]⟩,⟨[r4B,r1y,re,rn,r3,r1,r6,r8,rr,r4,r9,r0o,r4U,r1W,r0E,r0,rV],[3,w0k,wv,wn,w1V,wc,w0l,w0i,w1W,ww,wB,w6,wa,w7,w8,wd,ws]⟩,⟨[r4B,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[3,w1X,0x1fca375facf0a47008519800,0x14d8aca4be60d9590e8da380,w1Y,wc,0x31458c7abbc8cebf48af2d40,w1Z,0x3014739a719d626280747380,wg,w6,wa,w7,w8,0x2418f315250f208275fce680,wd,ws]⟩,⟨[r4B,r02,r1K,r0j,rk,r1,r2,r3,ri,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[1,0x1f2afb16825dda3d9299e0,w20,0x1b3e9314f734ea00dc11b080,w0R,w5,0x1ed22f77121bb3d391b07000,0x899fa8584fc24cdb513ef20,wh,we,w0,w1,w2,w3,0xa6d7f3bd69fa49750aaf340,w4,wm]⟩,⟨[r4B,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[3,w1X,w1Z,w1Y,w21,wc,0x5c768e6536531b7ab5115000,0x1ad608b7c3c7e6ff3b841940,wu,wg,w6,wa,w7,w8,w22,wd,ws]⟩]
theorem Q0:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r4B,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[3,0x8cda370b1b73834248b10,w21,0x27aedcd69b9e3b5e117ff760,0x1a7e00555cd6becd3216aaa0,wc,0x5bc67da06870cb16a23672c0,0x5d80f14387198eb8b7cda0,wu,wg,w6,wa,w7,w8,w22,wd,ws]⟩,⟨[r4B,r1t,r0j,rk,r2,r1,r02,re,ri,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[13,w20,0x160cd5686f1eb414307303c00,0xade89724e9aee50881414d80,0x190ac690beb6821be65f5b000,0xbc9cb3530165f94f787e82a6,0x1a6ca070602328588bae680,0x70d9d1eef5a157084e4b7080,0x8497e6fc86dca67d6ea80200,0x1fce3a9eaca788d35af51f00,0x69b2a1c8cc00e9d317f1915,0x17f46379769760b5bd2f426,0x1adf374785f1c8cfc72f11,0x8349d90fc602076884c8677,0x86df654518390b4b05d37d00,0x7bd7637f6d78b5891fcce000,-0x2384c28bface3ac9ae09e3d6]⟩,⟨[r4B,r09,r4,r3,rc,r1,r6,r1v,r8,ru,r0o,r4U,r1W,r0E,rK,r0,rV],[5,w23,wG,0x34ad946f0d1774e553106500,w0G,wF,0x3fdb9bb3c3d5169597770500,w24,0x11d93cdf98b6f20bd3fd7500,0xecd6e92cbc0e40a4ce61500,wH,wI,wJ,wK,w25,wL,wM]⟩,⟨[r4B,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0o,r4U,r1W,r0E,r6,r0,rV],[1,wn,wk,wo,w0K,w5,0xda4108b7fec2019fc66d200,wQ,wl,wi,w0,w1,w2,w3,w0J,w4,wm]⟩,⟨[r4B,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[5,w23,w24,0x1a8aea41aebca290b5a3eb00,0x17f072b89a598ff9ec6a0c00,wF,w0L,w0M,wG,w0N,wH,wI,wJ,wK,w25,wL,wM]⟩,⟨[r4B,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0o,r4U,r1W,r0E,re,r0,rV],[1,wk,w1Q,w0Q,wn,w5,wi,w0m,we,w1R,w0,w1,w2,w3,wo,w4,wm]⟩,⟨[r4B,r09,r1p,rr,re,r1,r6,r8,r4,r9,r0o,r4U,r1W,r0E,r3,r0,rV],[1,0xea1e0972b56e331c1e800,0x22246160ba75677419c800,0x615ba1b92df5d2198671800,wo,w5,wR,wC,wl,wi,w0,w1,w2,w3,0x2786e5e3d47fabce5abae00,w4,wm]⟩,⟨[r4B,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[95,0x29d1104896f7b6edc8ad900,0x30c2d97b9ea6f24d523fe9200,0x216cd296a3b6a062032d3aa00,0x192932f58b7f00ae35105f000,0x56251bbfc1de93193843a0982,0x2f0128cd0c5f9c83297e98e00,w1S,0xe86ce773da035e0884ff4500,0x2173181a73c44a85a69a4e600,0x30468281dd2cb99069b47c37,0xaf0d9bda13dc117edca8202,0xc45f3180d2d3319f9be1cb,0x3bf6a6d4be20ed3ad0569b8d,0x111d8cae585e192890e9fc400,0x388fe9c05a9d49111723ba000,-0x1038f1788c65937730b835992]⟩,⟨[r4B,r1k,r8,rr,re,r1,r6,rn,r4,r9,r0o,r4U,r1W,r0E,rx,r0,rV],[3,wS,w0E,w1U,wv,wc,w0h,w0j,ww,wB,w6,wa,w7,w8,w1T,wd,ws]⟩,⟨[r4B,r1t,rc,r3,r8,r1,r09,r6,r4,rg,r0o,r4U,r1W,r0E,rK,r0,rV],[25,0x53a220912def6ddb915b20,0xb828881f0fe9829d69553600,0x86e42176dc36be5a9951f680,0x77b23d9b03bfcfe19e123c00,0x16ab731783dc41a8522cbe78e,0xd7c2ea6749ba23e7a3ea80,0xdb10c4dd03906aeb5c53aa00,0x3d2a21f610f3699673d76300,0x71545409ba034ee7253ff200,0xcb43d4a988508695f2f7f01,0x2e110e10f7c0a649ce4730e,0x33ad42ec0195e4a343f80d,0xfc7a52a82e03e6dcb09515b,0x4810a12eed564efba5885c00,0xee280e1c700f847ddab16000,-0x444e13aabaef0e9789c43ffe]⟩,⟨[r4B,r1y,r6,r3,re,r1,rn,r8,r4,r9,r0o,r4U,r1W,r0E,rr,r0,rV],[3,w0k,w0l,w1V,wv,wc,wn,w0i,ww,wB,w6,wa,w7,w8,w1W,wd,ws]⟩,⟨[r4B,r09,r1e,rk,r0j,re,r1,r2,r9,r4,r0o,r4U,r1W,r0E,r0r,r0,rV],[1,w26,w27,0xf48345a6c47e064f55c42a0,w0n,0x10f9d1ce391e09a5fbbb7d60,w5,0x27b942de934bbc0509e68d00,0x52f2fbbe19cb8ca933b6d80,0x7f81e69609816b6c270ea80,w0,w1,w2,w3,w28,w4,w29]⟩,⟨[r4B,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r4U,r6O,r1P,r0I,r3j],[1,w9,w1u,w1v,wn,w0f,w5,w1w,w1x,w4,w0f,w0,w1,w2,w3,wE,w05]⟩,⟨[r4B,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0o,r4U,r6O,r1P,r2,r0,r3j],[3,w9,wA,wA,wO,wA,wc,wA,w1y,w1z,w6,wa,w7,w8,w1A,wd,w1B]⟩,⟨[r4B,r2x,r6,r3,re,r1,ru,r8,r4,r9,r0o,r4U,r6O,r1P,rn,r0,r3j],[1,wk,w1C,0x16aa4e1b4eb0108c3ebf200,wo,w5,w1D,wQ,wl,wi,w0,w1,w2,w3,wn,w4,wm]⟩,⟨[r4B,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0o,r4U,r6O,r1P,rn,r0,r3j],[1,wk,wh,0x79efa4ebbe7eba9ea538000,w0P,w5,0x88c857e76c3f2d0f7968400,we,wh,0x4c35c713570f34a32743000,w0,w1,w2,w3,w0O,w4,wm]⟩,⟨[r4B,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0o,r4U,r6O,r1P,r7,r0,r3j],[1,wk,w0B,wo,w0C,w06,w5,wR,wo,w0D,w0,w1,w2,w3,w0g,w4,wm]⟩,⟨[r4B,r02,r1e,rk,rc,r4,r1,rn,ri,r3,r0o,r4U,r6O,r1P,r2,r0,r3j],[15,0x208568af5cdcb1ad4724680,0x8cda370b1b73834248b100,0x14446174754ff78b13688de00,0x4f5422c4082ce2efac7c1800,0x31e7565647f1ad4215eb6d00,w1E,0xa29b0b6cd04f786263b60800,0xefff924b9f781390e33200,0xabd4bc9151b4f7d4f90e3680,w1F,w1G,w1H,w1I,0xf27d1630bc2923b03818a000,w1J,-0x263b6253389fc731073d7e32]⟩,⟨[r4B,r09,r1e,rk,rc,re,r1,rn,rg,r4,r0o,r4U,r6O,r1P,r2,r0,r3j],[1,w26,w27,0x950e1fce699e2e5a30bc320,0x5f7525d85adfd7f52507f80,0xb027f70b3700c26a96afde0,w5,w28,0x1904543482289697e2a2400,0x2c8eead7efb5dec2f357d00,w0,w1,w2,w3,0xfef4ff8ee14a03f38aaf2c0,w4,w29]⟩,⟨[r4e,r2,r1c,rf,rj,r1,r0b,r5,rb,rI,r0u,rdJ,rcZ,ri,r0,r0i],[1,0x1c9fa48515e5a16b97d5c600,wh,0x1bfce5b3a845b1c209d88c00,wP,w5,wb,w9,we,w0,w1,w2,w3,w2a,wr,w2b]⟩,⟨[r4e,rd,r2i,r2,r7u,r1,ra,rf,r5,ri,rb,rI,r0u,rdJ,r2r,r3,r0,r04],[3,wb,0x69459276edafe63e859d39,w2c,w08,wp,wb,wT,wf,wu,wg,w6,wa,w7,w8,wT,wj,wp]⟩,⟨[r4e,rd,rV,r2,r7u,r1,ra,rf,r5,ri,rb,rI,r0u,raO,r2r,r3,r0,r04],[3,wb,wU,w2c,w08,wp,wb,wT,wf,wu,wg,w6,wa,w7,w8,wT,wj,wp]⟩,⟨[r4e,r5,rd,rf,r7u,r1,ra,r3,r04,r2,rb,rh,r0u,rhE,r2r,r0d,r0,rbD],[1,w9,0xe14193fbc94a641c287968,0x1972d344fed341488c48f098,0xbe6de7d918e40d7c9193dda,wq,0x1b3ccb8e9a4aa309933b3da,0x3679971d3495461326767b4,wq,0x2448a3db145cc7994a2bb498,we,w0,w1,w2,w3,wh,wr,0xd28b24eddb5fcc7d0b3a72]⟩,⟨[r4e,rd,rq,r2,r1,ra,r3,rf,r5,r1n,ry,rvE,r04,r9C,ro1,r0Z,r0,rbf],[3,wb,w09,0x3725063f158ded1dc7b92c00,wp,wb,0x31be0434e362ab94d81e000,w2d,wf,ww,wg,wa,wp,w8,w6,w2e,wd,w7]⟩,⟨[r4e,r2z,rq,r3,rN,r2,r1,rf,r5,rb,rg,rvE,r04,r9C,ro1,r0Z,rbf],[1,wb,w2f,w2a,wr,0x16b1b3356b1c430d4f2f7000,wq,wP,w9,w4,0x3f5b9719d22e66115c58000,w1,wq,w3,w0,wh,w2]⟩,⟨[r4e,rlx,r5,rd,rly,r7j,r1,ra,rr,rU,r04,ry,rI,r0u,r1P,r2F,r0,r2],[3,wz,wf,wb,w0o,wU,wp,wb,w0a,w2d,wp,wg,w6,wa,w7,w8,wd,w0p]⟩,⟨[r4e,rbQ,r04,r5,rU,rhF,rf,r1,ra,rd,ry,rI,r0u,r1P,r2F,r7,r0,r7j],[1,0x1fbefd2405614ed50762cc00,wq,w9,wx,0x3ab5d0ce6d9dca2b3dd17000,0x2fe00038581443da7feeac00,wq,w0q,w0q,we,w0,w1,w2,w3,0x65cda78d288d3a86eccbf400,w4,-0x4bb315d785f02853b7062ae]⟩,⟨[r4e,r3,rbQ,r7j,r5,r2,r1,rr,rU,r04,ry,rI,r0u,r1P,r2F,rjq,r0],[1,w0S,wh,0xa7c97a5efeeb863a6eedd2,w9,w2g,wq,wt,wx,wq,we,w0,w1,w2,w3,wb,w4]⟩,⟨[r4e,rN,r5,rg,rly,r7j,r1,ra,rr,rd,r04,rlx,rI,r0u,r1P,r2F,r2,rb],[3,wj,wf,w0T,w0o,wU,wp,wb,w0a,wb,wp,wz,w6,wa,w7,w8,w0p,wd]⟩,⟨[r4e,rN,rbQ,r7j,rg,rb,r2,r1,ra,rr,r04,r3,rI,r0u,r1P,r2F,rd,r5],[3,wj,w08,wU,w0T,wd,w0p,wp,wb,w0a,wp,w0o,w6,wa,w7,w8,wb,wf]⟩,⟨[r4e,r2,rl9,rd,ra,r1,r3,ri,r0I,r04,ry,rI,rF,r1F,r35,r5,r0,r4W],[3,w0p,w08,wb,wb,wp,w0o,w0a,w2e,wp,0x153a8bf6a6a7c059107ea500,w6,wa,w7,w8,wf,wd,wU]⟩,⟨[r4e,rf,rae,r5,rg,r04,r1,ra,r3,rN,rb,rI,rF,r1F,r35,rd,r2,r4W],[3,w0a,w08,wf,w0T,wp,wp,wb,wP,wj,wd,w6,wa,w7,w8,wb,0x698fbefd85a8d799ea563400,wU]⟩]
theorem Q1:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r4e,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rI,r0u,rdJ,rcZ,r0,r0i],[1,0xb935b6150d4a58cdf50980,wV,wV,wW,wN,w5,wW,w2h,wV,w9,we,wX,w0,w1,w2,w3,wr,w0U]⟩,⟨[r4e,r1q,r0q,rf,r7u,r1,ri,r04,r2,rp,rb,rI,r0u,rhE,r2r,r0d,r0,r6p],[1,w0r,w9,w0V,w0W,wq,w0X,wq,w0Y,w9,we,w0,w1,w2,w3,w0Z,wr,0x19cff6454698642e40899ed]⟩,⟨[r4e,r1q,r0q,rf,ri,r7u,r1,rb,r04,rp,r2,rI,r0u,r3D,r2r,r0d,r0,rfc],[1,w0r,w9,w0V,w0X,w0W,wq,we,wq,w9,w0Y,w0,w1,w2,w3,w0Z,wr,w2i]⟩,⟨[r4e,r1q,r0q,rf,ri,r7u,r1,rp,r04,r2,rb,rI,r0u,raO,r2r,r0d,r0,r5i],[1,w0r,w9,w0V,w0X,w0W,wq,w9,wq,w0Y,we,w0,w1,w2,w3,w0Z,wr,w2i]⟩,⟨[r4e,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rht,r1G,rlr,r2F,r9F,r3,r0,r0i],[3,wb,w09,w2j,w10,wc,wb,wT,wf,wu,wg,0x10bd4e834e51d2b6e0bf6085,wa,w7,w8,w6,wb,wj,w11]⟩,⟨[r4e,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rls,rhu,r0i,r35,rlA,r3,r0,rcw],[3,wb,w09,w2j,w10,wc,wb,wT,wf,wu,wg,w7,0x11eb20a4733e6c139be71a46,w11,w8,wa,wb,wj,w6]⟩,⟨[r4e,rq,rf,rd,rAJ,r1,ra,rd3,ro2,r5,ri,rb,r04,rT,rcw,r35,r7,r0,rbf],[1,-0x30d46e3decb62aa6a1024b8,w12,w2k,w1,wq,w2k,w2l,0xb175518658bd3ebb2bd3e00,w9,wh,we,wq,w2l,w0,w3,w2g,wr,w2]⟩,⟨[r4e,rvF,rq,r3,rr,rcs,r1,r2,r5,r4,r9,r0i,rT,rlA,r35,r9F,r0,rbf],[1,wb,w2f,w12,wt,0x479f665b3a2d4d079629c99,w5,0x690b02118694e07d6a39000,w9,wl,wi,w2b,wi,w1,w3,w0,w4,w2]⟩,⟨[r4e,rd,rq,r9,rcs,r1,ra,r2,rf,r5,ri,r4,r0i,rT,rlA,r35,r9F,r0,rbf],[3,wb,w09,0x2f6f8a7d564af2f24532b00,0x1064dbd8f04d2da0907b00cb,wc,wb,0x2c5d5461962f4faecaf4f800,wz,wf,w0e,0xa4df27dae77a75fea8bbc00,w11,w10,wa,w8,w6,wd,w7]⟩,⟨[r4e,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0i,rm,r5,rh,r0u,rvm,r2r,r0,r3j],[3,0x31257ddb3354232d9be92000,0x5d631c6ffbe81e68c295d200,wg,wh,wz,w2m,wc,w2m,w0q,0x29baaa836336d983597beb63,-0x1fbefd2405614ed50762cc00,wf,w6,wa,w7,w8,wj,0xdf749f06668a8a6385a85f6]⟩,⟨[r4e,rbQ,r0q,r7j,ri,r0w,r2,r0M,r04,rm,ry,rI,r0u,r1P,r2F,r28,r0,rf],[1,w0n,w9,-0x196cbe16b4a9d3bef2967ae,wx,-0x1d0630758f1dc96532bc7600,0x33243c36b28e37434b1d7000,0xdbff466ee251eaec3651d21,w5,w0r,we,w0,w1,w2,w3,0xa1efafaf888ecc889877600,w4,0x2e307e4afbe2cca86fc8f600]⟩,⟨[r4e,r0i,ri,r7,rhF,rd,r1,ra,r8p,r3w,rm,ry,rI,r0u,r1P,r2F,r5,r0,r7j],[1,0x8888d2505814c29f5a55921,wx,0x5300a0793a982fb7654f800,0x2f0fcb82186ea354f83d000,w2n,w5,w2n,w12,0x7e4d3ddf4029c1b6e5ef400,-0x7e4d3ddf4029c1b6e5ef400,we,w0,w1,w2,w3,w9,w4,0x13b58f40bf8aa292ad09352]⟩,⟨[r4e,r1C,r2,rjq,rm,rf,r04,r1,rvG,r63,ri,rI,r0u,r1P,r2F,rb,r9,r7j],[1,w9,0x22cc838dc1ffd49ef9a9da00,0x1ae321a82f8726718d0bf600,wn,w2o,0xb1097be4077e1e1dc424edf,0x3719d6f848ff637f1eecedf,wC,0x846b88be62e6152631cc000,0xe394480a3b8fa1afdf70000,w0,w1,w2,w3,w4,wE,0x2159869223a67b6165e95d2]⟩,⟨[r4e,ra,rm,rd,r3,r2,r1,rf,r5,r0i,rp,rb,rg,rh,r1G,r0E,r0R,r0,raJ],[1,wW,w2p,wW,w2h,wN,w5,wV,w9,w0U,wV,we,wX,w0,w1,w2,w3,wr,w2q]⟩,⟨[r4e,rf,ra,rp,rd,rm,r1,rX,r5,r0i,rhw,r7,ry,rI,rF,r1F,r35,r0,r4W],[3,0xb86ead89199c4ae34b4c800,w2r,wx,w2r,-0x2c085c9ad23657a06e5d1400,wc,0x1cf0a447999570d8ba51d400,wf,0x424d6970fce0eb1a27707b63,0x24dc1e64667f1a6234eed800,0xc4626bef2cc30f975e39000,wg,w6,wa,w7,w8,wd,0x7d29a34fffe244084dd61f6]⟩,⟨[r4e,rf,rm,rae,r5,r3G,r04,r0M,ry,r2,r3,rI,rF,r1F,r35,rU,r0,r4W],[1,wt,wb,w0R,w9,wb,w5,0x49ac808730ed0afaa341d21,we,0x3105c80e65b8ceb9f7a0da00,wb,w0,w1,w2,w3,wx,w4,-0xd3b2d98bb36c1157baa7ae]⟩,⟨[r4e,ry,rm,rU,rd,rf,r1,ra,r0i,r5,r2,r9s,rI,rF,r1F,r35,r3,r0,r4W],[1,we,w2p,wx,wW,0xe9c75d8a768da87f022c800,w5,wW,w0U,w9,0x12240b82693df394b5f42800,wV,w0,w1,w2,w3,0x1848d3bab4a1a7d88691800,w4,w2q]⟩,⟨[r4e,r0q,rj,rm,rd,re,r1,ra,r8S,r0i,rU,ry,rI,rF,r1F,r35,r7,r0,r4W],[1,w9,0x3c5b3aca6081ace1e1946800,-0x260d58ad61b484a907347400,w2s,0x52b3d0f41dd822dae32fc00,w5,w2s,0x266ee53151801d3e52ebd400,0x44d996c3e0e51d4527505921,wx,we,w0,w1,w2,w3,0x327603876fae59eb54039000,w4,0xce8aa58d94c3ea4ee111d52]⟩,⟨[r4e,ra,rm,r5,r3w,rf,r1,rd,rla,r0i,r7,ry,rI,rF,r1F,r35,ri,r0,r4W],[1,w0s,w2t,w9,0xead74339b67728acf745c00,w2u,w5,w0s,w2v,w2w,0xe2732772159ff82f4a8b000,we,w0,w1,w2,w3,wx,w4,w2x]⟩,⟨[r4e,rf,ra,rb,rd,rm,r1,rX,r5,r0i,rN,rg,rhw,rI,rF,r1F,r35,rp,r4W],[1,w2u,w0s,w4,w0s,w2t,w5,0xdbcee5784208b461011cc00,w9,w2w,wr,0x6c74b05e2f79c2f53ed3000,w2v,w0,w1,w2,w3,0xf085dc1746e744bf629000,w2x]⟩,⟨[r4e,r1C,rp,r3,rH,rE,r0M,rf,r04,rm,rb,r2,rh,r0u,r3D,r6m,r0I,r4r],[1,w9,wY,w13,wY,w14,wy,w15,w5,w16,w4,w17,w0,w1,w2,w3,wE,w05]⟩,⟨[r4e,r13,r2,r1Q,r3,rm,r0M,r04,rcw,r4,r9,r7,r0u,r3D,r6m,rH,r0,r4r],[3,w07,w18,w19,w1a,w1b,w0t,wc,w6,ww,wB,w1c,wa,w7,w8,w0u,wd,ws]⟩,⟨[r4e,ro1,r2,r1Q,r3,rm,r0M,r04,r7,r4,r9,r13,r0u,r3D,r6m,rH,r0,r4r],[3,w6,w18,w19,w1a,w1b,w0t,wc,w1c,ww,wB,w07,wa,w7,w8,w0u,wd,ws]⟩,⟨[r4e,r29,r04,rX,rE,r0M,r2,rcw,rr,r4,r9,r40,r0u,r3D,r6m,rm,r0,r4r],[9,w2y,w2z,w2A,w2B,w2C,w2D,w2E,w2F,w2G,w2H,w2I,w2J,w0v,w2K,w2L,w2M,w2N]⟩,⟨[r4e,ro1,r04,rX,rE,r0M,r2,r40,rr,r4,r9,r29,r0u,r3D,r6m,rm,r0,r4r],[9,w2E,w2z,w2A,w2B,w2C,w2D,w2I,w2F,w2G,w2H,w2y,w2J,w0v,w2K,w2L,w2M,w2N]⟩,⟨[r4e,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,r0u,r3D,r6m,rf,r0,r4r],[1,w9,wZ,w00,w01,w02,wy,wC,w5,wl,wi,w0,w1,w2,w3,wt,w4,w05]⟩,⟨[r4e,r0K,r3,r04,r0L,rm,r0M,r2,rE,r4,r9,rh,r0u,r3D,r6m,rf,r0,r4r],[1,w9,w00,w5,wC,w01,wy,wZ,w02,wl,wi,w0,w1,w2,w3,wt,w4,w05]⟩,⟨[r4e,r1C,rp,r3,rH,rf,r0M,rE,r04,rm,rb,r2,rI,r0u,raP,r2r,r0I,r5i],[1,w9,wY,w13,wY,w15,wy,w14,w5,w16,w4,w17,w0,w1,w2,w3,wE,w03]⟩,⟨[r4e,r13,rr,rg7,rm,rf,r4O,r0M,r04,r4,r9,rI,r0u,raP,r2r,rct,r0,r5i],[1,wk,0x178d7daba67253ce2cfe8900,0x251a694a0d239dd65ff85f00,w2O,wo,0x5d296855bdba78edc327b00,w2P,w5,wl,wi,w0,w1,w2,w3,0x18e43e2767525575490a1a00,w4,w0w]⟩,⟨[r4e,r13,r3,r04,r2,r0M,rf,rm,raK,r4,r9,rI,r0u,raP,r2r,r3G,r0,r5i],[1,wk,w1d,w5,0x2905413bba054a7ac195fa00,w2Q,wt,w1d,w0n,wl,wi,w0,w1,w2,w3,wR,w4,w0w]⟩,⟨[r4e,rgT,r1Q,rr,r04,raK,rAK,r0M,rf,rm,r4,r9,rI,r0u,raP,r2r,r0,r5i],[31,w0q,0x19f1ae6e95135016506691300,0x266be9c18fbbcd0ffa1ed9200,0x1c1c4708adbf32b1ff7f29a02,0x12c5baa465923dc0efd6ba100,0x1f47d2c4b147f64783c5e400,0x40c41f90081cad0cee6a200ff,0x1814022d30b9a86538ff2ae00,0x2769218a2f7e2332f714da700,0xe9efa909edbdf91766ae6000,0x9e1793682aa49f1f6665db00,0xfc0c6e19e67854f7607b1f7,0x391f635cb8554913d6d3282,0x401448be3f67f28d025c8b,0x139128f746204d696c67b6cd,0x12750636af15aebf83823a000,0xf119da11916747e40a7ee212]⟩,⟨[r4e,r1Q,rm,rr,r3,r1,r9s,r2,r5i,r4,r9,rI,r0u,raP,r2r,r04,r0,rAL],[3,w0R,-0x4452074fd203848e73f3400,0x60c61279f031be20d3474000,w0S,0x1e4d90aea1cc34b883c8149d,w0S,w0d,0x27b188ca31a4434072ff70a,ww,wB,w6,wa,w7,w8,0xd390edaad4b5394e6cb449d,wd,wf]⟩]
theorem Q2:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r4e,rgU,rr,r1Q,rm,r04,r0M,r2,r8S,r4,r9,rI,r0u,raP,r2r,raK,r0,r5i],[1,wk,w2R,0xd541e6b3abe842c17f50900,w2O,w5,w2P,w2S,0x3b20abe80eee6c84698ce00,wl,wi,w0,w1,w2,w3,0xc362b22a5d1486116ee4500,w4,w0w]⟩,⟨[r4e,r13,r2,r04,r0w,r0M,rf,rm,raK,ri,r4,rI,r0u,raP,r2r,r28,r0,r5i],[1,wk,0x36922cda20b69482f48fd000,w5,-0x17bffd630e9ae0af62df6000,w2Q,0x2dcef1c70c17341324119600,w1d,w0n,wh,we,w0,w1,w2,w3,wR,w4,w0w]⟩,⟨[r4e,r29,rm,r8S,r0i,r1,rAM,r40,rr,r4,r9,rI,r0u,raP,r2r,r2,r0,rAN],[1,wk,-0x47bd6099afba5e7c026ea00,wQ,0x1b6917c53735fc299354521,w5,w0u,0x11df34894ed3bcb0106c400,w2R,wl,wi,w0,w1,w2,w3,w2S,w4,0x35fa424183b3d34b9279ad2]⟩,⟨[r4e,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rI,r0u,raP,r2r,rf,r0,r5i],[1,w9,wZ,w00,w01,w02,wy,wC,w5,wl,wi,w0,w1,w2,w3,wt,w4,w03]⟩,⟨[r4e,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r0u,raP,r2r,rf,r0,r5i],[1,w9,wZ,w5,wC,w00,wy,w01,w02,wl,wi,w0,w1,w2,w3,wt,w4,w03]⟩,⟨[r4e,r1C,rp,r3,rH,rf,r0M,r04,rm,rE,rb,r2,rI,r0u,raO,r2r,r0I,r7a],[1,w9,wY,w13,wY,w15,wy,w5,w16,w14,w4,w17,w0,w1,w2,w3,wE,w03]⟩,⟨[r4e,r13,rm,r7,r1Q,r3,r0M,r04,r2,rH,r4,r9,rI,r0u,raO,r2r,r0,r7a],[3,w07,w1b,w1c,w19,w1a,w0t,wc,w18,w0u,ww,wB,w6,wa,w7,w8,wd,w2T]⟩,⟨[r4e,r29,rf,r04,r5u,r2,r0M,rH,r9,ri,r4,rI,r0u,raO,r2r,rm,r0,r7a],[3,w07,0x2a362a344bfeabdd07cf8c00,wc,0x85807f1c3cec7e52e933600,0x2190544d62b6dfd3501b5800,w0t,0x10144e5387d3c8dcff495400,0xe7607702c7e79d370f07d00,0x1ad266d9ebfd04eadcfa400,0x15cd01460591720437290e00,w6,wa,w7,w8,-0x5b73bbb0cedf0bf6fbea000,wd,w2T]⟩,⟨[r4e,r0K,rE,r3,rm,r0L,r0M,r2,r04,r4,r9,rI,r0u,raO,r2r,rf,r0,r7a],[1,w9,w02,w00,w01,wC,wy,wZ,w5,wl,wi,w0,w1,w2,w3,wt,w4,w03]⟩,⟨[r4e,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r0u,raO,r2r,rf,r0,r7a],[1,w9,wZ,w5,wC,w00,wy,w01,w02,wl,wi,w0,w1,w2,w3,wt,w4,w03]⟩,⟨[r4e,rp,rm,r3,r0f,rH,rX,ra,r2,rd,r5,rb,rf,rI,r0u,r0E,r0R,r0,r5b],[3,wh,w1e,w1f,-0x2b869f894f17884d6a93593a,w1g,w1h,w04,w1i,w04,wf,wg,w1j,w6,wa,w7,w8,wj,-0x2b88be475d02f5cdff728f7d]⟩,⟨[r4e,rp,r1Y,r3,rH,rX,rm,ra,r2,rd,r5,rb,rf,rI,r0u,r0E,r0R,r0,r82],[3,wh,w5,w1f,w1g,w1h,w1e,w04,w1i,w04,wf,wg,w1j,w6,wa,w7,w8,wj,-0x1d06891997fb1db4314171bf]⟩,⟨[r4e,rp,rm,r3,rH,rd1,rX,ra,r2,rd,r5,rb,rf,rI,r0u,r0E,r0R,r0,rd2],[3,wh,w1e,w1f,w1g,wc,w1h,w04,w1i,w04,wf,wg,w1j,w6,wa,w7,w8,wj,0x21ebe0deb6d8094df3643]⟩]
theorem Q4:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r4e,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rhy,r1G,rlr,r2F,r8N,r0,r0i],[3,w0x,w0y,wD,wX,w1k,wc,wD,w0z,w0A,wf,wh,wg,0x3f46765bbd6137feea0f185,wa,w7,w8,w6,wj,w1l]⟩,⟨[r4e,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rls,rhz,r0i,r35,rlB,r0,rcw],[3,w0x,w0y,wD,wX,w1k,wc,wD,w0z,w0A,wf,wh,wg,w7,0x5223986e0c2acdca9c8ab46,w1l,w8,wa,wj,w6]⟩,⟨[r4e,rq,r3,rd,rX,rlf,r1,ra,rf,r2,r5,rp,rb,r0i,r10,rlB,r35,r8N,r0,rbf],[3,w0x,w0y,wD,wX,0x39bf4bb5dd16e699e5c91cb,wc,wD,w0z,w0A,wf,wh,wg,w1l,w1k,wa,w8,w6,wj,w7]⟩,⟨[r4e,r1C,rq,rr,rb,rf,rlf,r1,rp,r2,r9,r04,r1I,rlB,r35,r8N,rvF,r0d,rbf],[1,w9,0xa3e203837e399c2d40f3748,0xc5185ecf4beff3083622000,w4,w2o,0xaa793e55aedefb8438dc99,0xc694982ba874207723ca2df,wn,0x20386c17d5fe29a1b417d000,wE,0x218ebab0a8096125bf47adf,w0Q,w1,w3,w0,0x1ccae03bde81215c07a0d600,0x3b5039b09ca8092b1ba000,w2]⟩,⟨[r4e,rq,rx,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r8,r04,r9C,rlB,r8N,r0,rbf],[1,0x336c2bfa543cd826365e814,0x60804b0716c306cfbf17b24,w2U,0x2b833ed24120881c123a52c,0x9f927ca051f6831e902867,0xc3dae7be513a025db99d217,w2U,0x162907c4c41f2572747d5b24,0x1e808e685860d1b6b81f7d88,w9,0x27e49f28147da0c7a40a19c,we,0x115264b8bed6cc440093c74,0x24486b1dff437f3f2974ba7,w3,w1,w0,wr,w2]⟩,⟨[r4e,rd,rq,r2,rT,rf,ra,r04,r5,ri,rb,rfd,r0Z,rlA,rvo,r9F,r1I,r1n,r0,r4d],[3,wb,w09,0x376a95911d2d5ba7494a671c,0x5a83b42a435f284fd0edea7,wz,wb,wc,wf,0x290c19f3ef74da64a5f69c8,wg,w8,0xb0d412f86fe0bf87e556f1c,wa,w7,w6,w0v,0xe0439d75c62bb27a2a89a1c,wj,0x2caea6f225d67a8e23fb822d]⟩]
theorem Q7:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r4e,rq,r3,rd,rX,r10,r2,ra,rf,r04,r5,rp,rb,rlb,r1G,rjj,rlB,r8N,r6b,r0,r4d],[3,w0x,w0y,wD,wX,0x56811a8836a96de1b6f7443,w0A,wD,w0z,wc,wf,wh,wg,w8,0x40299a20cb5ba6e19f6a64,w7,0x1849103d39496f6ea4f556,w6,w0v,wj,0x4198b14e9dc653be85b2049d]⟩,⟨[r4e,r04,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rqq,r5,rlA,rbT,rvH,rg8,r0g,r0,r4d],[3,wc,0x1042a227943c66da3e428bf8,0x5ba925536ba780b0084ed8,0xb49a0d388b281bd7eab1030,0x55f2ca60c2706192ba4268c,w2V,w2V,0xe2e113bf11ba6eb7c46ba40,0x2234f80106fd3824ed5ce5c0,0x2c8264e0702663b11863f9e0,wg,w7,wf,0x490e9c980eec6bd16ab81b,w6,0xf640dc5f5b8aa7ed9a79f,w8,wh,wj,0x422b598a567292f2d28c1c5d]⟩,⟨[r4e,r04,rq,rT,r0b,r1D,rd,ra,rx,rf,r2,rb,rfd,r5,rbT,r1n,rjj,rvH,r0g,r0,r4d],[7,0x658f74406336e8b4a357d032,0x147c2e81b60e29197ac105b8,0x8d63388724022f5cddc420a,0xba4b8a59155e1a1000d8df0,0x48869fcc2161cc6880b7a8a,w2W,w2W,0x1ec7624c61dc0d5005699838,0x8fae77daa4c0c076513cb838,0xb50b37005828c1d44f31e930,0x112046f2fa819871ce83fd00,0x46b19c43920117ae6ee2105,0x2aad79b8e912c151203a000,0x38ea08586dd91b71aa6e61f,0x2ade5f0f681f1d17757bccc,0xe783175481fbae608ca93,0xce60e2db602bdebb4a34b2,0x1221a7f30858731a202dea28,0x318ec73df1abb59cf3d6a300,0x7a63d8280b4ce665c978c491]⟩]
theorem Qc:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psizx279a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psizx279a0n0R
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
theorem G256Psi73psizx279a0n0R:JRulesB72 .z .psi 256 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ 195345254403480723395689363 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.he.1
  have u2:=h.q.hv.2
  have u4:=h.q.hr
  have u7:=h.limit
  have u8:=h.q.hi
  have v0:=h.q.hv.1
  have v4:=hz.hw
  have v7:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v2 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,b9,c5⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a9,n,b2,b7⟩|⟨a9,n,b2,b7,d2⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q6 0 l erz ezr s u8 v7 j un m b9 c5 b7 t;exact p16 Q6 1 l erz ezr s u8 v7 v2 un m b9 c5 b7 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q6 2 l erz ezr s u8 v7 j un m b9 c5 d2 t;exact p16 Q6 3 l erz ezr s u8 v7 v2 un j m b9 c5 d2
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a9,n⟩|⟨a9,n,b2⟩
   ·rcases h.zeros60 with ⟨j,b1⟩|⟨j,b1⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩
    ·exact p17 Q0 0 b1 v4 v0 az u4 s erz u2 v2 ezr x y m n j l
    ·exact p17 Q0 1 rb u7 ez ezr u2 s b1 j ut x y m n u8 t l
    ·rcases h.zero67plus with a3|a3|a3|a3|⟨a3,b5⟩|a3|a3|a3;exact vd1 Q5 0 a3 j;exact vd3 Q3 0 b1 a3;exact p17 Q0 2 a8 ezr u1 erz s v4 b3 j un x y m n a3 t l;exact p17 Q0 3 a3 erz u2 s v4 u4 u1 j ut x y m n u7 t l;exact p17 Q0 4 a3 erz u2 s un u7 b5 ezr j x y m n u1 t l;exact p17 Q0 5 a3 ut v0 ezr b3 s erz u1 j x y m n u2 t l;exact p17 Q0 6 a3 u2 erz un s u1 v0 ezr j x y m n u7 t l;exact p17 Q0 7 a3 u2 u7 erz s u1 v0 un j x y m n ezr t l
    ·rcases h.vCases with a3|⟨a3,b5,c6,c7,c8,c9⟩
     ·rcases h.zero66 with a6|a6|a6|a6;exact vd1 Q5 0 a6 j;exact vd3 Q3 0 b1 a6;rcases h.alignedZero73 j b1 with ⟨d,alignedPay⟩|⟨⟨d,b4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q0 8 a8 u4 u1 erz s ezr d j v0 x y m n o t l;exact p17 Q0 9 o erz u1 u4 s u7 v0 j ut x y m n u2 t l;rcases alignedPay with o|⟨o,c3⟩;exact p17 Q0 10 a8 b4 u1 u4 s ezr erz j un x y m n o t l;exact p17 Q0 11 u7 c3 erz s ezr u2 u1 j ut x y m n u4 t l;exact p17 Q0 12 a8 d u1 s ezr u4 erz j un x y m n u2 t l;rcases alignedPay with o|o;exact p17 Q0 13 d u4 u1 erz s ezr a8 j un x y m n o t l;exact p17 Q0 14 o erz u1 u2 s ezr u7 j ut x y m n u4 t l;rcases alignedPay with o|o;exact p17 Q0 15 d u4 a8 u1 s ezr erz j un x y m n o t l;exact p17 Q0 16 o erz u7 u1 s ezr u2 j ut x y m n u4 t l;exact p17 Q0 17 a8 a6 erz re s a3 h.q.he.2 j ut x y m n u8 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a3
      exact p17 Q0 18 a8 vr ez erz s u8 u2 j ut x y m n b5 t l
    ·exact p17 Q0 19 a8 ut ez ezr b3 s erz u1 j x y m n v0 t l
    ·rcases h.vCases with a3|⟨a3,b5,c6,c7,c8,c9⟩
     ·rcases h.noGPay with a6|⟨a6,b8⟩|a6;exact vd8 Q9 0 h.so v4 u1 a6 u2 h.b0 az v0 l;exact vd1 Q5 0 a6 j;rcases h.alignedZero73 j b1 with ⟨d,alignedPay⟩|⟨⟨d,b4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q0 20 a8 j u1 ezr s v4 d erz u4 x y m n o t l;exact p17 Q0 21 u7 o u4 v0 s u1 u2 j ut x y m n erz t l;rcases alignedPay with o|⟨o,c3⟩;exact p17 Q0 22 b4 erz d u1 s u4 ezr j un x y m n o t l;exact p17 Q0 23 c3 erz u4 u1 s u7 ezr j v0 x y m n u2 t l;exact p17 Q0 24 a8 d u1 u2 s erz u4 a3 j ut x y m n t l;rcases alignedPay with o|o;exact p17 Q0 25 d u4 u1 erz s ezr a8 j un x y m n o t l;exact p17 Q0 26 o u2 re u4 s erz u7 a3 j ut x y m n t l;rcases alignedPay with o|o;exact p17 Q0 27 d u4 u1 ezr s a8 erz j un x y m n o t l;exact p17 Q0 28 o u2 u7 u1 s erz u4 a3 j ut x y m n t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a3
      rcases h.noGPay with a6|⟨a6,b8⟩|a6;exact vd7 Qb 0 vw u1 vr u2 b3 a3 a6 l;exact vd1 Q5 0 a6 j;rcases h.zero67 with d|d|d|⟨d,b4⟩|d|d|d;exact vd1 Q5 0 d j;exact vd3 Q3 1 d b1;exact p17 Q0 29 a8 u8 a3 ezr s vr d un j x y m n b5 t l;exact p17 Q0 30 a8 b4 vr ez s u8 u1 uv j x y m n b5 t l;exact p17 Q0 31 a8 d ez vr s u8 u2 uv j x y m n b5 t l;exact p17 Q1 0 d vr ez u2 s u8 a8 uv j x y m n b5 t l;exact p17 Q1 1 d vr ez u8 s a8 u2 uv j x y m n b5 t l
    ·rcases h.vCases with a3|⟨a3,b5,c6,c7,c8,c9⟩
     ·rcases h.noGPay with a6|⟨a6,b8⟩|a6;exact vd8 Q9 0 h.so v4 u1 a6 u2 h.b0 az v0 l;exact vd1 Q5 0 a6 j;rcases h.alignedZero73 j b1 with ⟨d,alignedPay⟩|⟨⟨d,b4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q1 2 a8 j u1 ezr s erz d u4 v4 x y m n o t l;exact p17 Q1 3 u7 o ez v0 s u1 u4 j ut x y m n erz t l;rcases alignedPay with o|⟨o,c3⟩;exact p17 Q1 4 a8 b4 u1 u4 s ezr erz j un x y m n o t l;exact p17 Q1 5 c3 u1 u4 u7 s ezr erz j v0 x y m n u2 t l;exact p17 Q1 6 a8 d a3 u2 s erz u4 j ut x y m n u1 t l;rcases alignedPay with o|o;exact p17 Q1 7 d erz u1 u4 s ezr a8 j un x y m n o t l;exact p17 Q1 8 o u4 a3 u2 s erz u7 j ut x y m n re t l;rcases alignedPay with o|o;exact p17 Q1 9 d ezr u1 u4 s a8 erz j un x y m n o t l;exact p17 Q1 10 o erz u1 u2 s u7 u4 j ut x y m n a3 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a3
      exact p17 Q1 11 a8 rb ez vr u2 s u8 ut j x y m n b5 t l
   ·exact p16 Q6 4 v4 ez ezr s uv u2 erz v2 rb x y m b2 t l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a9,n⟩
   ·rcases h.zeros60 with ⟨j,b1⟩|⟨j,b1⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩|⟨j,b1,b3,a8⟩;exact p17 Q1 12 b1 v4 v0 az u4 s erz u2 v2 ezr x y m n j l;exact p17 Q1 13 rb u7 ez ezr u2 s b1 j ut x y m n u8 t l;exact p17 Q1 14 a8 erz u1 u2 s v4 u4 j ut x y m n u7 t l;exact p17 Q1 15 a8 ezr ez erz s u8 j un u1 x y m n u7 t l;exact p17 Q1 16 a8 ut ez ezr b3 s erz u1 j x y m n v0 t l;exact p17 Q1 17 a8 rb ez ezr j s u7 uv u1 x y m n u8 t l;exact p17 Q1 18 a8 rb ez ezr u2 s u7 un j x y m n u8 t l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a9,n⟩
   ·exact p16 Q6 5 rb v4 ezr s uv u2 erz v2 x y m n ez t l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a9,n,b2⟩|⟨a9,n,b2⟩|⟨a9,n⟩;exact p16 Q6 6 ez kwz s u8 kz v7 uv v2 x n m b2 uk t l;exact p16 Q6 7 ez kwz s u8 kz v7 uv v2 x y m b2 uk t l;exact p16 Q6 8 ez kwz s u8 kz v7 uv v2 x y m n uk t a9
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hL
  have u3:=h.pay.pos
  have u4:=h.q.he.1
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,b9⟩|⟨m,s,b9⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with a0|a0;exact p17 Q1 19 y a0 ie h.q.he.2 o uk u3 x u0 d s l uv t hg;exact p18 Q2 0 m a0 ie h.so y o h.b0 u4 av u3 x un u0 d s l t hg;exact p17 Q1 20 h.so m y her o h.b0 ie u3 uv x u0 d s n u4 t cm;exact vd3 Q3 2 m j;exact vd3 Q3 3 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 4 m j;exact p17 Q1 21 h.so m y her o h.b0 ie u3 uv x u0 d s n u4 t cm;exact vd3 Q3 5 m j;exact vd3 Q3 6 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 7 j m;exact vd3 Q3 8 l m;exact p17 Q1 22 u3 h.so ie her o h.b0 u4 cm y x l d b9 n um t ef;exact p18 Q2 1 hw u5 ie her o uv cm y av x u0 d b9 l um t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 9 j m;exact vd3 Q3 10 l m;exact vd3 Q3 11 j m;exact p18 Q2 2 hw u5 ie uv her o x cm av y u0 d b9 l um t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q3 12 j m;exact vd3 Q3 13 l m;exact vd3 Q3 14 j m;exact p18 Q2 3 hw u5 ie uv her o av cm y x u0 d s l um t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have d:=h.q.hc
  have u0:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0∨(2*256≤L∧L<4*256)∨6*256≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨l,a1⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 Q7 0 hk u0 h.so h.q.ha j d h.b0 ie s x av n l hX wax1 a1 lmu m hg
    ·rcases nearDiv53 nuq with o|⟨o,b5⟩
     ·have a6:=j
      exact p18 Q2 4 h.so hk s j d h.b0 ie x uv n l hX wax1 a1 lmu u0 m hg
     ·have a6:=j
      exact vd2 Q8 0 b5 l hg
   ·obtain ⟨l,a1,b2,b7⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 Q7 1 hk u0 h.so h.q.ha j d h.b0 ie s x av n wax3 l hg b7 xmu m wax1
    ·rcases nearDiv53 nuq with o|⟨o,b5⟩
     ·have a6:=j
      exact p18 Q2 5 h.so hk s j d h.b0 ie x uv n wax3 l hg b7 xmu u0 m wax1
     ·have a6:=j
      exact vd2 Q8 1 b5 l hg
   ·obtain ⟨l,a1,b2,b7⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 Q7 2 hk u0 h.so h.q.ha l d h.b0 ie s x av n hg j xmu b7 lmu m wax3
    ·rcases nearDiv53 nuq with o|⟨o,b5⟩
     ·have a6:=j
      have a4:=j
      rcases step53 k (42) with a7|a7
      ·exact p18 Q2 6 hk ie h.so wax2 d h.b0 o a7 x uv n cm j wax1 b7 h.q.hv.1 m wax3
      ·rcases h.vCases with b6|⟨b6,e0,e1,e2,d4,e3⟩
       ·rcases h.fix with d3|⟨d3,e4,d5⟩;exact p18 Q2 7 a7 hk u0 b6 wax0 d s x d3 ut hg j xmu b7 lmu m wax3;exact p19 Q7 3 d5 hk b6 n ie wax0 d av s ut cm j xmu b7 lmu a7 um wax3
       ·have vr:=hv b6
        exact p18 Q2 8 h.so hk ut wax0 d h.b0 s ie x uv d4 hg j xmu b7 lmu m wax3
     ·have a6:=j
      exact vd2 Q8 2 b5 l hg
   ·obtain ⟨l,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p19 Q7 4 hk re h.so uk j d h.b0 ie s x av n h.q.hr cm b2 xmu lmu m wax2
    ·have o:=j
     have a6:=j
     rcases jlz with a4|⟨a4,b4⟩|a4;exact vd1 Q5 1 a4 wax0;exact vd1 Q5 2 b4 wax0;rcases splitGap53 h.modT (by decide) (0) with a7|a7;exact p17 Q1 23 h.so hk s d h.b0 u0 ie x ur a7 wax1 cm b2 a4 rv m wax2;exact p17 Q1 24 h.q.hK hk u0 a7 s d ie x n un wax1 cm b2 a4 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with l|l;rcases nu with j|j;exact p20 Qc 0 hk u0 h.so h.q.ha l s h.b0 ie cm x av n y2 hX y xmu2 lmu2 j m g0x0;exact p20 Qc 1 cm hk j h.q.ha l h.so h.b0 u0 ie s n y x xmu lmu2 xmu2 y2 av m g0x0;rcases nu with j|j;exact p20 Qc 2 cm hk l uk j h.so h.b0 re ie s n y2 x lmu ur y xmu av m g0x0;exact p19 Q7 5 h.so hk s l ie h.b0 cm x uv n y2 rv xmu2 y lmu2 j ur m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have x:=h.q.hi
  have d:=h.q.hX
  have u0:=h.q.hL
  have u3:=h.q.he.1
  have u6:=h.q.hc
  have u7:=h.pay.pos
  have u8:=h.q.hv.1
  have v1:=h.q.ha
  have v4:=high.w2
  have v6:=h.q.hp
  have y1:=h.q.he.2
  have y4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0∨(2*256≤L∧L<4*256)∨6*256≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q9 1 hw l h.b0 y4 u8 h.so v1 wax0 hg
   ·exact vd8 Q9 2 u8 v1 y4 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a9,a1,b2⟩:=mixCell
    exact p18 Q2 9 hw u8 v0 av ie h.so u6 h.b0 v1 hg l u7 wax1 d wax2 b2 s wax0
   ·obtain ⟨a9,a1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (230) with n|n;rcases splitGap53 v6 (by decide) (114) with m|m;exact vd9 Qa 0 m l y1 u8 v1 h.so h.b0 hg y4 wax0;exact vd9 Qa 1 m l h.so v1 n h.b0 wax0 hg u8 ie;rcases h.uCases with m|⟨m,b8,c1,d1,d0⟩;rcases h.vCases with t|⟨t,b4,c2,c0,d6,d7⟩;rcases splitGap53 v6 (by decide) (115) with a7|a7;exact p17 Q1 25 a7 u7 h.so n wax0 u6 h.b0 t m cm j u0 d wax1 a1 s x;rcases step53 k (141) with b6|b6;exact p17 Q1 26 a7 cm u7 m b6 ie u6 h.b0 h.so j u0 d wax1 a1 u8 s wax0;exact p17 Q1 27 u3 a7 wax0 u7 x u6 t m cm j u0 d wax1 a1 b6 s;rcases splitGap53 v6 (by decide) (115) with a7|a7;exact vd6 Qd 0 a7 wax0 y1 c0 b4 hg l;exact p18 Q2 10 a7 h.pay.floor wax0 uv t x g0x0 cm l j u0 d wax1 a1 b4 s ie;rcases step53 k (141) with t|t;rcases step53 e (0) with a7|a7;exact vd9 Qa 2 h.so u8 ie t h.b0 hg c1 l a7 wax0;exact p18 Q2 11 hg uv u8 t h.so u6 h.b0 a7 c1 l j u0 d wax1 a1 u7 s wax0;rcases h.fix with a7|⟨a7,c3,d8⟩;exact vd1 Q5 0 b8 a7;rcases step53 r (232) with b6|b6;exact vd5 Qe 0 c1 b6 l t hg wax0;exact p18 Q2 12 d8 x t l ie cm u6 b6 m uv u0 d wax1 a1 v0 ut wax0;rcases step53 r (230) with n|n;rcases splitGap53 v6 (by decide) (114) with m|m;exact vd9 Qa 3 l y1 v1 h.so h.b0 hg y4 m u8 wax0;exact vd9 Qa 4 m l h.so v1 h.b0 wax0 hg u8 n ie;rcases h.vCases with m|⟨m,b8,c1,d1,d0,d9⟩;rcases splitGap53 v6 (by decide) (115) with t|t;exact p17 Q1 28 j u7 un n wax0 u6 h.b0 m h.so cm t u0 d wax1 a1 x v0;exact p17 Q1 29 j t wax0 un v0 x u6 h.b0 m cm u3 u0 d wax1 a1 h.so u7;exact vd2 Q8 3 j un d0
   ·obtain ⟨a9,a1,b2,b7⟩:=mixCell
    exact p18 Q2 13 h.b0 l h.so u3 x u6 ie u7 hg av v0 un wax1 wax2 wax3 b7 s wax0
   ·obtain ⟨a9,a1,b2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v6 (by decide) (89) with n|n;exact p18 Q2 14 ie h.b0 av h.so l u6 v1 u7 hg n u8 j u0 wax1 wax2 b2 s wax0;rcases h.uCases with m|⟨m,b8,c1,d1,d0⟩;rcases h.highCash64 high with ⟨t,b4⟩|t|⟨t,b4,c2,c0⟩|⟨t,b4,c2,c0⟩;exact vd2 Q8 4 t m j;exact p18 Q2 15 ie l n u7 t cm g0x0 j x u3 u0 wax1 wax2 b2 m s wax0;exact p18 Q2 16 j l m h.so ie u6 h.b0 hg u7 x b4 u0 wax1 wax2 b2 u3 s wax0;exact p18 Q2 17 h.pay.floor y1 l h.so y4 u6 h.b0 c2 hg m j u0 wax1 wax2 b2 u8 s wax0;rcases splitGap53 v6 (by decide) (90) with t|t;exact p18 Q2 18 h.b0 l u7 c1 ie u6 h.so t hg u8 j u0 wax1 wax2 b2 uv s wax0;exact p17 Q1 30 x t h.so h.b0 u6 u3 uv b8 cm j u0 wax1 wax2 b2 u7 s wax0;rcases splitGap53 v6 (by decide) (89) with n|n;exact p18 Q2 19 ie h.b0 v0 h.so l u6 v1 u7 hg j un n u0 wax1 wax2 b2 av wax0;exact p17 Q1 31 ie n u7 un cm u6 h.b0 u3 j v0 u0 wax1 wax2 b2 h.so x wax0
   ·obtain ⟨a9,a1,b2,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,o⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8,c4⟩|⟨j,o,b3,a8,c4⟩;exact p18 Q2 20 o av u3 v4 lm g0x0 ie cm l v0 x wax1 d wax2 b2 j wax0;rcases jlz with n|⟨n,b5⟩|n;exact vd1 Q5 3 n wax1;exact p18 Q2 21 a8 x o u3 l g0x0 cm n j ut u8 d wax2 b2 v4 s wax0;exact p18 Q2 22 n x o u3 l g0x0 cm u8 j ut a8 d wax2 b2 v4 s wax0;rcases h.vCases with n|⟨n,b5,c6,c7,c8,c9⟩;rcases jlz with m|⟨m,b8⟩|m;exact vd1 Q5 3 m wax1;exact p18 Q2 23 a8 cm v1 lm g0x0 x m n j ut o d wax2 b2 l s wax0;exact p18 Q2 24 m cm v1 lm g0x0 x o n j ut a8 d wax2 b2 l s wax0;exact vd6 Qd 1 x b3 v4 y1 n b5;exact p18 Q2 25 a8 x u3 l lm g0x0 o cm j ut wax1 d wax2 b2 ie s wax0;exact p18 Q2 26 a8 u3 cm o l g0x0 x lm j ut wax1 d wax2 b2 ie s wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a9,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,o⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8,c4⟩|⟨j,o,b3,a8,c4⟩;exact p18 Q2 27 o av u3 v4 ie g0x0 lm cm l v0 x u0 d y7 a1 j wax0;rcases splitGap53 v6 (by decide) (85) with n|n;rcases step53 r (170) with m|m;exact vd7 Qb 1 lm y4 o m u8 hg l v1;rcases h.vCases with t|⟨t,b4,c2,c0,d6,d7⟩;exact p18 Q2 28 a8 t m l ie b3 g0x0 cm j ut u0 d y7 a1 n s wax0;exact vd7 Qb 2 y4 l b4 t hg v4 n y1;rcases h.vCases with m|⟨m,b8,c1,d1,d0,d9⟩;rcases h.highCash64 high with ⟨t,b4⟩|t|⟨t,b4,c2,c0⟩|⟨t,b4,c2,c0⟩;exact vd1 Q5 4 j t;exact p18 Q2 29 a8 u3 cm x g0x0 ie l n j ut u0 d y7 a1 t s wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with a7|a7;exact vd2 Q8 5 b4 ay a7;rcases step53 p (2109) with b6|b6;exact p18 Q2 30 c0 o m cm n b6 g0x0 ie l j ut u0 d y7 a1 s wax0;exact p18 Q2 31 o l m u3 u6 b4 x wax0 j ut u0 d y7 a1 cm s b6;exact p18 Q4 0 c0 m o l cm g0x0 x c2 j ut u0 d y7 a1 n s wax0;exact p18 Q4 1 a8 x cm m g0x0 ie l n uv j u0 d y7 a1 b8 s wax0;rcases h.vCases with n|⟨n,b5,c6,c7,c8,c9⟩;rcases step53 k (277) with m|m;exact vd8 Q9 3 lm n g0x0 y1 o m l wax0;exact p18 Q4 2 a8 l b3 hg u6 m o n j ut u0 d y7 a1 x s eq7;exact vd6 Qd 1 x b3 v4 y1 n b5;exact p18 Q4 3 a8 x u3 l lm g0x0 o cm j ut u0 d y7 a1 ie s wax0;exact p18 Q4 4 a8 x cm o u3 g0x0 l lm j ut u0 d y7 a1 ie s wax0
    ·obtain ⟨a9,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,o⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8⟩|⟨j,o,b3,a8,c4⟩|⟨j,o,b3,a8,c4⟩;exact p18 Q4 5 o av u3 v4 ie g0x0 cm l lm v0 x u0 d wax1 a1 j ge8;exact p18 Q4 6 a8 l u8 o u3 g0x0 cm x v4 j ut u0 d wax1 a1 s ge8;exact p18 Q4 7 a8 ie cm high.w5 x g0x0 v4 ut uv j u0 d wax1 a1 l s ge8;exact p18 Q4 8 a8 lm u3 l o g0x0 x cm j ut u0 d wax1 a1 ie s ge8;exact p18 Q4 9 a8 x cm o u3 g0x0 l lm j ut u0 d wax1 a1 ie s ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 10 av l u3 g0x1 v4 v1 h.b0 x h.so u7 v0 ie u0 d y y2 s g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 11 av g0x1 u3 v4 v1 l h.b0 x h.so u7 v0 ie u0 d y y2 s g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 12 av l u3 v4 g0x1 v1 h.b0 x h.so u7 v0 ie u0 d y y2 s g0x0

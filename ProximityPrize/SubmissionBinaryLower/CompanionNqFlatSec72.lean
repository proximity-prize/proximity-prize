import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGD5,jGOa,jGOb,jGOc,jGABG,jGAk,jGABH,jGABI,jGABJ,jGABK,jGae,jGaf,jGJA,jGABL,jGag,jGABQ,jGABU,jGABV,jGABW,jGABX,jGABY,jGABZ,jGABa,jGABb,jGABc,jGABd,jGABe,jGABf,jGOe].getD i jGD5) (fun i=>[(wDc),(wDG),(wEZ),(wBk),(wBj),(wGT),(wB4),(wDk),(wCO),(wAe),(wQQ),(wAL),(wE7),(wBY),(wCV),(wAK),(wBU),(wS),(wA1),((fun t=>jD (t%268435456) (t >>> 28))),(wPj),(wS6),(wCC),(wLc),(wQy),(wO7),(wHR),(wSE),(wTY),(wDQ),(wCK),(wC),(wBt),(wAJ),(wCc),(wAY),(wJV),(wIM),(wAM),(wM),(wAn),(wBQ),(wBH),(wFM),(wEa),(wFE),(wB7),(wAS),(wAv),(wCw),(wBN),(wU),(wBa),(wV),(wCh),(wA2),(wT),(wEI),(wBL),(wb8),(wak),(wYB),(wE)].getD i (wDc)) (wDc) 7 5 6
set_option maxHeartbeats 140000000 in
private theorem uDwe {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc rJ sec:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (k1:0<= s)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (g2:bZF3 a o yy R g zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (a3:bZAC xr yr)
 (f0:bZC4 uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (g0:bZB6 xr rB)
 (c7:bZAB d)
 (d6:bZH i)
 (d0:bZH g)
 (L5:bZH s)
 (p9:bZH R)
 (j9:bZEs d o)
 (I8:bZNP k z rB)
 (m7:bZGZ yy g rC)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (plusbsec72:0<= sec-g₁+rJ)
 (ubZ:bZi P d g g₁)
 (uch:bZFs R T)
 (plusintA:bZBZ a)
 (plusnsec:0<= sec)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (plusrJ0:0<= rJ/\0<= 1-rJ):
 0<=5*k-6*l-6*s+6*a+13*d-1*o-5*z+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebi k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc rJ sec)
   jFB0
  (jP 58 (jP 57 (jP 51 (wDc 0xe74e40c038202051cdfc17f3) (jP 49 (bKA 0x27361e35422a381d1d395616389c0b792e0183b31be3b86025c64fc3f3d012c07f88648c6ffc8f89405fa4bee6f99070883f01df148bec76ec705ff698ccaf0bf85c2843f9dd260618ec470b46fff686904327f1ef77f078a28302e03be2715caad291bc5bc83893b1f3c0341025a70d38980a4a2a75a8099ec4b6c41448237ff0683e720f05384d7e29c58282001ef1709e81e75e562763cc040e28854148ecc0e84cd13c91f4e0ff507933b8afed204fe1f91dc0e8e9cc74721118f3bbb9b13ec3a602d2e4c940187dc247db685d0a05a297379e79f4ae9f309b0f3031f1207ead191918d589d03191918d589902556c64646294ae11d1c863b6eec4b1b8d502a1f0f3509129686cde79b06c36bd6409fc311b9d1d4fd1e083d744678defad44309e5ad4603c0ef84a2f563a64a910231dbb041f7278001350ca91e02f4745b0f85b1caf98aa27ace04fe1b09e3232323232304479dbdde27b2c30154c8362bc3ec24796652e4a9f14fc751bef25f19b53dc7949b609fc480f8d121638f3bdf6cc4fd944602ea31052912c0c03ef091f9318cd425ba5d2670bcf3f17e54c1c79d252e09fc510bc76df189677ba02284147c3c45d5397b13628cdf7b64154e3528c13f8700f024b) (bKA 0x36271e381d1d3984171c4f029fdc38c01cfdc2ec2988a0064a6bc3f9e908978bb16b0c71bff23f0c4045d1f78f74cd42307f01df1612f6389ddd75600cfd85d3240307486f07e7e44458ba241ce0fba7ec0a821229e3d809ffe03be2523caad8c8c8c52961063b773b13625c585422521987cea081298f88dcdefb8ecf602557f1b49a2c07bc414398eddd0c4d88f161530008721f3286448625648e6f7dc6a7b011aa78d818f87a7f03191919191918a389bbdc5d8cb013e8d8a23b08be144bf12190acdefaaf40652f119c753a04fe201dc6890a31dbb381fc4d9071635200147e1f412955a58def95dd810553c6d3604fe1d9bc63b777f13641c58d480051f87d04a4fe2565637beebb020aa78da6c09fc3b3781ed62d61a106612723c1e700e12081a254e57a15170b031f0bcce23))) (jP 50 (jP 26 (bKA 0x86623e3a3a562018d4ce629b72aaf1da6c1e86fcea1a8221c8a41b0aac262a1bcffc08ff25eae61d8ac069f00c451a1493e4389029fa203f0301a970918999a05000180104c3224103100de792011c5c5987c4e035e242fd7c0423c62b878478e3333df0a1f1fdf06ef1e6706fc0a47f04d7e09c9c1c9837703770166838f85df8941f824236fff9f9e3efa32118672715f8d0062586c7d4f9f8017f1a7fc717f849fc5503c9fc313f3ce831e0ca24347f1fb83ee0c98192248b41ee0d5fc15e0fa9bdfefd193fc6bc192d8a3da00b3b0d0e29f3a3a2c389cf59e48fd82e8e002783280781789982585102183684838a31bdf964764768b1e1cc23da1356e61db98e011798291cc0a82d80f013c0f113c3302c0981604ae703eae89913477c29e2534242bddc758f902db472538894dcc849813808c223bf910c804b487f218c2a4721319bdfee8253c129c08fb43c483644c06bc5f53a71f2b1d1d602dceb714e8e6357c3b8330fa03301a017f1d60d60460d816625e07816e6f3fbbdebe3b47f01dc2d1a0072b0d0b49f1301cb9dcb8a9d1e31aef87dc1941f801d402d80cfe0a3e09706c41b10b382e3128783c82df379ff07bddf1d48fe40d1f17034012761b1b53e602dceb714e8e6357c3b8340f8038015017f1d20d215414e0d614e06c151dbcff0f7af8f11f60770b06801cac342da7e6a8498a7cac7474605bbadca775a294d5f1dc331f40cc0d017f3ac358230d82cc9783c16e6f3f77047f696be769fc0ee2d00d3e01caa382fa7c981cbbb972a77548ae4d77c7dc3287e00ea02d819fc28f84b86c43622ce17192878790b7cde7f83823fa92ddf3a93f9068f97001a7c049d474724fe05bbadca7762284d5f1dc341f00e00a817f3a4348aa14e1ac53836151dbcfe1c11fe25af9e27d83b8b0034f8072a8e0be9f9aa1262b1417a29) (bKA 0x10cc4a07d087474ad9457819cf35ce3e73d215af8b8643a38b82f183b78a219abc02d18abaf3926192608964e864c4fc28d52d266f3fd9c141f81ff90e0e2e5bc62bc68af1c7338abc01a7c06294788b4f91e0267e369e1e67f0d9e142f1f678359c79360c9002d78550f83b18118c19ce0ce7021b89a7c4b17c1e182b566f3ffe6075f4367a341787b185241a00c530d8fe9f1f876ff427f1110e4fe19f1ca423f02d8147f1db836e041825a211c829c157f02782a237bf3f027d027f8a7824e7d175ee9809f9a573a7e7de08b6eb872d18e2ab345062c39e6e31418f5c1461e2e1381b737bfb706780ffeba68fc5392280d3e024ea343327ce8eb1b991022d20e38cc343ac504c30444c3b98e393319070c6194623014c6f7e2a069c8380d4193869e83006bc5b779f1d1d422b65363a0ec361015c38804f0e05304b88a4c3409101287dc69e14f0379a1c4edc1406ffc6c11e021f0e553129a1ac31e21a01af191ceee3ac7a12bc9dc03fc9ce4af122797d900c24802638538477e64e1270127d88be522f07a1bff770113dc95f04af81f7c4f849fe448035e3737d6e0843fa10f043fcb8d07089e01ffcb8dcb29069284647063b09ba1ce426778973e30f8d291a52bd1d29f78f2431bcdefc8ef043e838797023f210ccb9f52380d3c06a90748a4fff004ff1a3fe393fe127f8ab23c9fe189fcf2b060c058c0938c347f8f9e0f3c1c38b225835e0d5fe0cc0311bb7bfdfd193fe39f064971419a00c430d0f09f3a3ac76eec000080afe8744c6000008c7c821f118c940c30e2037de68d46a350ae222001af119af1db630400bfc86c4c610211d0381685113938e4021c62237dec625128d46f15a42035e2333cee3ac7c816da3929c44a6e6424c09c046111dfc886437087f21dc2a4712601319bdfee8253c129c08fb43c483644c06bc6163a71f2b1d1d61ba2780e5f3b97c54fa3c78d77f0fbe0c563ce406c606a605b6067fc76383638b2d83998557f06b01545dbcfecbf7bbf8e571fcb07df0a726802d2c343b27eca855a27cac747586ea781cbeee5f2a7dd2b8b3735dfc7df0c5679c81b1835305b60cff9d8e1b1cb2d8733155fc3581545dbcfd97c11fcae5bbf9cae7f2c3ef8a72034f80b4a8e0f89fb2a1568b1417a37)) (jP 41 (wC 0xc5e852864) (jP 67 (bKA 0x15a21a8e8e8d8e83815f9f084822cdabc5fc2989a50f8f361e126061e0564130b3940c6f7e4d204395e5326d5e32bee4c077c5aebece83815f3e212116dabcbf8a6004fa51f1e24c987961e0ad04c59d40c71f811caf532dabccaf017e4c0778adcfe3b7815fac21027363c630aa9b83cf3598acc0b348504088ddf9ae7f9566c78bfee901df1238efc74751d1c5c8e16b9055793843d06ea63cdc7210b264bd884198aa0e9ad856115ec66046f3f631eb63aa52a83964e63cdc5575eb603be326fc7c3b51902ae4a10a025c6f385e6644001e3b38571d25613a09706551379e521cac7b92a486b8f3e76cac077c58c394e279601dceebacaf2472e4fa14cb7e11cc4bec51bced323b4fd71b7d7595e5e017c8e077895b78e8e5c8e16b9055793843d06ea63cdc7210b264bd884198aa0e1ad956115ec66046f3f633d529541cb2731e6e2abaf5b01df1822ef876a32055c9421404b8de70bccc88003c7670ae384aca7412e0caa26f3ca47dc952435c79f3b65603be2a55d471365b8ee5d32bc48e2e27c85316f811d622f98a379ed3a7d5c36f974caf17ac8e077c47d794e279601dceebac972472e4ca14cb1f44b2c51bfe945bd71b1d7592e46017c8e077889a76c66703a3a2c713817f241d98ef17cc11350a9e558732041c48839460046f3f351b68d3b9de3baf301df12a7e58713dc903b18ef0be30426a0a9e0cc1ac6081c4441c518008e3fcdb234e73bc3b979ba23e7ca9d1d4747371d07c885653134cd670acc229234401a2484091e9d32488d7b1bcf8b8fa63379906c69e09172299acede980ef8b79734741c92ec4d385330c040843817e8b939091688599a371e459ae36cc81939f33b5701df1227f9adc0af9c9365395c4a4bd5b063c97cbc411c1eab72f63a90138bfc4dd2aca731805f9781de25e3e3a386e3a0f910aca62699ace159845246880344908123c3a68911af6379f1739bcc83634f048b914cd676f4c077c58c3b4741c92ec4d385330c040843817e0ba39091688599a371e45bb6640c9cf99dab80ef88a1fc6b702bf3893329c570944bcad818e12f8bc208e0faadc729009c2ff09b92a6538c6b9781df12efe576b833243da40afad08b05e345e304259380363924f1489d04841dc71fde51b22fbc169a2f149c14f89777dab389c0af824ed9f89f14089009a530de011cd045376d3c6ef8342eddc63845ea0b3f02be245bdb0e8e8aed00cc601c0060e37e03b3a985aff41fb395da0198388040c1c6fc6f530b5fe83b5f2acd347c072025ea421905fcd4e63620b5089c272839c6eac229c1daccbd66eff6adc68b38c3526a7314e7053e2b55e65bc300ef324b19cac52864689dd99c99c27d18d21f088e775949c4d8ce76053c41a7b31d1d380b1c4e05fc907673bc1f3044d43789471cc81071220e518011bcf55e8db469dcef1dd7980ef8973f6a7c6b7ec1e1056578a4cf02614e1574e385fc674210603a15180c018206f3e43e97c5b0e55e68131573b8301df1668ed91d1c37c741fc03700055b2b13e33f17038b099524190060252d037f2633253c333b1bcf84e3689ebec85a381bb726566e2edc6603be33cbcb5c7059ec61e105300bbbaa7cf0c6043130a780e489c5e0b5f227b930203bc6438af379fc363d07519a7927bfcc31b53dc077c66938c6b763b89e533a9c2e1510bebb03c92f42f884707d567d794009e2ff047954ca7123dcbc0ef8991fd2e02c713817f241d9cef07cc11350de0cc2a3b041c48839460046f3cefa36d1a773bc775e603be25cfda9b8d41ec090815933082010b3b6fc22614ca6a816f8202231d898ed45a16d0e1fb6ce9062b9794cccdbf14b7dc04077c5f9bb6474737c741fc03700055b2b13e33f17038b099524190060252d037f0633453c333b1bcf84e3dbeafb2168e06edc9959b8bb71980ef8cd2f2d71c167b1878414c02eeea9f3c31810c4c29e0392271782d7c09ee8c080ef190e2bcde7f0d8e03d4669e49eff30c6d4f701df19a4e31add8ee2794cea70b85442faec0f04be0be211c1f559a9e500278bfc11e55329c48f72f03be2647f4b8243da40afad08b05e3c5e10425938032c5abc522741210771bcf8be9e54fbc169a2f149eec80ef89d0f6ace34abd825081ec8ec20301e73acde109851d4d04167c646b891aeef8197f1bcf593f648f18dc11d9966f1387edc101df1862e58e2702bf0420c0ecf1c08c28089802491c0bd0081046dcccc6f3e3aad897f28268ed7e03be25c3ce8eb2d6174890eb60a144b04c6820a0410852270272404820707d9c07fff84996c50ed4077c4783e5ac2e9121d6c1428960981448228210a44e04e4809040e0fad80ffff0932d8a1da80ef88f0765ac2e9121d3c142896098d04504214884084901e081c1f4f01fffe1264f137b501df1150e5d) (bKA 0xd0f94158e8e84c072e772e2a7478c6c2e1f726940e302d80d4035b8ee01b80e181df060c2b6e0ea0bccde7f41ef85c3364d210fb854ad0049d868694f8980e5cee5c54e8f18d91c3ee4cf81c606a016c06e707b857c0df07180e9831e15b706905ce6f3fb8f7c8e1b327c81f70a7da0093b0d8d89f9e072fbb97ca9f74ae2e3cd77f1f7c3159e7206c60d4c16d833fe76386c72cb61ccc557f0d6055176f3f65f043f2b9aeff7e587df14e4069f016951b1e13f08747479370380f7701e90e60817767f9f4dc1a6e9a741e6f9e1fc78ae194b15a6f0c820c97827bcde7eb5c1cde05bfa6e2d37451bf08f3051b8a9d00d3e0356a323da7c53c0f17dde2fa453045f74a4f895bf3510729fcf5207520608867e864188e2215b5f0da02d906f3fc3c135fc19fd5bf89056176bc32b8aa201a7c75f7d80cf8c871f3f39813b9fe07c789c36024714be09fc5306604c49bc98382a114aede7f2f828fb7c2f9157867f159a008230d8c89f3015e30c3d78a74731f70372680330af1a312706b0aae0e82a3b79ffe076b6e16e451c3b85434137be787475f40c0b3b5bbaced6e908a7821cdf6c47ba090a59e3c2bf4d2f2e3fd03cd318f8a50701c8ef961705686a4ad71f1574133d59bdfe47660931d0c19fce15ff17d038313e60697f62a5e5c0d3e0522a304f27e3c0677cecefce1781b3c8b623c760633816bc2c7e06ff1689853583d3e04b706c5f0d63060d9bcffa781d7d9ec6451f028681bfc28ced06ef38a701e2f3bc5e2846843103a391c9c997a061b0b4f8d5ac28d81f1503988373786f1836e4de7f51382803cd93e8a9e053a03c5852f5a00c530c0e69f3a3afbe05a8fdd6a3f486ac1053b6273048adf1e63a69981fefe68e1c5b51874370de0e2aaa7c26260d8ae6f7f92f824e37067f398fc5f7e0a2f3c35af15330069f020d5182193e23c0677cecefce1781b3c8c1a3c480633816bc2c7e06ff0a2d8316c0a26161206838365c2b17c71dcde7fd3c0ebecd06e88ce0569e0dfe1467680314c343da7d4c078b9de2e284508600e8c8e4c99780c342d3c6ad42b4c3e2809741b9b82480b25379fd44c1401cd93d153814eb078a14bcd005a58606d4ff1503c3a3ad7013679d3678a27830acffbe448bf4d0603138329bc1d7c6c1e15430e40b83f3834a3c335b43918de7fc5daa2fe8b73e0dae07570a833401aa6181d93e4780cef9d9df9c2f0367919c4782c0c9702d783d7c0c7e06ff1689854183d3e063706c5f0fd306859bcfe81fd538e8c7fc16740dfe1497683879d301af8c6c3ebe2a7478c8f726500e3068b833c6db0a743e3029786db868087d0de7f5bf577d1b3c16a07b8528d0049d860624f9d1d6b809b3ce9b3c513c18567fdf2245fa6830189c194de0ebe360f0a41b86e38390c2a51e1a0c0e46379ff176a8bfa2dcf82b5f83ab85419a00d530c0ec9f8f019df3b3bf385e06cf23388f058192e05af07af818fc0dfe2d130b520340c1b36158be192e0d0b379fd03faa71d18ff82cef06ff0a4bb41c3ce26035f18d87d7c54e8f191ee4ca01c60d170678db616987c6055836dc3280fa1bcfeb7eaefa36782d783dc29468024ec303127f89f282b1d1d302ddd6e53bad1666af8ee198fa0660680bf9d61ac1186c1664bc1e0b7379fbb821fb4d5fbf03b8b4034f8072a8d8b89f130397772e54eea91719aef8fb8650fc01d405b033f851f0970d886c459c2e3250f0f216f9bcff07043f526bbf7e41a3e5c0069f012751c1bd3e302ddd6e53bb11666af8ee1a0f80700540bf9d21a4550a70d629c1b0a8ede7f0e087f1357ef60ee2c00d3e01caa362ea7ce8e8605bbadca774a2ccfb8370c47d83303405e68c380b10c22fc1e0b5379fab821f94db8b74781dc5b01a7c039546c5b4f9c05bceb78a7a39c7de06f27503640ba05f03d812c48e0e70b003182abc1b42b86f3fbdefbc2de46d07d85a9a008330d0c09f1816eeb729dd48b33ee0dc321f20d80b8179a30dc28c378b706c2fcde7ece087e936e2dd1b077164069f00e551b16d3fc540f0e8e940438d163c38ab47d228e9e42a98371a861f40a03f40e41c1879065379fe1f58f475c160147172d050ef8a033c6431f3c55a3e91474f2154c1b81472d0c3e81407e81c83830f20ca6f3fe7eb1e8eb82c028e2e5a0072b0c8b69f501b8d4476e28b8cea28d32c2a904b9ab433a0881ce82a038218d0c7379fedeb1d1d60860518a5b400e061815d3e7474808468878451633914533055012cd40338128738580709bcff0eb1a3a82c8288a6680180c2c25a7d0198c80f98a2c67228a660aa0258289680670250e70b00e1379ff3d6347505905114cd0030185c4e4fa806f1a8c76f1568fa451d3b055306e356c3e81787e81d03831dc6f3fdbeb1e8eb83b028e2d9a0072b0b8a89fe245))))) (wE 0xc2ac60c24874))
  (_zz8 (_zz8 L V F c2 j c3 b2 ⟨d9,a0⟩) (_zz8 h3 e2 a9 h p e7 I ⟨a5,A⟩) (_zz8 c8 k1 a1 G q x r ⟨b8,a8⟩) (_zz8 t c1 c ⟨c0,D⟩ b1 a7 c4 ⟨n,b3⟩) (_zz8 E g2 d8 b9 a3 f0 C ⟨M,Xh⟩) (_zz8 e5 W U v g0 c7 d6 ⟨d0,L5⟩) (_zz8 p9 j9 I8 m7 old62 score62 ubT ⟨ubU,ubW⟩) (_zz8 ucI plusbsec72 ubZ ⟨uch,plusintA⟩ plusnsec ub1 ubb ⟨plusrJ0,bad62⟩))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBp (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1→i=0->H=0->0<a->1<=exc)
 (sec:ℤ) (red72:g₁=0\/zd=0) (s72:g₁-g₁%2<=sec)
 (rootLoc:(R-T)%16=0)
 (common67:bZOs d g g₁ P)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)
 (pole66:e=1→i=0→a=1->h=0→m<=1):
 0<=5*k-6*l-6*s+6*a+13*d-1*o-5*(a%2)+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have nsec:0<=sec:=by clear * - rGG s72;omega
 refine uDwe (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) (rJ:=((g₁)%2)) (sec:=sec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r13;omega
 .clear * - r28;omega
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - yr0;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r25;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - ty;omega
 .clear * - tz;omega
 .clear * - tv;omega
 .clear * - tw;omega
 .clear * - nb;omega
 .clear * - nonzero;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nd;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - score62;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - s72 nsec;omega
 .clear * - common67;omega
 .clear * - rootLoc s72 r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 .clear * - ;omega
 .clear * - s72 nsec;omega
 .clear * - r40;omega
 .clear * - ;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60

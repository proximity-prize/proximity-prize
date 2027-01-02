import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionEight67
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.ah6
open ProximityPrize.SubmissionBinaryLower.IntSum67.kB
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def lF:=IZ jP (fun i=>[gZi,gZj,kXV,kXW,kXX,kW4].getD i gZi) (fun i=>[(Ei),(waD),(wC),((fun t=>jD (t%268435456) (t >>> 28))),(wMe),(wFG),(waM),(wJN),(wXq),(wI6),(wHb),(wHA),(wJD),(wDP),(wAW),(wRf),(wU5),(wHZ),(wEx),(wXA),(wX2),(wFA),(wCS),(wI9),(wAt),(wBl),(wJw),(wDw),(wPg),(wRo),(wK5),(wBb),(wQv)].getD i (Ei)) (Ei) 6 3 6
set_option maxHeartbeats 14000000 in
private lemma mSH{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (c0:oS i)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (t:aKz k l s a d o z i b H R)
 (j:aVQ k l a d o z i b R H)
 (x:Ha a e i m k z)
 (O:aqx e o d g)
 (wa:0<=a+R+zz-o-g-yy)
 (u:0<=1-i)
 (C:0<=-b)
 (wd:Rt R)
 (Q:Rt m)
 (wc:Rt s)
 (wb:aOj a z)
 (K:bv3 xr)
 (P:0<=(0)-(4*g-1*xr))
 (F:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (h:0<=i)
 (c:UX o g m i a R)
 (p:0<=s)
 (q:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (Nd k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFq
  (jP 27 (lF 0xa158f08ef114587e2b06c18aa618847852109963f85239d7f89e2b9887ec381386f5e3dc45d8c8a7fa966f407ed5c80a7e356c64b8314e0906256c342e3aff276dae4b0c7981bf01cb4901403ea4c4320c16f0baa5814fac611d801d4d2c260931e7c1df993a7e4775bb1675a037e039491e2507f71ef15d8e4a20b66fa07f6dc9029fe75b4d2e4653c0907956d1c2f1cff93b79727cc79c0df80d5a480a01fad3a17a13b008090beca85c288e22365a1e40cf24c7fe118e23403408c19c390e763e285c5ff61c03cf150b19c0be5770aaf07301770af615ec30c756393f49d738167d96fec3a0394213) (lF 0x6d42b2e9893c1f855e45afd93624583741e90d2e2449c3bc2c785947719f8b45d4297566d200b3b0808a1ffc29c86bf63637418489670231049c3b0ab8528e71be2a01d643ca5c86d20f20ee27aecf0257504f6b96712030d995722f7c59f25203abfcb92ef4a46013c6241233e04bc06292444d0fd45841232f1402e0c92549804129c26b0924a90b8e75ffd0a20eca65ec387f9f2e1fc570660c4e8db049f80708df848f848690301f0a639d7f89b15e621f1b6b884f75ce0f8477510fe2b8458c30279c03882bc847c3f8797c3f0eafd70af2db010f8c65c407bcc484c4a3910b23e148d131027a8ae88fafee75ffc2dafe013e0a025e1abbea9138918caa153ed00b0d8971a58478d2dc457c44bc90bd634cebf8b2937613f9cb017f115cfba62ef172e5c49b2775ab9630a0c104c23a8b308d9caf871b311d090070ac705a1fa8788bd877f18ea85041049119e2f711b4e27914ce369ab950c025e02489221e07cd82853241a945d8e40be0d63128e475ce1fcc92803a8e3d4164c185d0a483c6fa708c388499587b2314c382428c79ce08ac929b85489c4fa732fe3a912b0fac69082d74c2c88a9dab0928001258110958ae099687b1c4ff6202476292e12d3ad20ed9ee2b0b160172f3e839401425ca0832c02c2cc0ac74fef312a5cd00bf1aeb87097e490484d31545a9bca1a87c04910022fc360f0e71be808a522635018e3c091483c63ba1424194904385ecff104d23981dc13e1099b9c6fc4217bc0b246c403be3f84c3b900b32c90961f8d6628161e64a321010b8e262813109c0a674fec624970f80fc7d70cd7fc9214003a2f0208018544459ce37e0828152f00d18249054b7a110c08f45d72120ce2b416af1ce37db4caa1a489c1066420812f0d55f114969b55051b02101e157257182aa998906da118055c8e2783c4409c592de38b5020eb9017f12d4e9c86f033ccfbe45420844611bd0475cfc28717cdbe5b084fc802fe1b27c70e251e21c165005cddce034d27b470bc142b9f85f0a43fe84f481b470e47f84c8d34fcdce621e5558559da3805fc07b524c640f8b0bc095172f3287b822c2ab87505520201c01283f39dcfa1d4ef1dcb87297f08f0131cdf91320649540d02b7c049810f531e72ff99c99857f5357b0e51f304e438c54fa10a0851160411846f41246c7c09cbf97186c09bc3243d6bd3af63810dd02f0147fe18cca10614b23afd58fd04f868b722c6631c3ab3a7e266cc27097ec1c3027f01c948f1183ed9d0bd09d8040485da9a15b62e1708b71102e5f144178326c9082282cb88d70b568e1c2439caf9a568146632e385710ceef08a7114587e2b05c180421c23050f111e14451438487395ff9570ae621e321ee209bf84e110b0f8a83e1954c20a1c4470a6424333fce67c46a1c8acc43ec3733aef09bf01c1a0acfd2c3b033bc05380a0126119c4b597770e4757e42bcef1b170f8be2712299582a7da0161b12a3d3193f812b88af88a7920f9d30cad9d7f15d26ec27f3a602fe2495ef5e109010695ae821104a81523c08eac9d3fa6c8f1481bf0b09e440288012205d329d71c1a4b6900e960c21033d610c1c521c9673a7e43c585a5e0cf5037e03949202807f71204480148fe86028aba01014520ecc175028818a545b9cbf40baeacdf00df87c47ac6064ae262b600de52e05b20288cdbe235f1c35816c723f863de58cd1c5b2609b6208fe315ca40a5a68d502c27be43de29975c10c241f5b462486747c90cef1cf7dd23c0df884372e2466478aa1d01aa98298d22298b580cf80d071223b5abe75ff41e99cbf81bf1005e5d))
  (_6 (_q d4 n a0) (_4 w r c1 a1) (_4 G V B d2) (_4 b6 y A b8) (_4 a7 b4 a9 a2) (_4 v W L N) (_4 J U b1 D) (_4 S M a4 E) (_4 d0 c3 d6 d1) (_4 b9 b2 c9 I) (_4 c0 b3 a5 c8) (_4 c5 t j x) (_4 O wa u C) (_4 wd Q wc wb) (_4 K P F f) (_4 h c p q))
  (by decide+kernel)
private def RJ:=IZ jP (fun i=>[gZe,kW5].getD i gZe) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wEJ),(wKt),(wS5),(wA),(waa),(wQ1),(wF0),(wR1),(wOV),(wGT),(wD8),(wND),(wCb),(wEg),(wB5),(wCO),(wFy),(wLp),(wVA)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 1 5
set_option maxHeartbeats 14000000 in
private lemma mSI{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (c0:oS i)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (u:aKz k l s a d o z i b H R)
 (j:aVQ k l a d o z i b R H)
 (wb:Ha a e i m k z)
 (wc:aqx e o d g)
 (O:0<=a+R+zz-o-g-yy)
 (wa:0<=1-i)
 (x:0<=-b)
 (we:Rt R)
 (wd:Rt m)
 (F:Rt s)
 (Q:aOj a z)
 (C:bv3 xr)
 (t:bpi g xr)
 (K:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (h:0<=i)
 (c:UX o g m i a R)
 (p:0<=s)
 (q:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 obtain t|t:=t
 ·exact mSH d4 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 a2 v W L N J U b1 D S M a4 E d0 c3 d6 d1 b9 b2 c9 I c0 b3 a5 c8 c5 u j wb wc O wa x we wd F Q C t K f h c p q
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
    (Nd k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFr
    (RJ 0xa955e584288020cc35dde90c421860086348b80d829fce8fd0c98750ca7e01f886acb31c3fc3a664641085c0f18e39095884f960d9d1f21cba879c0af80b32480860ef03f08706d0d9f7ac41ce314024c0100101789bb9e0f90ea5bea1a4bc88862a46a091d0e22f91470faf892020ec8f848e075127a55ceb7bceb27ce7f2880978711e7117c8a387d7c1f014241d8bf17c2470d049e9573adef3ac9f39fc82025e1e43ba458a4d0f4621058c8d0866e246076cbe0a3abfa59319cfc9404023e1abff126687d0e20c0d0e02163dc31838329c0b1d5f84a99873fe22c05808f874ee788bf23470fd6e0dc4b0f02ee223c03012e18049f491ceb7f6cdce7f91e025e1fb7d3119a1fb866ac614f0b02f81ab239d6f2759023ea7815f0b99dd46a08a9129a9f011e0a42c71e81ee48f3eb81eceaf9543e42c875ac73f008f86ebe8343c8c960298c04c0957cebfc4c135302be122bb74b07b8a98310a61210e085ec14e69670531d5f500c58da8046dd71a9808f87c9f610da563b9c2c44c00554a3d48a0a4b9d6f60b20050b63c4043c40e06a8e53e03587262910d3ef103a0ad702b5c0de25da0ad7415fcb2e1978a34f3ade543b7c856bb95ae057c06a524c57072b289e9a5bba24144d25309a10d7016301631ac710e773c3444b63e850fc016649110c1e973658486c96eeaf94212c2af2660866402bde0290a057879b1c65f9d7fa8481dca2212f8af80af80f52488aa0e2e02e4a4365fa52c0228bd8ca702de091c117822f58ae75fe092e054be4a702be209fba21d29331353178475e5d614a5c38465e05002807892dd6773e54c3af725f815f100bd644278911da7dc4199b8c90a62e78477c8f7d3cdcee78998a559204f015f016748f1001c7f13f829c2e8333fc0c91502aab253858809a6f02b3b9e6c1a95ca0094e057c3f2f8827893ee4371a7dc4068a7829e01b89e88a78a5e1af8931e94073b9fb109bc94f312804ff02be261b8fe27f05385d0667f819274855564a70b10134de056773cd823a7b940129c0af8805f20c5082a8500189ea0c482d0fd31d4c3108140548a0bc75bfa54b93c0af8543f11d46c48ed0fc836318ec0920766e1973b9f20b6a7815f0a45e10f4c3fc81c0cf12c053822207790ae55b9d8f4fce2257c10f8092a470700e44e25de42a39f620288f047806c41488f257829814c01d0c98bd99def372479d3fc47b0460fdb2b90d7b77572f2828c968851009de021e91886a430af9dcf0dd4439702beaec01a84901201c729e4e1e03fda78a80a60f10788a0c45639f3b9e69e4fc79f0040d23c3907585bf8aeb222b80e2a4622b531874c46462ab40598b48028b3d2e773c6b0d57083da602be041a91c270397142b650e20db418341c44acc5a8a439dcf287b1805fc0af80a3a468700e45)
    (_6 (_q n w c1) (_q a1 G V) (_q B d2 y) (_q b8 a7 a9) (_q a2 v W) (_q L N J) (_q U b1 D) (_4 S P a4 E) (_q d0 c3 d6) (_q d1 b9 b2) (_q c9 I c0) (_q b3 a5 c5) (_q j O x) (_q F Q C) (_q t K f) (_4 h c p q))
    (by decide+kernel)
private def SX:=IZ jP (fun i=>[gZf,kW6].getD i gZf) (fun i=>[(wIm),(wC),(wI6),(waw),(wD8),(wFG),(wEf),(wBl),(wXb),(wF0),(wVA),(wI3),(wFi),(wBx),(wK8),((fun t=>jD (t%268435456) (t >>> 28))),(wNY),(wQi),(wJs),(wH1),(wLS),(wD7),(wDO),(Kj),(wDN),(wB4),(wBb),(wJD)].getD i (wIm)) (wIm) 6 1 5
set_option maxHeartbeats 14000000 in
private lemma mSJ{k l s a d o z i b yy R H T g e m π₀ xr yr zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (b1:sR l i m)
 (D:CJ a i R m)
 (S:AU s yy R T g)
 (M:0<=a+d-o+R+g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (d1:DV a o yy R g zz)
 (b2:aky k l s a d o z i H)
 (I:bjL R T)
 (b3:0<=-yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (p:aKz k l s a d o z i b H R)
 (h:aVQ k l a d o z i b R H)
 (t:Ha a e i m k z)
 (K:aqx e o d g)
 (U:0<=a+R+zz-o-g-yy)
 (q:0<=1-i)
 (x:0<=1-b)
 (u:0<=i-1)
 (wb:a0E m k i b)
 (P:Rt m)
 (wa:Rt s)
 (F:aOj a z)
 (y:bv3 xr)
 (C:bT1 R)
 (O:0<=(0)-(4*g-1*xr))
 (Q:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (j:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebU k l s a d o z i b yy R H T g e m π₀ xr yr zz)
   jFs
  (SX 0x32a17994059b274eb53b7335887f7e6798e030be2100571172490e6c9c726fa74f9b7d37d04fc0598e40407f4522330c0647821ef403c4908c4925ce0f1cbfe9c3310b4021493c52b069bf6188619ef1097c2e50141b8fd05c361c37b3b5fd58a22032a57e2bac1c6be8153104f844404d208918d1aef18395f424c6e1a939425011f0c73d8c864f818c5ed41522184be511a0d60e291cafa85e68a2ca2792405bc39c74460265182c89d1859c51cafd1b031a492011f09afe8a34bb4a050a0099433b4dcaa8b5224140730e57aafa26d5f6bc5b80b78756f6984d1802797198a48e7a19967c5072bf11e523198dc9c05bc30afa8cde5e3280ef856ca284227a499db5cd1cafc05795ced5016e1953da58d5378076f146b8458aae3a8480e01287e73abea9c43b3bcae016f0de7e63f985d0a9ede278562086c539c4673d0703b7ceaf8cf85bcd805bc379791418d2981821a7e8df00ba088210e08298f27eee624693b296067c338fc118f0cc8c85c105de7478e00f090780594fbced7e9869c07c157189fe43787c5e19a847c2f332f2028e2a0292597c0b981ef8b8e978d7dd899fb36b033e028a920213fc459687ec49703167c03013f127f817ab0dc74473ffa81c225c7429f32e02b253fcae005bc44771a84da9d1fe1d99b11604dbed1985f848a0abc12f39608268e17e38fea0cb6bceaf91f486470042f0afca380b78825e6c7b517087c61c60c1b4fbc9bf80028c231e3bc743fc09bf49c46ccde02de1eb39a90120b3846d23c181157ce97ae0cf4ad2819f0997de09c1a0cc5819f7d8719c6cb80a012635acbbb9def90a321cc77e43657a168a42cc334ca40675408ce39f1026218321b19e03bf340ceafca2437e436067c3e4f584387f986808bc9673b207e4546ae1620c63021323b3e4052b3f57019f0ed3f0448d90f821e0c88d61c1bdde5a5778123c01622f8bbbce87d9c99311d89ef643947b4b240f0d91a5f070ef7464413c14fc06780b2bef0c63a7f23c8538e703e253f122b07e7e70f0697818efe1a017053e0338140298df65fb844674fe47415549f142c1d9b9384984198aa8233e027ec34ae03c0389dcbb3c7b0e77eb21db42e3c95cbb00b78825f23191d93e11f9d8da019106f82ae07527ceafe8991a4124fc067c33276323b27c10f3b1b403220df055c0e0c8d2ea9f3abfa46d5f019f0d09c5ac2c7849d46be436c651f9d1e06057e580f2f047d54fb9daf209d132057e8f2c067c451f387a580ec2f32f97c50a828217f9d2f420bd90f5f033e160b98ff34dc10f3d8dd03e13cf08a5e2486404804c8f8ea7b1c17f8660f8050a18b0048798ff34dc10f3d8dd03e13cf08a5e2486404804c8f8f57b1c0cf8660e49)
  (_6 (_q d4 n a0) (_4 w r c1 a1) (_q G V B) (_4 d2 b6 A b8) (_q a7 b4 a9) (_4 a2 v W L) (_q N J b1) (_4 D S M a4) (_q E d0 d1) (_4 b2 I b3 a5) (_q c8 c5 p) (_4 h t K U) (_q q x u) (_4 wb P wa F) (_q y C O) (_4 Q f c j))
  (by decide+kernel)
private def bKD:=IZ jP (fun i=>[gUm,kW7,kW8,kW9,kDE,kXa,kXb,kX8].getD i gUm) (fun i=>[(wC),(wFx),((fun t=>jD (t%268435456) (t >>> 28))),(wNM),(wQd),(wWx),(wTJ),(wCb),(wJu),(wHa),(wCU),(wB5),(wPB),(wD9),(wJB),(wRr),(wEg),(wQr),(wU8),(wHS),(wBu),(wFy),(wLk),(wXA),(wFA)].getD i (wC)) (wC) 6 3 5
set_option maxHeartbeats 14000000 in
private lemma mRS{k l s a d o z i b yy R H T g e m π₀ xr yr:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (U:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (D:CJ a i R m)
 (F:bZu b a k R)
 (S:AU s yy R T g)
 (M:0<=a+d-o+R+g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (c3:tO l a o R g yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:0<=-4+yr)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (h:aKz k l s a d o z i b H R)
 (x:Gk e g o d)
 (u:aqx e o d g)
 (j:0<=1-i)
 (q:0<=1-b)
 (p:0<=i-1)
 (Q:a0E m k i b)
 (K:Rt m)
 (P:Rt s)
 (O:aOj a z)
 (t:bv3 xr)
 (C:0<=(0)-(4*g-1*xr))
 (c:UX o g m i a R)
 (f:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebT k l s a d o z i b yy R H T g e m π₀ xr yr)
   jFt
  (jP 37 (wC 0xc0284ac50) (jP 36 (wC 0xc02848c50) (jP 24 (bKD 0x5cb972ec57eeb887dcd81795f013edd50e02a095139ede7e23c0bf00e33900d85c718ae7c43f3cce081f930023cc4c05127d9b9e9e7f05f02fc312fb0a9315d5f3153e9cd302c53590e3127ca4e023ebe0933a9cc7027d3f018c802bc3e2758d6b2b197cb9960a896b21c5cde293422e3c483a9f6013ebf5200af0e07c3c57f6f621f8f31c2f1bba30027f2078581794e3dbff075817e020c7201c8b8e1895beef19c080fc4c44c26d0280be04f59b9e9f3f843c0bf8661e0d) (bKD 0x307caac5284e7518305bc6e1400dd3cc2b24092d74e1e3a9e223aba20fe5e02be1b63f4a42409e26d582843d987a102087a96c245ca5365e30c601b60753945a96c7013d2bdd0215b002bc06a8e4c5617bd20e13fd5fb043dbc6e01fc637240fa489152d07f1f1d4f3edcd3b1fcbc057c3cbf30fe576c08761c6181f0dae83824328e677a3e128ce8face463beef6f8ac015f100fcc02abba8470ce1c6098c01570c90634622c12ee55b67e11b463a9e2f2774033fc0d83934602bc0628e4c541738c54be21f9e67040ed3a88f3513682093ecdcf1737e3fae80af0d2dd72e8908626afe3ff3998b81b13a473e015ffceff90e1b63f031c0390e4034175cb938d3abda0391f98f8768b87c83e9c82283405715f8f2799008e83c57702fc0520e444417b549533a1825b38cc02131489064e3e4275af091d3f319dc9fb1f9200af86cbe39d360a1678ce040765e96a22049eb370e8e9fc466d93fb1fcba02be1c57b3dc10ec51880d258710003b0c4932a79d4fd8ec97990c0c78634ecefee718c2700cd314c2f24cbfe753d8ee0159be06b02fe17cfd8554ba311fe906087c73187c46a2cb89cbd269f12ccebf59c04ffb7c09f22c815e1e4bd21b118a49c1d7cdccd81c136bdccbf9de015e2b8ee3a9d891dfcb08dfe37ebb80af10a3d86139251c618210865980f8a6e279581ce198753ec126dd043e298057c3a87092be21d30c0c4a448f1dbf9dfe4a171e06380509c80542e389ff61b087e3cc70fc6374a004f34c9122f29cbf1e3ffb7e0c5817e1c3fa711d4ef807e27dce0189374c9a77832d3801018fbd7cf170d93f8a9e05f80a31c88862eb972e5cc57eeb887c73185c57c047f85ba281c1412298f6ff867817e18bbc255588d2c4b561f655524c271513ce34c17853115e4c093f227d0c758fc311d3f106bbbca84fc98015f0fcfcc22e151ac5d1b2a425ee582759964c62af1275a2e3874ec5eceb79657252043a75abc02bc059ce4c5017a49c274a3cf3c69c1f429c49b96314fe49fa31ebc78631d3f763b1de8227f2c602be2137a4714aabc29b0f30e0bc6393957e8a4078db3b5e7c19d0c87e063c346754c24593771985c065411f97849e3fc2474fdf6a404307e0fe2802be1b2fb0915fddc66120196447e5e1278d7091d3f69a9010c1f83a8c80af86cbf20820884214800072bd87d9550ab5295eecf407f71dd83ac933e59e2bbf18e051ca4f4afef849fba2fbb19b0b25dfad177e59e055f01475131405c9c2c4accf3c69c19433c450c9d893f9117431eb13c3b8e8f892ae779884fe4ec057c444f8ac334ef441ca0c32420cb3073389f2f319b0a66753d37199e112e600af8748f1213695e133ca3e71d306324f149f2a7e31012f53b174f849f745f4c6b0561df1a29f949f055f01265131305ee1e4b79ef1ae026c4cf543c97f2dc853ac1e0879d1f4c5189a77c10bf921e057c413f494238bfefec43f1e6387e3f74e2fe6b33e03e5397e3d5ff0b5817e199b8f6245492e01fab1662540409b2908c4c46e7109901cfdaab9e9ecc1a6e05f80c39c888a2e5f))))
  (_6 (_q d4 n w) (_q r c1 U) (_q G V B) (_q d2 b6 y) (_q A b8 a7) (_q b4 a9 v) (_q W L N) (_q J D F) (_q S M a4) (_q E c3 b2) (_q c9 I b3) (_q c8 c5 h) (_q x u j) (_q q p Q) (_q K P O) (_4 t C c f))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private lemma mRT{k l s a d o z i b yy R H T g e m π₀ xr yr zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (M:0<=a+d-o+R+g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d1:DV a o yy R g zz)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (q:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (h:aKz k l s a d o z i b H R)
 (p:aVQ k l a d o z i b R H)
 (wa:Ha a e i m k z)
 (wc:Gk e g o d)
 (K:aqx e o d g)
 (we:0<=a+R+zz-o-g-yy)
 (t:0<=1-i)
 (x:0<=1-b)
 (u:0<=i-1)
 (F:a0E m k i b)
 (P:Rt m)
 (U:Rt s)
 (Q:aOj a z)
 (C:bv3 xr)
 (wb:bT1 R)
 (O:0<=(0)-(4*g-1*xr))
 (wd:bC0 yy g zz)
 (j:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (f:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 obtain q|q:=q
 ·exact mSJ d4 n a0 w r c1 a1 G V B d2 b6 A b8 a7 b4 a9 a2 v W L N J b1 D S M a4 E d0 d1 b2 I q a5 c8 c5 h p wa K we t x u F P U Q C wb O wd j c f
 ·exact mRS d4 n w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 v W L N J D a3 S M a4 E c3 b2 c9 I q c8 c5 h wc K t x u F P U Q C O c f
private def bKE:=IZ jP (fun i=>[gRh,kIE,kIF,kX9,kYa].getD i gRh) (fun i=>[(wBb),(wRr),(wTS),(wDw),(wCT),(wCU),((fun t=>jD (t%268435456) (t >>> 28))),(wVU),(wFG),(wPa),(wAt),(wB1),(wBk),(wA8),(wB8),(wBq),(wBl),(wXE),(wK5),(wPg),(wBA),(wBx),(wA5),(wA0),(wAW),(wJt),(wBI),(wMo),(waI),(wFg),(wVA),(wNY),(wJD),(wGQ),(wA7),(wIB),(wI7),(wEB),(wEU),(wTd),(wQd),(wNM),(wYH),(wEl),(wHd),(wC),(wGt),(Ei),(wBB),(wEW),(wBf),(wHz)].getD i (wBb)) (wBb) 6 3 6
set_option maxHeartbeats 14000000 in
private lemma mRU{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (M:bfy a d o i R g e m)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (j:aKz k l s a d o z i b H R)
 (t:Ha a e i m k z)
 (O:Gk e g o d)
 (p:c5A R T)
 (K:aqx e o d g)
 (U:0<=a+R+zz-o-g-yy)
 (q:0<=1-i)
 (x:0<=1-b)
 (u:0<=i-1)
 (wb:a0E m k i b)
 (wc:Rt R)
 (wa:Rt s)
 (F:aOj a z)
 (C:bv3 xr)
 (P:0<=(0)-(4*g-1*xr))
 (Q:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (h:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (Nd k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFu
  (jP 36 (jP 25 (bKE 0x253060c1830d7cbae0878881b8282000f18ce0c02981b0e23b7f2968609fc068273c326cbc1821f8960cc0c612c28639805e0be138e123cedfd72d0f016380ec3fe73561f10f811e2c530a322ca0d6c0e509e8e398e3b7cb805f43c1f018e1d85fce6ac3e21f023c58a614645941ad81ca53c9c731c76f9700be8785e031c3b0bf993761f025cb198632594352c49962f17c9c72479dbeb805f43c43e0638760fc33f966e043cb007c1411c05e64d804902c1383f0a23b7f31ad6790d80e0b) (jP 25 (bKE 0xe12b42ac939c32d97060d1c4a1c464021010e0d8c4f25fc26b39df89560565a1c68543a2f8ef0fdd17a741670d006186c2dfc363c13bc05279fab0503099de17579c8face2bd1d5091b2bf1b1ea8a4df3b05b9399fc3e3195045afb1e641d65c43e03fae7b0c6521c627815f09144fc51c9ae723ae3580e74fdc602bc4167eac93bc336cb5f82ff8960a20c6346086021e03fcc4f926f09ae73bf195202b96878e3544263bc34197f4170d0618c65384f015e77c477866e723eb82181785075446cfc6a7a880bfe1ff154b021f10a0bf0488d2010204302c738e09f85b072fed82fe60b2e187215104eec1830603b7fd030042dd59d26733e8107ac0601257a63d4041bc72a395f83faf03e0185395c62dea957a8c82c36c3604e0a9c06c49467c052e98fe22c676fcbadf825bc0c78849f68f049837c5a206f3d9851405e0a00c5085c19bc0740324ef0608e47d9a48bad37c884779caa80f0c6d9583820bccb06919104f009f806780b09d1d4f84779d8fce07c693f1a2a8829778b897b6530cf813fa224ec23bc14e14b896b927931cec72140773bde00af01243921106f6ad0f1389af61f13b813fa1127648ef252710bf1e72639d3e87dd006f3bde405787c8fc941c3a8b0b067e851e209c04f815e0295af0c473be47214c930346a7c71543a2fb8230602b1409ba10760477021c0215364c385839dfc8849268e3b8d8a8745f1e08e0956596c1a3d091d908ef055e0145bc4c3c2c8e77f310932e869de36550fd0e1d9d07861c3925cf07dcf5c3622af37b867c5622af371b8cfd990edd28df7c80381844411baa3e087826f257db118bc4c7c286156870415939d7c36ff118d9c6fe88262e192399cdef0e09512cffc1060cd15b31634718868382159e2422170dbf1411c6fb40718314e326bb0e0aa209de84a8426cebfe822086c2079bf5098f63b5fceb84460987b0e6788ccd266577c4cf391f284d902df030152338e2374fc0cf8906760c183030cfe59b810f1103f05040002182c65405300ae0f8511dbf94b21824780e8be386512fbc433ce1200892973445e3848e723e3066e0899c008617967f054f01f15d38673ca91c48dde304418504ee72919012b14c129e288e47d1b8485ba009cbf8054f02213c9c7e0a45c91a8790b8710588a59ad90c9df38e31c8f46202c9825ec89e063c3e23dab45d130506134d23ddd7135f86010762508c35223e19dd72c1c5431caf275b8b82e00141701e1e097c0729244521bdc2592936a6d6c437d492a18c04ab4d1e733c5fc532d9bdda1a431ad2540cf87c3f2918495e14483544c770fbaf5220cd4aa8ba1b0df4cb7032dc227d8e8fbf63b4754a8880b523825f01ed49015c6e19041050213a4000385e49) (bKE 0x361f0478324582c19fceb83082842670c580344be257e142ce57f2a287a9dfc87b3795a2d5a2ea553a2270db47a94074171056469e0424588631b0df785f19cafee81c66d4827602a752a71cf2a244be746c680f960202c0268c90194008ab860076c368e57d201e359048af28d2543b93b060c181dafbd40c0131f2f324ce67d020dfab0180522e92a02152a399ff7fabc0f80561fc92fc943608c43f8047200661d0afe1d1d3f8acf6019487043f01a41c2db568ba264ea078664542e082f43a4470078283c02ca7de757f4c44e03e0ab944ff21bbfde09c1a0ac5819fa58819c4cb80a2ad64ddceafc93210a321d477e4367bb8324afc484124a98101c35ef9ccfb9da03d810c056a7fc85eefb84b2526d4dad886fad57409569a3ce678bf8a65b37bb434863024ad24a819f0fc7fb08b87fcae5c11b812f8703fa9cc371d22811422b11f8e77b5f6713a1f04be1f39c227))) (bKE 0x19325592a54a870c5653d9dcca06c20084c2a84c18b859273be8f3a560e18aa1967fa4ecd6ad30f456302acd818164232141d0a1c26e71bea3580624b4d3c72a86997b1f2516811fd4d8b4823e44706b857fc2454e37d78c8c03fe4ae00b493f8e92a1f63d432195ee065ce03a422836341e449705071fe819d65d01307c81dc69543a2f8680c38157c1bf3205c5908c3119c2a7391f53ccc24a0a353c72a86587ad5861bc97bc10f3390a196423208c2e0938a6ce37d4e63111c9e395435c3f93e8047ea8c55c10f227897f87b0e37cb8d6c0fe32be636527e35ca8717fc02856c62026df5ab70d872f27441c2688bc00c1792106e0bc1a7c4e19d5fab6310da3f8dea8757776ba5ae4c4bfe0ea0b6e14249a71f003f11486c746719f097a99c24725fe14ddfadc055f016851213c6f8050ad8c404dbed5a26192e56c40d9ce506c17409323506d0a8f0a3a71be70e7990a7416531e3d150fd0f9ac13251902cf5185d024c129cda83685df848538df3874fc84b80b498f1e8a8781f17864fe5747032fce7c75208bc1c9f41cf88ffc11838ff2319b9cbae04983be81df8d495122cfb09c950e05f33280a2174849c8d60db0b6b84af9c6f9d0d4869549b482e531f1e95442af8f27200efa2e35c11e09be627c9df86e1c6f961de116e04bc847a1b293f1dca87e87094e3205ec4e3d815b205941e86ab923ef8ab1101e1b1b069b009b15571d6f57eaa8a9ea058eab80af8a3571704b04c72b0206ce788390ba0887908048f251e1304e77cbb3f22be52ce3d151010e538c817b138f6056c816507a1aae48fbe2ac440786c6c1a6c026c555c73bd5faea2a7a8163aae02be28d5ecd2f5ca32e04fca2d2dc458d5df2040e025143cea3b9d0e02bbbddc02bc3ba7ae7faad632f027df158a844fc2e0efaf491137c8e5bf9b4773a7e02bbbe06787d474f0c5fcac4e0a9f9df1470687e0620a4b84b3c4b0331f01f06ffcef7d0fd4b8f91067e2f))
  (_6 (_q d4 n a0) (_4 w r a1 G) (_4 V B d2 b6) (_4 y A b8 a7) (_q b4 a9 v) (_4 W L N J) (_4 b1 D a3 S) (_4 M a4 E d0) (_q c3 d6 d1) (_4 b9 b2 c9 I) (_4 b3 a5 c8 c5) (_4 j t O p) (_q K U q) (_4 x u wb wc) (_4 wa F C P) (_4 Q f c h))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private lemma mRV{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (j:aKz k l s a d o z i b H R)
 (p:aVQ k l a d o z i b R H)
 (t:Ha a e i m k z)
 (O:Gk e g o d)
 (wc:c5A R T)
 (K:aqx e o d g)
 (U:0<=a+R+zz-o-g-yy)
 (q:0<=1-i)
 (x:0<=1-b)
 (u:0<=i-1)
 (wb:a0E m k i b)
 (wf:Rt R)
 (we:Rt m)
 (wa:Rt s)
 (F:aOj a z)
 (C:bv3 xr)
 (wd:bT1 R)
 (P:0<=(0)-(4*g-1*xr))
 (Q:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (h:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 rcases M with M|M
 ·exact mRT d4 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 a2 v W L N J b1 D a3 S M a4 E d0 c3 d1 b2 c9 I b3 a5 c8 c5 j p t O K U q x u wb we wa F C wd P Q f c h
 ·exact mRU d4 n a0 w r a1 G V B d2 b6 y A b8 a7 b4 a9 v W L N J b1 D a3 S M a4 E d0 c3 d6 d1 b9 b2 c9 I b3 a5 c8 c5 j t O wc K U q x u wb wf wa F C P Q f c h
private def Ux:=IZ jP (fun i=>[eXH,eWS,kIG,kYb,kDF].getD i eXH) (fun i=>[(wF7),(wFC),(wDO),(wId),(wC),(wRg),(wIW),(wH1),(wRb),(wFG),(wMW),((fun t=>jD (t%268435456) (t >>> 28))),(wIl),(wJN),(wFx),(wDN),(wBl),(wBB),(wCM),(wBb),(wDh),(wA5),(wHZ),(wJD),(wEx),(wRl),(wDw),(wE2),(wDP),(wHb),(wCb),(wPc),(wAt),(wBW),(wAW),(wB5),(wLY),(wJP),(wCU),(wHx),(wX9),(wby),(wQZ),(wUj),(wBI),(wI9),(wEv)].getD i (wF7)) (wF7) 6 3 6
set_option maxHeartbeats 14000000 in
private lemma mRW{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:0<=-yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (j:aKz k l s a d o z i b H R)
 (q:Ha a e i m k z)
 (K:Gk e g o d)
 (C:aqx e o d g)
 (F:0<=a+R+zz-o-g-yy)
 (p:0<=1-i)
 (u:0<=1-b)
 (t:0<=i-1)
 (wc:a0E m k i b)
 (O:Rt m)
 (wb:Rt s)
 (wa:aOj a z)
 (x:bv3 xr)
 (A:bT1 R)
 (M:0<=(4*g-1*xr)-(4))
 (Q:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (h:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (Nd k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFv
  (jP 36 (jP 34 (Ux 0x1c366ccdcb17087a4c0991c9220b80992d07e64d539deffe24d5507d037e1b07f1f265c087d91848c9c4a20b8098ad07e34cb38ef7bfc646b501f606fc390bb0c6341c087884a258ee014c2c01814c0583f1e7f90c0d7d8600f1af07105f3d9fe1e51c04c0e07) (jP 28 (jP 51 (wFC 0xca98810ed87850ec47821e2101416601d43f1d0fd7e10f2fdc) (jP 43 (wC 0xc02856c60) (jP 43 (wRg 0x107030ea02b146e) (jP 27 eXH (jP 27 (jP 37 (Ux 0x342ec44c6acd30051f4878c309561708e0681b82c3f39dea8457f887a85013f3ae02fe2013cc6acc4810dea425587c2b00f8a4c04027ce97edae9a1a80f8d6dc35239c6e991e10fd5f8b5c4e5be21c15a3f1cff9dcef25faa743f1b9c0bf8703f51bb08ac3f1c18f1d4fc0fd7c00f81bf0806e07) (Ux 0xd4baa54a87194c5f087efc290109647c447062c55c49e72fdea27a2c5f31fce202fe1d9fce3299aa10fdf8520212c8f888e6c55ab81d4e67bd475458be63f9c405fc3b3feb1a30dbf062ba87ce9fe306027fa2e6ded47530a9c747ec66ac650e224ff64ff3a900bf8912f1637cc47832fa8b8f810d758f5018e5d965f0b4733d755a44448bb17e648817f101ef8960d4760abac24188328866e44664eb0e3472fc6ccc7998fce8100b786d271d4ee163ae13010a16a58dbc91cd3d7dc6c72fd0cd779ccfe760b016f0e63eb122c131055847bb1851020e891a3634348c13f86d8e7fc1e6c9f466554ce03602de20bdf83468d1a0ee7ee0d010afa139634f0c51a2f07ced5c39c88c13c12bc447808f471e18c723eb9f381c14a809f92358418bac718464ef8b1a28202386b14608d1078a2391e588f1c4c10ac9f042cc8016f0f5ee38c468bf2c6844427095c88e0478e38c4723d6266e4c043b4f83e4e202de1e1fd61e185193b810fb4b86c082208f06b851c08e120f2c1f0a31c8f973ed9630027e422b0890f1c310d17043dab0e6444138257111c047138cbc70c4723eb3c92b5009f24560fa0fa164e6a719c85779d897493d19c26dc8b384f78d7e29ece47f62452063f0a9db1f06c64f40b788cffc53878c5345e15beae39d1184f095e447993ebc78c6391eb988f9914a813f48c05bc407b8fc65cd2dd7c59124f62fc257e447e6246b19e24f6723ef8c56c93de78280013fd09ec0b7892ef78651a07043edb862216b0bc12bc447a0ff12d6723f70c9f15af441409f80831ad76111cf8250690d00489ce00611c610ce6fc87df81e8176fab9856347019d18973047219981331af1208a5ef639cae5c06f950ae12de06b80b39c888c5f98b31509c329fc16f1621413053c564f786c73fe5e8902c0b24004f22ac1923cb32541122804b05a71464d9e128ce5fcab096e151d0e80481194d3928583b6be53f815e2c428260a78ac35f2f786c73fe5e8d06c90013c8ab0648f4d09d8b60ca7b828f19143049e2592ef399fb9a902e02c96004fd85acf199d77ae4f60860ce11627fcdd8e57d7e0fc377a22603002ca9c4ed60e18eca63825f1f22c13049e2b257e1b1cff8bd1200a4164f804f25ac1a2ff262b30366304b04ef1464c7e18c72ffb844f812f43a01804651de48d60d96e568d1a341dcfdc1a0215e32b1f7609829e2b26fc36397f57117a6402105949e0971dac18a9c654de35255e11824f12c8cf895e73bf5f4a40800b24d6027812e357d8394fb4119dcfe02d81d01e97caf45042f258260a78ac023558e77ced320d924a04f0438ed60c91ebb948b810f6be0920ac66e146046120e583ce57cb3ed0970ab14403f0d15c3b439d52f087e9c230d90b19bc88e17141d75e2b1d8f2da9cb001fcd60580b78767fa1a272e156dbd6f8b01457f8d3e1e8cd26bce6fbe0ad8081a61e89bed78de017f0e82fa98e147d784e1931e2ba5de76bd20b816379580f8d602fe179dd6621f94aa903117009f829fe12f00a7d386e12e3397fea038425c741700ac5a7f92e1610cde9c98a99287084397c3601dd39739bf348932055a380300a6a2fec303395aa07d85008561a54c6e4234309d3c92a733d1233da10a653080fd12a05bc040924c432f9d95fea018850118f8c8720b9cdf51208242c7ba443e444d9c4cd9c0df80a2a480825f129bc087151410660940b86d658f3b5fa83124804db0acae5f)) (wE2 0x1af0b0853073d9fe1e500fb)))))) (Ux 0x33366c63e4cb810fa98490b89441c01315a0fc699671def7f8a65a8123037e1c05e758b0bb4622633e698028fa43c61847b0b8470340dc161f9cef5422be8bd243d89f9d7017f1009ea119489e644a04ab1486202856ac109641af18869cffa598ae5497d6f54e02028d72ae0300b202697c653c418788fd582ef0c00a46892efce77cc204fac7eb77ec0409638372fd0e1c2376071e2e98cf0c6023d338e7fe7293016290e0678d2f70caaeaade0cb124a0e17e12605c3d25ce75bee46956700fc66ae17d3fdc28f843d35c60351d4573c8e148c24cb1ef0836a96fceb7ec641e8923947b010de06fc47a3c686ae8d8eb8477ef99170d87170d9a0d2c1b892791e16e43fb8948b641009d978bec0240c202297f12e1398761f789f12782c51db09f259cbdce47875116783831812113ed3f33b817f012049211cbe4c61d54f09381f493684f12ca2bce4fc0c8ec38f41880c089e52504f8d86e1ecfc49cc9a23efe17047da4cb841c4fc8e0e25fce77d2a9ce6c1298154a795402be06fc05912484a2f8c6fa03206b855f860e3f812f0d8e77fac1c042bf041c0df808324786e5f9049050213a40003a6e1618c683810f10944b1dc0298580302980b07e3a1f6bd887c0c01e1f))) (Ux 0xccd9b2ce98a750386d18fe067c523cc2388472bc3e786638df5908742c04169f24d60d93fc121d461ec04eb4a1a87c04902218b23d0360e370e071be804a316b531c98583d73d2966040874fa1f82504a621a8d12140eee1e1c6f8b43a312502b61dc9cb07977187b224c6429874025a3b03c0f7e1c9c67e6495d352e9e4cac00e46100e4beca19043e7027e0611b848c641231df870e37e9056c27427932c19dbf158b098668c7e815988c3e812621663d41b43fdc3a0e37ce214d214e72c863c9a2c1f21d30cd18fd02b31187d024c229cba83687fb8741c6f9c429a42cce590c7934583e43c6c5858261cdfe1c9c3216046cf94420472e980e1e28b870edc20e7ff105cf91882c14d7e362c1952043e781100c3200a40762272df9cffe8cd67721ac9cb060a725110232d30b0a10d083b675be2cf2221600c158e0a4bf12ca1d40cbd7c527c1609de18007d07842e87038fcef7c9f41dfb012458f0ecbe1d4c210e06ff818d00a40bc4bc20474efce7fa7f7024f00e348e0ccbe21))
  (_6 (_q d4 n a0) (_4 w r c1 a1) (_4 G V B d2) (_4 b6 y b8 a7) (_q b4 a9 a2) (_4 v W L N) (_4 J U b1 D) (_4 a3 S P a4) (_q E d0 d6) (_4 d1 b9 c9 I) (_4 b3 a5 c8 c5) (_4 j q K C) (_q F p u) (_4 t wc O wb) (_4 wa x A M) (_4 Q f c h))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private lemma mRX{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (p:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (j:aKz k l s a d o z i b H R)
 (K:Ha a e i m k z)
 (Q:Gk e g o d)
 (x:aqx e o d g)
 (wb:0<=a+R+zz-o-g-yy)
 (q:0<=1-i)
 (u:0<=1-b)
 (t:0<=i-1)
 (C:a0E m k i b)
 (F:Rt m)
 (wd:Rt s)
 (wc:aOj a z)
 (M:bv3 xr)
 (O:bT1 R)
 (A:0<=(4*g-1*xr)-(4))
 (wa:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (h:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 obtain p|p:=p
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
    (Nd k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFw
    (jP 24 (wC 0xc00830c36) (jP 24 (jP 18 (wRg 0x10491058613143a) (jP 17 (jD 1061775 0x2e7871e388be6c7f1275c4fa0fa86e7a79cea1c6bc08f) (jP 17 (jD 1205135 0x3c31818e5e04b51478b300f585c4903bc13d1d53a4c85c408f) (jP 21 (jD 1049487 0x79130ca43c37e32a2a0d013a49d8e7a3c3abf49835408f) (jP 15 (jD 791438 0xa1108d402392321a416cf4716a71007f) (jP 31 (jP 28 (jD 1065873 0x16324310974a011f106fb42e630783d109593d396815ce007f) (wQd 0x264689fa159c326829914f351b43f71a0f073894d659a2cd8f3a007f)) (wIV 0x388f20307e83c1e7c80e200ff))))))) (wA 0xc16830)))
    (_6 (_2 n w) (_2 G V) (_2 B d2) (_2 b6 y) (_2 a7 b4) (_2 a9 p) (_2 v W) (_2 N J) (_2 b1 S) (_2 P a4) (_2 E I) (_2 c5 j) (_2 x q) (_2 u t) (_2 C A) (_q f c h))
    (by decide+kernel)
 ·exact mRW d4 n a0 w r c1 a1 G V B d2 b6 y b8 a7 b4 a9 p v W L N J U b1 D a3 S P a4 E d0 d6 d1 b9 c9 I b3 a5 c8 c5 j K Q x wb q u t C F wd wc M O A wa f c h
set_option maxHeartbeats 14000000 in
private lemma mRY{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (j:aKz k l s a d o z i b H R)
 (p:aVQ k l a d o z i b R H)
 (u:Ha a e i m k z)
 (F:Gk e g o d)
 (wg:c5A R T)
 (Q:aqx e o d g)
 (wc:0<=a+R+zz-o-g-yy)
 (t:0<=1-i)
 (C:0<=1-b)
 (x:0<=i-1)
 (wf:a0E m k i b)
 (wh:Rt R)
 (wa:Rt m)
 (we:Rt s)
 (wd:aOj a z)
 (K:bv3 xr)
 (O:bT1 R)
 (q:bpi g xr)
 (wb:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (c:UX o g m i a R)
 (h:8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H<0):False:=by
 obtain q|q:=q
 ·exact mRV d4 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 a2 v W L N J b1 D a3 S M a4 E d0 c3 d6 d1 b9 b2 c9 I b3 a5 c8 c5 j p u F wg Q wc t C x wf wh wa we wd K O q wb f c h
 ·exact mRX d4 n a0 w r c1 a1 G V B d2 b6 y b8 a7 b4 a9 a2 v W L N J U b1 D a3 S P a4 E d0 d6 d1 b9 c9 I b3 a5 c8 c5 j u F Q wc t C x wf wa we wd K O q wb f c h
set_option maxHeartbeats 140000000 in
private lemma mSG{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (L:Go R e π₀)
 (N:tZ T π₀)
 (J:Ip a i m π₀ e)
 (U:ajx l i o g m)
 (b1:sR l i m)
 (D:CJ a i R m)
 (a3:bZu b a k R)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b9:agg uu zz yr)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (I:bjL R T)
 (c0:oS i)
 (b3:axc yr)
 (a5:oS d)
 (c8:bjH k b xr)
 (c5:a6Z k z xr)
 (p:aKz k l s a d o z i b H R)
 (h:aVQ k l a d o z i b R H)
 (C:Ha a e i m k z)
 (wi:Gk e g o d)
 (wf:c5A R T)
 (O:aqx e o d g)
 (wb:0<=a+R+zz-o-g-yy)
 (x:0<=1-i)
 (wg:0<=1-b)
 (t:EZ b i)
 (wj:a0E m k i b)
 (we:Rt R)
 (F:Rt m)
 (wd:Rt s)
 (wc:aOj a z)
 (K:bv3 xr)
 (wh:bT1 R)
 (Q:bpi g xr)
 (wa:bC0 yy g zz)
 (f:aTQ k l s a d o z i b R H)
 (q:0<=i)
 (c:UX o g m i a R)
 (u:0<=s):
 0<=8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H:=by
 by_contra! j
 obtain t|t:=t
 ·exact mSI d4 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 a2 v W L N J U b1 D S M P a4 E d0 c3 d6 d1 b9 b2 c9 I c0 b3 a5 c8 c5 p h C O wb x t we F wd wc K Q wa f q c u j
 ·exact mRY d4 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 a2 v W L N J U b1 D a3 S M P a4 E d0 c3 d6 d1 b9 b2 c9 I b3 a5 c8 c5 p h C wi wf O wb x wg t wj we F wd wc K wh Q wa f c j
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma fu7(r:Cell .aaD o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(N:aaj .aaD k l s a d o i b yy P R H T v)
 {E active:Bool}(C:ulN .aaD E active (k+4*H) o l a g yy R T v w kO):
 0<=8*k-1*l-8*s+3*a+9*d-4*o-5*(a%2)+31*i-17*b+2*R+24*H:=by
 have q:=bu0 r N
 simp only[grade] at q
 have t:=b2C r N
 have n:=r.data.site
 have L:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have B:=r.data.wronskian
 have M:=r.data.plane
 have A:=r.data.plane_upper
 have u:=r.data.determinant
 have G:=r.data.OU
 have wn:=r.data.source
 have I:=r.data.second_source
 have O:=r.data.denominator
 have c:=r.data.second_factor
 have S:=r.data.second_wronskian
 have U:=r.data.polar
 have V:=r.data.polar_lower
 have wo:=r.data.leading_odd
 have F:=r.data.quartic
 have wa:=r.data.GW
 have wb:=r.data.second_companion
 have wc:=r.data.parity37
 have wd:=r.g0
 have wp:=r.g1
 have K:=r.node
 have p:=r.par
 have wf:=r.s0
 have j:=r.ke
 have wg:=r.lI
 have wh:=r.h0
 have wi:=r.hc
 have wj:=r.tp
 have wk:=r.ro
 have wl:=r.one
 have wm:=r.sharp
 have wq:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wr:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=N.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have x:=he
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=C
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC] at det
 obtain⟨eo,et,_⟩:=det
 have D:=djz r N
 refine mSG (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-L;omega
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-wh;omega
 ·clear*-wi;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-M;omega
 ·clear*-A B;omega
 ·clear*-u;omega
 ·clear*-I c;omega
 ·clear*-I c;omega
 ·clear*-c r44 r6 r7;omega
 ·clear*-wd;omega
 ·clear*-O;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-wj;omega
 ·clear*-wk;omega
 ·clear*-wa;omega
 ·clear*-c F r44 r6 r7 M;omega
 ·clear*-G B;omega
 ·clear*-A G B M;omega
 ·clear*-A V B M;omega
 ·clear*-n u L wl M;omega
 ·clear*-c wb r43;omega
 ·clear*-c S wm r43 B;omega
 ·clear*-B tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tv;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-q;omega
 ·clear*-t;omega
 ·clear*-wc j n u;omega
 ·clear*-K r44 c n;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-K r44 c n;omega
 ·clear*-ez;omega
 ·clear*-n;omega
 ·clear*-L n;omega
 ·clear*-L n;omega
 ·clear*-wg L n u;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-n j p c x op we je ex ey eu ez eo et;omega
 ·clear*-D;omega
 ·clear*-n;omega
 ·clear*-U B;omega
 ·clear*-wf;omega

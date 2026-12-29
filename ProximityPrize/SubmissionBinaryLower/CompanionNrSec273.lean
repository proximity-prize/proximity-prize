import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlatEven72
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionNrSec273
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ubP
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(jI 664719 0xb08c1b7ae05a8342b9162090e64733d3790b822f)
private abbrev JB:=(jI 669075 0x3817af88f821312e3be2634017490684f8c8e67df272df6275)
private abbrev JC:=(jI 529294 0x1c5c1af793d23d9cc411b4753c023bc117)
private abbrev JD:=(mA 0x86286a)
private abbrev JE:=(mBh 0x417c2c1043025f3288ea7c10f828f)
private abbrev JF:=(WD 42 (WD 49 (mAQ 0x1016a413800105401bdfdc99d86aa) (WD 49 JD (mAQ 0x1016bb80014625011a9fdc99d86aa))) JE)
private abbrev JG:=(WD 49 (mF 0x862852c8e) (WD 49 JD (jI 398731 0x102c852a5953c73bee3860e053f)))
private abbrev JH:=(mS 0x250707fe3c703c761)
private abbrev JI:=(mK 0x405a9063ae0428540c04446b3f7c1e2)
private abbrev JJ:=(WS 14 5 0x205052020b431e0c14)
private abbrev JK:=(WD 90 JJ (jI 665230 0x2c08d80c22d010342a616051acfd7b401022e8))
private abbrev JL:=(jI 529807 0x202e90cb9c870c5150604899d3fc0907045f)
private abbrev JM:=(jI 398991 0x1016a38b36e04283404106c7f799c801715e2)
private abbrev JN:=(mAJ 0x4058ce6b8b34e0c283404106c7f7bc1de2)
private abbrev JO:=(WD 48 (mA 0x86086a) (jI 398986 0x1017e8004b85111a5ffe984ab))
private abbrev JP:=(WD 39 (jI 398223 0x3be669489110cc4e94e8f93b813f) (WD 42 (jI 398610 0x106f1046fbbe28d8a040bac0a9dcaae8ff1c2c97089f) (mBR 0x1a260815003ca3a3e92002af)))
private abbrev JQ:=(jI 1475989 0x4f70f738cd4e95688fcf07e041f1690af2030b91d3c88fe13b0da5ce67d07c5a621a580b15507e8790de55)
private abbrev JR:=(WD 90 (WD 40 JJ (jI 668561 0xa1181ce0067f0a45b9000154063e006dbb022ed78117)) (jI 534157 0x2011db010203605048681e351fa3951a2))
private abbrev JS:=(jI 664719 0xb08c23fae05a8342b9162090e7471fd3992b824f)
private abbrev JT:=(jI 669075 0x3817bb90f82131be43e2634017490684f908e3fdf3731f6a76)
private abbrev JU:=(jI 1201556 0x17e08fdc5fa3e5d9a790bf88e374033c84f95e01be130181c4f89e7f8cf317f6f56)
private abbrev JV:=(jI 263688 0x741af2948dfffede52c)
private abbrev JW:=(WD 95 (jI 1074578 0x17831f6b6a24dae3ee4a40465060663fc341f4de4b9f71cb2f7297e2496) (WD 41 JV (WD 105 (jI 398734 0xf83efb9a8c50ee65bf293d1e3869f79) (jI 263565 0x87d80010fd70f4f996fa97dbcb79))))
private abbrev JX:=(jI 1667 0xc78)
private abbrev JY:=(jI 804370 0x58972a601d40b733ac4641c89b1f2657fb818e9bbdb3e25dca832)
private abbrev JZ:=(mA 0x8ca870)
private abbrev Ja:=(jI 935569 0x5e0c786e3345780f0a6a801b8450a600dc3d199fdc517bc5f3419)
private abbrev Jb:=(jI 529550 0xe1708bef23a88f338c20433c747e97824f)
private abbrev Jc:=(mA 0x86a87a)
private abbrev Jd:=(mK 0x405a60f0101035e19131d1fe020bea)
private abbrev Je:=(WD 45 (WD 53 (mAQ 0x1016dc13800105541aafdcda987ad) (WD 53 Jc (mAQ 0x1016f380015a2501196fdcda987ad))) Jd)
private abbrev Jf:=(WD 53 (mF 0x86a856caa) (WD 53 Jc (jI 398731 0x102cc66eda53c71fee78812057f)))
private abbrev Jg:=(mS 0x2586bbfefcc04c763)
private abbrev Jh:=(mK 0x202db8327702142a060226335fb840fde4)
private abbrev Ji:=(WS 14 5 0x2054525a0de3238c16)
private abbrev Jj:=(WD 111 Ji (jI 665230 0x16046f885188081a1530b028cc7eb83ffc01032ea))
private abbrev Jk:=(mBx 0x2016dc1901c43850a1503011333a1fc0449e4)
private abbrev Jl:=(jI 398991 0x1016db8b4ae0428340410677f7d9ca02715e4)
private abbrev Jm:=(mAJ 0x202c8749c5a370a141a020833bfb841fc21e4)
private abbrev Jn:=(WD 52 (mA 0x8688dc) (jI 399242 0x402e700012e0a13190ffeea0b2e))
private abbrev Jo:=(jI 656785 0x783e07f8609ff703d0404c8f23cca395f795e1198e4fb496)
private abbrev Jp:=(jI 525457 0xe0e1e11bdc1e082d1d9d303ce4ffad89b3a7e9016f)
private abbrev Jq:=(jI 533392 0x18bc237c35485d27929196f81b7595b4780de00b7)
private abbrev Jr:=(jI 263951 0x1079c642a5160744a0e2ab31feed4183513c8)
private abbrev Js:=(WD 41 (jI 398223 0x4fe669489110cc4ed4e7793c814f) (WD 45 (jI 398610 0x106fd060fbc628d8a040bac0a9dceae77f1c3c97091f) (mBR 0x1b260815003ce39de92002df)))
private abbrev Jt:=(jI 529556 0xa1107feb780229822c540388393a9befb835e65e5a016f)
private abbrev Ju:=(jI 1066644 0x65e2f369701fe5705f00608c0180479477335fe5e77f807f10a603fc1438c8f004acf96)
private abbrev Jv:=(WD 111 (WD 42 Ji (jI 668561 0xa11823e008ff0a45b9000154063e006a3b02fed78127)) (jI 533389 0x41108ff0886c525a3c653a029d035f8127))
private abbrev Jw:=(jI 664974 0x3ef4797ab1a030b0300f3a7f7c4f95701fa96)
private abbrev Jx:=(jI 668948 0x183a43efeb6a63c284c0205e2e2d8e8dfbfd04cf694824dbd2dd63065f)
private abbrev Jy:=(jI 131974 0x8dcc874fb415f)
private abbrev Jz:=(jI 803858 0x2c71c46f986ca8d74b8fdb637ee1bcd52535d8d1a9e57815f7032f)
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JF,JG,JH,JI,JJ,JE,JK,JL,JM,JN,JO,JP,JQ,JR].getD i JA) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(mA),(mAj),(mAB),(mCF),(mCL),(mBy),(mBi),(mS),(mK),(mF),(mA3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 5 4
set_option maxHeartbeats 280000000 in
private theorem uDxg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
 (M:0 <=  i)
 (U:0 <=  -i+e)
 (d0:0 <=  1-e)
 (a4:0 <=  H)
 (W:0 <=  1-i-H)
 (d9:0 <=  -H+e)
 (a0:0 <=  a)
 (j:0 <=  a-z)
 (d1:0 <=  z)
 (N:0 <=  1-z)
 (d4:0 <=  m)
 (a9:0 <=  2*o+4*g-m)
 (Q:0 <=  k+2*i-m)
 (w:0 <=  -2*d+o)
 (e2:0 <=  1+2*d-o)
 (b9:0 <=  1-y)
 (b1:0 <=  -a+2*o+i+y)
 (b3:0 <=  g)
 (n:0 <=  yy)
 (p:0 <=  k+3*i+T)
 (L:0 <=  1+4*T+π₀)
 (d6:bZLr a i m π₀ e)
 (a3:0 <=  -2*l+4*i+3*m)
 (b8:0 <=  2*a+2*i+4*R+m)
 (b4:bZJW a d o R g g₁ i e m)
 (A:0 <=  -g \/ 0 <=  a+2*d-i+e-m+4*g₁)
 (c7:0 <=  -k+2*a+4*R-4*H+2*xr)
 (b7:0 <=  k-2*a-4*R+4*H-2*xr)
 (b2:0 <=  l+2*a-o+4*R-2*g+2*yr)
 (B:0 <=  -l-2*a+o-4*R+2*g-2*yr)
 (J:0 <=  a-o+2*R-T-2*g+uu)
 (c8:0 <=  a-o-yy+R-g+zz)
 (r:0 <=  -a+o+yy-R+g-zz)
 (n3:bZPs xr yr)
 (C:bZPt yr uu zz)
 (s4:0 <=  rA)
 (d7:0 <=  1-rA)
 (h1:0 <=  rB)
 (e0:0 <=  1-rB)
 (f4:bZN3 uu rB)
 (j8:bZIO g)
 (n9:bZIO H)
 (f6:bZNQ k i)
 (g8:bZKd k o i R)
 (k0:bZIe k o yy R g rA)
 (j6:bZJ8 k a g₁ rB)
 (n6:bZLs k d xr rB)
 (ubc:bZHH a e i m k z)
 (ubk:bZMB e g₁ o d)
 (ubg:bZMC e g₁ o d)
 (uhH:bZJE yr)
 (ub0:bZMD R T)
 (udU:bZJ9 R g₁)
 (plusextra7213:bZME g₁)
 (pluspolar62:bZIC o g m i a R)
 (plusred:bZQG g yy)
 (new73q1:0 <= e-i)
 (new73q2:0 <= 1-e)
 (new73q3:0 <= a-z)
 (new73q5:0 <= 1-z)
 (new73q7:0 <= 2*o+4*g-m)
 (new73q8:0 <= k+2*i-m)
 (new73q9:0 <= k+2*i-2*mc)
 (new73q10:0 <= 2*mc-m)
 (new73q13:0 <= 1+2*d-o)
 (new73q14:0 <= 2*o+1-a+i)
 (new73q15:0 <= 2*o+y-a+i)
 (new73q16:0 <= π₀-4*m-4*i+e)
 (new73q17:0 <= g)
 (new73q26:0 <= a+2*R+i-mc \/ 0 <= a+2*R+i-o-2*g+m)
 (new73q27:0 <= 2*a+2*i+4*R+m)
 (new73q40:0 <= e-H)
 (new73q42:bZKY uu o g T a R)
 (new73q43:bZI4 yr o g l a R)
 (new73q44:bZMZ zz o g yy a R)
 (new73q46:bZPC yr xr)
 (new73q49:bZNF zz uu yr)
 (new73q52:bZMO e g y)
 (new73q53:0 <= yy)
 (new73q55:bZLy i l m o g)
 (new73q56:bZQY m i l)
 (pd1:0 <= deepRem)
 (pd4:0 <= R-T-deepRem-Pay)
 (pd100:0 <=  Pay-(0) \/ 0 <= (-32)-R+T)
 (sg2:0 <= Sec+2-g₁)
 (sg3:0 <= Sec)
 (bad62:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (extra178:0 <= (0)-(R-T-deepRem) \/ 0 <= (R-T-deepRem)-(64))
 (extra179:0 <= (0)-(deepRem) \/ 0 <= (deepRem)-(32))
 (extra181:bZLA R)
 (extra182:0 <= (-1)-(d) \/ 0 <= (d)-(0)):False:=by
 exact ubP.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  jHB
  (WD 46 (WD 45 (bKA 0x159104b31536184f5717863c4e8f81e291820f806e228a601b9b46a3ee397e0bfb0c00722c80721ec29a29a198061f7863c2e9781e291820f806e228a601b9b469fee23865f82fec3001c8b221d878f3000068302838e8166b52044863549101b1362b005536ff930a0a2284aa920084a8072ac907a1ef863e398c740491bccf24404c578a5f3394e4fd1e278bb29e4bfc42540415648400e2fc11facbf27cbb22f1d7f11c6e8067909f2bc037c2603039bf13c5f11e5afeceaa024ab2825070a04c150c91185d9823f7577247140462066c3a5e62606ef0200063c0201248330ecc32fcd2635627e07e1621f01f3a7f56560c18900300186b1c18071a0535e82e532d63371087434812008da32f399f6e4301c1b0139dba4d800c45951083e02f836c5a40e012117071173a3f40c13c08c3702c00512c88621d307755c0be3924486a609c3c220d1d1fb02824068a60028d644330e883c37d0f169c0c1c05bf4e6128e78c04360551e2e1c2e8fe825d4f9ae0c3e0144a2c21874e6660608b669235c518230a21e03ce9fd72a0c72d800a258f0b838b046bcc967cd8e1b8099a7399fc52cb887a57c00512c785c1d30775e07073bc22240b85c0e3301b0f0b82b9d1fb028298f9cbe0028d6543c0e25) (WD 39 (bKA 0x15a58a998c17c18fe6b431c01b09da2a99fe817c8120752e18ddfd7fb9f14a8bf4e30109543f5e2f063f35834c0982111549fe02f20403a2c81bbfafee78a50bf1d88422a020cb242107b04742c7aad9db0168002d2838202048da7d7be5b711500a25920d03d811e2415b29ce9c164100e0f8e20c884088da7d781ff9869e2aa86a9d99104940c6c621198234291a88649d0202f0280a36bfe2f22417c089f8051b090761c6c5305de3807eac1189527c4e4871a49cdc7602fd5c3691ab04fc030ce483c0f2d80ba5858abc778086013c3c061b1bbff3f837ce139f9a9a22958f2a40de7f861e700206890683976928280c00d9fe087d3413f8325f02f8405499d60460259b06091566cfeb0ee6121ac13fc0209648340e15) (WD 43 (WD 53 (bKA 0x28291542548ad682899d819bdfb7b380b000f051f006058c090389c1b03393face0750231cc29a61b8c05ee9934514f1e042676375f3e87867380a01605ce5a160028964c370f0dd0a0030f4417047a708ad98ebc05c3032a66031782c6cfebccbfac44e05e55e0a043f00c359410839d30171606c68a5422163626367fdd9ce04581739685800a25920c83882c1cf88280129023072bfea07076a1c0c78030a480561e78c1817a23a8aae06134984808d9ff66e701427bc60276f044fa0449036ff33a416f700080b160f07808d265270329011e0b1b4fb738e07703ccf043f00825900bc3a129159eb23244c2c8c880b104a060a3bdfbc7ee0c02efec8c8b023910f50ac0202c787f648b2bf96c00622c584e1d48acf59202ef8182a792810e0fde9d9c6400141b831b021f852dc8d90a01190d3b0553b248c052707e5e9f66c6500815069c16323821f80722c88781d89888178010adc08652351f74bf63f9dc10fc0185638280e348174860215b810c37bf74bf63f9dc10fc0185638280e33) (bKA 0x52b4607391d0a50c004d73780040086a7ff0290463a85a2f2f2f080bf4002202ca808d2fff541d58030b458441d81c88583de0280b24d2697b829ee1dc0af80309c684c1c702fe8044ac281868d2fefa80eac0205a2c230ec0e5c0bfa0112b08a08314d2fefa4000eac0205a30260e84c9657202b018859abfee02ed00e1d420104d1411076c6053e045f2cd04564741e43a056f004040c08c3c51e8018c0329c07351ff80e989c1b00403450461dc009e001a63015739a8f9c09c422c0200628240ea888d59b6372f0f2653133a1eeff22087c020122c210ec4850a012d08747b807f2343e7043c0184e34230ea888d59968083f8eb842be5fc3f95b59e33dd0fdf7ff31c217c0285438320ec6142804b421d9f2343e7043c0184e301e0f4cb088b4ea9544b6880b0a02454059c0a2e359fb8d4e01540fcf4235)) (bKA 0x1104b315182f2f2f470ebd0000059d63023a5ec84e6272580ae737f61f834295923d2ec00722c907c1c5f063f18e52baa5468204120480e445a3431d3f9f0dd8254582220e930109543f5e3c37c177b9bc1e8202747379101e39bfe370997c8fe4c4402be01889241d0717063f0655e35c0b903036224680a81cdfcc3402316e22fa4c10d500e55920f43af2f2f23c3af1d907581d6132d71f24dc4f8cf14de737f70cde168a67219d29fc0082ac90841d7c31f69c95809fe1bc05f42002393e5d873bef0fe0cc527917e9f848540415648410e33c66f3a02af49d9c051c780d740ed8cf5f1cdf51ccc1132a6e8a3ca4e5e02be024892423871e0dfb981eab8de079040272396839dff0dc1317c47e9f08950c93850215)))) (bKA 0x16159104b315361819343a1b305def33b874472ac15264850dc7f12f9c9fe8480491eb77878022580af8072a4a88c1d6a097063f25517ccbe0b84c15a2ac488ace29b393fb83100e2640514be8c80509aa8072aca88e1e84417fada008a608b1500e20e4aa727da522ee8b98057c0205250350edc8f9d7c177ee13d63f08fa76b2015a26f158e3190338addce479e123a5e9dc53804f8fc04f6bd48015e024e72e2c8779bc1775f3e0f45d2806830186f1e4a3d2bce477c568f8b80bef809eba280af00c03961183cb13077c998c09a20132265405cc0da7d530b42364a80512c80601e2cb40b88093f02400891a206dbf5de132a8030ac704c1e281445af559104b31519362d411631c1777655178b245615326b34e2c6f9c9f046921204013d7808e95b00af00c439611438e1bc187f23e1d080b870a0201220c23e0c9caf22e6697e28d00af8051a4a87a1f9c006071990e81f39bfe334af18541dbe80b8803ffc4c04800c0c180804640039822737f8c9398aa0104b281b07028884c2d9c147aab8990ca0204a8021b951d1f5b701043e01009221887501411b3f9c06fe95f1a202085c4128d8973a3f4acaf83021f00a34920dc3a97a31))
  ⟨(_zz8 (_zz5 M U d0 a4 W) (_zz6 d9 a0 j d1 N d4) (_zz5 a9 Q w e2 b9) (_zz6 b1 b3 n p L d6) (_zz5 a3 b8 b4 A c7) (_zz6 b7 b2 B J c8 r) (_zz6 n3 C s4 d7 h1 e0) (_zz6 f4 j8 n9 f6 g8 k0)),(_zz8 (_zz5 j6 n6 ubc ubk ubg) (_zz6 uhH ub0 udU plusextra7213 pluspolar62 plusred) (_zz6 new73q1 new73q2 new73q3 new73q5 new73q7 new73q8) (_zz6 new73q9 new73q10 new73q13 new73q14 new73q15 new73q16) (_zz5 new73q17 new73q26 new73q27 new73q40 new73q42) (_zz6 new73q43 new73q44 new73q46 new73q49 new73q52 new73q53) (_zz6 new73q55 new73q56 pd1 pd4 pd100 sg2) (_zz6 sg3 bad62 extra178 extra179 extra181 extra182))⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem uDB1 (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (red72:g₁=0\/zd=0) (sec72:(g₁-zd)%2=0 /\ g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64<=Pay)
 (sec:ℤ) (secMore:g₁%2=0 /\ zd%2=0 /\ g₁-g₁%4<=sec)
 (common67:bZOs d g g₁ P)
 (hard72:e=1→i=0->∀ j:ℤ,o=2*j→m<=a\/2*m<=h)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1):
 0<=1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=u2m r pr (R-T) (by clear * - rootLoc;omega) common67 strong67
 have use70NrFourthFlat:=u5I r pr (by clear * - rootLoc;omega) common67 strong67
 have use68NrFlat:=u5H r pr (by clear * - rootLoc;omega) common67 strong67
 have use71NrEighthFlat:=u5J r pr (by clear * - rootLoc;omega) common67 strong67
 have use65nr:=r65nr r pr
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>hard72 en iz d
 have base72:=uABi r pr red72 sec72 (by clear * - rootLoc;omega) common67 strong67
 by_contra! bd73
 refine uDxg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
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
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - yr0;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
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
 .clear * - tw;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nb;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - eu ex na nb;omega
 .clear * - eu ex na nb;omega
 .clear * - ex;omega
 .clear * - r32;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r29 r18 r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - sec72;omega
 .clear * - r20 r8;omega
 .clear * - red;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r11;omega
 .clear * - ;omega
 .clear * - r15 r18;omega
 .clear * - r7 r6 r13;omega
 .clear * - r7 r6 r13;omega
 .clear * - r23;omega
 .clear * - r27;omega
 .clear * - r21 r8;omega
 .clear * - r21 r8 r10 r9;omega
 .clear * - hh;omega
 .clear * - eu;omega
 .clear * - ey;omega
 .clear * - ez;omega
 .clear * - tx ty tz;omega
 .clear * - tu tv tw;omega
 .clear * - r0 r13 r29 r27;split_ifs at r29 <;> omega
 .clear * - yr0;omega
 .clear * - r12 r8;omega
 .clear * - r10 r8 r12 r9;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rGG secMore sec72;omega
 .clear * - rGG secMore sec72;omega
 .clear * - bd73 secMore rootPaid;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrSec273
section ProofsCompanionNrSec473
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ubP
set_option maxRecDepth 19000
private def bKB:=tree85 WD (fun i=>[JS,JT,JU,JW,JX,JY,JZ,Ja,Jb,JV,Jc,Je,Jf,Jg,Jh,Ji,Jd,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz].getD i JS) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(mA8),(mA0),(mAj),(mAB),(mAJ),(mBi),(mBz),(mBy),(mA),(mS),(mK),(WS 14 7),(mF),(mA6),(mAW),(mA3),(mAQ),(mCG)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 6 5
set_option maxHeartbeats 280000000 in
private theorem uDxh {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
 (M:0 <=  i)
 (j4:0 <=  b)
 (U:0 <=  -i+e)
 (d0:0 <=  1-e)
 (a4:0 <=  H)
 (W:0 <=  1-i-H)
 (d9:0 <=  -H+e)
 (a0:0 <=  a)
 (j:0 <=  a-z)
 (d1:0 <=  z)
 (N:0 <=  1-z)
 (d4:0 <=  m)
 (a9:0 <=  2*o+4*g-m)
 (Q:0 <=  k+2*i-m)
 (w:0 <=  -2*d+o)
 (e2:0 <=  1+2*d-o)
 (b9:0 <=  1-y)
 (b1:0 <=  -a+2*o+i+y)
 (b3:0 <=  g)
 (n:0 <=  yy)
 (p:0 <=  k+3*i+T)
 (L:0 <=  1+4*T+π₀)
 (d6:bZLr a i m π₀ e)
 (a3:0 <=  -2*l+4*i+3*m)
 (b8:0 <=  2*a+2*i+4*R+m)
 (b4:bZJW a d o R g g₁ i e m)
 (A:0 <=  -g \/ 0 <=  a+2*d-i+e-m+4*g₁)
 (c7:0 <=  -k+2*a+4*R-4*H+2*xr)
 (b7:0 <=  k-2*a-4*R+4*H-2*xr)
 (b2:0 <=  l+2*a-o+4*R-2*g+2*yr)
 (B:0 <=  -l-2*a+o-4*R+2*g-2*yr)
 (J:0 <=  a-o+2*R-T-2*g+uu)
 (a8:0 <=  -a+o-2*R+T+2*g-uu)
 (c8:0 <=  a-o-yy+R-g+zz)
 (r:0 <=  -a+o+yy-R+g-zz)
 (n3:bZPs xr yr)
 (C:bZPt yr uu zz)
 (s4:0 <=  rA)
 (d7:0 <=  1-rA)
 (h1:0 <=  rB)
 (e0:0 <=  1-rB)
 (f4:bZN3 uu rB)
 (j8:bZIO g)
 (n9:bZIO H)
 (q9:bZIO rA)
 (f6:bZNQ k i)
 (g8:bZKd k o i R)
 (k0:bZIe k o yy R g rA)
 (j6:bZJ8 k a g₁ rB)
 (n6:bZLs k d xr rB)
 (ubc:bZHH a e i m k z)
 (ubT:0 <=  1-i)
 (ubk:bZMB e g₁ o d)
 (ubg:bZMC e g₁ o d)
 (uhH:bZJE yr)
 (udO:bZNR a z)
 (ub0:bZMD R T)
 (udU:bZJ9 R g₁)
 (ufF:bZKv yy g g₁ rA)
 (uzC:bZLv k xr rB)
 (uv3:bZKn yy g g₁ rA)
 (plusextra7213:bZME g₁)
 (uce:bZNB a z)
 (ubb:bZNC a z)
 (pluspolar62:bZIC o g m i a R)
 (plusred:bZQG g yy)
 (new73q0:0 <= i)
 (new73q1:0 <= e-i)
 (new73q2:0 <= 1-e)
 (new73q3:0 <= a-z)
 (new73q5:0 <= 1-z)
 (new73q7:0 <= 2*o+4*g-m)
 (new73q8:0 <= k+2*i-m)
 (new73q9:0 <= k+2*i-2*mc)
 (new73q10:0 <= 2*mc-m)
 (new73q13:0 <= 1+2*d-o)
 (new73q14:0 <= 2*o+1-a+i)
 (new73q15:0 <= 2*o+y-a+i)
 (new73q16:0 <= π₀-4*m-4*i+e)
 (new73q17:0 <= g)
 (new73q20:0 <= 1+4*T+π₀)
 (new73q25:0 <= 1-y)
 (new73q26:0 <= a+2*R+i-mc \/ 0 <= a+2*R+i-o-2*g+m)
 (new73q27:0 <= 2*a+2*i+4*R+m)
 (new73q39:0 <= 1-H-i)
 (new73q40:0 <= e-H)
 (new73q41:bZKG xr k H a R)
 (new73q42:bZKY uu o g T a R)
 (new73q43:bZI4 yr o g l a R)
 (new73q44:bZMZ zz o g yy a R)
 (new73q46:bZPC yr xr)
 (new73q49:bZNF zz uu yr)
 (new73q50:bZNF uu zz yr)
 (new73q52:bZMO e g y)
 (new73q53:0 <= yy)
 (new73q55:bZLy i l m o g)
 (new73q56:bZQY m i l)
 (new73q58:0 <= i-b)
 (pd1:0 <= deepRem)
 (pd2:0 <= 32-deepRem)
 (pd4:0 <= R-T-deepRem-Pay)
 (pd100:0 <=  Pay-(0) \/ 0 <= (-32)-R+T)
 (sg2:0 <= Sec+4-g₁)
 (sg3:0 <= Sec)
 (bad62:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (extra177:0 <= (0)-(Sec) \/ 0 <= (Sec)-(8))
 (extra178:0 <= (0)-(R-T-deepRem) \/ 0 <= (R-T-deepRem)-(64))
 (extra179:0 <= (0)-(deepRem) \/ 0 <= (deepRem)-(32))
 (extra183:0 <= (24)-(k+2*(o-2*d)+2*R-2*g₁) \/ 0 <= (k+2*(o-2*d)+2*R-2*g₁)-(28))
 (extra191:bZLA R)
 (extra192:0 <= (0)-(g₁) \/ 0 <= (g₁)-(4))
 (extra193:0 <= (-1)-(d) \/ 0 <= (d)-(0)):False:=by
 exact ubP.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  jHC
  (WD 49 (WD 48 (bKB 0xb89042e05900657da83bad9433b0883a8f41ea8a014232a008073fe92e016c76175653ff074ad7a8ef4a9640146c282103e90a9e07d8326600405d5d214c20804666ff20120741c85f3de998c8661e223a059b94a11b18f524406c4d8ac0154d47e4f28788e12ea500212c01cab241e8386848280992d1a2430be3061eeaf048e2808c40cf873fcc4c0e1e44000cf80402490660ee18083fce2635627e07e1621f01f39ff56760c19900320186b1c19039a0a7da276b00ffd9db908e8d209009b4ebce3fb7630386c09e1bd180cf806224a8840e300bbe6be59403802210b81c2ae73bf40604f0114b701320144d221b0393077c5c0b821ff28890d4c13878442a39df6050480d34c8051ac886c0e903c37e8f16dc0c1c07ff4ea128e78c04360551e2e2c2e77e825dcfaae0cbe0144a2c2183a9381818200fff3891ae28c118510f01e73feb9d063a6c80512c78620f608dda100ffdf3e386e02679ce3ff1cb3621ea5f20144b1e1803898ec0e7e1c7013fe452172e1d983679725ce77614539c03fae06780519ca87a0e29) (WD 41 (bKB 0x2e5a163840128c80908076b21ce697a85a83220e0342860391adfb2f298ea8e08cb591cb00832c90860eb047b2c7bcda1b0168002d2838202068d2fd7043fce6e42c0144b241b83ac04760815a24e42702c4100703e1c40c84204234bfafacc227494b006234907c0ee090425063f662022fc274526a2329d040bc140a34ffc043f934338123e0146a241e038d8a60fbc7011d582312a4f89c90e34939aaec087abc6d24560a780619c90780f6980bb3858f3c878086013c3c061b1adff57847d21393dd5d114f4895206b7fdd13480103448340e61a4a0a0300349f82ef51053e0c8fb0177d009d990b010c0258d81812156693f585a8c12117485e2e15) (WD 46 (WD 61 (bKB 0xa8ac628cb549b505133b03363f746c016002e0abe00c0b1812038c41b0337bfb1e076822ae65956d04602fe4c9b48a79302133b1acf9f93c73b00500b0ae72d2b20144b261b83c4142a00c9e905c08edf0455f6217805c180ca8cc030bc0b1a2fd792be9615380bc55e05460186d2822039c8c05c583bdb49708858d898d17f027fcec022c2b9cb4ac80512c906a0e40b095f081400251010e1c2ffbe0b81cd25f200c2b201603df191817da3ad2b606134984808d27f021fdd80286f80c8548e82afd022481a8f8087fb81f0720080b16108388045b9122b018a4021e058d2fed871804b80f19f18547e8cac637db46a5a65b46a202c61781828eafef7fc6320b9bed1ad808e32145056008058ec7f63450af8ecc80623458520eac637db42016f603029cc52021aefde6e87168000a0ae061b460104d22190396ed2802318cc5815396288c02935df979be86c5a80202a0a9c0b0c8f1807234887a0ed4d4202df0082a58083148cafee6bd313e3bc6111794880b6e0c020a96020c355fb9af4c4f8ef18445e33) (bKB 0x2b6e6f342ae5542b434012df814610292c611181c42b41bc0c33c6e43d00c9ea9b9bcc8c8c90584ef00882ea18c87f83cf8e05de00c29161203b42ac2c2770140592007f2643b83aee5dc0bb80309c68500fc2e13bc0a5650cf190f783cf0e05de01029161283b42af0b84ef0295914472990f783af04381778040a460500e8cd9b57702b01885997fee0afe0161d460104d141103c03372c82c1a0102a2471dfc288f2e00203860460f49d9006300629c03994ffe05cd0910800100f141283f000c403180314e01cca7ff02e686900403c504a0eb490a2e1b1b97879329899ccf79fa1047e01009161083a690a14025a10e777011e4e87ce08f80309c68460eb490a2e02445583ae040af85fc0fe15b167833dccff7c9fe5478c0142e1c1a03a6c2850096843afe4e87ce08f80309c603c0f1b90f40327e52f24249ca2ad20ef202c2819750171028b8cc7ee4db005683ebe7a39)) (bKB 0x9042e058c8c8c900eda8645c0e3c39cbd440a8d3280dc14c0a007684cc57607b32ffe7528853446e06d0d5312be54264253f960638665f0060104f202c1082107a11c5381b197fcd7188b0281b422f29cc806234a88a0fad943264b871e33819fd442a214fe506e298500ed266aec3d996fce59c123f129a8dc369aa695fa840cbe01caa2c2a038b0c713019fc0604009fe41621108f48ea70d8cb7994c0a7cd161436917d380cf806224b0900e23a4cba8642f87e2dc2828725615c43f058078cbffe02fdbe28cb18202c0188d201c03903f0f0209172c6c8a0123002040cbff809da884463dec85c2fad9432657c1f1ae1414392b0ae21f82c03c65bff037c3f53e28cb18202c1987a07e0e0c122e58d914024600408196ff0330f52884463dec804134986e0e221301a4c3a86458ef3e18107fd10bc97da6b31fe096143fb898f34f49f50500b3e0144a241e038f83bc3e06153601b0428a2085e1178d4663fe03b6e06862e21728f844b0061b4a0840fad94326458ef1e38107fd10bc97da6b2ffe1967c123fb898f34f49f50500b3e0144a261f03be0ef0783854d806c10a288217845e35197ff81e0fb2e06862e21728f844b07aee2212bab20a0235)))) (WD 47 (WD 46 (bKB 0x908cc2e1c1b7aab9190ca0204a8021b9d1cef5c701047e01009221883aa50470f811fe049f4af95101042e20946c6b9cefa6657c1811f8051a490720e8ad207) (WD 36 (WD 56 JS (WD 22 (jI 533908 0x405e0028fe2e024006060c040232001cc11393fc84acd56) (WD 26 (mA3 0xe780181c6643a07ce4ff90d4bc616) (WD 64 (jI 664724 0x261d841fcb382710170c302026c98433c15383f9f42a9f6016f) (WD 48 (bKB 0x3232323c694428e0fbe3c56547088905182605a5a1e891ce5ccb7c40a3d6df8220d00aa479473180b78072a4b89e0e8ff372c03585f088c15046335fc7b3c1d85460080c00e511b40188d201c83c71d707de6e31eb1e08e406a708f4f2118a88c71fdbcecad6020c03aa3e5ac0d7807224a8900ef8f8d0d1a85e31e61e0ebecc54d57c0bd44086c54d808d0d184aaccaf8782bf1394d359029a5f97d31b02de020092c2a03eb650cba170a3c4e35b90668304bf97b90a220b1de69703b997f394e04debf39bc12c14a09b029e7b3080b78082a4b0ac0f638c61879fce38d6b84b88c38ea5a5a2deca7e1ac3091f1589ad53a611eabce138c0b3e0180a2c2703888881ac1ffaf8aca8e11118aa0ad511ec141479bff59ce3772682002a91e7e3500b78072a4b0940f7cf171a5a1b74b23b212ffac3ad3105049ad56c74d9afe6a66f83b1286682482802ad2be80180c282403afe86820e8d27f64814fc1c1c1800a4d0405e34353c61c3e3fc12fed6d8b1b55c34b0139296d5ff860dbe8a4b86a678b3e87d0345769e80d3e01caa2c2a03d87187dfe70e37c00e32552cb3ef683f97e0a4263863c03a608f4c2381600603090840e50883ff58cb0100d4b759a0f8107cb194412815494c02de01029281b03b4343a170a3c0a7a0cd06097f2ef781712424446a0b0ae54b85e389eef39b88e6940a504dd5e9f46680b7808324b8ac0f61c6053fbc7bc12ff0f1c1d6b825a2307078966a55c27f513b1d30c31d167438775574d467180b3e020ca2c2b83d0460ffaf36b60a40a836966aa61c4bce0f55738e84281402bd804f4ed005b80621cb88a0e726de1e392735f84271c0a9680040c1a1003bc343469186fe3d88e827ff372c150f1d141e695b33fe0abf7dd65557cd1d02cf804128a8800ebfd9108c333fdecc1e0f06804a60c2c0104d1813038d106ca871bf878771a02a618b00412c58420e20f136f7a3caa71dfa102710d0a82f7e0104c161383c63ac207c358e08e0a0c340ab2d1e13f37fe04678bb316a9c81d479526500b7807024a08c0e2683a411fcd761679b0268814e408e44d326813458e1fd34f2659502025cda50ce6c01c4b2a258388c1af42c137c7963811a0c0158078d190f8419171c2f9b3c72c7107547698b00702c988c0e31) (bKB 0xa4c8c8c8ecbc28c3ac19fc584df8f4831af29678f3af1eb8db1af705f76a5a506b5e33410ebc69be123e01c0a2a2883e932ea281ee1f8121262412534bc2389f030331ff80a76b12140215b8d0681fad9432c338e079e8529e1882803c118ac663f09e78127cdc08451f249802de014492e1f8388bc2c3b59c60cff057f465ac01ff9cb97ed714dc27a7084b55699e18b95b95c247805120a8840ee905a4c2e2dafcfd61c748e14ff4d12d10037c31db79c27ed84f9298619698608228af8ab92ba658e0580180c2a2583ea2ce0c370dd81b2398836206db23e0870a71632b5331fbb5534117725118574a570638b00a3b4909a0fad94325c71c6c097fc7e097f4f12f101bf8bf6bd65ff65b048fb76277a719068afcabd2be65ce00b3e0186a2e298388c81efdccda64419c27c43c2e03fe31dc2c78030a078540f05a4c2bb447160a207335fde758050de19c681025a2062c0102d201803b6b7190a40a414f254137d7969814a0a0578c69139811c2f9119b23523310955350d114b00702ca0920e681a037cf8137e795b83486067a179b070bee1b724889c4a537537132c0188b262083c82906798c26ff32c60a5100731ce4fcd9384fde44c919310ce6bc99a611c16005030a88c0ebab24a31)))))) Jb)) (WD 46 (WD 36 Js Jk) (WD 36 (WD 56 JS (WD 22 (WD 90 Jv (mAJ 0x405b05d011001090d081a8fe85d38d96)) (WD 64 (WD 90 Jv (jI 665232 0x260771c8e3013220098898a805c70697f4ce1f2719b16)) (WD 25 (bKB 0xc0a4e904ecc8c8c90ba4c23e0ffdda008515525738cb7c827f70557194080bb402de00c292a1a83aeace928d83ff36b052251034b4311111d3b32dea09fcc1f940806af440b7804024b07c0ee2daecc8c8c90ba4c2d0d03ffae3606210284c65bfe680420e157131576400c2e1e1683be8c7387dfed63650043fd6cfccb7f8287b512b3b1b186af3c057f81978051a0987e0ebab2acfcfcc8c8c902461eb087fa0e59869cd468820d38e0dd8edfbf2e14725d862cb46189044971c98eabf1415801c0c2a2883aebcb2323240ac343414146d50f3b55e667b0b07d03385c073d99c4fb307b0887a22059cf654fc80622ca8860efb9550ad0d004b7b6461eb6d1b7e07c2a31d7843fd44a174ee73ff0422641a838e4c8170281d386a7fd9006230a8940ef105a4c22fe71a36dfdcf0900050c09051f320ec7b69f059f71dae2cf8363831d3ff8553240002b52c0cf80412488620ebaf2b85dfbe322f5e731fc2c7586f381417be0104a1614038c2a04275ff0340107c5c80202c50380e4a1a43) (bKB 0x69057ca5a83bad9432c8c8c823875c36079f3b0095c35889a1451b01e1bb8dc4ca7ec5b151fa2024b4d40761050d7401c8b2c2683bb17863c3d30063f0101989441d09b8d864a653fc5e296f8ac848254110942220b0071acb08e0ead7071e19cd2417bf9a5385001001c89903509b8575653f9c59c5ddedcd940cc5a7c316801cac2a2683b923875c36991aafaf29cc3734f9104cbfec5b151fc8e4f052ccae63f89844b00722ca0880ed0d0c05e1c787cd5044a95825610ffe078f1b2d07e250c92f2ccd98ffc5f1627df3e2e08f82c59b926ea86401c6c322c03bf3f298fec7ad084a0b7f276e8606e012ff4cc7fa5e97c07ffa35aca5c34f099fe48a66098832f807228b0a20e28146091c7ed86310240b23467bf2148567d787c0a084c3263508c57320186d282083e90a941c187134505efd2cd8ab28bb998ff106be3c4595e2c17c38c1f84a42bc7c4ebc09d90072b0a89a0e221ea1a2d03407aba6a318a3c258ecc7f44b44b4423fe18691318678239e8ba3825e40180c2a2603ae0e3c339a6a89fd5ac118b38341de89f8b6f663f9c59c5b9d8c79c4f419c0ec1845e44c49d5a0072b0c0a80fe0df0b81e7d4b219c49050210743b0f4653ee2b8bef79a202aca01321c4bfc1bf0bc0f3e92c833c4882a08a0e439879194fbc578bf7be68c04ac900cc8072aca0880e224a3ec2f307ff607317e02f92970073a226a278296381124d27936077dc033b91ed613517fb802de024892c2a03b6d0883ff5bc0114c1162a01c41c9d4dffb5e65e537300b78040a4a06a0e27))))) Jb))))
  ⟨(_zz8 (_zz7 M j4 U d0 a4 W d9) (_zz7 a0 j d1 N d4 a9 Q) (_zz7 w e2 b9 b1 b3 n p) (_zz7 L d6 a3 b8 b4 A c7) (_zz7 b7 b2 B J a8 c8 r) (_zz7 n3 C s4 d7 h1 e0 f4) (_zz7 j8 n9 q9 f6 g8 k0 j6) (_zz7 n6 ubc ubT ubk ubg uhH udO)),(_zz8 (_zz7 ub0 udU ufF uzC uv3 plusextra7213 uce) (_zz7 ubb pluspolar62 plusred new73q0 new73q1 new73q2 new73q3) (_zz7 new73q5 new73q7 new73q8 new73q9 new73q10 new73q13 new73q14) (_zz7 new73q15 new73q16 new73q17 new73q20 new73q25 new73q26 new73q27) (_zz7 new73q39 new73q40 new73q41 new73q42 new73q43 new73q44 new73q46) (_zz7 new73q49 new73q50 new73q52 new73q53 new73q55 new73q56 new73q58) (_zz7 pd1 pd2 pd4 pd100 sg2 sg3 bad62) (_zz7 extra177 extra178 extra179 extra183 extra191 extra192 extra193))⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem uDB2 (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (red72:g₁=0\/zd=0) (sec72:(g₁-zd)%2=0 /\ g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64<=Pay)
 (sec:ℤ) (secMore:g₁%4=0 /\ zd%4=0 /\ g₁-g₁%8<=sec)
 (common67:bZOs d g g₁ P)
 (hard72:e=1→i=0->∀ j:ℤ,o=2*j→m<=a\/2*m<=h)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1):
 0<=1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=u2m r pr (R-T) (by clear * - rootLoc;omega) common67 strong67
 have use70NrFourthFlat:=u5I r pr (by clear * - rootLoc;omega) common67 strong67
 have use68NrFlat:=u5H r pr (by clear * - rootLoc;omega) common67 strong67
 have use71NrEighthFlat:=u5J r pr (by clear * - rootLoc;omega) common67 strong67
 have use65nr:=r65nr r pr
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>hard72 en iz d
 have base72:=uABi r pr red72 sec72 (by clear * - rootLoc;omega) common67 strong67
 by_contra! bd73
 refine uDxh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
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
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - yr0;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tw;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nb;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - eu ex na nb;omega
 .clear * - eu ex na nb;omega
 .clear * - ex;omega
 .clear * - r32;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - ;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 .clear * - sec72;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r20 r8;omega
 .clear * - red;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r11;omega
 .clear * - ;omega
 .clear * - r15 r18;omega
 .clear * - r7 r6 r13;omega
 .clear * - r7 r6 r13;omega
 .clear * - r23;omega
 .clear * - r27;omega
 .clear * - r24;omega
 .clear * - r13;omega
 .clear * - r21 r8;omega
 .clear * - r21 r8 r10 r9;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - ex;omega
 .clear * - eu;omega
 .clear * - ey;omega
 .clear * - ez;omega
 .clear * - tx ty tz;omega
 .clear * - tu tv tw;omega
 .clear * - tu tv tw;omega
 .clear * - r0 r13 r29 r27;split_ifs at r29 <;> omega
 .clear * - yr0;omega
 .clear * - r12 r8;omega
 .clear * - r10 r8 r12 r9;omega
 .clear * - r3;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rootLoc rootPaid;omega
 .clear * - rGG secMore sec72;omega
 .clear * - rGG secMore sec72;omega
 .clear * - bd73 secMore rootPaid;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 .clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrSec473

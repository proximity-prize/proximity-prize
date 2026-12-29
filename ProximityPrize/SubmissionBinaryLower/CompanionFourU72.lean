import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGW1,jGFn,jGy0].getD i jGW1) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wBu),(wO1),(wBB),(wEf),(wAU),(wAh),(wRb),(wBn),(wGP),(wYV),(wAt),(wBz),(wb7),(wBy),(wCF),(wAo),(wN9),(wQH),(wDO),(wHn),(wAw),(wDq),(wSk),(wHY),(wDB),(wBT),(wDz),(wCb),(wMN),(wLV),(wId),(wDR),(wQP),(wBf),(wBg)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 6
set_option maxHeartbeats 14000000 in
private theorem uDwl {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (g6:0<= -g)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (a5:bZC7 k l s a d o z i H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (plusuu0:bZHr uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAi
  (jP 43 (jD 262789 0x39803bfe0af) (jP 52 (bKA 0x1c2d5eb11bb09f008e9fc07f61177e3bdb141354b095b89be91ba86258e4ac6ec727b174d6029e6c08f80a41c909e0754d313265804e827c0b591e4986f011ae49f1076093ca3293e3b92b1d1f23f1342a428057c3f739a1db63b0214442610d7df0d8e3798bfb602c14b4f0a0b1900af868d751a0ec59665084288815c96698e678c52ed00903b03d194af819f0d19f26d1b9173f620852965080721c637824968e4792e56a8a705d00a107035e1db1ed0bb231042b4d382c496274a88670d0ce67bfcd3edb81342cf556057c394ff6c114238557912c3b027b18c012c84d974421298bc4b1c8f6ab2061e1ab3f9439d12f1e8480b0dea00478c1505562ea956723d3e4e77f495f71408fc3b4faa6989932c0a9415383eac98c9b4396032f61800ea0ca4242cac4a61637646f1c6f095131e1da0dc83602be2637f43b6c760428884c21afbe1b1c6f5e5fdb0160a5a785058c8057c346bab41d8b2f4a10991b03f92cdd14c727d14afda035f0478f261c0cf86acf9368dc8b9fb104294b2840390e31bc124b4723c9b2b545382e80508381af0ed8e5a17646208569a705892c4e9510ce1a19c9f244ffadc09a167aab02be1ca7fc3d16eb2011604e50593d52232c9cbfcc14960b3c295f8a1909d8c859b00ba4191036b034d319d0f368bc584815f85eb764c84866ab1d1f10c0c0c30700d8783c12231cbf90cd995cd3e43057882dcccca2b1b10c02a1860e01b0f0782446397f219b32b9b7c8662f141b546a72490447600060448672ffa353286e3790a54ffa3696a482bf45f923e51e178970901203e849142389ebf6479c7e13e0afc3b4fdaec23a2d0e3781cc5c220d00a45ab623926723d728f2d057e1725ec34f0e031c445e299806f604477ec872c5c0d60b70a670f9bdf9e80cf1a81ae1d23f12ab9804c97968e248370105fd03a06b8b62a787614c158e4fd3ce8f52882543843b2645a0e16296288810110c1c0fc323c0be932111fd555ad9228151430e3fe4c059ae41a3be6cd99820e42cc1583d2078c55935c1d6c3f03f1c4fed1fe0790b860a5829737988766f28b42446e26c284a1ae1a0d1c4fae7a0d0b702e05e6180b4cec9915588a652e4bc5888e6e80b09601c71fe6712c423916e04180bf168110f0a87a5f5aa2c2850051334190516389f2224a420c07283550a0ae62945e24e9cbfa749830762a0c13d28bc4ad38ff4e93060ec541623dcc02e94ab6620a1260206088b212e27654616224672febc6246cf456a1b0fe375ac1105795c1700874e27e811fc703ee3787e130160cf561aea868371d62e120af2f0780874e27e8239f381fe31f1a0b005c33d465bd50d45e356c2008fe5288b88d189c263581c2419c8fa8c4e30ec59b039c0cfb0b6a1e09c4ea978842c17093b0df8c44b0442b0c4713e662f28fc0e8abe8320fa3a2bde4391cc5c220d00a45ab62392672fe335def0b415f860175b5688f1006e55fdbf0c81ac741d0424a8ea381ebed754782df0cc1e57) (bKA 0x69e0f23e78c12f8082881a890000092c35f45c17804f05c478e1fcae72b33683b2ff0b96ac6264c8647457011485069c4c15c9c1a1ee71fe037c6c246ebe42d33ac83b1658a26e000b12cb05e239cbfc38d301e4fc851071e478963d8a0281320c7148220a8460085e0b8e4fd58c47b44da0cc6f91c4a450ea5788834144045e0d1c9fbe920549341447c723c4b32c05154bbf1483609488c010bc123393f3f1d8a4f3868348bdab1899321602bce9b02a9498d0e9628faa72eee387d07735940ce027d1c0cf0da1eb55658a26e000b12cb05e238e38ff38e34c0793f21441c51e8b7be41883a8763e53c4f957148210528a127272fe398f7be0b3c377fb264702deeee07479c9f2a7e624f1e425271fbd9f5c09700b819e01407261c01c71be04fafbea6dc5e166acbf28cba7888c8e3ff3765e04b805f033c377b8c05bf35c152d9392e6f309624b9b671ff36dc04fae06785cef64c864745704160d026c338a8298602c4e1b1cbfa795c0be42d338c57dc033af62c684d99d514cc169cd8e5f4c0cf5c2e06785eef64745704160d0220fe2a0d61842c4e1be72fe9e5702f90b4ce25)))
  (_zz8 (_zz8 w m2 D g9 j c6 b3 e0) (_zz8 y f7 t p9 f3 C d6 r) (_zz8 b6 x g6 J u a1 h6 c1) (_zz8 a9 n rowX63 I a0 A P c0) (_zz8 N k6 e4 h7 e8 L a5 d3) (_zz8 h b0 b4 a4 c5 g0 d5 e7) (_zz8 a7 j0 score62 ubc unX uoX ub3 ubn) (_zz8 ubd plushirestZ pluslorestU plusmiY plusplX plustail2 plustail75 ⟨plusuu0,bad62⟩))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwm {k l s a d o z i b yy R H T v g m xr zz rA restZ:ℤ}
 (w:0<= i)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (b4:bZQZ R T v rA)
 (a4:0<= -1-d)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plushirestZ:0<= 4-restZ)
 (pluslorestZ:0<= restZ)
 (plustail75:bZOK g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYE k l s a d o z i b yy R H T v g m xr zz rA restZ)
   jFAj
  (jP 28 (wCM 0xd1bb121001e9ffc) (jP 18 (wRE 0x4cd96ecc018c4584c00f1faca812f) (jP 15 (jD 1049744 0x9c16490c13d1141dc0144b2254564a20cb459453cf278ee1600ff) (jP 18 (wbM 0x2123a9ad1a33015958946273c9ce027bc097) (jP 17 (wG2 0x2045832605948b8a279a158e3c9fa5608600ff) (jP 29 (jP 31 (wFc 0x2322022c000027273c5f0d6011f) (jD 533386 0xc94bcd43ba590d1e3f80ff)) (jD 935184 0x63b976e5b04875248ce5619f49385c33f78ffb56c05109e)))))))
  (_zz6 (_zz8 w j c6 e0 y f7 p9 ⟨f3,C⟩) (_zz5 r b6 f g6 J) (_zz5 u a1 c1 a9 n) (_zz8 I a0 k6 e4 e8 L p7 ⟨b4,a4⟩) (_zz5 a7 j0 ud9 ull ub3) (_zz5 ubn plushirestZ pluslorestZ plustail75 bad62))
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jGDr,jGy1,jGW2,jGND,jGy2].getD i jGDr) (fun i=>[(wBS),(wJ4),(wRL),(wCH),(wN5),(wEv),(wIm),(wAN),(wCZ),(wAT),(wBz),(wJB),((fun t=>jD (t%268435456) (t >>> 28))),(wF8),(wGY),(wHe),(wTy),(wEt),(wKL),(wEo),(wB2),(wGD),(wEI),(wA3),(wBQ),(wBr),(wLe),(wDR),(wDS),(wDt),(wAh),(wLa),(wEx),(wBy),(wAc),(wA4),(wEy),(wAB),(wF2),(wGu),(wAb),(wDD),(wXf)].getD i (wBS)) (wBS) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDwp {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:0<= xr-yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:0<= d)
 (c5:bZFu rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
   jFAk
  (jP 54 (bKB 0x3232b15145cad898303c06faf8837223d3755e17bcf2630e7279fcf2372e025c417d800a70ddfe11816a58ce023188023b81205866258f9ce4fdc4d0a81203d27f80d1ef6bb663a3a9ea66805fd48928cb5254023acc1c143749e23994e2d8e5fecb51ac05f9a8300a7119dec18694838a58a230204430727e850ef94c03ee708aab304001e6089156679c4f948724200b0be53c050df269aaee22091dd06a754f3e87e283391f1227c5c3302bf0b9af67edbf02e600dc258780d0025439280431cbd612e79d82e441f84d602ffce7ff6a10340df832af88d440d282bb3f060c0b843d8c488d8ea1c283b86a1ab9bfe0d4385b0690bc01858443033a8a0da0c08f4291c20d440a011d01af2d143b299b82ccd60ee73ba0ca0cdca1e10604bd405f896c760c1708152352f81a0152dfa3b1383501c251c9fa86a428c8cc168201002050a076bf78118739f3807f2f6411e7419008f6dde9a4e9c398f8e4f1f3e7145133274e36c0439101780412080a714d6e170120258d2df304222c0e8096270031ca0600ff0b586627c7a339bf4b1d43da307810d5eb842055b2ac07fec4500cee022c156a2024027cbe5ef39a6e09b3639bcab2979c4fb015e4b814e2729c4087580cdf0b864c743f062381ea501e4fe2b4b8dba4e64e0693029235244a470651871d0b4213444a8845b397f31c94992d20b43a5dc454bb060909c74f403fafd20a1a440600fed8c0a6d7bb19fb4727f9e988534fc08fc606387c8f98e04f27d2898271c10a60db303f6803c5a23ca0e3a26985c9ccc21e7b0cd50087fc9d3c73fe4b8a3942702a04843fc90fd41910e5b827636f3b7807fb78a000465410ac02a78b7954c116013ea8cd94534e26415ab8f0e48e6fb79e3c067a2b814e2c1fc68c1c1e053cde29ea25dc74e6e9877ea06100a13077109de7cefa376f4268353ce97f5cd25e04384c8a63029c0628e546033e260c0f015ebf9cdc80c854fd573c24e4bd23931cbe7f3d0457c087105f031c393bdcc043c78044620c8da7d16a32d95cac99c9ebbc1590c6047c606386c6f30e053de108848c45e5dd942a6739c9ef22013023ec0c700803940d4cf7014efe23d28dc8e113298ea44dccb492ce6f5f9d428c782ae1917ea2ee1f638709bc940803e1608025141cfff1530f4103d70acaf69830892deba8220f20085a89a0b4c250d7c5f07e1339cefac8a80af35302170e89e12c3434f403fa3ee010d2005007f2e3c1bda3c70673a1cbdea378915f023e1c0c71048e7035e869ab13e297c8600612c0ef909618b866157c44b027ce9fe5e05f84ff0932210feb4aaeb3041cc54384e85071146af1e8548b91cef9d3c860e0abc341bb060561418d06ef01063011068409b61c695011a8582268e4727e471a0f0db015f01f8bc8c2d813f0616cb41504c00485163b4133248fdf1c9ec0739986b031c38139c141c7d14aac0d8924070713033930c086f434cace6ff018f2e08c0c78741f60c08c86ccc81a151168202082011461393f28d19460280bc04150d9810942a22d04041040228c2727e51a328c0540f1c0a2f1c9965828bc04070782c0639b060519c80c676727e7c7d94780e00e51) (bKB 0xc8caa28b9d059c5439a87340b6a1c8228059135e086c543915c96ca1fc4d289bb512d642044259c7f572ea1c0c78254024053c5babd6b5995f9cf3cf227f019f3ccbc5a7c060e7a109e80b2a7edadd0f89b7bbef266397d89d67a213814e32818029c55a7b060b31b097923002360051a18a99e1a7393f865c46c81c51e48f00182b241c99c2d6b8142afb808800f04fec37e1af820e320b0a572810cc8c2ca03b8e57e159f3c06661acf132106941428ea8a0fb41f44c033c1304480507e50008f8cacdbd0112396582441ce5f163683ec50d405839b021e0a20014e2bcff15a5c6d1c53c526303400bf8a61c30614838a348017e60ba816526e072ca405cc73fe2829302fce45ce817e294dd830485a4c0edb6633c1206d02c013c440664fbc8b0920c412788ce72fecf218c7bb9e4462821cbcb181bc03e19f3f0821010616801af01f0b581ac96ec29586a87041c60dee73bf1d8cf8eb5567e826c9ec1544d790419892e3418886ae782341589cdf5b9e860c15785ed7ad13815759820e62a1c27428388a3578f42a45c8ec7f218382af0d06f697341531a98acbb014c621002a6b4f0001fe5904bc261119d1fa9e1dc32b8751760c0f053c69e23f62f98c14f410020df87bc7a1f83a11f9cdf8869e474e1c0be025c408fc5ab00ac1a1e91e2881a0908c0e9860458e43110bce6fcac7a215ccaf21bc5ed2860c175c1669b0cbaf1cd460829b1e3618b4cf874ee6ff2e39b1c3d68c0862800c16120f8ce26ca842ac2080b8dce97e1d62e0d43d316932212c903b10206c01663b00b07745b43581c818b9cefb1d1db0b3a071075b04daa7c56ea675bf802ca127c50a7c40075b801a1904e146737d6e69f44782df0102495124ce37))
  (_zz8 (_zz7 w m2 D g9 j c6 b3) (_zz8 e0 y f7 t C d6 r b6) (_zz8 x f g6 J u a1 h6 c1) (_zz8 a9 n rowX63 I a0 A P k6) (_zz8 e4 h7 e8 L p7 f4 d3 h) (_zz8 b0 b4 a4 c5 d5 e7 a7 j0) (_zz8 score62 ubc unX ull uoX ub3 ubn ubd) (_zz8 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62))
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGy3,jGy4,jGy5,jGy6].getD i jGy3) (fun i=>[(wJE),(wB5),((fun t=>jD (t%268435456) (t >>> 28))),(wAj),(wAO),(wEo),(wW),(wCW),(wBF),(wCh),(wPk),(wNS),(wR9),(wBy),(wBs),(wAo),(wRL),(wBZ),(wJB),(wBw),(wTD),(wBc),(wFw),(wEZ),(wFW),(wDS),(wCT)].getD i (wJE)) (wJE) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDwq {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:0<= xr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:0<= d)
 (c5:bZFu rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
   jFAl
  (bKC 0x5c60c142ec8f22e020f004be0491a49a22003590ce8680cc2d0e8fe4f3901e6e1aebe6ad7bb6f8c58b43294eb4eb5280be9d62349309829d459a076f21fd6c5407119257417453399d3a5660cb80901ca89c2f6372cc6c25e68c008d80146862a67869ce47e19711b2071479a3c0060ac90722fa560e296288c08110c1c8fa143be7300fe7b2c52a2520ccf04054b8c8117a443f150e153906e70fe6702931f0980f3134e5a1a3e81fe3dfa11f647e3a1b4a31342c7eac34386c67d9123055e220ce1ff804da6af16fe24fe49b8d57a0091aca8a42e2f71e51f28d19ed43c4b026223230720f2929cd35608a067b3707359f14b7293b38fe53f1ca434305de29dfb2238d1e40864711400b103a0d721a8af423200805a0888e77d1c0a22591a3c4548154112dcc8a06d0351806726d82a81a1803007e6f9c3e2e068e68c8e8740c1a439e6023d7f1098c029c4bafbd8e0af67b0959e18200905a4e04186c342e9e24d8e737c890672b057e1c53dadddb4f91798bf18219819814633cc2086b31dcc33858b391f6437da51e15fcb3603d9fb80a77f11e948e4708994c75226e65a496733afcea1463c15f0ca5c7c6f9df34e015cf85f30e06c978df227e0c3c9e659c24fd3c4396973a3ef827f44d49d905bc4b8fdd7859a6c32ebc73d1820a6c78d862d33e1d3b99fcb8e6c70f6a30218a003058483e171365c215610405c6e747f0eb97069bc8c86cce81a151168202082011461391f28d1a46028871121604cba822132034a2054e1286be3b83f091ceafeaaa981012940ddfd1216064b430884681428215184a1af8420dc14b1239d5fa1d54c7150387f2023e5e02ce14853000ac5828282858eaff55f809ddc897016b658605450c3a3f5aae01a6fc9130381c3956af0ae0203146413c1a0cc6b24f79ef426b0a9989cc484e4efe73be0e35a305de25b3e6ad7ac0d602de78320126dd9106c800003f46ce51ca22cdaf8bfa5fce77ca418278dee0b3886bea3132dd4f033b035f0f5f3c83048900250e5706ae035f092d0074279be836431fc1a3c06bc727ea5f1ebe04b61388030be8a38851a8322bb0c4c312e95079889c4047a19c622510880474060d9ff1dda3c1dc29ce678811c41ca6c3ccbfc4404f95c0bf1393d70920acc4281851f01047de03ff0430e19e95c24402a232b02ed0430d61377c30fc27fc8bcce6fce47e7870c1c1e1472345f660f4150fc480de048693f60805410268121907881f02bc7b116cfb6723eb0d21f034b959e0413711021d70337c2e1931cffc188e07b14078bd4c042b07087c27f08218000800e197b808a41c218f1337635bd2113829c74ffc21eb050c6042bb16ed05327642e08e0ce3ce87680a7ce2860a65182460c5d178a6f15a036081c988e77e7021e4a7847167011f4c033e298f93c0be11568a808f8c5c96125455302803f31cf872489f8289d0e8a8d2b01450d2047b2206780921cb0a42e4fc259305f140291c063e009c8c08c243a54f4273a3e767a27b057e1b879e15ba7701dee22318440822e2774b51954d60534b0c9bd1a399cef2560bb87a0e51)
  (_zz8 (_zz8 w m2 D g9 j c6 b3 e0) (_zz8 y f7 f3 C d6 r b6 x) (_zz8 f g6 J u a1 h6 c1 a9) (_zz8 n rowX63 I a0 A P k6 e4) (_zz8 h7 e8 L p7 a5 f4 d3 h) (_zz8 b0 b4 a4 c5 d5 e7 a7 j0) (_zz8 score62 ubc unX ull uoX ub3 ubn ubd) (_zz8 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwr {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:0<= d)
 (c5:bZFu rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain h7|h7:=h7
 .exact uDwp w m2 D g9 j c6 b3 e0 y f7 t C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
 .exact uDwq w m2 D g9 j c6 b3 e0 y f7 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDws {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain a4|a4:=a4
 .exact uDwm w j c6 e0 y f7 p9 f3 C r b6 f g6 J u a1 c1 a9 n I a0 k6 e4 e8 L p7 b4 a4 a7 j0 ud9 ull ub3 ubn plushirestZ pluslorestZ plustail75 bad62
 .exact uDwr w m2 D g9 j c6 b3 e0 y f7 t f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwt {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (plusuu0:bZHr uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain g6|g6:=g6
 .exact uDwl w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L a5 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX uoX ub3 ubn ubd plushirestZ pluslorestU plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 .exact uDws w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwu {k s a d o z i b yy R H T v g m xr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (u:0<= k+3*i+T)
 (c1:bZAK a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (e8:0<= -2*yy-2*R+2*T+2*g)
 (f4:bZEM k s a d z i b yy R H)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (e7:bZDY k z xr)
 (score62:bZJy k s a d z i v)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (plusuu0:bZHr uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYG k s a d o z i b yy R H T v g m xr uu zz rA restU restZ)
   jFAm
  (jP 30 (jP 16 (wPf 0x14e2fbdf88ffb3ef0121043e2d74cbb337a14bc2d8ad86c8b2328ecf17f100de8dc087) (jP 16 (jD 533392 0xc70a49c732cc4819820a3c5e00df0087) (wLQ 0x234e8b267450d65cc6487322458f17a01be8087))) (jP 33 (jP 26 (jP 13 (jD 263301 0x8801ebff3d) (jD 533642 0x6451982ac41a3c9f8ef97d)) (jP 39 (wSt 0x165c013c64e00030d78f94c348120825a40d3b1d7a7ee80d7) (jP 13 (wDO 0x2b0c1f20e0281764c9380621c44e306f8ec04989a1e4767d92ce027ed7d) (jP 16 (wJ0 0xc6f2c448d083d2c1c500c645c14ec79ab810fb27d) (jP 16 (jD 394129 0x9a033d2118872550c80492cecf35810f4087) (jD 394129 0x9a033d2d18872550c80492cecf35810f4087)))))) (jP 27 (jP 26 (wMK 0x660102605c007838f37d03fa) (jP 13 (wNa 0x57860facf814bac1f017022747017701f7a2bf040222219b0ed8f37f0833d82ed) (wH1 0x2b0c1d6702ad60e0281068e0ba041d15e1d0e90f23cdfc83360ad))) (jP 13 (wB7 0xac31c03c23c51c6ac55c00413c03c8b889459c0c82c80c59c2677fe1321e2bad8ed) (wBK 0xac2d30642c8a7341c05020c19254269a38c0c0980f58d21e59dff8f932255ef2d)))))
  (_zz8 (_zz5 w j c6 e0 y) (_zz5 f7 p9 f3 C r) (_zz5 b6 x f g6 u) (_zz5 c1 n I a0 c0) (_zz5 N k6 e4 e8 f4) (_zz5 b4 a4 e7 score62 ud9) (_zz5 ull ub3 ubn ubd plushirestZ) (_zz6 pluslorestU pluslorestZ plustail2 plustail75 plusuu0 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwv {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:bZGt l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZOK g yy R T rA)
 (plusuu0:bZHr uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain e8|e8:=e8
 .exact uDwt w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 .exact uDwu w j c6 e0 y f7 p9 f3 C r b6 x f g6 u c1 n I a0 c0 N k6 e4 e8 f4 b4 a4 e7 score62 ud9 ull ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plustail2 plustail75 plusuu0 bad62
private def bKD:=tree85 jP (fun i=>[jGBD,jGy7,jGy8,jGy9].getD i jGBD) (fun i=>[(wIB),(wAO),(wXL),(wF2),((fun t=>jD (t%268435456) (t >>> 28))),(wB7),(wRK),(wGS),(wV),(wDg),(wGA),(wB0),(wKD),(wD1),(wIO),(wMv),(wbD),(wSd),(wBW),(wRl),(wIU),(wCu),(wJg),(wEp),(wAo),(wCk)].getD i (wIB)) (wIB) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDww {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (c1:bZAK a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (c0:bZAs a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:bZC4 uu zz yr)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:0<= (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAn
  (jP 29 (wIB 0x92027effd) (jP 16 (jP 47 (wAO 0x25818a1937bb1400e040c0070714321308b110761b300aec186061832a23584023a1f26f896987f70) (wXL 0x9b85b60518946e2fbc6e01a882e56d921e41a9aa8c0685a217383242dda3ee4599d0f28c08f8d791b810f)) (bKD 0x38ad4352a54319a54741d0a8200c13a101be294e57d128d6aa1367b8cf4ae1238a20084b8110c606c44318c297395fd134351ceee447806f8f3322a5428cd2a3a0e8542613e57ce87e7322464a1aaa125fb19d2b1c83b15c24e150d39d0fcf3708e4c0d6a84f6ea950952f184740e18918ac470df8ac72be4158cc17836823a85b5f490c6701e9548c39171cdfa9904815491a2a1253aa54319a54741d0a824e07f20f81843e75fe224974a1aaa1533b18e92c7106b109e07f93204c298ebfdc24bd28196a8573e4b4cc5807020c00e098b12d08b033482e0183131b2b47144b3a9f4462316a5a0752e7a023cbd0993b52654a850953c55529243145230b2111233b5e62712ea2804fc2b8f154e254549590a405112075fd098ae85013f0921ea2a5428d40d5cc0544860309212200483854763fb29d114027e16a7ed254a8536ccab2c4801614489618aef7395edac09bceb1404fc2c3f954a87209b66559624189a28912c1ad739ded2bbe0179d62809f85a7e39199c4e230209c3e231581c6a2b39df413a1006a73d84e6183f99202b28e59ccf2cbdf4c087830eeb5152a1d2d600644a280080828ec7e100a0b5079bf47ef32f126e9c898028e5c213f46e37ceb7af2be0de1382b9e043c3557d54952a18cd2a3a0e85412703f8c9c24e21f39bf45888a5e1550ad9e46031c21b0b80f2c76ba5f04dc0208e2820279cb504cd082062223b284c77ae43708e429c737ec4d80ec0abc04192383527eba34044f22408108760be601e12739be2a81230ab12cd010f0c97e60fde75e04d1792722600a397084fd1b8df3b1ebc5bc270573c08786aae35c3c0024131118101d05e0040385c76be06986ca021e16a7de49851c1c62e3739cc61802474727197c1f130c8c26864e0c32878ac8673a3ee3025e7fbe3810f1351e85a4ca950a09aec5aac9658014498a0785490a3bbfa9609963809f85a7f8654f8b5595c9a0151084460f0a90c5ea53afedab80da22a027e1a1b89c117ac3677205077145e51782572101a86b43f819e8680e7a753c9913fa8bc25788bc09f8945f8868a9f90eccaa0884aab400eab40e88a28529a18878899d6f9543bb3b039e02009262293e7a67b21803f74e0acc7c1d3dcf06726b2a3151e75826c86b240e529440743e7b3a7015f3c33c0738a03e5d)))
  (_zz8 (_zz7 w m2 g9 j c6 b3 e0) (_zz7 y f7 t p9 C r b6) (_zz7 x f g6 J u a1 c1) (_zz7 n I a0 A c0 k6 e4) (_zz7 h7 c4 L p7 a5 f4 d3) (_zz7 h b0 b4 a4 c5 g0 e7) (_zz7 a7 j0 score62 unX ud9 ull ub3) (_zz8 ubn ubd plushirestZ pluslorestU plusplX plustail2 plustail75 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwn {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:bZC4 uu zz yr)
 (e8:bZGt l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZNn g yy R T rA)
 (plusuu0:bZHr uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain plustail75|plustail75:=plustail75
 .exact uDwv w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 .exact uDww w m2 g9 j c6 b3 e0 y f7 t p9 C r b6 x f g6 J u a1 c1 n I a0 A c0 k6 e4 h7 c4 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 e7 a7 j0 score62 unX ud9 ull ub3 ubn ubd plushirestZ pluslorestU plusplX plustail2 plustail75 bad62
private def bKE:=tree85 jP (fun i=>[jGzA,jGzB,jGzC,jGFo].getD i jGzA) (fun i=>[(wY4),((fun t=>jD (t%268435456) (t >>> 28))),(wNv),(wUJ),(wBF),(wCp),(wX),(wRx),(wBH),(wDe),(wMK),(wBk),(wEX),(wDg),(wGA),(wJ3),(wAU),(wBb),(wCl),(wCs),(wKf),(wD1),(wBW),(wRl),(wKD),(wIU),(wCu),(wJg),(wEp),(wAo),(wCk)].getD i (wY4)) (wY4) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDwo {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (c1:bZAK a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:bZC4 uu zz yr)
 (e8:bZGt l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (g0:bZJK R T rA)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestU:0<= 4-restU)
 (pluslorestZ:0<= restZ)
 (plusplX:bZJL xr)
 (plustail2:0<= (rA-restZ+restU)-(8))
 (plustail35:bZKM yr uu restU)
 (plustail75:bZNn g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAo
  (bKE 0x3a3e40f2c54dca956c768d290742a000306e8406f8a5391f45236aa84deee3bd1b868e4880212e0442181b150c630a5ce47f4550c474bb911e01bf7d2d0a956a3b469483a150586f95f39df9ce8899488aa849cec7746ca20ec470d385434e73bf3cfc1395045aa13efaa55a54bc612903862461b15c37e2b1c8f90563b03e05a68ea16ebd2431a807a452b0e45c72fea740a0154488a8499ea956c768d290742a01381fca3e0610f9d6f888a5d488aa8558ec73a2b2841ac32781fe5c8130a63adf7052f52085aa15df92d331601c0830038262c6b442c0cd1cb8060c6c6cad1c512ce9fd1184c5a9681d4d9e808f6f5372a55b5bc30d1860191285400c0828ebfeaad41eafa49939ad4aa39220c48a13058c42223391f97980d32950a4c2da7d033f5f2ae7c8c184c8b130ae0c9b1ce733db2be3afa5716027e194fb4f8ab8f88c0c13216130570323614e29c2c723ed8b91cbe4ae16986d2e38ef2ee2dc97044125c03f833e0208ce099c257399fe97707bf3baa1bc788ed1a1bb21d05128074400c210528138938529c8f97bbb4c723b806d0ec38313c0d784d331438e67ca48e055e0fbfd21fdcabc09a2f34e84c01462e10dfa371be75bd783794e0b67810f0d5dc6d8580048364230202a0bc00c070b8ec7c0532dd4043c2d6fc14ae47f46dfea2f01a714e2a2f36df41a70221264d693f064d395f18602e0e612e06bf38df45f2dbe3e403fd10f783c0878bcce5ba5884cad182c0806d19ac689481453ecd122de8499c8f68e6c0a3a90fca120ab4cf021e24af8c354c806584111d5fe35f178032aea956d0a0abcb121a0448502184301a08c196669c5f13008fe8340af8669ede2fe8bfad62f00d0c0608c93fa3c583165b8076ec15c41e351521c906a7cfb04e2fc653fd011f62f86eb02be2ca3d2c426e428d02f96db006a105c56d8d0f206a3550a0682d105ce16482dd91f71166717f6da0a388d6e8de0291fbd964593bcb030208146cf359a1cdb03f80a1285ee8df18b9c6f67c64f0f973f40c08788c6e2908effed3e0517c0840a3551b28e10740409f961950d108146a8390204e8152a954ae9ea7810e11dbd4ebd0e778b3753391fa3a08fce740870bc7d52a95a5a0c4b0ac475acab2ac451884519c170d02309447393f592aa3cee45c03717b834b2b01dd7575686c886d62e64464a8ea271bae1e8c0c79c7810e014072a1e07ad466301de32338ec69acd31410482c90d12727c717a8c7c09f16220438740e257)
  (_zz8 (_zz7 w m2 g9 j c6 b3 e0) (_zz8 y f7 t p9 f3 C r b6) (_zz7 f g6 J u a1 c1 n) (_zz8 I a0 A P c0 N k6 e4) (_zz7 h7 c4 e8 L p7 a5 f4) (_zz8 d3 h b0 b4 a4 g0 a7 j0) (_zz7 score62 unX ud9 ull uoX ub3 ubn) (_zz8 ubd plushirestU pluslorestZ plusplX plustail2 plustail35 plustail75 bad62))
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem uDwk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (a9:bZAI o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:bZC4 uu zz yr)
 (e8:bZGt l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:bZBE k s a d o z i b)
 (a5:bZC7 k l s a d o z i H)
 (f4:bZEM k s a d z i b yy R H)
 (d3:bZJ7 k s a d z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a4:bZAB d)
 (c5:bZFu rA)
 (g0:bZJK R T rA)
 (d5:bZHY d)
 (e7:bZDY k z xr)
 (a7:bZJP R T rA)
 (j0:bZH1 k z xr)
 (score62:bZJy k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:bZJg yr)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (uoX:bZGe zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestU:0<= 4-restU)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plustail2:bZPV rA restZ restU)
 (plustail35:bZKM yr uu restU)
 (plustail75:bZNn g yy R T rA)
 (plusuu0:0<= -uu\/0<= uu-4):
 0<=6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v:=by
 by_contra! bad62
 obtain plustail2|plustail2:=plustail2
 .exact uDwn w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 .exact uDwo w m2 g9 j c6 b3 e0 y f7 t p9 f3 C r b6 f g6 J u a1 c1 n I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 g0 a7 j0 score62 unX ud9 ull uoX ub3 ubn ubd plushirestU pluslorestZ plusplX plustail2 plustail35 plustail75 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBt (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=6*k-3*s+3*a+6*d-2*o+1*(a%2)+19*i-2*b+2*H+3*v:=by
 have score62:=row62k r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine uDwk (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tv;omega
 .clear * - la;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pa;omega
 .clear * - pd;omega
 .clear * - pc;omega
 .clear * - pe;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - score62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 .clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60

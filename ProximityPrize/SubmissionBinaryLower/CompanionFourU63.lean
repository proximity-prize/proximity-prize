import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
local infixr:15 " & " => And.intro
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionFourU63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def aC:=tree85 jP (fun i=>[v2y,wzO].getD i v2y) (rL8 [(wKt),(wHp),(wLI),(wIW),(wEO),(wN2),(wE2),(wK2),(wZE),(wVA),(wJ8),((fun t=>jD (t%268435456) (t >>> 28))),(wLV),(kP 24 5),(wJv),(wFi),(wBC),(wBs),(wBu),(wFA),(wBj),(wCy),(wJu),(wLH),(wCN),(wBK),(wCs),(wKN),(wC),(wM0)] (wKt)).get (wKt) 6 1 5
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0<=i)(m2:0<=b)(D:0<= -i+e)(j:0<=H)(c6:0<=1-i-H)(b3:0<= -H+e)(e0:0<=a)(y:0<=a-z)(f7:0<=z)(t:0<=1-z)(p9:0<=m)(f3:x6B o g m)(C:0<=k+2*i-m)(d6:0<= -2*d+o)(r:0<=1+2*d-o)(b6:x9r a d o i)(f:0<=yy)(g6:x7Q g yy)(J:0<= -l+2*s-o)(u:0<=k+3*i+T)(h6:bZm l i m)(c1:x7r a i R m)(n:bZG s yy R T g)(aJ:bZ7 a d o R g i e m)(I:bZq k a R H xr)(a0:bZj k a R H xr)(A:bZl l a o R g yr)(N:x7X a o R T g uu)(k6:0<=a-o-yy+R-g+zz)(e4:x7y a o yy R g zz)(m3:x8R xr yr)(Q:x7Q xr yr)(c9:x91 uu zz yr)(L:0<=4-R-T+v)(p7:xfl k s a d o z i b)(a5:x_m k l s a d o z i H)(b0:0<=4-rA)(b4:x_t R T v rA)(d9:bZH i)(c5:J5h rA)(g0:J8o R T rA)(j0:J8l k z xr)(aI:J5j k s a d z i v)(ull:J8v zz restZ g yy)(aK:0<=1-i)(plushirestU:0<=4-restU)(plushirestZ:0<=4-restZ)(plusintz:xcX z)(pluslorestU:0<=restU)(pluslorestZ:0<=restZ)(aH:Jf4 rA restZ restU)(aF:Jcr yr uu restU)(aG:0<= -(g-yy+(-1)*(R-T-rA))+(0)\/0<=(g-yy+(-1)*(R-T-rA))-(8)):
 0<=2*k-s+a+d+6*i+v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (eba k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ)
   ypF
  (aC 0x50593b43eab0b418e312d630cc4b0080808ca63a3f5acf15d826ef1384193c0d2b24c04039d023ced7ae01b8f09816f00c048e0c17e02ccd0818b50cc04f3e45944038ef7e0ef603f7de52457a666941048812083cecfd145021db0377f59f11a7570a0a67c2c8222c901468d878743f9b87a1908dbc08f863aeffa5c57da33c480b23b82cf0cc2e914a150ee3314d7273bf80dc6b94cf0edb8b023e22678c6ccc4c878ae08049a1d7fc1e247eb03f8f9a50412206078a3a1f8aa00876c0ddfb8747497c28c38cb238212294b80664d246ac767e582f9e47132c9ec08f8776efab225dbd820bbc52c1408282b094c95e8a500d05422cc73ff79b785431de74bdd0169f023e2257c49b184d1084bb108d10008b21421094747f66d8d2729d0d69c08f86d4eb9b746b4278a87cab7028a900c03941291c446773c9eeb7193416b6047c399f22a191a101ec0019c55140210c43aff7024d60d0df2cb811f0c65c6087e08022a000dc1010af080bcec7f07252158278f289f23400789c322c0908e920dc0012e73bfd3800028e44e885b0e8d001e270c8b02423a48370004b9ceff4e000083913a216c3901d7d25708f0ab2b6e17024042853068422893464c76beb9db7142c7ec08f87cfe201c777f64d4ec073bc9443449442749442049461c49461b03cdefb45ac8a031b9477b1a24919044e19e10fc78c854c51d5f278f4807776047868ceb0436a31c8a9882b6e06dca36855310c6013c079846d141304b1ccfaa736dd231d80485648485f56a3c8da1702e5202f88700a04c2380019e74bedcd749760bd5e2f518e459c4330590ace34805786606013825794e3b3f59ea63c4354f77c9cd4ddd05a9c93a24775dc2c1589d614c282ceaf4efb807e9c0ff0e11cefe98f48bc834b02b03179f605dc6c10e15dccc711c767e2f7c407fc383fbc680671e30046875ff0ce2ec0b9bd21aa9089c6c802571d0119b00a44c767e404f15360a0bdf40ed445e50200b5822c09a817c71daf40bba050c816f0a89f40bd3d71664e870404b4649cbfc8901ff80ff8483eca44686065016300410446072fee6d22c108bce23fa7d1fc0505f3c0b8c45cf1d9f42fbe03fe1207cfd4962c4811768ab20471a91630508154763e2c1478560e49)
  (((((w&m2&D)&j&c6&b3)&(e0&y&f7)&(t&p9)&f3&C)&((d6&r&b6)&(f&g6)&J&u)&(h6&c1&n)&(aJ&I)&a0&A)&(((N&k6&e4)&m3&Q&c9)&(L&p7&a5)&(b0&b4)&d9&c5)&((g0&j0&aI)&(ull&aK)&plushirestU&plushirestZ)&(plusintz&pluslorestU&pluslorestZ)&(aH&aF)&aG&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K1Z (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .four k l s a d o i b yy P R H T v)(aJ:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=2*k-s+a+d+6*i+v:=by
 have aH:=kEq r pr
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
 have aI:=r.data.second_source
 have aK:=r.data.denominator
 have r18:=r.data.second_factor
 have aL:=r.data.second_wronskian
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
 have aF:=r.par
 have r31:=r.s0
 have aG:=r.ke
 have r33:=r.boost
 have aN:=r.h0
 have r35:=r.hc
 have aO:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aM,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aJ
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-aN;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aI r18;omega
 ·clear*-aI r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-aK;omega
 ·clear*-red;omega
 ·clear*-aM;omega
 ·clear*-aO;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aL r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aH;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r0;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourU63
section ProofsCompanionHaX65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ak:=tree85 jP (fun _=>wzP) (rL8 [(wBF),(wB6),(wBn),(wO4),((fun t=>jD (t%268435456) (t >>> 28))),(wTI),(wY6),(wGY),(wBy),(wA0),(wFO),(wBB),(wLZ),(wBX),(wQa),(wbe),(wFu),(wCf),(wUm),(wMu),(wAy),(wWP),(wOJ),(wXW),(wS7),(wB1),(wCS),(wP9),(wFg),(wGl),(wN6)] (wBF)).get (wBF) 6 1 5
set_option maxHeartbeats 140000000 in
private theorem al {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (j:0<=b)(x:0<= -i+e)(b1:0<=1-e)(B:0<=H)(N:0<=1-i-H)(b5:0<=a)(I:0<=a-z)(d0:0<=z)(b0:0<=1-z)(e4:0<=m)(d5:x6B o g m)(C:0<=k+2*i-m)(g5:0<= -2*d+o)(p:0<=1+2*d-o)(a2:x9r a d o i)(E:0<=g)(t:0<=yy)(q:0<= -l+2*s-o)(L:0<=k+3*i+T)(a1:xKC l i o g m)(e5:bZm l i m)(A:xKv o g m a i R)(Xh:bZG s yy R T g)(W:bZ7 a d o R g i e m)(c0:bZq k a R H xr)(c2:bZl l a o R g yr)(F:0<=a-o-yy+R-g+zz)(c4:x7y a o yy R g zz)(h3:J7n l o T g yy R)(J:0<=2+yy+v-g)(g0:J4z k l s a d o z i b yy H v)(j2:J7p k s a d z i b yy v)(a6:J4F k s a d z i b yy v)(s2:0<=rA)(S:0<=2-rA)(V:0<=yy+v-g+rA)(a3:0<=2-rE)(g8:0<=2-rF)(r5:J4k xr rE)(d7:bZH d)(c3:xc1 rA)(e3:J6q k z)(n:J74 yy g rA)(j5:J5f yy g rA)(r7:Jd8 k z)(v1:J8V R)(u8:J7m R T zz)(y1:J8F k z)(l0:J6S yy g xr rA rE)(v0:Je5 R T zz)(C5:0<=12-5*R+T\/0<= -16+5*R-T)(aJ:J5c a e i m g)(aH:0<=1+o)(aI:0<=1-i)(ucf:bZZ yy)(aG:0<=v-g+yy+zz-xr+rE)(aF:0<=v-g+yy+zz-yr+rF)(plusintI:xcX i)(uce:0<= -a\/0<=a-2\/0<=z-1):
 0<=3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
   ypG
  (jP 41 (wBF 0xc16a07214982546a) (jP 42 (ak 0x2a58b1733cbaa58f8a103b031f46e3f20dc1560d6076149609fdd5ff1f0528e40897587c5fc592d101d14921dffee560d00d600c0c161113ec37272d835c1402612e04041defb79a7013a84a3fe3101d799028ceaff012ec0b0babca4793bc4302603bd17121e158420d60cc3379d5fbbc134eca8681e09) (ak 0x589952cacbb1207e0f21e048365162e50f1160fc0df747fb16ed2e80989130051b088704f43009eff194087da35f95f3f94cbefb484cb6f3d8d8dd0fc537027fc07bc17d13c1378072a0a0924f9303a03a43e04a4f40ae2d4c3811701a0b2d0cfdd0fe40e8796c69a014898983df74350c41d0a232b07844152807ce87c42246174604530afbd239431c2505a7a45117b0d2490b686b0d2e7ff0a2d8480f40488998028184c3e272f1d3872a14e0930c5862074e2933d98a003803910ca073c546ea7f3f39508f08be600e061412c9d75098e22f2800080448680f06c431dbfa28040315d8a620b542be7b1b091f0721c0c2e078545f4901a2da1bc3ce57f8af2540f4058899834df9dcb15eb4971447241dd99534416c12451c14dc6ff6a66869068ba312182681688c4c0180c262193e0e99ba66cd867854120f102ae4410442c0c71fe8c588b2df2005c5a6176bddf7d9d674ddc6fce15ade359c03bf4a918ae42826f80502878644e2fc6afb3045798b27b8773314c0cf399fd98dda1f0caf4b44a01b00fe19a61ee7cf1fe0ca85a0d7c95f0fe14c2fbcb48130fd836371bfb7a711774b803de02f889f30878f9e393f9c30e50727e890f0c70eb81542d62f70759ccfe45c527e0c02683cb48121e0061067cc265f9f0fea5f41c5648215ab0de2e38b7ec53dc39ce37f81c195cf44c33f478add3a494c097e0456225330a36f5a5839585961a62a24b257727fa44b0606038c5519606114c18d7dcb43bbf0abcfb073c571abdccff5d5b03406cfd8b5e04f113cc0188c1e1b93e0387e0bbcf90bca20506ac3a1c8e87fc0a0402ff2401789d30c29fa741c1f848841543a453b9c8fbaa082d0e8282800930a27c4c3bc1ed0fc0dc7bc2bc5bb878e2cc1bc7bfb91ff64e43d9c311f7702e126983f971162304e723f726080003eb05e3ce2c5c46c802674d00dc5014d1b2848c00323a1f310198e0c2cf133026d43b8798c1321ba34590265b0eee3ff0158932e27307801112600806110d09fa745c7a968720c05a150dc250143d5163717fa20ea11bf411260c1fd8e3ee97702585382960f70ad8f8c39e06123f61dbe1b205dee2ff940dfdd2d2980b508c7984a77b578ee9543a0970a43744a8190e9c35076167b8dff1ae6345048494c0188c241e93e2afddbf825f6fe70e77f2a6f5df6b7a55d2fe7bfe66e1ff38bfd70eb701fe867ba1c380ef90a46c40e411026f014841617c9c62dd46097d466a973f0dd4edea51d2dc98a4fc69336419c45fae37f3c03fccb6a904fe3813280a906209bc04810585d2718ef2ba2e299764b8604a8221f862ea7f226df006c0510e600806120dc9e1e0ce091840ab0cc48386b0e0e3adf81986614f5894c2c6f233cbaa347c7081d93b8fc83705583581d8512c11fdd4fe8f869031fc320425d6024ac242393d09826f1998087d530e4338d4abeec412acc3add7f872681dfc47b0711304de01808262113915eee81d87163bdfe16e1706c0ab006160b08c9e80eb8fc781be12301984a4202a3b7f6f02013e29e027a858ce372aa2ae4525c39708816094838550ec757ee01008f12f05aa192fd05845a27701586628f1dafac345602a0e2b88c2ec2a4054eec5083ec1748af897052a31415c42c757ee70b9e3d8090283987e9f5e523c5de3181326e1c3c4b0841ac19866f3abf7813019f2b2a1987d058280214143a20e1dafc8562a2260d23af4a68803fa9e225325328e9d70a0ce12351d5ea62014c08f5344204f8727e8394d71b38ca0749607971442268e20f43539d5fdc0e8137a16e61a87daea88272c0ac268120ba1742585222e757eacf6b0526e57)))
  (((((j&x&b1)&(B&N)&b5&I)&((d0&b0)&e4&d5)&(C&g5)&p&a2)&((E&t&q)&(L&a1)&e5&A)&((Xh&W)&c0&c2)&(F&c4)&h3&J)&(((g0&j2&a6)&(s2&S)&V&a3)&((g8&r5)&d7&c3)&(e3&n)&j5&r7)&((v1&u8&y1)&(l0&v0)&C5&aJ)&((aH&aI)&ucf&aG)&(aF&plusintI)&uce&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K1V (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .ha k l s a d o i b yy P R H T v)(aI:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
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
 have aH:=r.data.second_source
 have aJ:=r.data.denominator
 have r18:=r.data.second_factor
 have aK:=r.data.second_wronskian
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
 have aF:=r.par
 have r31:=r.s0
 have aG:=r.ke
 have r33:=r.boost
 have aM:=r.h0
 have r35:=r.hc
 have aN:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aL,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aI
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine al (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aM;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aH r18;omega
 ·clear*-aH r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aJ;omega
 ·clear*-aL;omega
 ·clear*-aN;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aK r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r0;omega
 ·clear*-aG aF na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-aG aF na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-aG aF na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX65
section ProofsCompanionFourU65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ab:=tree85 jP (rL8 [JT8,JT7,wzQ,wzR,wzS,wzT,wzU,wzV,v2z,wzW,wzX,wzY,wzZ,wFz] JT8).get (rL8 [(wA7),(wRY),(wFd),(wBI),(wDf),(wGR),(wEP),(wDo),(wJv),(wJ),(wBx),(wFC),(wLp),(wE2),(wMC),(wHl),(wA),(wIW),((fun t=>jD (t%268435456) (t >>> 28))),(wOj),(wCd),(wP4),(wNS),(wGZ),(wYy),(wPR),(wI6),(wKl),(wP5),(wSy),(wDq),(wSs),(wBb),(wBg),(wBe),(wGB),(wBD),(wZd),(wC),(wYz),(wJ5),(wI2),(wC0),(wFO)] (wA7)).get (wA7) 6 4 6
set_option maxHeartbeats 140000000 in
private theorem am {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0<=i)(D:0<= -i+e)(j:0<=H)(c6:0<=1-i-H)(b3:0<= -H+e)(y:0<=a-z)(t:0<=1-z)(p9:0<=m)(f3:x6B o g m)(C:0<=k+2*i-m)(d6:0<= -2*d+o)(x:0<=g)(f:0<=yy)(J:0<= -l+2*s-o)(u:0<=k+3*i+T)(b7:x7U R e π₀)(b1:x6X T π₀)(S:bZN a i m π₀ e)(h6:bZm l i m)(n:bZG s yy R T g)(aH:bZ7 a d o R g i e m)(I:bZq k a R H xr)(a0:bZj k a R H xr)(A:bZl l a o R g yr)(c0:x74 a o R T g uu)(N:x7X a o R T g uu)(k6:0<=a-o-yy+R-g+zz)(e4:x7y a o yy R g zz)(Q:x7Q xr yr)(a5:x_m k l s a d o z i H)(d3:J8J k s a d z i H)(n4:J63 k z xr)(e7:J4G k z xr)(l7:0<= -4-k-2*z+R-T\/0<=k+2*z-R+T)(e2:0<= -4-k+2*z+R-T\/0<=k-2*z-R+T)(uCrY:0<= -8-(xr-2*zz)\/0<=(xr-2*zz)-(0))(ucr:bZR e g o d)(aI:0<=1-i)(ubn:0<=1-b)(ubd:bZs b i)(aG:bZo b m k i)(uAHJ:J7x d uu)(plusmiX:J9l xr)(aJ:bZO b a k R)(plusplG:0<= -(g-yy)\/0<=(g-yy)-8)(plusplX:J8p xr)(aF:bZM o g m i a R)(plusred:0<= -g\/0<= -yy):
 0<=1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee)
   ypH
  (jP 33 (ab 0x13269ee882824f07c6930403e8993fb0060e161e020ccf07f3704441c0bbc9ff540082f0a385385c020629e0fa76f82e884c0f27b8402041210ef7c6930500e07) (jP 42 (jP 32 (ab 0x115a71428502506304980e0c182e757f24df1ea4047c1f479a2c1c42d00c875e0c1597022c49d3f5938011f064fee2b56ad5ab563010104724ea7f4820f04ceec1260751290ac0693ed50a14091840000023abf089c7110500e68a84042b216a8180693c4046104005c3cebffa98df01737d0a140918282c5843abf041d7110500ffa438b480c86608384780880a030f96f1d4f9e13fe7cc329f81919c57f91c5298321b04384f0220501ff81e217cea7ffea338d4fc0c4be0d6ad5ab56acc4283021cebff543380915d824c0ea2521580d27a0e1080856a0601a4f1d820cecfea0dc0388e5c30b159388757ca5328023e0c0fd326d90640c2c1c28c185808eafdf512388c15108c6e590d0a11c530438eafdea28c441a20e8bcd946854430148091c3abf7d468e23064421138239) (jP 39 (ab 0x13268969c28b91912a8de7c23e300128b28341588744c1a854fc11816add17e11d1f9f10ab1e150024ac201fa5c91ca6c191b1ef0144461058e1e23835c2c3023ce8ff2360071d23c78c1c8c8a5ecf0ea0051d8484e4baf8c47a97230c81bb82e149c1d0326e87f5f024158bbf95940072307870971fe223066050f07f0cc703846382c087ce8fe80b15ff209e519cea009f30ed9e8ae4656f0fa7160d3c7808169060b3874ba1ff000efc74e9609f305ac77c04b854225412bccc6d46041093a1fe0b03abff4cc600fee0b11008f0e57e3f80c7c2144c40c729e47ce0707c239eee747e8068efff969b0e01fbf08fcc7011e21add183885a0190e5a1321e1b9d2f8579208ca60babc42840980049daff10384c1553968449786e757e09e62b2982c9f6d07a12e1bceafe09f312cd300a258907d2e1f) (ab 0x13264572238b51b5517ac4891428507c7a7f80492f80714e01cec7cd06e2892801e1a21351d29b924ff8261d862e8ff701cc61c4131e550a002018382d4b9937d59c9c581f1ab820135d47f38518378f78268e9bf83110633f11f1800945941a0ea260d42a7e08ce93f08c8fc16ac588788758f0a801256100fd2e2e0c42442c01337849a69fa8c999642cbe72f856193c669747fab806114c34f4c64e176e0cc320117c4197e4bef85053c6781030893a3fdc26961305e0608885127bd42850c4d37eb3a5960ba3d068201c74ff9c0d8a34c6164e9f570b0c0117c028d44c3c4b8feb1004b8f0db830af801d2fe2ff07930f58f01f0888591f1792fe04400b0d865c6bc00747fc06011649a97c0e08442c8b925f01321e753e16e48232982eafb6850a149f5a50e4fef02b1487f8384b828e9fc88e8289cd00705a214c3eba6bef20ba1541e64055121c1a1d2fa80788c129fc452aa015c3a443783c97c04c478de753e16e5822e9832e7a544b1b5bd8b40701d1fbc18f80841387af88008f83cff75916238cb34e59fe65921961b2cc99663659e74fccb0dfc1d32ccb9668cb3013f01cc48c1052f6d0a14230e97f7c60a87cbc0445c10e97b19129a6c0c257385008f85cf7a4f9c4731fd87242c2468fe0899c21d2fcd8aa3621e41f0663008f862ef92f80988f1bced7ee58208453065cf4a896f48905e6fd654925b8627e10e8fe62e134b022563c0b8c023e16b7c831e9fc428024c0020cb3d01757c2e28549e0214e28747ef831b10612a89c4ed9f24023e15b5dd64588b4df08810b0c22400a73b5fe490476161220142b1c1525c5e1468a40173b1eaee270047c191f925f01125e75fe0ae62b2982c9f64bf00f425cebfe0af312cd300a258907d2e5b))) (ab 0x27264c92f809820404c6f3aff8532cda60dd7c53e01044828147cebfc8acccc19abe9f802d02809008acebfc45b3398374f4c99684c10202637866757f09e59b4c1baf8e8208905028f869d5f91799983357f40b40a024022b0e9d5f88be67306e9e0b)))
  (((((w&D&j)&c6&b3&y)&(t&p9&f3)&C&d6&x)&((f&J&u)&b7&b1&S)&(h6&n&aH)&I&a0&A)&(((c0&N&k6)&e4&Q&a5)&(d3&n4&e7)&l7&e2&uCrY)&((ucr&aI&ubn)&ubd&aG&uAHJ)&(plusmiX&aJ&plusplG)&(plusplX&aF)&plusred&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K25 (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .four k l s a d o i b yy P R H T v)(aH:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=1*k-1*s+1*a-3*(a%2)+6*i-4*b+1*R+2*H:=by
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
 have aI:=r.data.second_source
 have aJ:=r.data.denominator
 have r18:=r.data.second_factor
 have aL:=r.data.second_wronskian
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
 have aF:=r.par
 have r31:=r.s0
 have aG:=r.ke
 have r33:=r.boost
 have aN:=r.h0
 have r35:=r.hc
 have aO:=r.tp
 have aK:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aM,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aH
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine am (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aN;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aI r18;omega
 ·clear*-r27;omega
 ·clear*-aJ;omega
 ·clear*-aM;omega
 ·clear*-aO;omega
 ·clear*-aK;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aL r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tz;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r40;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aG aF na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r20 r8;omega
 ·clear*-red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourU65
section ProofsCompanionTilt63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ai:=tree85 jP (rL8 [v2A,w_0,w_1,w_2,w_3,w_4,w_5,w_6,w_7,w_8,w_9,w_a,w_b,w_c,w_d,w_e] v2A).get (rL8 [(wSS),((fun t=>jD (t%268435456) (t >>> 28))),(wMC),(wJ1),(wUA),(wRE),(wFd),(wOj),(wM0),(wFO),(wFM),(wMP),(wJg),(wDf),(wFN),(wBD),(wEp),(wJX),(wBy),(wC0),(wCq),(wC),(wAx),(wCf),(wA),(wRO),(wDc),(wFC),(wR3),(wXk),(wWj),(wbC),(wOf),(wJz),(wYf),(wGk),(wHp),(wHl),(wKe),(wDp),(wME),(wDo),(wKG),(wCR)] (wSS)).get (wSS) 6 4 6
set_option maxHeartbeats 140000000 in
private theorem ao {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (v:0<=i)(f6:0<=b)(a5:0<= -i+e)(f1:0<=1-e)(p:0<=H)(d3:0<=1-i-H)(f3:0<= -H+e)(M:0<=a)(q:0<=a-z)(a1:0<=1-z)(f8:0<=m)(N:x6B o g m)(c4:0<=k+2*i-m)(a6:0<=1+2*d-o)(B:x9r a d o i)(b0:0<=g)(L:0<=yy)(h:0<= -l+2*s-o)(y:0<=k+3*i+T)(a7:xKC l i o g m)(I:bZm l i m)(d0:x7r a i R m)(c1:bZ7 a d o R g i e m)(n:bZq k a R H xr)(g1:bZj k a R H xr)(aK:bZl l a o R g yr)(j:bZh l a o R g yr)(K:x74 a o R T g uu)(b5:0<=a-o-yy+R-g+zz)(c5:x7y a o yy R g zz)(U:x8R xr yr)(b3:x7Q xr yr)(D:bZ2 yr uu zz)(x:xfl k s a d o z i b)(V:J4l yy g)(d7:bZH H)(d2:bZH d)(e3:0<= -k+l-o-2*g\/0<= -4+k-l+o+2*g)(e5:J68 k a zz)(ubc:bZC a e i m k z)(ucp:J4t e o d g)(aL:0<=1-i)(uAHG:bZZ d)(udM:J5Q a z)(plusintA:xcX a)(plusintD:J4f d)(plusred:x7Q g yy)(aJ:0<= -(zz+(-1)*(g-yy))+(0)\/0<=(zz+(-1)*(g-yy))-(2))(aG:0<= -(xr+(1)*(2*R))+(-2)\/0<=(xr+(1)*(2*R))-(0))(aF:0<= -(xr+(1)*(2*R))+(0)\/0<=(xr+(1)*(2*R))-(2))(aI:0<= -(zz+(-1)*(2*g))+(0)\/0<=(zz+(-1)*(2*g))-(2))(aH:0<= -(yr+(1)*(2*R))+(0)\/0<=(yr+(1)*(2*R))-(2)):
 0<=3*k-2*l+4*a+12*d-6*o-6*z+12*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC)
   ypI
  (jP 43 (jP 40 (jP 45 (wSS 0x5481d4fc0147) (jP 37 (jD 1332363 0x8097ad9c10ef2d8856c59f0b8e9f9c967c8ad825f) (jP 48 (wMC 0x281014c53a3ea24828f) (ai 0x23423606428012af4d9ac19022ac10ec2e5b399f850e1bd09838a7c4320455821d82359ccfc19aef260d25e4701d85818e8d9d2f9233b8198309fb9126de042b00fcce8f9401b467022c0208a2c2207bc998be5a6c1b038ecea7c2418a185d30652f0bb33c0010158f33a3f9c186803c80d23e74e79331919275c58fa5b860b7c168f8af9d3ff15809818c480164c2443958f1a084a60b4f8379cefe21e54c0b83192008b98527fb566a3194ce15ce67d725e23c6d8718b3c1098446f64424f50d96ce7fd4365b1994cef6074ef8965c96cf6c728133aa747f8a8815020e681173088de991060f4618e5b1ccfd828c5dca9c662f8ee11a61419ee5a2c842342e733e84a2d0284d960e989261017f80ec2c7c046c6ce77ca18189c0cc1c2bd371f4b1098459cd0112b03cab0cce87ceb58634a260e13e45a0048778523f926339ccfad4d0344f2a546984a47b91097456a5ac6b44ce67ceb8258930587f20dc460e22c372dce7fd67f830b414c1d1bc4b848ace21b252914060b2b9cefaa2e833008058a0801f02f3e5fdc46ac88481614e87b8de78581ff0785f215b888a6c4919ac63c225a5cb2f6ce6794e6e01fc08383a2718ec14234cb95b3a5cc601fb6c107006038d0901fa4012242035158c4e77e44a7d1cc1a60f87ee122825f)))) (jP 45 (ai 0xa18135c98f1af704a2803b8257047c220ae017cecfe5e658eb7804156343007e404249823810c580b871d4fe14f7250980612c68500f28f5e383604e024659d9fe04e652530799f0a10b80331c6d124e0832500bc22e753f429fc94c038d62825079d10880b000415ce9ff05f682ebfc1c3039850314a05a0456e0d) (jP 40 (ai 0x6094993c14038f675ffb08444c1487c07c5fd8896204890409f1d7fc4118103fe0fc1e30bf64a199059610401fa3aff4698207f840ffd4c4003c44038f675ffb081280186bc68097ad9c10ef2d8856ad9f3b8e9f9ce56c6cf823f014548b0c01e99e4ce6c5c72410e639039898095c0ae618e97e62d385292530a1eeb0e804b80b568960b4021351422bf256f00c743ac19b07291fb34613e15b807f5a02dc4477f920319581b70ca822716002b5181c743eb7c36fc2f634b036fc95a3ab7b078e724908f4e1205e63180e1d3fd287d6800c46890941e8b238d205a327c530880101c999e3a1f419f362e026f212fc18b7f5e0103b8200e041b9d3fe1ee8061ae1b) (ai 0x172228b10095f4cf254cc5f48c93a72cb1384d40e4d069d3fd89410884c17a3d4f4cb3f8ccb771d80d6757ee637f1d388bc0433916111cc2cabd49c4025c003fa5d42dc2ac0424eaf4a5827e01407161403fdb3185f031d3b3f61616320052b33070af691fb881a0a404b8763c47e809f8354f6699619d3399d916582aedc8358d554e7fb9b88b1b0b912013f0866e4b70818b8151c65a39ffe1f048c4623a0b261221edb13a6381325673ff8438108b004a4c1a47a683b8ab3a1f9c478ab020044a98368f13301874eafe4460314245305e8e2978b8d2240c76bf72c0a15dda60dcfc54c5c691240090eafee58142bbb4c1d1bbb01f5f7a804f76112308400fc3bbe5e603f804114704c0fbd18817f313229b08180505753a1e7764e0a07fc249bc8c0a97ec94488d310b1e73a7dc39b608383affc089db5021d807674fc830f3c1278332fc11ac622ff850c7c590b25d2f39de79e0d78101ff08a4e5020471d3f967b047e0947d7f7119b321215753a1e6360b66083c1e179b7ee4516b6a545cb3a7d419b2a02b9820e10c5c185085c0198e49)))) (jD 804489 0x24908f4e1200ea1a51cc070ea7f36b))
  (((((v&f6&a5)&f1&p&d3)&(f3&M&q)&(a1&f8)&N&c4)&((a6&B&b0)&L&h&y)&(a7&I&d0)&(c1&n)&g1&aK)&(((j&K&b5)&c5&U&b3)&(D&x&V)&(d7&d2)&e3&e5)&((ubc&ucp&aL)&(uAHG&udM)&plusintA&plusintD)&(plusred&aJ&aG)&(aF&aI)&aH&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K26 (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .tilt k l s a d o i b yy P R H T v):
 0<=3*k-2*l+4*a+12*d-6*o-6*(a%2)+12*i:=by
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
 have aH:=r.data.second_source
 have aI:=r.data.denominator
 have r18:=r.data.second_factor
 have aJ:=r.data.second_wronskian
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
 have aG:=r.par
 have r31:=r.s0
 have aF:=r.ke
 have r33:=r.boost
 have aL:=r.h0
 have r35:=r.hc
 have aM:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aK,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine ao (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aL;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aH r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aI;omega
 ·clear*-aK;omega
 ·clear*-aM;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 aJ r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tw;omega
 ·clear*-previous;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey nc nd;omega
 ·clear*-ex nc nf;omega
 ·clear*-r26 aF r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-red;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
 ·clear*-aF aG na nb nc nd ne nf ng nh;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionTilt63
section ProofsCompanionLg68
section UnitCompanionQb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ap:=tree85 jP (rL8 [v2B,w_f,w_g,w_h,w_i,w_j,w_k,w_l,w_m,w_n,w_o,w_p,w_q,w_r,w_s,w_t,v2z] v2B).get (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wOe),(wDw),(wHz),(wIm),(wDH),(wTd),(wE8),(wFA),(wbd),(wbX)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 6 5 4
set_option maxHeartbeats 140000000 in
private theorem aq {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<=i)(b1:0<= -i+e)(y:0<=H)(P:0<=a)(a8:0<=a-z)(e1:0<=1-z)(b8:0<=m)(b2:x6B o g m)(d6:0<=k+2*i-m)(Q:0<= -2*d+o)(b9:0<=1+2*d-o)(u:x9r a d o i)(a3:0<=g)(a5:0<=yy)(d7:0<= -d+o-z+i)(A:0<=k+3*i+T)(d8:x6X T π₀)(c2:J7u a i π₀ e m d o)(r:bZm l i m)(e5:x7r a i R m)(c9:J4S k a R H l o g)(V:bZq k a R H xr)(K:bZj k a R H xr)(G:bZl l a o R g yr)(D:bZh l a o R g yr)(h:x7y a o yy R g zz)(w:x8R xr yr)(M:J6C l o yy R T g)(d2:0<=1+yy+v-g)(F:x8Y yy v g zz)(I:x8T yy v g xr yr zz)(b4:xfl k s a d o z i b)(J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)(d3:xKy k)(W:xbx R T)(aH:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)(ucr:bZR e g o d)(aI:0<=1-i)(ubn:0<=1-b)(ubd:bZs b i)(ukV:J7g m k i b)(plusde:JdW s l o)(plusintD:J4f d)(aG:xcX d)(aF:xcX o)(aJ:bZO b a k R)(uds:0<= -k\/0<=k-2):
 0<=5*k-1*l-8*s-1*a+1*d+8*o-4*z+34*i-16*b+12*yy-4*R+7*H+6*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
   ypJ
  (jP 27 (ap 0x1452a93a1502008fddb2eb4f5a926ccadf2c575fe81c44478db5e036f00c34100d4388023edf76553ab493a3a5b9515d7f901c50195bc5b01b7807220806c1ed5ab56ad5a4e8b8b2bd2f98fcd748e32a28505102a0327eeb7eb9cb4c027e4b077246d8a051f01475111243992a46c311a242dcac950ad5338c8a228130a874dc0409008020130b1d8faf0ed95502a5f535638a01023054b025052091068626757ec05a185da4650053c324e32c4294ac137821622008150096031d7fd5c16092d6a32a8181fb15a75291bf1107c513509661f0403b0785b154badfb9158996e806df00c45110e4381a494ed29d42315c58f344c31715aeaff04142286b701b7c02054402b0e24023fcbb882086b4d63542a9de5d6d98a61d5fb447e12825c8e9c12f8e051e020c8242307b88509c4b80b0331330590191ef0730332311d3fa12126c1283d836fc9450392f3809d9d4ad5ab56ad5a3a2b12b0ba8f55f61801217f06e757f639be2466ed35a051f010550f0e03998424672cb94f0cf0612856dd5ff04425e5e2f6c0144c1a16072a46a0dc804773f02ea0307890a06671dc01422013c283048763861e74ff4130eb98c9500415634320e4b) (ap 0x2944a93a134a12242315c78e2c4c31715aebfe5042286a5a7034f8040a880581de8d9d6473dc7c968149e3b8fb0ec1ec56fbb0fec2183472bbc64f799c1a7c0415448440f051bae3c7161e0c322d75ff0108a1eacad81a7c02054402c0e891117e3828b830b120682928a02072baff806266b2d6825c4022f8675e80a2ad605e09178305849149e4181c3093aefe0b833d74b609389022f8061a8a87e1ca2ed61478628f0850a1d33e0891a3761f1a22e1b6b26d81a7c0305448390e28bb582933930e2e4c3a6c0e1bb761f1a4d294132b1211f1808be0184a261e07c047e48f1919a9a3414d46a7f604a99f75fec07fb852dc036f00c34120e43dc69d2bc8c10b45a36bacf849dc0c0d3e0102a1812071d05c7c1454bc11343e8fae8fe9109bba0e069f00825100b8396602ff8928482150bf52fd19f827e6d04afd6c9c37e1aefba7f55b70483c04c9f9a0822780b4a090a01d4d4513a1507ae6d5ab56ad5ad177588a4e727c98f40f02663d3adfb59b44cb4b1b4c5ac051f00e45100e83992a46c311a242dc6ab6742a0f5cdab56ad5ab4647f17856b5895c12757fee2b00b89f978ce50134f32548d851bc393879386829af9672c3e2a757f749a0cacf68051f00a25120d438d1216e355ec890c0af8d805c580dcb978e9fa6a50f1d9312814f00e34900cc3a99d688f97909e84f113809c94fc0148b824160001744c763d7e39904fe1bc75112a2ad4a5e65f36331900825e060231cf3abfa05f19b4b6a80a7862fcac978fa58c8e0cf20001e023851d7f85807c4668da4053c040d244360f50d58e280408c152c14f8488343133abf602d0c2d25324650053c334e3a759000a65ee070f12c016026c01c30591d7fcb98098249e4ee33b18ea81e373a57))
  (((((b0&b1&y)&P&a8&e1)&(b8&b2&d6)&Q&b9&u)&((a3&a5&d7)&A&d8&c2)&(r&e5&c9)&V&K&G)&(((D&h&w)&M&d2&F)&(I&b4&J)&d3&W&aH)&((ucr&aI&ubn)&ubd&ukV&plusde)&(plusintD&aG&aF)&aJ&uds&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _C (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .qb k l s a d o i b yy P R H T v):
 0<=5*k-1*l-8*s-1*a+1*d+8*o-4*(a%2)+34*i-16*b+12*yy-4*R+7*H+6*v:=by
 have aF:=row_d r pr
 simp only[grade] at aF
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
 have aG:=r.data.second_source
 have aI:=r.data.denominator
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
 have aH:=r.ke
 have r33:=r.boost
 have aJ:=r.h0
 have r35:=r.hc
 have aK:=r.tp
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine aq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aJ;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aG r18;omega
 ·clear*-aG r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aI;omega
 ·clear*-r0 r13 aG r18 r44 r5 r6 r7;omega
 ·clear*-aK;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r7;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r8 tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-aH;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aF;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r33 r3 r0 r11;omega
 ·clear*-r47;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r40;omega
 ·clear*-aH;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQb68
section UnitCompanionLg68
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem av {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0<=i-b)(b1:0<= -i+e)(y:0<=H)(a8:0<=a-z)(e1:0<=1-z)(b8:0<=m)(d6:0<=k+2*i-m)(Q:0<= -2*d+o)(a5:0<=yy)(j:0<= -l+2*s-o)(d7:0<= -d+o-z+i)(V:bZq k a R H xr)(D:bZh l a o R g yr)(b4:xfl k s a d o z i b)(a0:0<=1-rB)(e0:0<=1-rC)(xv:0<=v-xr+rB+yr)(yv:0<=v+rC)(logscore:0<=k-l+d+5*i-b+yy+v)(aF:0<=k-l+5*i+yy+v)(ucr:bZR e g o d)(uABZ:0<= -1+d\/0<= -d):
 0<=3*k-2*l-1*s+3*a-1*d+1*o-4*z+15*i-3*b+5*yy+2*v:=by
 by_contra! bad62
 obtain uABZ|uABZ:=uABZ
 ·obtain ucr|ucr|ucr:=ucr
  ·linarith only[Q,a5,a8,b1,b4,b8,bad62,d6,d7,e1,f,aF,ucr]
  ·linarith only[D,Q,V,a0,a5,a8,b4,bad62,e0,e1,f,j,aF,ucr,uABZ,xv,y,yv]
  ·linarith only[a5,a8,b4,bad62,e0,e1,f,j,logscore,aF,ucr,uABZ,yv]
 ·linarith only[a5,a8,b4,b8,bad62,d6,d7,e1,f,logscore,aF,uABZ]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _D (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .lg k l s a d o i b yy P R H T v):
 0<=3*k-2*l-1*s+3*a-1*d+1*o-4*(a%2)+15*i-3*b+5*yy+2*v:=by
 have aF:=row_e r
 simp only[grade] at aF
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
 have aG:=r.data.second_source
 have aH:=r.data.denominator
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
 have aJ:=r.h0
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
 obtain ⟨r43,r44,aI,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨na,nb,nc⟩:=op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 subst zd
 refine av (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-aJ;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r11;omega
 ·clear*-aG r18;omega
 ·clear*-aH;omega
 ·clear*-aI;omega
 ·clear*-r0 r13 aG r18 r44 r5 r6 r7;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb we je ex ey;omega
 ·clear*-nc je na ey;omega
 ·clear*-pa;omega
 ·clear*-aF;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionLg68
end ProofsCompanionLg68
section ProofsCompanionHb64
section UnitCompanionQa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def aD:=tree85 jP (fun _=>(wA 0)) (rL8 [(wA),(wGO),(wFc),(wKc),(wUR),(wQl),((fun t=>jD (t%268435456) (t >>> 28))),(wP2),(wSr),(wGQ),(wIV),(wSb),(wMC),(wA5)] (wA)).get (wA) 5 1 4
set_option maxHeartbeats 140000000 in
private theorem aw {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0<= -i+e)(g9:0<=1-e)(c5:0<=1-i-H)(d6:0<=a)(h2:0<=a-z)(c6:0<=z)(h0:0<=m)(h:x9r a d o i)(M:0<=g)(F:0<=k+3*i+T)(S:x7U R e π₀)(C:bZN a i m π₀ e)(a9:bZm l i m)(p:J4S k a R H l o g)(g8:0<=rC)(a2:0<=1-rC)(e5:J8U k z rC)(aH:0<=2*k+d+z+7*i-2*b+2*T)(ubc:bZC a e i m k z)(aI:0<=1-i)(ubn:0<=1-b)(unH:x6X T π₀)(aG:J8f b a k i m)(aF:bZo b m k i)(plusbs:0<=i-b)(uce:0<= -a\/0<=a-2\/0<=z-1):
 0<=2*k+1*a+3*z+6*i-4*b+2*T:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (eba k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD)
   ypK
  (aD 0x17597597412492087a3e49011bd68e407c8a31eefd8b0433a1d20057a063ddf0c858277d638fca6dcc1147a3c468b52b05eb9c7e536e63d9e2145a958040a44836dd6cb2820806be1879bfe1758b0527a1080deb40f37c2f65824fd4379233f047079fc859387912c1a8e87c86bc0f4f880aa16093f474013dbf1900317c0b1131d6cfe2824658f473f8fcc02f80611c5846dc44639333f42483d9fcc7d1ac030d2241f6f623a009eef8a8018bf2c8ba93dff84580b1ed0c699262ba46b8233abcf47a28ea540378429d6b868409e2e2cf37c1ec4889b060fde1d208f4bc63cdea2ed14358305e0ca0b0060f047043d9fec058f823821ebff702c7c1661400c1e0bb0a0060e2b)
  ((((I&g9&c5)&d6&h2&c6)&(h0&h&M)&(F&S)&C&a9)&((p&g8&a2)&(e5&aH)&ubc&aI)&(ubn&unH&aG)&(aF&plusbs)&uce&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K1X (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .qa k l s a d o i b yy P R H T v):
 0<=2*k+1*a+3*(a%2)+6*i-4*b+2*T:=by
 have aF:=kEt r pr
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
 have aH:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have aI:=r.tp
 have aG:=r.ro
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine aw (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aI;omega
 ·clear*-aG;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r8 tr;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-aF;omega
 ·clear*-r26 aH r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r24;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r3;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQa64
section UnitCompanionHb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def aA:=tree85 jP (rL8 [v2C,w_u,v2D,w_v,v2E,w_w,w_x,w_y] v2C).get (rL8 [(wJv),(wRk),(wKO),(wIN),((fun t=>jD (t%268435456) (t >>> 28))),(wD3),(wDq),(wAk),(wP6),(wE6),(wUN),(wEd),(wIT),(wSb),(wMH),(wI6),(wB6),(wFP),(wFO),(wEp),(wRY),(wA),(wJ1),(wMx),(wFM),(wRG),(wLP),(wOo),(wWO),(wCN),(wV2)] (wJv)).get (wJv) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem aB {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0<=i-b)(q:0<= -i+e)(y:0<=1-e)(K:0<=H)(p:0<=a-z)(J:0<=1-z)(a7:0<=m)(c6:x6B o g m)(a9:0<=k+2*i-m)(d4:0<= -2*d+o)(U:x9r a d o i)(V:0<=g)(x:0<=yy)(t:0<= -l+2*s-o)(e2:0<= -d+o-z+i)(d0:0<=k+3*i+T)(M:xKC l i o g m)(c9:x7r a i R m)(C:xKv o g m a i R)(n:bZG s yy R T g)(b9:bZ7 a d o R g i e m)(S:bZq k a R H xr)(Q:bZj k a R H xr)(c4:x74 a o R T g uu)(c3:x7X a o R T g uu)(D:0<=2+yy+v-g)(d9:J4z k l s a d o z i b yy H v)(F:J4H k l s a d z i b yy v)(l6:0<=rB)(h3:0<=2-rB)(e7:x_q k z)(e5:J9k uu rB)(h6:J4l xr uu)(g2:xbx k xr)(h0:J7G k a)(aF:0<=2*k-l-s+a-2*z+8*i-2*b+2*yy+v)(ubc:bZC a e i m k z)(ucr:bZR e g o d)(ucp:J4t e o d g)(ubW:xvs o d)(uAHG:bZZ d)(udM:J5Q a z)(uei:xcg a z)(udU:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(4))(udT:JdK g xr rB)(plusnnB:0<=b)(plusnnI:0<=i):
 0<=2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   ypL
  (jP 30 (wJv 0x10d3d0214f27de) (jP 33 (aA 0x284c992218ab966e40074e8c19289780011163bfe5f0878097856ff387e06c0bca7764e4c13e3cf7c1888ecfd29f269003e0404bc3037a0f0aa792405e27359dc22823afe763e00f027e12bbc89121328a3800f2f8217277fc00a043e0bb7f04074bb020bb3c1f0508f02ccf28a7c0f05659709930e14f89dcf440011e52b00025e142fa05c2025f49323c607a41557b40f3bdcb5804f00f580870b15ec0fc9240d0309000ab0962c787e4ab0940224f0a0ad61f264d7023f1cb1102784f0caf97a79dee8e015de325810e152388e034ac270604422b03406e270248bb9179d4fb9326180dc5280687e11647a55be0013043303f0644e524579d6f6a362d45cc9810f0c4dea4efc1012fc19e4c67d11c5ee1f3abe923a6c10f00c338e0b09e81581a54021c1107c35e02a2b642e75fe7cc4d9c3680545e2f79d00cc47d30953b1e847d85304fe01849161313e3cec28fc2763c160cc0a782c3e84812fab4eb00810f7078e182309770bc4986349d9f1ef25cc8a9e92021e1e0ba585b812e50083c90844794c0854b0b3d8ef78914c04f79ec0438681e2b) (aA 0x4c99024ad1254a512244848b82dcb8b0ca22d60e05f14f76bf960a153202c21f0057cf1e960c654586522d4100cc5ced7f83a650504d004bbea2448909b2f04bd023f8cb338aee76bf14c01be1298107008230f0b49e3d40672865138700c060a9daff71636f0b08a00937e44890951706d9716172c7f41c0be29eed7f4415454c80b087c015f394179466241f4351676bfa82afc10250041ef11013906216280404123b5fc0c1915007bbe9281705b9716172c15459c37c3409eeb7fc7a6405843e00af9cb0632a2c2f0148b50e62e75bf83d32828268025df1715e57ac23715e279d7fc2bb1a0bb012f08b5d418ca0f062706020b70da2cea7f992ac5128025cfa1022282c8bd84820b8182899ddf8780b803b8f4a00b227b84c102e0c094eb7c803500ac020b7162b95dc0346718ee31d9f581d4a3020f086fdb2a54c9900391304b02c010204a767ee01900560105bc2542600d5f2335993212a13006af1002f912b04040404a3aff9044031a0b305500969e466b224484c40ac918c2e2ce040222a3aff2122046201a804b3f1a08c8adc251475ff080052ac0d006e5e05827287003433861fc10211ceffe095a780451ed38041e4400002c358f500ee0580711c214b8aa3bdfb85428bf30ce1c24d)))
  (((((h&q&y)&K&p&J)&(a7&c6&a9)&d4&U&V)&((x&t&e2)&d0&M&c9)&(C&n&b9)&S&Q&c4)&(((c3&D&d9)&F&l6&h3)&(e7&e5&h6)&g2&h0&aF)&((ubc&ucr&ucp)&ubW&uAHG&udM)&(uei&udU&udT)&plusnnB&plusnnI&bad62)
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K1Y (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have aG:=kEw r pr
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
 have aI:=r.data.second_source
 have aJ:=r.data.denominator
 have r18:=r.data.second_factor
 have aK:=r.data.second_wronskian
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
 have aH:=r.par
 have r31:=r.s0
 have aF:=r.ke
 have r33:=r.boost
 have aM:=r.h0
 have r35:=r.hc
 have aN:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aL,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine aB (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aM;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aI r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aJ;omega
 ·clear*-aL;omega
 ·clear*-r0 r13 aI r18 r44 r5 r6 r7;omega
 ·clear*-aN;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aK r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-ex ey je na nb nc nd ne nf ng op we;omega
 ·clear*-ex ey je op aF we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aG;omega
 ·clear*-r26 aF r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-;omega
 ·clear*-aF aH na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-aF aH na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-aF aH na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionHb64
end ProofsCompanionHb64

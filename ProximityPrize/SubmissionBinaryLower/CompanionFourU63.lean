import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
private abbrev ArR {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev TB {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev QZ {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev MC {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionFourU63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def NT:=XO jP (fun i=>[MNw,RQt].getD i MNw) (fun i=>[(wKt),(wHp),(wLI),(wIW),(wEO),(wN2),(wE2),(wK2),(wZE),(wVA),(wJ8),((fun t=>jD (t%268435456) (t>>>28))),(wLV),(kP 24 5),(wJv),(wFi),(wBC),(wBs),(wBu),(wFA),(wBj),(wCy),(wJu),(wLH),(wCN),(wBK),(wCs),(wKN),(wC),(wM0)].getD i (wKt)) (wKt) 6 1 5
set_option maxHeartbeats 140000000 in
private theorem Kj {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA MO AqZ AaQ:ℤ}
 (w:0<=i)
 (m2:0<=b)
 (D:0<= -i+e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (b3:0<= -H+e)
 (e0:0<=a)
 (y:0<=a-z)
 (f7:0<=z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:UQ o g m)
 (C:0<=k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<=1+2*d-o)
 (b6:AM0 a d o i)
 (f:0<=yy)
 (g6:tA g yy)
 (J:0<= -l+2*s-o)
 (u:0<=k+3*i+T)
 (h6:UI l i m)
 (c1:Xp a i R m)
 (n:WR s yy R T g)
 (QG:bZ7 a d o R g i e m)
 (I:Ye k a R H xr)
 (a0:VA k a R H xr)
 (A:WN l a o R g yr)
 (N:sY a o R T g uu)
 (k6:0<=a-o-yy+R-g+zz)
 (e4:ZP a o yy R g zz)
 (m3:AFl xr yr)
 (Q:tA xr yr)
 (c9:AGN uu zz yr)
 (L:0<=4-R-T+v)
 (p7:AdK k s a d o z i b)
 (a5:Axl k l s a d o z i H)
 (b0:0<=4-rA)
 (b4:A0V R T v rA)
 (d9:Qk i)
 (c5:BXi rA)
 (g0:DHO R T rA)
 (j0:C8l k z xr)
 (Od:BXj k s a d z i v)
 (ull:DRx zz AaQ g yy)
 (ub3:0<=1-i)
 (DZO:0<=4-AqZ)
 (Bay:0<=4-AaQ)
 (Bcp:ASt z)
 (BmG:0<=AqZ)
 (BmH:0<=AaQ)
 (BhU:MDK rA AaQ AqZ)
 (GTA:I6I yr uu AqZ)
 (BfL:0<= -(g-yy+(-1)*(R-T-rA))+(0)\/0<=(g-yy+(-1)*(R-T-rA))-(8)):
 0<=2*k-s+a+d+6*i+v:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (eba k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA MO AqZ AaQ)
   PkE
  (NT 0x50593b43eab0b418e312d630cc4b0080808ca63a3f5acf15d826ef1384193c0d2b24c04039d023ced7ae01b8f09816f00c048e0c17e02ccd0818b50cc04f3e45944038ef7e0ef603f7de52457a666941048812083cecfd145021db0377f59f11a7570a0a67c2c8222c901468d878743f9b87a1908dbc08f863aeffa5c57da33c480b23b82cf0cc2e914a150ee3314d7273bf80dc6b94cf0edb8b023e22678c6ccc4c878ae08049a1d7fc1e247eb03f8f9a50412206078a3a1f8aa00876c0ddfb8747497c28c38cb238212294b80664d246ac767e582f9e47132c9ec08f8776efab225dbd820bbc52c1408282b094c95e8a500d05422cc73ff79b785431de74bdd0169f023e2257c49b184d1084bb108d10008b21421094747f66d8d2729d0d69c08f86d4eb9b746b4278a87cab7028a900c03941291c446773c9eeb7193416b6047c399f22a191a101ec0019c55140210c43aff7024d60d0df2cb811f0c65c6087e08022a000dc1010af080bcec7f07252158278f289f23400789c322c0908e920dc0012e73bfd3800028e44e885b0e8d001e270c8b02423a48370004b9ceff4e000083913a216c3901d7d25708f0ab2b6e17024042853068422893464c76beb9db7142c7ec08f87cfe201c777f64d4ec073bc9443449442749442049461c49461b03cdefb45ac8a031b9477b1a24919044e19e10fc78c854c51d5f278f4807776047868ceb0436a31c8a9882b6e06dca36855310c6013c079846d141304b1ccfaa736dd231d80485648485f56a3c8da1702e5202f88700a04c2380019e74bedcd749760bd5e2f518e459c4330590ace34805786606013825794e3b3f59ea63c4354f77c9cd4ddd05a9c93a24775dc2c1589d614c282ceaf4efb807e9c0ff0e11cefe98f48bc834b02b03179f605dc6c10e15dccc711c767e2f7c407fc383fbc680671e30046875ff0ce2ec0b9bd21aa9089c6c802571d0119b00a44c767e404f15360a0bdf40ed445e50200b5822c09a817c71daf40bba050c816f0a89f40bd3d71664e870404b4649cbfc8901ff80ff8483eca44686065016300410446072fee6d22c108bce23fa7d1fc0505f3c0b8c45cf1d9f42fbe03fe1207cfd4962c4811768ab20471a91630508154763e2c1478560e49)
  (MC (TB w m2 D j c6 b3) (QZ e0 y f7 t p9 f3 C) (QZ d6 r b6 f g6 J u) (QZ h6 c1 n QG I a0 A) (TB N k6 e4 m3 Q c9) (QZ L p7 a5 b0 b4 d9 c5) (QZ g0 j0 Od ull ub3 DZO Bay) (QZ Bcp BmG BmH BhU GTA BfL MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem SgO (r:Cell .four o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .four k l s a d o i b yy P R H T v)
 (AXs:umA .four false (k+4*H) o l a g yy R T v MO):
 0<=2*k-s+a+d+6*i+v:=by
 have Od:=EYi r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨AFb,y₀,Kc,AF7,hx,hy,hu,hz,det⟩:=AXs
 rw[show AFb=xr by omega,show y₀=yr by omega,show Kc=uu by omega,show AF7=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨XY,jS,jO,AGk,ANq,⟨AN6,a₆,a₇⟩⟩:=det
 refine Kj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (MO:=MO) (AqZ:=((uu)%8)) (AaQ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r3
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB hh
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB OP
 .exact OB red
 .exact OB Oe
 .exact OB Sj
 .exact OE NG OI r8 r9
 .exact OE NG O6 r8 r9
 .clear * - LQ PN Sl;omega
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tz
 .exact OB tu
 .exact OF ex ey je op we
 .exact OB previous
 .exact OB pa
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OA
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OB Od
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .exact OB r0
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .exact OA
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇ eu ez;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourU63
section ProofsCompanionHaX65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def iU:=XO jP (fun _=>RQu) (fun i=>[(wBF),(wB6),(wBn),(wO4),((fun t=>jD (t%268435456) (t>>>28))),(wTI),(wY6),(wGY),(wBy),(wA0),(wFO),(wBB),(wLZ),(wBX),(wQa),(wbe),(wFu),(wCf),(wUm),(wMu),(wAy),(wWP),(wOJ),(wXW),(wS7),(wB1),(wCS),(wP9),(wFg),(wGl),(wN6)].getD i (wBF)) (wBF) 6 1 5
set_option maxHeartbeats 140000000 in
private theorem L8 {k l s a d o z i b yy R H T v w g e m KZ xr yr uu zz rA rB rD rE rF MO:ℤ}
 (j:0<=b)
 (x:0<= -i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:UQ o g m)
 (C:0<=k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<=1+2*d-o)
 (a2:AM0 a d o i)
 (E:0<=g)
 (t:0<=yy)
 (q:0<= -l+2*s-o)
 (L:0<=k+3*i+T)
 (a1:AvJ l i o g m)
 (e5:UI l i m)
 (A:AxA o g m a i R)
 (Xh:WR s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:Ye k a R H xr)
 (c2:WN l a o R g yr)
 (F:0<=a-o-yy+R-g+zz)
 (c4:ZP a o yy R g zz)
 (h3:Czt l o T g yy R)
 (J:0<=2+yy+v-g)
 (g0:BZK k l s a d o z i b yy H v)
 (j2:Czy k s a d z i b yy v)
 (a6:BbZ k s a d z i b yy v)
 (s2:0<=rA)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (a3:0<=2-rE)
 (g8:0<=2-rF)
 (r5:A6h xr rE)
 (d7:Qk d)
 (c3:ARG rA)
 (e3:CD7 k z)
 (n:Crp yy g rA)
 (j5:B2M yy g rA)
 (r7:HpR k z)
 (v1:DR4 R)
 (u8:Crl R T zz)
 (y1:DHJ k z)
 (l0:C8d yy g xr rA rE)
 (v0:I6j R T zz)
 (C5:0<=12-5*R+T\/0<= -16+5*R-T)
 (ui9:Bh9 a e i m g)
 (ud9:0<=1+o)
 (ub3:0<=1-i)
 (ucf:bZZ yy)
 (A6Y:0<=v-g+yy+zz-xr+rE)
 (CRe:0<=v-g+yy+zz-yr+rF)
 (CiZ:ASt i)
 (uce:0<= -a\/0<=a-2\/0<=z-1):
 0<=3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (ebd k l s a d o z i b yy R H T v w g e m KZ xr yr uu zz rA rB rD rE rF MO)
   PkF
  (jP 41 (wBF 0xc16a07214982546a) (jP 42 (iU 0x2a58b1733cbaa58f8a103b031f46e3f20dc1560d6076149609fdd5ff1f0528e40897587c5fc592d101d14921dffee560d00d600c0c161113ec37272d835c1402612e04041defb79a7013a84a3fe3101d799028ceaff012ec0b0babca4793bc4302603bd17121e158420d60cc3379d5fbbc134eca8681e09) (iU 0x589952cacbb1207e0f21e048365162e50f1160fc0df747fb16ed2e80989130051b088704f43009eff194087da35f95f3f94cbefb484cb6f3d8d8dd0fc537027fc07bc17d13c1378072a0a0924f9303a03a43e04a4f40ae2d4c3811701a0b2d0cfdd0fe40e8796c69a014898983df74350c41d0a232b07844152807ce87c42246174604530afbd239431c2505a7a45117b0d2490b686b0d2e7ff0a2d8480f40488998028184c3e272f1d3872a14e0930c5862074e2933d98a003803910ca073c546ea7f3f39508f08be600e061412c9d75098e22f2800080448680f06c431dbfa28040315d8a620b542be7b1b091f0721c0c2e078545f4901a2da1bc3ce57f8af2540f4058899834df9dcb15eb4971447241dd99534416c12451c14dc6ff6a66869068ba312182681688c4c0180c262193e0e99ba66cd867854120f102ae4410442c0c71fe8c588b2df2005c5a6176bddf7d9d674ddc6fce15ade359c03bf4a918ae42826f80502878644e2fc6afb3045798b27b8773314c0cf399fd98dda1f0caf4b44a01b00fe19a61ee7cf1fe0ca85a0d7c95f0fe14c2fbcb48130fd836371bfb7a711774b803de02f889f30878f9e393f9c30e50727e890f0c70eb81542d62f70759ccfe45c527e0c02683cb48121e0061067cc265f9f0fea5f41c5648215ab0de2e38b7ec53dc39ce37f81c195cf44c33f478add3a494c097e0456225330a36f5a5839585961a62a24b257727fa44b0606038c5519606114c18d7dcb43bbf0abcfb073c571abdccff5d5b03406cfd8b5e04f113cc0188c1e1b93e0387e0bbcf90bca20506ac3a1c8e87fc0a0402ff2401789d30c29fa741c1f848841543a453b9c8fbaa082d0e8282800930a27c4c3bc1ed0fc0dc7bc2bc5bb878e2cc1bc7bfb91ff64e43d9c311f7702e126983f971162304e723f726080003eb05e3ce2c5c46c802674d00dc5014d1b2848c00323a1f310198e0c2cf133026d43b8798c1321ba34590265b0eee3ff0158932e27307801112600806110d09fa745c7a968720c05a150dc250143d5163717fa20ea11bf411260c1fd8e3ee97702585382960f70ad8f8c39e06123f61dbe1b205dee2ff940dfdd2d2980b508c7984a77b578ee9543a0970a43744a8190e9c35076167b8dff1ae6345048494c0188c241e93e2afddbf825f6fe70e77f2a6f5df6b7a55d2fe7bfe66e1ff38bfd70eb701fe867ba1c380ef90a46c40e411026f014841617c9c62dd46097d466a973f0dd4edea51d2dc98a4fc69336419c45fae37f3c03fccb6a904fe3813280a906209bc04810585d2718ef2ba2e299764b8604a8221f862ea7f226df006c0510e600806120dc9e1e0ce091840ab0cc48386b0e0e3adf81986614f5894c2c6f233cbaa347c7081d93b8fc83705583581d8512c11fdd4fe8f869031fc320425d6024ac242393d09826f1998087d530e4338d4abeec412acc3add7f872681dfc47b0711304de01808262113915eee81d87163bdfe16e1706c0ab006160b08c9e80eb8fc781be12301984a4202a3b7f6f02013e29e027a858ce372aa2ae4525c39708816094838550ec757ee01008f12f05aa192fd05845a27701586628f1dafac345602a0e2b88c2ec2a4054eec5083ec1748af897052a31415c42c757ee70b9e3d8090283987e9f5e523c5de3181326e1c3c4b0841ac19866f3abf7813019f2b2a1987d058280214143a20e1dafc8562a2260d23af4a68803fa9e225325328e9d70a0ce12351d5ea62014c08f5344204f8727e8394d71b38ca0749607971442268e20f43539d5fdc0e8137a16e61a87daea88272c0ac268120ba1742585222e757eacf6b0526e57)))
  (MC (QZ j x b1 B N b5 I) (MC d0 b0 e4 d5 C g5 p a2) (QZ E t q L a1 e5 A) (MC Xh W c0 c2 F c4 h3 J) (QZ g0 j2 a6 s2 S V a3) (MC g8 r5 d7 c3 e3 n j5 r7) (QZ v1 u8 y1 l0 v0 C5 ui9) (MC ud9 ub3 ucf A6Y CRe CiZ uce MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem O3R (r:Cell .ha o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .ha k l s a d o i b yy P R H T v)
 (AXs:umA .ha false (k+4*H) o l a g yy R T v MO):
 0<=3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨AFb,y₀,Kc,AF7,hx,hy,hu,hz,det⟩:=AXs
 rw[show AFb=xr by omega,show y₀=yr by omega,show Kc=uu by omega,show AF7=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨XY,jS,jO,AGk⟩:=det
 refine L8 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (MO:=MO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r3
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .exact OB Sj
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC Ot r8
 .clear * - LQ PN Sl;omega
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OB ey
 .exact OB ez
 .exact OB ez
 .exact OB la
 .exact OF ex ey je op we
 .exact OB pa
 .exact OB pd
 .exact OB pe
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .exact OF ex ey je op we
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .exact OA
 .clear * - na nb nc nd ne nf;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .exact OC ex nc
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OB VR
 .exact OF r0 r7 r6 r5 OZ
 .exact OB r0
 .clear * - NA My na nb nc nd ne nf op we je ex ey XY jS jO AGk;omega
 .clear * - NA My na nb nc nd ne nf op we je ex ey XY jS jO AGk;omega
 .clear * - NA My na nb nc nd ne nf op we je ex ey XY jS jO AGk;omega
 .exact OA
 .exact OA
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX65
section ProofsCompanionFourU65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def kB:=XO jP (fun i=>[I9o,I8o,P9G,RQv,RQw,RQx,RQy,RQz,MKJ,RQ0,RQ1,RQ2,RQ3,RQ4].getD i I9o) (fun i=>[(wA7),(wRY),(wFd),(wBI),(wDf),(wGR),(wEP),(wDo),(wJv),(wJ),(wBx),(wFC),(wLp),(wE2),(wMC),(wHl),(wA),(wIW),((fun t=>jD (t%268435456) (t>>>28))),(wOj),(wCd),(wP4),(wNS),(wGZ),(wYy),(wPR),(wI6),(wKl),(wP5),(wSy),(wDq),(wSs),(wBb),(wBg),(wBe),(wGB),(wBD),(wZd),(wC),(wYz),(wJ5),(wI2),(wC0),(wFO)].getD i (wA7)) (wA7) 6 4 6
set_option maxHeartbeats 140000000 in
private theorem L7 {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA MO:ℤ}
 (w:0<=i)
 (D:0<= -i+e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (b3:0<= -H+e)
 (y:0<=a-z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:UQ o g m)
 (C:0<=k+2*i-m)
 (d6:0<= -2*d+o)
 (x:0<=g)
 (f:0<=yy)
 (J:0<= -l+2*s-o)
 (u:0<=k+3*i+T)
 (b7:rW R e KZ)
 (b1:WL T KZ)
 (S:bZN a i m KZ e)
 (h6:UI l i m)
 (n:WR s yy R T g)
 (QG:bZ7 a d o R g i e m)
 (I:Ye k a R H xr)
 (a0:VA k a R H xr)
 (A:WN l a o R g yr)
 (c0:Wp a o R T g uu)
 (N:sY a o R T g uu)
 (k6:0<=a-o-yy+R-g+zz)
 (e4:ZP a o yy R g zz)
 (Q:tA xr yr)
 (a5:Axl k l s a d o z i H)
 (d3:DHN k s a d z i H)
 (n4:Byy k z xr)
 (e7:BI0 k z xr)
 (l7:0<= -4-k-2*z+R-T\/0<=k+2*z-R+T)
 (e2:0<= -4-k+2*z+R-T\/0<=k-2*z-R+T)
 (K8:0<= -8-(xr-2*zz)\/0<=(xr-2*zz)-(0))
 (ucr:pX e g o d)
 (ub3:0<=1-i)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ACg:bZo b m k i)
 (G3k:Crj d uu)
 (K7:D55 xr)
 (oP:bZO b a k R)
 (Iis:0<= -(g-yy)\/0<=(g-yy)-8)
 (BmT:DHP xr)
 (XD:bZM o g m i a R)
 (AB7:0<= -g\/0<= -yy):
 0<=1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (ebY k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA MO)
   PkG
  (jP 33 (kB 0x13269ee882824f07c6930403e8993fb0060e161e020ccf07f3704441c0bbc9ff540082f0a385385c020629e0fa76f82e884c0f27b8402041210ef7c6930500e07) (jP 42 (jP 32 (kB 0x115a71428502506304980e0c182e757f24df1ea4047c1f479a2c1c42d00c875e0c1597022c49d3f5938011f064fee2b56ad5ab563010104724ea7f4820f04ceec1260751290ac0693ed50a14091840000023abf089c7110500e68a84042b216a8180693c4046104005c3cebffa98df01737d0a140918282c5843abf041d7110500ffa438b480c86608384780880a030f96f1d4f9e13fe7cc329f81919c57f91c5298321b04384f0220501ff81e217cea7ffea338d4fc0c4be0d6ad5ab56acc4283021cebff543380915d824c0ea2521580d27a0e1080856a0601a4f1d820cecfea0dc0388e5c30b159388757ca5328023e0c0fd326d90640c2c1c28c185808eafdf512388c15108c6e590d0a11c530438eafdea28c441a20e8bcd946854430148091c3abf7d468e23064421138239) (jP 39 (kB 0x13268969c28b91912a8de7c23e300128b28341588744c1a854fc11816add17e11d1f9f10ab1e150024ac201fa5c91ca6c191b1ef0144461058e1e23835c2c3023ce8ff2360071d23c78c1c8c8a5ecf0ea0051d8484e4baf8c47a97230c81bb82e149c1d0326e87f5f024158bbf95940072307870971fe223066050f07f0cc703846382c087ce8fe80b15ff209e519cea009f30ed9e8ae4656f0fa7160d3c7808169060b3874ba1ff000efc74e9609f305ac77c04b854225412bccc6d46041093a1fe0b03abff4cc600fee0b11008f0e57e3f80c7c2144c40c729e47ce0707c239eee747e8068efff969b0e01fbf08fcc7011e21add183885a0190e5a1321e1b9d2f8579208ca60babc42840980049daff10384c1553968449786e757e09e62b2982c9f6d07a12e1bceafe09f312cd300a258907d2e1f) (kB 0x13264572238b51b5517ac4891428507c7a7f80492f80714e01cec7cd06e2892801e1a21351d29b924ff8261d862e8ff701cc61c4131e550a002018382d4b9937d59c9c581f1ab820135d47f38518378f78268e9bf83110633f11f1800945941a0ea260d42a7e08ce93f08c8fc16ac588788758f0a801256100fd2e2e0c42442c01337849a69fa8c999642cbe72f856193c669747fab806114c34f4c64e176e0cc320117c4197e4bef85053c6781030893a3fdc26961305e0608885127bd42850c4d37eb3a5960ba3d068201c74ff9c0d8a34c6164e9f570b0c0117c028d44c3c4b8feb1004b8f0db830af801d2fe2ff07930f58f01f0888591f1792fe04400b0d865c6bc00747fc06011649a97c0e08442c8b925f01321e753e16e48232982eafb6850a149f5a50e4fef02b1487f8384b828e9fc88e8289cd00705a214c3eba6bef20ba1541e64055121c1a1d2fa80788c129fc452aa015c3a443783c97c04c478de753e16e5822e9832e7a544b1b5bd8b40701d1fbc18f80841387af88008f83cff75916238cb34e59fe65921961b2cc99663659e74fccb0dfc1d32ccb9668cb3013f01cc48c1052f6d0a14230e97f7c60a87cbc0445c10e97b19129a6c0c257385008f85cf7a4f9c4731fd87242c2468fe0899c21d2fcd8aa3621e41f0663008f862ef92f80988f1bced7ee58208453065cf4a896f48905e6fd654925b8627e10e8fe62e134b022563c0b8c023e16b7c831e9fc428024c0020cb3d01757c2e28549e0214e28747ef831b10612a89c4ed9f24023e15b5dd64588b4df08810b0c22400a73b5fe490476161220142b1c1525c5e1468a40173b1eaee270047c191f925f01125e75fe0ae62b2982c9f64bf00f425cebfe0af312cd300a258907d2e5b))) (kB 0x27264c92f809820404c6f3aff8532cda60dd7c53e01044828147cebfc8acccc19abe9f802d02809008acebfc45b3398374f4c99684c10202637866757f09e59b4c1baf8e8208905028f869d5f91799983357f40b40a024022b0e9d5f88be67306e9e0b)))
  (MC (TB w D j c6 b3 y) (TB t p9 f3 C d6 x) (TB f J u b7 b1 S) (TB h6 n QG I a0 A) (TB c0 N k6 e4 Q a5) (TB d3 n4 e7 l7 e2 K8) (TB ucr ub3 mV ZS ACg G3k) (QZ K7 oP Iis BmT XD AB7 MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem SgU (r:Cell .four o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .four k l s a d o i b yy P R H T v)
 (AXs:umA .four false (k+4*H) o l a g yy R T v MO):
 0<=1*k-1*s+1*a-3*(a%2)+6*i-4*b+1*R+2*H:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨AFb,y₀,Kc,AF7,hx,hy,hu,hz,det⟩:=AXs
 rw[show AFb=xr by omega,show y₀=yr by omega,show Kc=uu by omega,show AF7=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨XY,jS,jO,AGk,ANq,⟨AN6,a₆,a₇⟩⟩:=det
 refine L7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (MO:=MO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB hh
 .exact OB r5
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .clear * - LQ Oo PZ r6 r7 r9;omega
 .exact OE NG OI r8 r9
 .clear * - LQ PN Sl;omega
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB tz
 .exact OB pa
 .exact OB pc
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .exact OE PT PZ LQ r0
 .exact OB r0
 .exact OC r3 r0
 .exact OC r3 r0
 .exact OF Vo r0 r3 r5 NZ
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .exact OB Tw
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .clear * - NA My na op we je ex ey XY jS jO AGk ANq AN6 a₆ a₇;omega
 .exact OC Ot r8
 .exact OB red
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourU65
section ProofsCompanionTilt63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKD:=XO jP (fun i=>[MNx,P02,P2m,RQ5,RQ6,RQ7,RQ8,P9H,P9I,RQ9,RRA,P2n,P9J,RRB,RRC,RRD].getD i MNx) (fun i=>[(wSS),((fun t=>jD (t%268435456) (t>>>28))),(wMC),(wJ1),(wUA),(wRE),(wFd),(wOj),(wM0),(wFO),(wFM),(wMP),(wJg),(wDf),(wFN),(wBD),(wEp),(wJX),(wBy),(wC0),(wCq),(wC),(wAx),(wCf),(wA),(wRO),(wDc),(wFC),(wR3),(wXk),(wWj),(wbC),(wOf),(wJz),(wYf),(wGk),(wHp),(wHl),(wKe),(wDp),(wME),(wDo),(wKG),(wCR)].getD i (wSS)) (wSS) 6 4 6
set_option maxHeartbeats 140000000 in
private theorem K9 {k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC:ℤ}
 (v:0<=i)
 (f6:0<=b)
 (a5:0<= -i+e)
 (f1:0<=1-e)
 (p:0<=H)
 (d3:0<=1-i-H)
 (f3:0<= -H+e)
 (M:0<=a)
 (q:0<=a-z)
 (a1:0<=1-z)
 (f8:0<=m)
 (N:UQ o g m)
 (c4:0<=k+2*i-m)
 (a6:0<=1+2*d-o)
 (B:AM0 a d o i)
 (b0:0<=g)
 (L:0<=yy)
 (h:0<= -l+2*s-o)
 (y:0<=k+3*i+T)
 (a7:AvJ l i o g m)
 (I:UI l i m)
 (d0:Xp a i R m)
 (c1:bZ7 a d o R g i e m)
 (n:Ye k a R H xr)
 (g1:VA k a R H xr)
 (QG:WN l a o R g yr)
 (j:VV l a o R g yr)
 (K:Wp a o R T g uu)
 (b5:0<=a-o-yy+R-g+zz)
 (c5:ZP a o yy R g zz)
 (U:AFl xr yr)
 (b3:tA xr yr)
 (D:qZ yr uu zz)
 (x:AdK k s a d o z i b)
 (V:A6i yy g)
 (d7:Qk H)
 (d2:Qk d)
 (e3:0<= -k+l-o-2*g\/0<= -4+k-l+o+2*g)
 (e5:Byx k a zz)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (ub3:0<=1-i)
 (G3h:bZZ d)
 (udM:CD6 a z)
 (AJn:ASt a)
 (AOW:A7b d)
 (AB7:tA g yy)
 (K5:0<= -(zz+(-1)*(g-yy))+(0)\/0<=(zz+(-1)*(g-yy))-(2))
 (K2:0<= -(xr+(1)*(2*R))+(-2)\/0<=(xr+(1)*(2*R))-(0))
 (K3:0<= -(xr+(1)*(2*R))+(0)\/0<=(xr+(1)*(2*R))-(2))
 (K6:0<= -(zz+(-1)*(2*g))+(0)\/0<=(zz+(-1)*(2*g))-(2))
 (K4:0<= -(yr+(1)*(2*R))+(0)\/0<=(yr+(1)*(2*R))-(2)):
 0<=3*k-2*l+4*a+12*d-6*o-6*z+12*i:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (ebZ k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC)
   PkH
  (jP 43 (jP 40 (jP 45 (wSS 0x5481d4fc0147) (jP 37 (jD 1332363 0x8097ad9c10ef2d8856c59f0b8e9f9c967c8ad825f) (jP 48 (wMC 0x281014c53a3ea24828f) (bKD 0x23423606428012af4d9ac19022ac10ec2e5b399f850e1bd09838a7c4320455821d82359ccfc19aef260d25e4701d85818e8d9d2f9233b8198309fb9126de042b00fcce8f9401b467022c0208a2c2207bc998be5a6c1b038ecea7c2418a185d30652f0bb33c0010158f33a3f9c186803c80d23e74e79331919275c58fa5b860b7c168f8af9d3ff15809818c480164c2443958f1a084a60b4f8379cefe21e54c0b83192008b98527fb566a3194ce15ce67d725e23c6d8718b3c1098446f64424f50d96ce7fd4365b1994cef6074ef8965c96cf6c728133aa747f8a8815020e681173088de991060f4618e5b1ccfd828c5dca9c662f8ee11a61419ee5a2c842342e733e84a2d0284d960e989261017f80ec2c7c046c6ce77ca18189c0cc1c2bd371f4b1098459cd0112b03cab0cce87ceb58634a260e13e45a0048778523f926339ccfad4d0344f2a546984a47b91097456a5ac6b44ce67ceb8258930587f20dc460e22c372dce7fd67f830b414c1d1bc4b848ace21b252914060b2b9cefaa2e833008058a0801f02f3e5fdc46ac88481614e87b8de78581ff0785f215b888a6c4919ac63c225a5cb2f6ce6794e6e01fc08383a2718ec14234cb95b3a5cc601fb6c107006038d0901fa4012242035158c4e77e44a7d1cc1a60f87ee122825f)))) (jP 45 (bKD 0xa18135c98f1af704a2803b8257047c220ae017cecfe5e658eb7804156343007e404249823810c580b871d4fe14f7250980612c68500f28f5e383604e024659d9fe04e652530799f0a10b80331c6d124e0832500bc22e753f429fc94c038d62825079d10880b000415ce9ff05f682ebfc1c3039850314a05a0456e0d) (jP 40 (bKD 0x6094993c14038f675ffb08444c1487c07c5fd8896204890409f1d7fc4118103fe0fc1e30bf64a199059610401fa3aff4698207f840ffd4c4003c44038f675ffb081280186bc68097ad9c10ef2d8856ad9f3b8e9f9ce56c6cf823f014548b0c01e99e4ce6c5c72410e639039898095c0ae618e97e62d385292530a1eeb0e804b80b568960b4021351422bf256f00c743ac19b07291fb34613e15b807f5a02dc4477f920319581b70ca822716002b5181c743eb7c36fc2f634b036fc95a3ab7b078e724908f4e1205e63180e1d3fd287d6800c46890941e8b238d205a327c530880101c999e3a1f419f362e026f212fc18b7f5e0103b8200e041b9d3fe1ee8061ae1b) (bKD 0x172228b10095f4cf254cc5f48c93a72cb1384d40e4d069d3fd89410884c17a3d4f4cb3f8ccb771d80d6757ee637f1d388bc0433916111cc2cabd49c4025c003fa5d42dc2ac0424eaf4a5827e01407161403fdb3185f031d3b3f61616320052b33070af691fb881a0a404b8763c47e809f8354f6699619d3399d916582aedc8358d554e7fb9b88b1b0b912013f0866e4b70818b8151c65a39ffe1f048c4623a0b261221edb13a6381325673ff8438108b004a4c1a47a683b8ab3a1f9c478ab020044a98368f13301874eafe4460314245305e8e2978b8d2240c76bf72c0a15dda60dcfc54c5c691240090eafee58142bbb4c1d1bbb01f5f7a804f76112308400fc3bbe5e603f804114704c0fbd18817f313229b08180505753a1e7764e0a07fc249bc8c0a97ec94488d310b1e73a7dc39b608383affc089db5021d807674fc830f3c1278332fc11ac622ff850c7c590b25d2f39de79e0d78101ff08a4e5020471d3f967b047e0947d7f7119b321215753a1e6360b66083c1e179b7ee4516b6a545cb3a7d419b2a02b9820e10c5c185085c0198e49)))) (jD 804489 0x24908f4e1200ea1a51cc070ea7f36b))
  (MC (TB v f6 a5 f1 p d3) (QZ f3 M q a1 f8 N c4) (TB a6 B b0 L h y) (QZ a7 I d0 c1 n g1 QG) (TB j K b5 c5 U b3) (QZ D x V d7 d2 e3 e5) (QZ RL ucp ub3 G3h udM AJn AOW) (QZ AB7 K5 K2 K3 K6 K4 MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem SgP (r:Cell .Aap o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .Aap k l s a d o i b yy P R H T v):
 0<=3*k-2*l+4*a+12*d-6*o-6*(a%2)+12*i:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine K9 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r3
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB hh
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .exact OB Sj
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OE NG O6 r8 r9
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tz
 .exact OB tw
 .exact OB previous
 .clear * - na nb nc nd ne nf ng;omega
 .exact OA
 .exact OA
 .exact OE ex ey nc nd
 .clear * - ex nc nf;omega
 .exact OE VR NA r0 NZ
 .exact OE PT PZ LQ r0
 .exact OB r0
 .clear * - NA My na nb nc nd ne nf ng nh;omega
 .exact OA
 .exact OA
 .exact OA
 .exact OB red
 .clear * - NA My na nb nc nd ne nf ng nh;omega
 .clear * - NA My na nb nc nd ne nf ng nh;omega
 .clear * - NA My na nb nc nd ne nf ng nh;omega
 .clear * - NA My na nb nc nd ne nf ng nh;omega
 .clear * - NA My na nb nc nd ne nf ng nh;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionTilt63
section ProofsCompanionLg68
section UnitCompanionQb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKE:=XO jP (fun i=>[MKK,P2o,P2p,P2q,P3S,P3T,P3U,P9K,RRE,RRF,P9L,RRG,RRH,RRI,RRJ,RRK,MKJ].getD i MKK) (fun i=>[((fun t=>jD (t%268435456) (t>>>28))),(wOe),(wDw),(wHz),(wIm),(wDH),(wTd),(wE8),(wFA),(wbd),(wbX)].getD i ((fun t=>jD (t%268435456) (t>>>28)))) ((fun t=>jD (t%268435456) (t>>>28))) 6 5 4
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQb68
section UnitCompanionLg68
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionLg68
end ProofsCompanionLg68
section ProofsCompanionHb64
section UnitCompanionQa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKF:=XO jP (fun _=>(wA 0)) (fun i=>[(wA),(wGO),(wFc),(wKc),(wUR),(wQl),((fun t=>jD (t%268435456) (t>>>28))),(wP2),(wSr),(wGQ),(wIV),(wSb),(wMC),(wA5)].getD i (wA)) (wA) 5 1 4
set_option maxHeartbeats 140000000 in
private theorem L6 {k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC rD:ℤ}
 (I:0<= -i+e)
 (g9:0<=1-e)
 (c5:0<=1-i-H)
 (d6:0<=a)
 (h2:0<=a-z)
 (c6:0<=z)
 (h0:0<=m)
 (h:AM0 a d o i)
 (M:0<=g)
 (F:0<=k+3*i+T)
 (S:rW R e KZ)
 (C:bZN a i m KZ e)
 (a9:UI l i m)
 (p:BQ4 k a R H l o g)
 (g8:0<=rC)
 (a2:0<=1-rC)
 (e5:DdW k z rC)
 (Od:0<=2*k+d+z+7*i-2*b+2*T)
 (RL:vU a e i m k z)
 (ub3:0<=1-i)
 (mV:0<=1-b)
 (unH:WL T KZ)
 (DZN:FOr b a k i m)
 (ACg:bZo b m k i)
 (DFD:0<=i-b)
 (uce:0<= -a\/0<=a-2\/0<=z-1):
 0<=2*k+1*a+3*z+6*i-4*b+2*T:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (eba k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC rD)
   PkI
  (bKF 0x17597597412492087a3e49011bd68e407c8a31eefd8b0433a1d20057a063ddf0c858277d638fca6dcc1147a3c468b52b05eb9c7e536e63d9e2145a958040a44836dd6cb2820806be1879bfe1758b0527a1080deb40f37c2f65824fd4379233f047079fc859387912c1a8e87c86bc0f4f880aa16093f474013dbf1900317c0b1131d6cfe2824658f473f8fcc02f80611c5846dc44639333f42483d9fcc7d1ac030d2241f6f623a009eef8a8018bf2c8ba93dff84580b1ed0c699262ba46b8233abcf47a28ea540378429d6b868409e2e2cf37c1ec4889b060fde1d208f4bc63cdea2ed14358305e0ca0b0060f047043d9fec058f823821ebff702c7c1661400c1e0bb0a0060e2b)
  (ArR (TB I g9 c5 d6 h2 c6) (QZ h0 h M F S C a9) (QZ p g8 a2 e5 Od RL ub3) (QZ mV unH DZN ACg DFD uce MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem Pdb (r:Cell .qa o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .qa k l s a d o i b yy P R H T v):
 0<=2*k+1*a+3*(a%2)+6*i-4*b+2*T:=by
 have Od:=Haw r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine L6 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r0
 .exact OB WK
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OB r9
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB Sj
 .exact OB XZ
 .clear * - LQ Oo PZ r6 r7 r9;omega
 .exact OE NG OI r8 r9
 .exact OC r8 tr
 .exact OA
 .exact OA
 .exact OB ex
 .exact OB Od
 .exact OE VR NA r0 NZ
 .exact OB r0
 .exact OC r3 r0
 .exact OB Pr
 .exact OF Vo r0 r3 r5 NZ
 .exact OF Vo r0 r3 r5 NZ
 .exact OB r3
 .exact OA
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQa64
section UnitCompanionHb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKG:=XO jP (fun i=>[MKL,RRL,MGy,RRM,MHd,RRN,RRO,RRP].getD i MKL) (fun i=>[(wJv),(wRk),(wKO),(wIN),((fun t=>jD (t%268435456) (t>>>28))),(wD3),(wDq),(wAk),(wP6),(wE6),(wUN),(wEd),(wIT),(wSb),(wMH),(wI6),(wB6),(wFP),(wFO),(wEp),(wRY),(wA),(wJ1),(wMx),(wFM),(wRG),(wLP),(wOo),(wWO),(wCN),(wV2)].getD i (wJv)) (wJv) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem L5 {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA rB rC:ℤ}
 (h:0<=i-b)
 (q:0<= -i+e)
 (y:0<=1-e)
 (K:0<=H)
 (p:0<=a-z)
 (J:0<=1-z)
 (a7:0<=m)
 (c6:UQ o g m)
 (a9:0<=k+2*i-m)
 (d4:0<= -2*d+o)
 (U:AM0 a d o i)
 (V:0<=g)
 (x:0<=yy)
 (t:0<= -l+2*s-o)
 (e2:0<= -d+o-z+i)
 (d0:0<=k+3*i+T)
 (M:AvJ l i o g m)
 (c9:Xp a i R m)
 (C:AxA o g m a i R)
 (n:WR s yy R T g)
 (b9:bZ7 a d o R g i e m)
 (S:Ye k a R H xr)
 (Q:VA k a R H xr)
 (c4:Wp a o R T g uu)
 (c3:sY a o R T g uu)
 (D:0<=2+yy+v-g)
 (d9:BZK k l s a d o z i b yy H v)
 (F:BZL k l s a d z i b yy v)
 (l6:0<=rB)
 (h3:0<=2-rB)
 (e7:Ay9 k z)
 (e5:Dq9 uu rB)
 (h6:A6i xr uu)
 (g2:AMZ k xr)
 (h0:Cro k a)
 (Od:0<=2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (RL:vU a e i m k z)
 (ucr:pX e g o d)
 (ucp:BFA e o d g)
 (Ps:AkR o d)
 (G3h:bZZ d)
 (udM:CD6 a z)
 (uei:AQe a z)
 (udU:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(4))
 (udT:I6Y g xr rB)
 (GWz:0<=b)
 (Au6:0<=i):
 0<=2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! MB
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (ebZ k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA rB rC)
   PkJ
  (jP 30 (wJv 0x10d3d0214f27de) (jP 33 (bKG 0x284c992218ab966e40074e8c19289780011163bfe5f0878097856ff387e06c0bca7764e4c13e3cf7c1888ecfd29f269003e0404bc3037a0f0aa792405e27359dc22823afe763e00f027e12bbc89121328a3800f2f8217277fc00a043e0bb7f04074bb020bb3c1f0508f02ccf28a7c0f05659709930e14f89dcf440011e52b00025e142fa05c2025f49323c607a41557b40f3bdcb5804f00f580870b15ec0fc9240d0309000ab0962c787e4ab0940224f0a0ad61f264d7023f1cb1102784f0caf97a79dee8e015de325810e152388e034ac270604422b03406e270248bb9179d4fb9326180dc5280687e11647a55be0013043303f0644e524579d6f6a362d45cc9810f0c4dea4efc1012fc19e4c67d11c5ee1f3abe923a6c10f00c338e0b09e81581a54021c1107c35e02a2b642e75fe7cc4d9c3680545e2f79d00cc47d30953b1e847d85304fe01849161313e3cec28fc2763c160cc0a782c3e84812fab4eb00810f7078e182309770bc4986349d9f1ef25cc8a9e92021e1e0ba585b812e50083c90844794c0854b0b3d8ef78914c04f79ec0438681e2b) (bKG 0x4c99024ad1254a512244848b82dcb8b0ca22d60e05f14f76bf960a153202c21f0057cf1e960c654586522d4100cc5ced7f83a650504d004bbea2448909b2f04bd023f8cb338aee76bf14c01be1298107008230f0b49e3d40672865138700c060a9daff71636f0b08a00937e44890951706d9716172c7f41c0be29eed7f4415454c80b087c015f394179466241f4351676bfa82afc10250041ef11013906216280404123b5fc0c1915007bbe9281705b9716172c15459c37c3409eeb7fc7a6405843e00af9cb0632a2c2f0148b50e62e75bf83d32828268025df1715e57ac23715e279d7fc2bb1a0bb012f08b5d418ca0f062706020b70da2cea7f992ac5128025cfa1022282c8bd84820b8182899ddf8780b803b8f4a00b227b84c102e0c094eb7c803500ac020b7162b95dc0346718ee31d9f581d4a3020f086fdb2a54c9900391304b02c010204a767ee01900560105bc2542600d5f2335993212a13006af1002f912b04040404a3aff9044031a0b305500969e466b224484c40ac918c2e2ce040222a3aff2122046201a804b3f1a08c8adc251475ff080052ac0d006e5e05827287003433861fc10211ceffe095a780451ed38041e4400002c358f500ee0580711c214b8aa3bdfb85428bf30ce1c24d)))
  (MC (TB h q y K p J) (TB a7 c6 a9 d4 U V) (TB x t e2 d0 M c9) (TB C n b9 S Q c4) (TB c3 D d9 F l6 h3) (TB e7 e5 h6 g2 h0 Od) (TB RL ucr ucp Ps G3h udM) (TB uei udU udT GWz Au6 MB))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem PdZ (r:Cell .hb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have Od:=Imn r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine L5 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r3
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB r5
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OC OI r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .clear * - LQ PN Sl;omega
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OB ex
 .exact OB eu
 .exact OB eu
 .exact OF ex ey je op we
 .exact OB pa
 .exact OB pc
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .exact OC ex nc
 .clear * - na nb nc nd ne nf ng;omega
 .clear * - ex ey je na nb nc nd ne nf ng op we;omega
 .clear * - ex ey je op NA we;omega
 .exact OF ex ey je op we
 .exact OB Od
 .exact OE VR NA r0 NZ
 .exact OE PT PZ LQ r0
 .exact OE PT PZ LQ r0
 .exact OA
 .clear * - NA My na nb nc nd ne nf ng op we je ex ey;omega
 .exact OA
 .exact OA
 .clear * - NA My na nb nc nd ne nf ng op we je ex ey;omega
 .clear * - NA My na nb nc nd ne nf ng op we je ex ey;omega
 .exact OB r3
 .exact OB r0
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionHb64
end ProofsCompanionHb64

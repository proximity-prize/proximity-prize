import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
section ProofsCompanionQaRoot69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS224_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 23 (b 11 (b 5 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v16)))) (b 3 (l (L z0 v11)) (b 4 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 8 (b 6 (l (L z0 v6)) (b 7 (l (L z0 v17)) (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))))) (b 9 (l (L z0 (d (a v0 (m 2 v7)) v17))) (b 10 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5))))))) (b 17 (b 14 (b 12 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (b 13 (l (L z0 v15)) (l (L z0 v9)))) (b 15 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (b 16 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17))))))) (b 20 (b 18 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (a (d (a (a (d v3 v5) v7) (m 2 v10)) (m 2 v15)) v17)) (L z0 (d (a (d (d (a (g v3) v5) v7) (m 2 v10)) (m 2 v15)) v17))))) (b 19 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))) (b 21 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (b 22 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v15)) v21))) (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v15) v22)))))))) (b 34 (b 28 (b 25 (b 24 (l (A (L z0 (g v19)) (L z0 (g v20)))) (l (A (L z0 (a (g v21) v22)) (L z0 (a (g v20) v22))))) (b 26 (l (A (L z0 (a (a (a v1 v5) (m 2 v12)) (m 2 v15))) (L z0 (a (a (d (m (-2) v9) (m 2 v10)) (m 2 v12)) (m 2 v15))))) (b 27 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v23)))))) (b 31 (b 29 (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))) (b 30 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (l (A (L z0 (d (a (d (g (n 2)) v9) v15) v23)) (L z0 (a (d v9 v15) v23)))))) (b 32 (l (A (L z0 (d (d (g v9) v15) v23)) (L z0 (a (a (a (g (n 2)) v9) v15) v23)))) (b 33 (l (L z0 (a (d (a (a (a (m 2 v0) v4) v6) (m 7 v7)) (m 2 v8)) (m 2 v12)))) (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))))))) (b 40 (b 37 (b 35 (l (L z0 (d z1 v7))) (b 36 (l (L z0 (d z1 v8))) (l (L z0 (d v7 v8))))) (b 38 (l (A (L z0 (d (a (a (a v15 v3) v10) v4) v5)) (L z0 (d (a (m 4 (d (a (a (a v15 v3) v10) v4) v5)) (m 2 (a (a (d (d (a v5 (m 2 v15)) v3) v16) v7) z1))) v17)))) (b 39 (l (L z0 (a (a (d v27 v10) v12) v28))) (l (A (L z0 (g v15)) (L z0 (g v9))))))) (b 43 (b 41 (l (L z0 (d (n 2) v28))) (b 42 (l (A (L z0 (d v27 z0)) (L z0 (a (d (g (n 2)) v10) v12)))) (l (A (L z0 (d v27 (n 4))) (L z0 (a (d (n 2) v10) v12)))))) (b 44 (l (A (L z0 (d v27 (n 8))) (L z0 (a (d (n 6) v10) v12)))) (b 45 (l (L z0 (a (a (d v13 v15) v9) v23))) (l (T (a (a (a (a (d (a (a (a (a (d (m 4 v0) (m 4 v2)) (m 1 v3)) (m 2 v4)) (m 1 v5)) (m 21 v7)) (m 8 v8)) (m 4 v9)) (m 2 v12)) (m 2 v13)) (m 1 v27)) z0))))))))
def c:=u 20 20 0x8403a524140a03807c261e45a06c343c03e1e4041e40e0f02e0d4161e40c08c080a446bb4481e44c1e4503c4587841a0f440
def e:=u 16 18 0xc03ab41440380c26145a44364406203e2404102e44164c0c8448144c1450105224584c10
def f:=u 23 20 0x3e80400905009e100b445a5a086c0390281621a0114062d007c1dc0c815a0750c44801f0940f91310b02703e4500ec0a45a11600f22005041c
def h:=u 21 20 0x5901d20d05014070154281522d029028148685403e1a6070a80b83c82c46c0c9e2240a9130548a02a0522a22c2a1068248201541c
def i:=u 19 19 0x580e8c01c05c26168b4b10d80a05014342c07c5901058170341645819591205a260b450160a459161160817400
def j:=u 18 17 0x583a090785022070507c5a070d02c0e3c0f02416d91207c4c1f14028563d161e41a0b0401c40
def k:=u 20 14 0xfc14280381e45a784360443404c063c03e0cc161a408ac4481e0523c4581e44023c00
def o:=u 15 14 0x101d141e4048408862d6436a07c305a224404e10a48150a2c1410
def q:=u 12 2 0x824838
def _p:IntSum67.Proof:=(s 41 (s 31 (s 28 (u 20 16 0x1041e3e41807414280381e45a044343c03e0ec0e0ec0c12408bc4481e0523c4587841a1644028400) (s 18 q (s 25 (s 17 (s 23 (s 29 c (u 22 20 0x580e8aa41801508008c2612d16811c342580f8230320890100f40e0440b805c0881d1202244c089140290522591612c41a05d1001941c)) (u 22 19 0x12041806608812414067080074281d9168184343b00f8300320380b820408c411201c44c0711405a0523b1161d841a0e11000441c)) (s 37 (s 18 (u 20 17 0x1841e0c02418418010220441403c201745a044342e03e070320bc0ea84480a04a170522e4586841a04440) (u 16 13 0x441e402410230c20145a203e10320c0e8448204a10522458441a)) (u 21 20 0xba010250602b0460b4201fe2d025028208680b412072031fc0f86e065ce44805c2500d130068a03c8523fa2c3f90680e8802141c))) (s 23 (s 29 c (u 18 17 0x303a11078a41805098545a050d0a03e080c8440407038202e07032444814148a458610681440)) (u 20 18 0xc41e204180841402c20054281445a044342803e0a03209c0e0a02e024160240c9044814052284586441a04440))))) (s 18 (s 28 k q) (s 18 (s 23 (u 21 17 0x2241e190120890501984c3245a6421b01f0d0c807c324040c81705d058338113f448190291911606483421440) (u 20 17 0x1f41e64024384141942825c5ac8436054347d03e3202e2cc1611408f6448258524b4583241a164401941c)) (s 25 (s 17 (s 37 (u 22 18 0x2e90792802408a0882641408b0805445a5410d8024342a00f8450320e9022244480501281444c051140400522a11603c440) (s 39 f (s 23 (u 20 20 0x3a41e60024098220e41409c20024261845a744364403e13032084040402e14408984480844c1404e08450100523045814440) (u 19 19 0x610794012048220c828130800a140a45a6086c700f840190202e108110112022260804e088a018148a22c08440)))) (s 29 (u 16 18 0xe03a6024082294140c201c5a34361032240e241634086448144c145008523458341a3440) (s 37 (s 39 (u 16 14 0x441e402410230c20145a4436203e10320c0e8448204a404e10522458) (s 43 (u 16 16 0x103a641e602408230c201c5a34361032140ec448204a144c145008563458341a) (s 30 j (s 42 (u 16 13 0x441e402410230c20145a443610320c0e203c8448204a10542458) o)))) (s 43 (u 20 20 0x803a0641e024020702201c201b45a3643606434090320ac0ec04480104a1244c1245009056364583641a064400641c02400) (s 30 j (s 39 f (s 42 (u 19 17 0x54020a0460b0807a2d3c43608814110d01209034061e064780f012236e448050943c150f22c0a41c) o))))))) (s 28 k (s 23 (u 18 18 0x6d07a802431050a038150987c5ac90da303e280c94404280b86c1611020a446a912078523d1604440) (u 17 16 0x320f3c090c8282c28162d510d9e07c50322817130584811044814291516048802c1c))))))) (s 23 (s 31 (s 29 (s 28 (u 20 20 0x5803a41414040380ac261545a0440a044342a03e2a4041540e1502e0c41637c0ca04481544c15450150522a4585441a22c10) c) (s 24 (u 18 21 0x503a0907a8418500c1442a07098545a050d0a03e19011442c0c0b814160b032444815130545054148a4580b0401440) (u 18 22 0x100e94418180c01c2005098342815168140a050d0a03e11010642c080b81c0c0511a544815130545014148a458390686410))) (s 18 (s 28 (s 29 e i) q) (s 18 (s 24 (u 15 20 0x283c809220c14146060d0a86130c5a286c9011a16102e182c70322240c4c18a0a148a2c1c10) (s 33 (s 28 (s 29 e i) (u 18 24 0x150088024190603414380c03c20100e01c261d0a0645a490d8140a050d0603e19010e42c0c0b85042b9120644c19140605231160ac10)) (s 33 (u 16 19 0x4024403014200c262428145a4436203e2404442c102e1c0c10428448144c1450105224584c10) (s 29 (s 28 e (u 17 18 0x1a074bc14501c0b098a8b544360e05070d1407ca404281713059788d9c482a2615140a0a4a458)) (u 18 22 0x100e860300708014260d0a0545a290d8140a050d04404190b0202e07030a0420511a544815130545014148a458110686410))))) (u 15 18 0xa0f2024483050506130c5a486c40f9202102e182c70322240c4c18a06148a2c1c10)))) (s 18 (s 28 (s 29 (s 31 h (u 17 19 0x780eb6828a0380a1409169086ca406201f03038405ca416460641120489824501029111610820141c)) (s 31 (u 19 20 0x2c074dd060781c05c28168b409028121a1603e1605c19058720654448168982d14058291645858834390402e0e0d400) (u 19 20 0x2c0742d060781c05c28168b4b10d81205024342c07c2c0b8320b0e40ca88902d1305a280b0522c8b0390402e0e0d400))) q) (s 18 (s 31 (s 29 (s 28 h (u 17 12 0xa01d3009208280c20401c0d0a0381c602e320b211118834241c)) (u 19 20 0xc074c90603a0a02c200a850291681205024342807c280b8320b02c0c0488d2912052260a450140a451161420d0a410)) (u 19 20 0x340486705036100d4281c8b5490d8060501c346c07c680b8860b0c40c0188dab12072260e450180a471160fe0801440)) (u 15 18 0xa0f4024e8309050a140c5a286c80b8e0b140c88903130628385228b05068a08141c)))))
end _IS224_0
set_option maxHeartbeats 140000000 in
private theorem tree69QaRoot {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (U:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (f8:0≤ -xr∨0≤ -yr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b5:0≤ -s∨0≤ -1+s)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d8:0≤ -yy-g-rA∨0≤ -2+yy+g+rA)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusbs:0≤ i-b)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusred:0≤ -g∨0≤ -yy)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T)
 (plusrr6:0≤ Pay-(4)∨0≤ (2)-R+T)
 (plusrr8:0≤ Pay-(8)∨0≤ (6)-R+T)
 (plusv1:0≤ v-g+yy+rA):
 0≤4*k-4*s+1*a+2*d+1*o+21*i-8*b+4*yy+2*T+2*v+1*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rC) (.leaf rD)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  _IS224_0._t
  _IS224_0._p
  ⟨⟨⟨⟨⟨vb65,I⟩,⟨f,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨h0,f0⟩⟩,⟨r,⟨d3,a0⟩⟩⟩⟩,⟨⟨⟨h,⟨M,q⟩⟩,⟨u,⟨F,a9⟩⟩⟩,⟨⟨U,⟨K,b6⟩⟩,⟨b9,⟨b0,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f8,a6⟩,⟨e1,⟨d1,c2⟩⟩⟩,⟨⟨b5,⟨A,f5⟩⟩,⟨d8,⟨score62,plusaug2⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusbs⟩⟩,⟨plusqrr,⟨plusrcap,plusred⟩⟩⟩,⟨⟨plusrhi,⟨plusrr4,plusrr6⟩⟩,⟨plusrr8,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69QaRoot (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay):
 0≤4*k-4*s+1*a+2*d+1*o+21*i-8*b+4*yy+2*T+2*v+1*Pay:=by
 have score62:=row62c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree69QaRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - red;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionQaRoot69
section ProofsCompanionNrRoot69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS224_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (d v7 v8))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 (d z1 v6)))))) (b 10 (b 8 (l (L z0 v16)) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 12 (b 11 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 13 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 21 (b 17 (b 15 (l (L z0 v23)) (b 16 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v14)))) (b 19 (b 18 (l (L z0 v24)) (l (L z0 v9))) (b 20 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (A (L z0 (a (g v1) (m 2 v7))) (L z0 (a (d (a (d (g v1) v5) (m 2 v7)) (m 2 v14)) (m 2 v16)))))))) (b 24 (b 22 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (b 23 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v8)) (A (L z0 (a (g z1) v3)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v16))))))) (b 26 (b 25 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23)))))) (b 27 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 42 (b 35 (b 31 (b 29 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (b 30 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))))) (b 33 (b 32 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v21))) (l (A (L z0 (a (g v18) v19)) (L z0 v19)))) (b 34 (l (A (L z0 (d v20 v21)) (L z0 (a (g v19) v20)))) (l (L z0 (d (a (a z1 v9) v13) v14)))))) (b 38 (b 36 (l (L z0 (a (d (a (a z1 v9) v13) v14) v21))) (b 37 (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v18) v19) v21))) (l (L z0 (d z1 v26))))) (b 40 (b 39 (l (L z0 (a (d (a v9 v13) v14) v26))) (l (L z0 (d z1 v27)))) (b 41 (l (L z0 (a (a (d (a v9 v13) v14) v21) v27))) (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))))))) (b 49 (b 45 (b 43 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (b 44 (l (A (L z0 (d (a v9 v14) v26)) (L z0 (a (d (d (g (n 2)) v9) v14) v26)))) (l (A (L z0 (d (d (d (d (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v12))) (L z0 (a (a (a v0 (m 2 v5)) (m 4 v7)) (m 2 v12))))))) (b 47 (b 46 (l (A (L z0 (d (a (d (g v0) (m 2 v3)) (m 4 v5)) (m 2 v27))) (L z0 (a (d (a (a (g (n 4)) v0) (m 2 v3)) (m 4 v5)) (m 2 v27))))) (l (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d (d v5 (m 2 v4)) z1))))) (b 48 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))))) (b 52 (b 50 (l (A (L z0 (g v15)) (A (L z0 (d v23 z1)) (L z0 (a (g v5) (m 2 v4)))))) (b 51 (l (L z0 (a z1 v5))) (l (L z0 (a (a (d v29 v10) v12) v30))))) (b 54 (b 53 (l (L z0 (d (n 2) v30))) (l (A (L z0 (d v29 z0)) (L z0 (a (d (g (n 2)) v10) v12))))) (b 55 (l (A (L z0 (d v29 (n 4))) (L z0 (a (d (n 2) v10) v12)))) (l (T (a (a (a (a (d (a (d (a (d (a (d (a (d (m 4 v0) (m 1 v2)) (m 1 v3)) (m 2 v4)) (m 3 v5)) (m 1 v6)) (m 18 v7)) (m 6 v8)) (m 4 v9)) (m 2 v10)) (m 11 v11)) (m 5 v12)) (m 2 v13)) (m 2 v29)) z0))))))))
def c:=u 18 25 0x1832240a06c08301080c2ac9018c43a290e04436191b86030211201c0477008640a1109144261b1800c64111984468201b04444210f87c16
def e:=u 17 19 0x20c880856406221d030781834246e1018110f018080c0e620109029084884261632101b088882c16
def f:=u 15 12 0xc064810921d1410283c30b0a0d243c181c81612122426
def h:=u 16 8 0x803220420c2a243a1c10143820582426
def i:=u 16 18 0x403220429c06243a0c1c0c6e0830205220401434144c0c181056305434020c0a14661468
def j:=u 14 9 0xc127078c2c706882e6161426317a06c
def k:=u 14 8 0x5078c2c506882e6161426519206c
def o:=u 16 16 0x14461422b406146e1030144c144e105618586402140a2426206a143e085a1416
def q:=u 15 14 0xa230c00b80c31b8418144e20b0d0086050c2620d450f842d0c16
def r:=u 12 4 0xc20c4a856c24
def t:=u 12 3 0x82ec0e854
def _p:IntSum67.Proof:=(s 24 (s 43 (s 53 (s 44 (s 54 (s 33 (u 15 18 0x6041042b80c50e860f0c1a18dc20c0a1e0858680430292122c2628c841b0a220c16) (u 19 22 0x62230c40804084030ab72030243a03820050e052370a0307480429028421228426048c011190423308468180d821110621f0a416)) (s 23 (u 16 18 0x2c123c085c068c1e2c2c8c1a0c6e0830302e144c105680580c0a7c2614661468a06c0c16) (s 23 j k))) (s 42 (s 23 (s 45 (s 41 (s 46 (u 15 14 0x12045c0618dc20c0c17405228a070086052c2630b841a8a1f085a) (u 17 20 0x1a091902028553c06121c11080486c2c6e141811120705c1450382a2f0085814cc26142e141a8a87c085a)) (u 18 22 0xb0001c12090200c2ab70181438090801436131b848300912100521d13070566d0084c0a3f09874661d1a0206a090f8cc16)) q) (s 23 (s 45 (u 17 20 0x1a09050aa780c24382210090d858dc28302224180b828a070545e010b029984c3c602835150f810b42c16) q) t)) (u 15 14 0x6005c0618dc20c0a26105620a82161a010c0a184c5198a340c16))) (u 17 18 0x6800140c0e0959018d828241e0e160906848dc20302226101598804140a2233111a0c0d42416)) r) (s 43 (s 24 (s 53 (s 41 (s 44 (s 54 (s 33 (u 15 17 0xc221085701861d0c6e106030f0626085668043028a12242628c841b06220c16) (u 18 23 0x2446090205422081080c2add018243a070401438151b8503071008540a2109144260918044640d19834681c1b08444090f85416)) (s 23 (u 16 19 0x2c1234080c225c06841e2c2c841a0c6e0830302e144c105678580c0a742614661468986c0c16) (s 23 j k))) (s 23 (s 45 (u 18 19 0x64081108ac406111b84030180b880520d140544c14158185849008440a410981466051a0706a0d0f8185a) o) (s 23 (s 45 (u 18 19 0x4422b1018446e100c0602e201483450151305056061612402110290426191801466051a0706a0d0f8185a) o) (u 16 16 0x1422b406146e1030182e2052244c1c0e205618586402140a142614661468106a)))) (u 15 14 0x6115c0618dc20c1029144c20acd008605242618cc31a04351c16)) (u 15 18 0x6000c0c1824308ae031c14183c30b060d0c6e1060513082b340228cc51a0c350c16)) (s 53 (s 41 (s 44 (s 23 (s 25 (s 33 f h) (s 54 (s 33 e (s 20 c (s 32 (u 18 26 0x40c84446020a03c080c10b04060d0e80c1e030e00c1a111b840300e0b82040050d0140453008440a110911426111984468101b04444110f85416) (u 18 24 0x40c82c08101080c2ab1018443a030401c1e050e01c1a111b840300a0b82040050115c02110288424410984466111a0406c211105416)))) (u 19 20 0x20644f048c2042c4068483c530b2120d0446e08060600b80a020844c100acfa16022053b426108cc211a2903605416))) (s 23 (s 54 (s 25 (s 33 f h) (s 33 e (s 20 c (s 32 (u 18 26 0x40c84446020a03042c1018343a030780c3803068446e100c0382e081001434050114c02110284424450983c60111984468101b04444110f85416) (u 18 24 0x40c84042030aac406110e80c1007078143807068446e100c0282e08100140457008440a2109104260b1804466111a0406c211105416))))) j) (s 54 (s 25 (s 33 f h) (s 33 e (s 20 c (s 32 (u 17 25 0x8321223120a03810a042c203290e89870246e1018220b820800c3406022b008481424240e300319048cc2468103609110487c2c16) (u 17 23 0x20c818103042061559018687414381237080c0205c104006022f008481444243a130318038c824661234081b088882c16))))) k))) (s 45 (s 42 (s 23 (s 46 (u 15 16 0x4811701860e0c6e106080ba029145010a85008605342630b841a8a1f085a) (s 20 (u 17 20 0x101419022780c2c1c121c11080486c2c6e141811120c05c1450342a250085814f426142e141a8a87c085a) (u 16 21 0x241210284408cc061c1c1438442014361c6e18302448402e1450585454021c0a9426185c306a343e085a))) (s 23 (s 46 (u 15 16 0xb80c30706370830405d0148a28085428043029a13185c48c041a8a1f085a) (s 20 (u 17 20 0x10144f018583824382210090d858dc28302224180b828a068544a010b029e84c285c3230141a8a87c085a) (u 16 21 0x24121028cc061c1c1438442014361c6e18302448402e1450585454021c0a9426185c4460306a343e085a))) t)) (s 33 (u 16 16 0x2042b406243a141c146e10302052243c185418586402140a44241426206a2444) (s 20 (u 15 17 0x82820857018a1d0c1c187031b8418105230a82161a010c0a28485198a341444) (s 25 (s 23 (s 32 i (u 15 18 0x8190c081085701861d0c1c18dc20c041710521080513082b085858043028e13106a)) (s 23 (s 32 i (u 15 18 0x8190842b80c30e860e0c6e106020b882908402898415842c2c0218147098630106a)) (u 18 24 0x180c86828190213042070aac4064d0e8441c270e0446e100c1182e20148345015130505649008440a191805466151a0306a0d0f8185a))) (s 49 (u 19 23 0x80c8081402042b080c090e80a1c0846e10060501480a280f44c1e0ac30150542c30402108142909810310f4661e8d0041a80a1f0085a) (s 49 (u 16 14 0xb406146e10302052244c2056185418586402140a1426106224662468) (u 19 23 0x80c8081402042b080c090e80a1c0846e10060a01480a28024041e8983c158882a0f858608042102850310f4661e8d0041a80a1f0085a))))))) (u 18 19 0x744609000240cb1018441c111b8403020148144c2513810562e1618402090281466051a0706a1d0f8485a))) (u 15 13 0x5c06183831b8418205228984159a010c0a484c5198a341c16)) (u 15 18 0x6000c0c18257018e0a0c1c183c30b060d0c6e1060513082b340228cc51a10350c16))) r))
end _IS224_1
set_option maxHeartbeats 140000000 in
private theorem tree69NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (h:0≤ i-b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (a7:0≤ k+2*i)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (c2:0≤ -d∨0≤ -1+d)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (r3:0≤ -k-2*a+4*o-2*rB∨0≤ -4+k+2*a-4*o+2*rB)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T)
 (plusrr6:0≤ Pay-(4)∨0≤ (2)-R+T):
 0≤4*k-1*s+1*a-2*d+3*o-1*z+18*i-6*b+4*yy-2*R+11*H+5*T+2*v+2*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 21 (.branch 20 (.leaf yr) (.leaf uu)) (.branch 22 (.leaf zz) (.leaf y)))) (.branch 27 (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rA))) (.branch 29 (.branch 28 (.leaf rB) (.leaf rC)) (.branch 30 (.leaf Pay) (.leaf rem67))))))
  _IS224_1._t
  _IS224_1._p
  ⟨⟨⟨⟨⟨M,⟨h,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨d4,⟨a9,Q⟩⟩,⟨⟨a7,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,b3⟩⟩,⟨⟨a1,n⟩,⟨p,V⟩⟩⟩,⟨⟨a3,⟨b8,c1⟩⟩,⟨⟨c,A⟩,⟨c7,b7⟩⟩⟩⟩⟩,⟨⟨⟨⟨b2,⟨a8,c8⟩⟩,⟨⟨r,c4⟩,⟨a2,q⟩⟩⟩,⟨⟨K,⟨c0,d7⟩⟩,⟨⟨d2,e0⟩,⟨c9,c2⟩⟩⟩⟩,⟨⟨⟨f6,⟨e9,g5⟩⟩,⟨⟨r3,plusaug18⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨plusaug42,⟨plusaug8,plusrcap⟩⟩,⟨⟨plusrhi,plusrr4⟩,⟨plusrr6,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤4*k-1*s+1*a-2*d+3*o-1*(a%2)+18*i-6*b+4*yy-2*R+11*H+5*T+2*v+2*Pay:=by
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
 refine tree69NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tu;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNrRoot69
section ProofsCompanionPaMix69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS224_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 32 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11))))) (b 6 (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))) (b 7 (l (L z0 v6)) (l (L z0 (d z1 v6)))))) (b 12 (b 10 (b 9 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16)))) (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5))))) (b 14 (b 13 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7)))) (b 15 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 (a (d (a (g v4) v5) v6) v7))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))))) (b 22 (b 21 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18))))) (b 23 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v19)))))) (b 28 (b 26 (b 25 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v20)))) (b 27 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))) (l (A (L z0 (d v17 v18)) (L z0 v17))))) (b 30 (b 29 (l (L z0 (g v17))) (l (A (L z0 (a (g v19) v20)) (L z0 (a (g v18) v20))))) (b 31 (l (A (L z0 (d v18 v19)) (L z0 (d v18 v20)))) (l (L z0 (a (d (d z1 v10) v12) v13)))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (a (d (a (d (a (m 6 v0) (m 3 v3)) v6) (m 20 v7)) (m 2 v8)) (m 4 v13))))) (b 35 (l (L z0 (a (d (a (d (d (a (d (d (m 12 v0) v1) (m 6 v2)) (m 4 v3)) v5) v6) (m 40 v7)) (m 3 v8)) (m 4 v13)))) (l (L z0 (a (d (a (d (a (a (m 6 v0) (m 4 v3)) (m 2 v4)) (m 4 v6)) (m 22 v7)) (m 2 v8)) (m 4 v13)))))) (b 38 (b 37 (l (L z0 (a (a (d (a (d (a (m 6 v0) (m 2 v3)) v6) (m 20 v7)) v8) (m 3 v11)) (m 4 v13)))) (l (L z0 (d z1 v21)))) (b 39 (l (L z0 (a (a (d (g v10) v12) v13) v21))) (l (L z0 v22))))) (b 44 (b 42 (b 41 (l (L z0 (d z1 v22))) (l (L z0 v23))) (b 43 (l (L z0 (d z1 v23))) (l (A (L z0 (g v14)) (L z0 (a (g z1) v14)))))) (b 46 (b 45 (l (A (L z0 (a (d (g (n 2)) v17) v23)) (L z0 (d v17 v23)))) (l (A (L z0 (a (d (g v0) (m 2 v6)) (m 2 v23))) (L z0 (d (a (a (g (n 4)) v0) (m 2 v6)) (m 2 v23)))))) (b 47 (l (A (L z0 (d (d (d (g (n 2)) v10) v12) v21)) (L z0 (a (a v10 v12) v21)))) (l (A (L z0 (g v6)) (L z0 (a (g z1) v6)))))))) (b 56 (b 52 (b 50 (b 49 (l (A (L z0 (a (d (d (g (n 4)) v0) (m 2 v6)) (m 2 v23))) (L z0 (d (a v0 (m 2 v6)) (m 2 v23))))) (l (A (L z0 (a (a (a (d (g (n 2)) v1) v3) v12) v22)) (L z0 (d (d (d v1 v3) v12) v22))))) (b 51 (l (A (L z0 (g v15)) (A (L z0 (g v14)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (L z0 (d z1 v7))))) (b 54 (b 53 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))) (b 55 (l (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) v8)))) (l (A (L z0 (a (g v9) z0)) (L z0 (d v9 z1))))))) (b 60 (b 58 (b 57 (l (A (L z0 (d z0 (a (d (a (m (-1) v10) v12) (m 1 v24)) v25))) (L z0 (d (a (d (a (m (-1) v10) v12) (m 1 v24)) v25) (n 2))))) (l (A (L z0 (d z0 (a (d (m (-1) v17) (m 1 v22)) v24))) (L z0 (d (a (d (m (-1) v17) (m 1 v22)) v24) (n 2)))))) (b 59 (l (A (L z0 (d (g (n 2)) (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v24))) (L z0 (d (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v24) z0)))) (l (A (L z0 (g v7)) (L z0 (d v7 z1)))))) (b 62 (b 61 (l (L z0 (a (a v26 v23) v18))) (l (A (L z0 (a v26 v25)) (L z0 (a (a (d v26 v19) v18) v21))))) (b 63 (l (B (L z0 v25) (L z0 (d z1 v25)))) (b 64 (l (B (L z0 v24) (L z0 (d z1 v24)))) (l (T (a (a (a (d (d (a (d (a (d (a (d (m 4 v0) (m 1 v1)) (m 1 v3)) (m 1 v4)) (m 1 v5)) (m 1 v6)) (m 14 v7)) (m 2 v8)) (m 2 v10)) (m 7 v11)) (m 2 v13)) (m 2 v26)) z0)))))))))
def _p:IntSum67.Proof:=(s 44 (s 27 (s 30 (s 48 (s 43 (u 17 18 0x282ca05612400d07a88a8d40c401b0d0a078243c100a2208160e0c0c4660a34111e04808242a) (u 14 14 0x30224068158c1850b903cd15340c40d8c2861814227198c1a)) (s 53 (u 18 18 0x1d080740a3100024481d200742e1d0b0703c3d1507036190f8a05812180d422301a8e4780709b1404) (u 16 18 0x1420140a1480240e142e142c103c14541036243e2058186034222468406a24780c269404))) (u 21 20 0x4b20e2590c88a8004b4800f20f02f1185a8581a4424b01e4b1151a406c1e42807a0903d040068809605822a342591e07483595404)) (u 12 3 0xc54836858)) (s 48 (u 13 7 0x50e182940c60841610c1466) (s 57 (s 53 (s 61 (s 58 (u 22 20 0x1f90e00e4200830281b4161af050524000ed2003041e1af0400b4441290f801c401481a84a0741d81e87647d1291f81a4268150104a430) (s 43 (u 18 20 0x410e0440a0d02044161d05084000f120c056212001c1e190b0741003110c0582c1a8c478101e8447d0909b5c04) (s 30 (s 45 (u 19 20 0x228704d020120b074480c0ac392008a170e42c22078090300e1414058090b445088a8350b478220f4451f42a0d47404) (u 18 19 0x34381d080740a3100024481d200742e1d0b0703c09148643e12168d422301a874781c1e8747d0709b1404)) (s 47 (s 55 (s 45 (s 59 (s 49 (s 29 (u 18 22 0xd0807408240e8f400111204c50241589480250b80c46130b0903c251484c2824160486213088d06a481e9247d0f06a1404) (s 56 (u 20 22 0x10c0a06c08104162003a8a400204340fc48304502048046452234280243e46058300623086a2006e2e0704007a1247d2e47f25c041042a) (u 22 21 0x11420185000064500e12003241e2f9061ae42e02311a724521890a04e43e015102720580181885506a7d81c1ae0741c01ea6647d1211f8e941a))) (s 56 (u 20 23 0x764382e41c2e432154080b4800a41e05c461742c2e03c6b40c014405f058160622f85a2c4220906a1607016072a30761607a0e41a00c264f404) (u 20 21 0x5c200840a10c801e41e3d41882c2eacc52154282143e03440ac8580d8620dc4e1b06ab1070828742107ad247d2ec7e4bc1a1fc04))) (u 17 20 0x121c07028883844321240030604858a85e201e29148887c50602211101a9d0ec407a223e87068284d2404)) (u 17 20 0x121c07028883844327600092001830242c542f100f148a4443e282d1108880d4407a223e87068284d2404)) (u 17 16 0x321905020682834000a240d200188c342c301e0d04080d4606e303d191f448352404)) (u 17 20 0x321009028c8386432260a09120c90014461a1620178c0781c241a29070a060b0806a603d311f42835e404))))) (s 43 (u 16 20 0x4438140a140814161c142400144820562480142e242c144a1c1030581422306a3478107a0c26d404) (s 45 (u 19 19 0x450e09a04024160e8901815872401142e1c858090300e141144a280b0121688a111506a168f0441e82a0d47404) (u 18 18 0xd0e074201d028c4000912074801d0b8742c09148744a190f8485a35088c06a1d1e0707a0709b1404)))) (s 50 (u 12 3 0xc0286486a) (s 61 (s 50 (u 18 20 0x110e0740a1105814140f120848007078940e190b0141003110606030190b468501a8c478101e8447d0909b5c04) (s 46 (s 30 (u 19 20 0x1e870050283a400742e100b8071183a160844c0e0781c160ba11040640a8cc2d1a03a3c0707a0e8fa05068221341404) (s 47 (u 18 21 0x743821070843211200141818170442c3c178644c200f0b452090f858603908884682c1a8807a211f4341a0f09aa404) (s 54 (s 56 (u 21 21 0x245020a400510784188c4305e0b61210114842850024402002c009088840c8064661ea3410e1b0040e0020724103d2011f40a83543404) (u 18 20 0xd0e0541407120548015078340e10170444c150400c40061907c680a1a88070281e9247d211f82c1a0709a4c04)) (u 20 21 0xb4382241c2243202448224801c05c084461142c1c44c2203c08c24384220c0640646618c681986c4407a4447d0d41a05c26fe404)))) (s 54 (s 47 (u 17 19 0x130284900405c5c2f0509208a414282225110f840b070600432111a2f0d4306c203d111f41834a404) (u 22 20 0x2052002d41e0081704044620e1782a42420514840c280091280243e0131008105820a19006c661e51a07e06c4081e90247d02f06a85404)) (u 19 19 0x490287a401005c0788c1f091022907c282089403040821f0f058110c024191b8351706c3c0f4791f4120d4b404)))) (s 50 (u 16 18 0x1438240a141614482480240e142e242c144a1860142220643468506a3478107a0c26d404) (u 19 19 0x1d0e02a050f4801e85c171187a160f44a1087c0c160303017422180c84d1a098350f4781e0f405068121371404))))) (u 12 5 0xc52858c4e872c7f))))
end _IS224_2
set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf xr)) (.branch 19 (.leaf yr) (.leaf uu)))) (.branch 23 (.branch 21 (.leaf zz) (.branch 22 (.leaf rA) (.leaf rB))) (.branch 25 (.branch 24 (.leaf rC) (.leaf rU)) (.branch 26 (.leaf rH) (.leaf fee))))))
  _IS224_2._t
  _IS224_2._p
  ⟨⟨⟨⟨⟨⟨a4,a2⟩,⟨t,b0⟩⟩,⟨⟨S,E⟩,⟨f2,c2⟩⟩⟩,⟨⟨⟨h0,g7⟩,⟨W,U⟩⟩,⟨⟨c3,q⟩,⟨I,c1⟩⟩⟩⟩,⟨⟨⟨⟨B,n⟩,⟨f5,r⟩⟩,⟨⟨f9,y⟩,⟨d5,c4⟩⟩⟩,⟨⟨⟨u,K⟩,⟨a5,f4⟩⟩,⟨⟨A,rowX63⟩,⟨e4,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j8,d6⟩,⟨h6,c9⟩⟩,⟨⟨a8,g3⟩,⟨e1,l4⟩⟩⟩,⟨⟨⟨b3,f7⟩,⟨e9,b4⟩⟩,⟨⟨j9,m6⟩,⟨c8,d7⟩⟩⟩⟩,⟨⟨⟨⟨k8,l0⟩,⟨plusaug0,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug35,plusaug74⟩⟩⟩,⟨⟨⟨pluscut23,pluscut26⟩,⟨pluscut34,plusintI⟩⟩,⟨⟨plusm2,plusm4⟩,⟨plusrH,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS224_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 v11)))) (b 4 (l (L z0 (d (d z1 v7) v11))) (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 9 (b 7 (l (L z0 v6)) (b 8 (l (L z0 (d z1 v6))) (l (L z0 v16)))) (b 11 (b 10 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16)))) (b 12 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5))))))) (b 20 (b 16 (b 14 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (b 15 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))) (b 18 (b 17 (l (L z0 (a (d (a (g v4) v5) v6) v7))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17))))))) (b 23 (b 21 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (b 22 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))))) (b 25 (b 24 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v19))) (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19)))) (b 26 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v20))) (l (A (L z0 (d v17 v18)) (L z0 v17)))))))) (b 40 (b 33 (b 30 (b 28 (l (L z0 (g v18))) (b 29 (l (A (L z0 (d v18 v19)) (L z0 (d v18 v20)))) (l (L z0 (a (d (d z1 v10) v12) v13))))) (b 31 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (b 32 (l (L z0 (a (d (a (d (d (a (d (d (m 12 v0) v1) (m 6 v2)) (m 4 v3)) v5) v6) (m 40 v7)) (m 3 v8)) (m 4 v13)))) (l (L z0 (a (d (a (d (a (a (m 6 v0) (m 4 v3)) (m 2 v4)) (m 4 v6)) (m 22 v7)) (m 2 v8)) (m 4 v13))))))) (b 36 (b 34 (l (L z0 (a (a (d (a (d (a (m 6 v0) (m 2 v3)) v6) (m 20 v7)) v8) (m 3 v11)) (m 4 v13)))) (b 35 (l (L z0 (d z1 v21))) (l (L z0 (a (a (d (g v10) v12) v13) v21))))) (b 38 (b 37 (l (L z0 (d z1 v22))) (l (A (L z0 (g v14)) (L z0 (a (g z1) v14))))) (b 39 (l (A (L z0 (a (d (g (n 2)) v17) v22)) (L z0 (d v17 v22)))) (l (A (L z0 (a (d (g v0) (m 2 v6)) (m 2 v22))) (L z0 (d (a (a (g (n 4)) v0) (m 2 v6)) (m 2 v22))))))))) (b 47 (b 43 (b 41 (l (A (L z0 (d (d (d (g (n 2)) v10) v12) v21)) (L z0 (a (a v10 v12) v21)))) (b 42 (l (A (L z0 (g v6)) (L z0 (a (g z1) v6)))) (l (A (L z0 (a (d (d (g (n 4)) v0) (m 2 v6)) (m 2 v22))) (L z0 (d (a v0 (m 2 v6)) (m 2 v22))))))) (b 45 (b 44 (l (A (L z0 (g v15)) (A (L z0 (g v14)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (L z0 (d z1 v7)))) (b 46 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 50 (b 48 (l (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) v8)))) (b 49 (l (A (L z0 (a (g v14) z1)) (L z0 (d v14 (n 2))))) (l (A (L z0 (d (g (n 2)) (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v23))) (L z0 (d (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v23) z0)))))) (b 52 (b 51 (l (A (L z0 (g v7)) (L z0 (d v7 z1)))) (l (L z0 (a (a v24 v22) v18)))) (b 53 (l (B (L z0 v23) (L z0 (d z1 v23)))) (l (T (a (a (a (d (d (a (d (a (d (a (d (m 4 v0) (m 1 v1)) (m 1 v3)) (m 1 v4)) (m 1 v5)) (m 1 v6)) (m 14 v7)) (m 2 v8)) (m 2 v10)) (m 7 v11)) (m 2 v13)) (m 2 v24)) z0))))))))
def c:=u 17 18 0x282ca04a12350d07a8890d40c401a0d0a078243c100a1f08130e0a8c4580a2d111984808242a
def e:=u 15 14 0x6041c14880c812860c5448a81880d0612142850a8716060d142a
def f:=u 15 11 0x90d8a0a44064891103061214281824813102a142a
def h:=u 12 3 0xc4883484c
def _p:IntSum67.Proof:=(s 46 (s 28 (s 41 (s 48 (s 39 (s 49 (u 22 22 0xa010d82f4081110588246a209078820386e11205b40c0ab090734281ff0482843e1910e80143c1681388a05c398189044663991a1c24041910c07d42a) (s 42 (s 38 (s 26 (s 37 c e) h) f) (s 50 (s 37 (s 40 (u 20 22 0xa4360d40a0e41606c424c04a1c46a1842e1e0501742c0a8521e4463644802c2407c1201054544223185c1806238466184690c426e0c04) (u 19 19 0x390d8d2050a4169c80029108a0251446a1885c301409a16180521807003090622201c12280a87817142336e404)) (s 40 (u 17 19 0x190d85810804a123507060c85c4050121611118c0710448520618139c844405c8432111985834e404) (s 38 (s 26 (u 18 18 0x1d080740a3100024421d1a8742e1d0b070383d1207034190e8a04c12150d42230170e4660709b1404) h) (u 16 18 0x6436740894001442604a346a642e60500c40342c603834286444604c405c6466241a6404)))) (u 16 16 0x44362c0a0c163414246a185224481424443a10544422405c586444660c1ae404)))) (u 18 18 0x390d85c0a15059b4001d1a8541e381481448050903412390e80c3c1a138e42234170c0603919b1404)) (u 16 17 0x4436240a1c082c00246a0c18442e242c40384448443a8422405c406044661c1ae404)) (u 15 14 0xa1b142028143108a35142e2858614881c2448284461712335c04)) (s 38 (s 26 (s 42 (s 37 c e) (u 18 18 0x41080e41c390c8a4000d108746a150600c401d0b0e03839120e03438130705428170e4660506a8404)) h) (s 42 f (u 23 20 0x3cc86c381080c120e18243224e8000f910879a3503241e0778803050b0c101c0964480328500150f01902608f05424e0b87991982a20d587404)))) (s 43 (u 12 3 0xc0285685c) (s 42 (s 38 (s 26 (s 37 c e) h) f) (s 28 (s 47 (s 38 (s 26 (u 16 17 0x44363420340a1442346a240e20341c241428243a30542422545a705c485e6466e404) h) (u 15 13 0x2436282c51a86200c241850413042a145a20b861792335404)) (s 41 (u 16 16 0x44362c0a0c16246a185224481424443a10544422145a585c305e44660c1ae404) (s 48 (s 43 (s 37 (u 16 15 0x2436240a14161442204a246a142c34480c2408541c5a305c185e4466b404) (u 12 2 0x84a856)) (u 17 18 0xc86c240a2235050382880142c2a24070908874185422110c15838b4705c242f0818108cdc404)) (u 16 17 0x44363c0a246a0c18442e242c185240384448443a8422445a285c406044661c1ae404)))) (u 16 16 0x44361420441c44320c42246a2c0e0c40242c403820542c5a505c4466141acc04)))))
end _IS224_3
set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rC rU fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -yr)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr)))) (.branch 21 (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))) (.branch 23 (.branch 22 (.leaf rA) (.leaf rC)) (.branch 24 (.leaf rU) (.leaf fee))))))
  _IS224_3._t
  _IS224_3._p
  ⟨⟨⟨⟨⟨a4,⟨a2,t⟩⟩,⟨b0,⟨S,E⟩⟩⟩,⟨⟨f2,⟨c2,h0⟩⟩,⟨⟨g7,W⟩,⟨U,c3⟩⟩⟩⟩,⟨⟨⟨q,⟨I,c1⟩⟩,⟨⟨B,n⟩,⟨f5,r⟩⟩⟩,⟨⟨f9,⟨y,d5⟩⟩,⟨⟨c4,u⟩,⟨K,f4⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,⟨e4,j⟩⟩,⟨j8,⟨h6,c9⟩⟩⟩,⟨⟨a8,⟨g3,e1⟩⟩,⟨⟨e9,b4⟩,⟨j9,m6⟩⟩⟩⟩,⟨⟨⟨c8,⟨d7,k8⟩⟩,⟨⟨plusaug0,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug35,⟨plusaug78,pluscut34⟩⟩,⟨⟨plusintI,plusm2⟩,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part2 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 rcases A with A|A
 ·exact tree69PaMix_part0 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrH plusrU bad62
 ·exact tree69PaMix_part1 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K f4 A e4 j j8 h6 c9 a8 g3 e1 e9 b4 j9 m6 c8 d7 k8 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug78 pluscut34 plusintI plusm2 plusrU bad62
namespace _IS224_4
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 32 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11))))) (b 6 (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))) (b 7 (l (L z0 v6)) (l (L z0 v16))))) (b 12 (b 10 (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16)))) (b 11 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5))))) (b 14 (b 13 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v14))) (b 15 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 (a (d (a (g v4) v5) v6) v7))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))))) (b 22 (b 21 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18))))) (b 23 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v19)))))) (b 28 (b 26 (b 25 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v20)))) (b 27 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))) (l (A (L z0 (d v17 v18)) (L z0 v17))))) (b 30 (b 29 (l (A (L z0 (g v17)) (L z0 (g v18)))) (l (A (L z0 (a (g v19) v20)) (L z0 (a (g v18) v20))))) (b 31 (l (A (L z0 (d v18 v19)) (L z0 (d v18 v20)))) (l (L z0 (a (d (d z1 v10) v12) v13)))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (a (d (a (d (a (m 6 v0) (m 3 v3)) v6) (m 20 v7)) (m 2 v8)) (m 4 v13))))) (b 35 (l (L z0 (a (d (a (d (d (a (d (d (m 12 v0) v1) (m 6 v2)) (m 4 v3)) v5) v6) (m 40 v7)) (m 3 v8)) (m 4 v13)))) (l (L z0 (a (d (a (d (a (a (m 6 v0) (m 4 v3)) (m 2 v4)) (m 4 v6)) (m 22 v7)) (m 2 v8)) (m 4 v13)))))) (b 38 (b 37 (l (L z0 (a (a (d (a (d (a (m 6 v0) (m 2 v3)) v6) (m 20 v7)) v8) (m 3 v11)) (m 4 v13)))) (l (L z0 (d z1 v21)))) (b 39 (l (L z0 v22)) (l (L z0 (d z1 v22)))))) (b 44 (b 42 (b 41 (l (L z0 v23)) (l (L z0 (d z1 v23)))) (b 43 (l (A (L z0 (g v14)) (L z0 (a (g z1) v14)))) (l (A (L z0 (a (d (g (n 2)) v17) v23)) (L z0 (d v17 v23)))))) (b 46 (b 45 (l (A (L z0 (a (d (g v0) (m 2 v6)) (m 2 v23))) (L z0 (d (a (a (g (n 4)) v0) (m 2 v6)) (m 2 v23))))) (l (A (L z0 (g v6)) (L z0 (a (g z1) v6))))) (b 47 (l (A (L z0 (a (d (d (g (n 4)) v0) (m 2 v6)) (m 2 v23))) (L z0 (d (a v0 (m 2 v6)) (m 2 v23))))) (l (A (L z0 (a (a (a (d (g (n 2)) v1) v3) v12) v22)) (L z0 (d (d (d v1 v3) v12) v22)))))))) (b 56 (b 52 (b 50 (b 49 (l (A (L z0 (g v15)) (A (L z0 (g v14)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (L z0 (d z1 v7)))) (b 51 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1)))))) (b 54 (b 53 (l (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) v8)))) (l (A (L z0 (a (g v9) z0)) (L z0 (d v9 z1))))) (b 55 (l (A (L z0 (d (g (n 2)) (d (d v14 v9) v24))) (L z0 (d (d (d v14 v9) v24) z0)))) (l (A (L z0 (d z0 (a (d (a (m (-1) v10) v12) (m 1 v25)) v26))) (L z0 (d (a (d (a (m (-1) v10) v12) (m 1 v25)) v26) (n 2)))))))) (b 60 (b 58 (b 57 (l (A (L z0 (d z0 (a (d (m (-1) v17) (m 1 v22)) v25))) (L z0 (d (a (d (m (-1) v17) (m 1 v22)) v25) (n 2))))) (l (A (L z0 (d (g (n 2)) (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v25))) (L z0 (d (a (d (d (m 2 v14) (m 1 v17)) (m 1 v19)) v25) z0))))) (b 59 (l (A (L z0 (g v7)) (L z0 (d v7 z1)))) (l (L z0 (a (a (d v27 v20) v18) v24))))) (b 62 (b 61 (l (A (L z0 (a v27 v26)) (L z0 (a (a (d v27 v19) v18) v21)))) (l (B (L z0 v24) (L z0 (d z1 v24))))) (b 63 (l (B (L z0 v26) (L z0 (d z1 v26)))) (b 64 (l (B (L z0 v25) (L z0 (d z1 v25)))) (l (T (a (a (a (d (d (a (d (a (d (a (d (m 4 v0) (m 1 v1)) (m 1 v3)) (m 1 v4)) (m 1 v5)) (m 1 v6)) (m 14 v7)) (m 2 v8)) (m 2 v10)) (m 7 v11)) (m 2 v13)) (m 2 v27)) z0)))))))))
def c:=u 13 7 0x40e182540c60741590b9462
def e:=u 15 11 0x80e0a09440648a5103061214281820815902e142a
def f:=u 12 4 0x836c4c870c7f
def h:=u 12 3 0xc52836856
def _p:IntSum67.Proof:=(s 51 (s 54 (u 17 17 0x2420421903020182844122e00091208900442c120819038c0cc806c423b411ec18316404) (s 27 (s 30 (u 18 20 0x790712432050203400051209480190b83c46250b0603c1903060360d0a0642228198c06c491d8647b210630404) (s 28 (u 22 20 0x12c0e22641c5790c836c0003f120644800650783bc1608b1184b42c2580f03840c3200d83ec2800b1006e8663201b0c847625f06193c04) (u 22 20 0x12c0e22641c5790c836c0003f120644800650783bc1608b1184b42c2580f03840c1f40d83ec2800b1006e8663201b0c847625f06193c04))) (s 43 h (s 44 (s 28 (s 46 c (s 58 (s 29 (u 16 20 0x6038641c4408603a14483480642e0c46342c940c1c289056485864224066606c907464762418c404) (s 42 (u 17 16 0x620e190c8281034121a0005120c0a8348006230d0b0681c40663036191d848312404) (s 60 (s 57 (u 22 20 0x1f80e00e4200830281b4141af048524000ed2003041e1af0380b4441290f801c401481984a0721d81e07647d1291f81a4268150104a430) (s 55 (s 56 (s 30 (u 16 21 0x6038641c4408603a14483480642e0c46342c603c940c1c289056485864224066606c907464762418c404) (s 47 (s 53 (u 20 21 0x10c0a06c08104142003a8a400204340fc485e44e2048018036234280243e3005e308662006a2e06e2e070400781247d25c041042a) (u 17 15 0x190c8281034121a000512069000c461a160d03880cc606a323b191ec48312404)) (u 20 23 0x760382e41c2e432154080b4800a41e05c461742c2e03c6b40c014405f0561605e2f8582c422090661606e16070a3074160780e41800c264f404))) f) (u 20 19 0x74200140a1f400144801441e48416a042e02c46e6036234281e43e024401f066be06ea007228078e647d1e47e57418))) (u 16 19 0x60384408144860543480642e0c46342c940c1c28644a9056485864224066907460782418c404)))) (s 60 (u 18 21 0xb40a4107104321f0486448352000c46210b050360b09064500b0a0305c4c1993074411d8a078411eca47d1d063f404) (u 19 20 0x3c838490c85a04054481e900310b816230f42c0c06c0d0a062250c422280cc301b0483a12476180f0191ec520c4e404)))) (s 30 (s 58 (u 15 19 0x40e220e2432290050b8623142c20789030614105610b05088833206c20e891d8a0c5404) (s 29 (u 19 19 0x7907092190b40818074151207a400c42e0588c3d0b0301b0342818844501986036090743c8ec491ec520c4e404) (u 19 20 0x3c838490c85a040c03a0a8903d200621702c461e858300f0301b0342818844501986036090743c8ec491ec520c4e404))) (u 18 21 0x10038a9071a4321304814482120044160d118542c280f0940c1c0d81c24170a04056081609066401b104762d061f404))) (u 18 16 0x41080e41c390c8a4000d1207480150580c461d0b0e4501c160a066391d8e47b050628404))))) (s 54 (u 18 17 0x2420390c824141d04834481d2000c461d0b03c102b038a46428198e06c391d9c47b050628404) (s 48 (u 12 3 0xc02860866) (s 48 (u 17 15 0x31070c86434121a4003118685814421a071818068c830663036191d848315404) (s 27 (s 46 (s 42 (u 16 18 0x841c44320c121448a054248014524036142424282c10085c106034643066406c44763404) (s 30 (u 14 14 0x30224068150c1650b903cd14b40c40d8c2861714227188c18) (s 43 (u 17 20 0x920e390c828902480220b090b140786452501b0b0a038201c0e282b0217068c830662036111d8a8301404) (s 28 c e)))) (s 52 (u 18 19 0x1e41c490c894800f118342c05108c0360d0906450190a0305c251909066241a0c06c491d8647b210627404) (u 18 19 0x1841c490c894800b118642c0910860360709034500d0a0185c131909066121a0606c491d8c47b1d0633404))) (s 43 h (s 56 (s 46 (s 28 c e) (s 45 (u 17 15 0x19070c864348006230d0b02884605a32280c17068c89066323b191ec48315404) (s 29 (u 20 20 0x3241c1e4321403a01448194801442e0bc461942c1605a0a03605428144220b0601a464040661406c324761e47b0d41898404) (s 52 (u 21 18 0x12c07400c4825a400650784a88c4c05a2581b0650904b85002c4025c300171888d8c84b0684b23b2591ec0d83175c04) (u 18 19 0xa41c290c8a03a05120a48011118542c1c16850360b0902c28181803c64101987868511d9447b0d0639404))))) f)))))))
end _IS224_4
set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part3 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rG rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (pluscut2:0≤ (-2)-(g-yy-rG)∨0≤ (g-yy-rG)-(0))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee-zz+yr+rG)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrG:0≤ rG∧0≤ 1-rG)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 24 (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))) (.branch 26 (.branch 25 (.leaf rG) (.leaf rU)) (.branch 27 (.leaf rH) (.leaf fee))))))
  _IS224_4._t
  _IS224_4._p
  ⟨⟨⟨⟨⟨⟨a4,a2⟩,⟨t,b0⟩⟩,⟨⟨S,E⟩,⟨f2,h0⟩⟩⟩,⟨⟨⟨g7,W⟩,⟨U,c3⟩⟩,⟨⟨q,f1⟩,⟨I,c1⟩⟩⟩⟩,⟨⟨⟨⟨B,n⟩,⟨f5,r⟩⟩,⟨⟨f9,y⟩,⟨d5,c4⟩⟩⟩,⟨⟨⟨u,K⟩,⟨a5,f4⟩⟩,⟨⟨A,rowX63⟩,⟨e4,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j8,d6⟩,⟨h6,c9⟩⟩,⟨⟨a8,g3⟩,⟨l4,b3⟩⟩⟩,⟨⟨⟨f7,e9⟩,⟨b4,j9⟩⟩,⟨⟨m6,d7⟩,⟨k8,l0⟩⟩⟩⟩,⟨⟨⟨⟨plusaug0,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug35,plusaug74⟩,⟨pluscut2,pluscut23⟩⟩⟩,⟨⟨⟨pluscut26,pluscut34⟩,⟨plusintI,plusm2⟩⟩,⟨⟨plusm4,plusrG⟩,⟨plusrH,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem tree69PaMix {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut2:0≤ (-2)-(g-yy-rG)∨0≤ (g-yy-rG)-(0))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr∨0≤ fee-zz+yr+rG)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrG:0≤ rG∧0≤ 1-rG)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU):
 0≤4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee:=by
 by_contra! bad62
 rcases plusm2 with plusm2|plusm2
 ·exact tree69PaMix_part2 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 plusaug78 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrH plusrU bad62
 ·exact tree69PaMix_part3 a4 a2 t b0 S E f2 h0 g7 W U c3 q f1 I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 l4 b3 f7 e9 b4 j9 m6 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 pluscut2 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrG plusrH plusrU bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69PaMix (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pa k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .pa true (k+4*H) o l a g yy R T v fee):
 0≤4*k-1*l+1*a-1*d+1*o-1*(a%2)+14*i-2*b-2*R+7*H+2*v+2*fee:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,nc⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨m₁,m₂,m₃,m₄,m₅⟩:=det
 refine tree69PaMix (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) (rG:=((g-yy)%2)) (rU:=((xr+uu)%2)) (rH:=((xr+uu+R-T)%2)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - eu r18 r30;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - ;omega
 ·clear * - m₂;omega
 ·clear * - m₄;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionPaMix69

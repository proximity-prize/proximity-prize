import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
namespace _IS222_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 row68_104 (b 2 row68_7 row68_9)) (b 4 row68_4 (b 5 row68_115 row68_109))) (b 9 (b 7 row68_105 (b 8 row68_2 row68_3)) (b 11 (b 10 row68_33 row68_65) (b 12 row68_0 row68_35)))) (b 20 (b 16 (b 14 row68_1 (b 15 row68_281 row68_731)) (b 18 (b 17 row68_150 row68_116) (b 19 row68_224 row68_129))) (b 23 (b 21 row68_130 (b 22 row68_151 row68_135)) (b 25 (b 24 row68_179 row68_153) (b 26 row68_225 row68_282))))) (b 40 (b 33 (b 30 (b 28 row68_369 (b 29 row68_60 row68_21)) (b 31 row68_223 (b 32 row68_160 row68_73))) (b 36 (b 34 (l (L z0 (a (a v14 v20) v25))) (b 35 row68_584 row68_45)) (b 38 (b 37 row68_505 row68_259) (b 39 row68_55 row68_506)))) (b 47 (b 43 (b 41 row68_585 (b 42 row68_370 row68_233)) (b 45 (b 44 row68_267 row68_12) (b 46 row68_16 row68_235))) (b 50 (b 48 row68_253 (b 49 row68_184 row68_328)) (b 52 (b 51 row68_134 row68_332) (b 53 row68_5 row68_434))))))
def c:=u 12 2 0x854856
def _p:IntSum67.Proof:=(s 43 (u 12 3 0xc00856c5c) (s 47 (u 12 2 0xc5a85e) (s 18 (s 25 (u 18 20 0x91a88c68191982460db172245a1514064481911074420d0d87032050a1002411060c416170486c10170196402) (u 20 19 0x646a0bc681246606460a3c5c6645a164500b448124441e4361c03203428300240c4182441610c1213c1010c0642402)) (s 42 (u 12 3 0xc00854c5c) (s 43 (s 38 (s 18 (s 42 (u 18 21 0x6442280906444281304c26091a87c4825142c40215048342c18150b0568916b745c091806466451a16416050604436) c) (u 20 22 0x10442160240f4441d04c00c220b4260546a13448164506d40201c0a0b4120842c1c0565545a8945c1b4600f4662b4681e4160141809436)) (s 47 (u 21 21 0x1446a0aa340f119a980bca345c06629033138ae09802c481ba220151083287c0543c0221c1190d8058581441a39a0b03b0483e81cd2402) (s 47 (s 25 (u 15 16 0x50bc3170a27404c487c80c8a1514281844307860e24141824703a2020c00) (u 16 14 0x341e3400341cc04c1c284032643e6404344e640e0c481450605e1468)) (u 14 10 0x3078c00307204c90f944e3038c12f16105e)))) (s 50 (u 12 2 0x856864) (s 26 (u 12 6 0x864c60856834c30c2e) (s 18 (s 35 (u 19 20 0x9c08c1910850123e4100984c091a8321e07c48128a0b1008b209114060685889169322e024600c8cc410580a0c04436) (s 42 c (s 47 (u 19 22 0x223509468188cc11182202f3745c140ac0c1502a2903450058902811812210c43c1086c400d082180742a0384c40090620b26402) (s 16 (s 25 (u 14 13 0x20464080c2840d103250f942a9010c4e50c10544159064) (u 14 14 0xc119820c0d1032d0f9c2a7138c4851434306153458c191468)) (s 47 (u 14 13 0x1064217a4584159054313a04650f903450c0c2a2080c0c) (u 16 20 0x3846182020241c4410340c2a0c6a6c0214300c12105430568c5a5c5c305e0c601c660c6844162c36)))))) (u 13 8 0x81240d185543082b51820c8c18)))))))))
end _IS222_0
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part0 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
  _IS222_0._t
  _IS222_0._p
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨h2,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨d3,a0⟩⟩,⟨⟨h,M⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨S,C⟩⟩,⟨⟨J,a9⟩,⟨K,b6⟩⟩⟩,⟨⟨a4,⟨b9,j⟩⟩,⟨⟨b0,f1⟩,⟨b1,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,h1⟩⟩,⟨c2,⟨b4,a2⟩⟩⟩,⟨⟨E,⟨P,A⟩⟩,⟨⟨e5,b2⟩,⟨rowX63,d2⟩⟩⟩⟩,⟨⟨⟨e7,⟨old62,plusaug0⟩⟩,⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,pluspolar62⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part1 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases pluscut0 with pluscut0|pluscut0
 ·exact tree68QaFlat_part0 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug2 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
 ·linarith only[C,a0,b4,d2,h,plusaug14,plusaug26,plusaug32,pluscut0,r]
namespace _IS222_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 (a (g v7) v16))) (l (L z0 v11))) (b 3 (l (L z0 (d (d z1 v7) v11))) (l (L z0 (d v3 v6))))) (b 6 (b 5 (l (L z0 v17)) (l (L z0 (d (a v0 (m 2 v7)) v17)))) (b 7 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7)))))) (b 12 (b 10 (b 9 (l (L z0 v9)) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 11 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18))))) (b 14 (b 13 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19))))) (b 15 (l (L z0 (a z1 v14))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 (d z1 v24))) (l (L z0 v25))) (b 19 (l (L z0 (d (a (g v9) v15) v23))) (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))))) (b 22 (b 21 (l (L z0 (a (d (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v24)))) (l (L z0 (d (a (d (g (n 2)) v0) v19) v25)))) (b 23 (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))) (l (L z0 (a z1 v5)))))) (b 28 (b 26 (b 25 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))) (b 27 (l (L z0 (d v7 z1))) (l (L z0 (a (a z1 (m 4 v12)) v18))))) (b 30 (b 29 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d (d (a v0 (m 2 v7)) v17) z1)))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4)))))) (b 31 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (b 32 (l (L z0 (a (a (d v13 v15) v9) v23))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def _p:IntSum67.Proof:=(s 28 (u 12 2 0x838c32) (s 28 (u 24 21 0x964401c243e9ba038019c3606442c2d042a00dc261c24242eb42201e41e22641c16841a129c18019c160304123844100bbc0e0acc0c15cc0a09340606e402) (s 28 (s 30 (u 12 2 0x83cc32) (s 30 (u 22 20 0xf1100b443ef900f0198380a10b12042a02b098b44244d50880c41e3710709041a1dd0603c4125a10404b40e1150305dc0a1150182c402) (s 30 (u 14 10 0x20f083850a94223068c163050c0a9010c00) (s 30 (u 14 10 0x40f083850d142a309a4223068c18501a404) (s 30 (u 14 8 0x20f083850d142a5088c1a3062404) (s 30 (u 13 4 0x41e50c1814c08) (u 14 8 0x80f243450a8c269088c1a501a404))))))) (u 14 6 0x20e142a5088c1a3062404))))
end _IS222_1
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part2 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases e7 with e7|e7
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_1._t
    _IS222_1._p
    ⟨⟨⟨⟨⟨I,f⟩,⟨c5,h2⟩⟩,⟨⟨h0,r⟩,⟨a0,h⟩⟩⟩,⟨⟨⟨q,F⟩,⟨S,C⟩⟩,⟨⟨c0,a4⟩,⟨x,d1⟩⟩⟩⟩,⟨⟨⟨⟨b4,g8⟩,⟨P,e5⟩⟩,⟨⟨d2,e7⟩,⟨old62,plusaug14⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug32⟩⟩,⟨⟨plusboost63,pluscut0⟩,⟨plusone62,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68QaFlat_part1 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part3 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases A with A|A
  ·linarith only[A,C,E,a0,bad62,c0,c2,d1,d6,e5,f,f0,h,h2,j,old62,plusaug30,plusaug32,plusv1,q,r,x]
  ·linarith only[A,C,F,I,P,S,b4,bad62,c0,d1,d2,f,h,h0,old62,plusaug30,plusv1,pluszs,q,r,x]
 ·exact tree68QaFlat_part2 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 plusone62 pluspolar62 plusred plusv1 pluszs bad62
namespace _IS222_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 22 (b 11 (b 5 (b 2 (b 1 (l (L z0 (a (g v7) v16))) (l (L z0 v11))) (b 3 (l (L z0 (d (d z1 v7) v11))) (b 4 (l (L z0 (d v3 v6))) (l (L z0 v17))))) (b 8 (b 6 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (b 7 (l (L z0 (d (a v0 (m 2 v7)) v17))) (l (L z0 (a (m (-2) v4) v5))))) (b 9 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 10 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 16 (b 13 (b 12 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 14 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (b 15 (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17)))))) (b 19 (b 17 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (b 18 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))) (b 20 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (b 21 (l (L z0 (a z1 v14))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))))))) (b 33 (b 27 (b 24 (b 23 (l (L z0 (d z1 v23))) (l (L z0 (d z1 v24)))) (b 25 (l (L z0 v25)) (b 26 (l (L z0 (a (a v14 v20) v25))) (l (L z0 (a (d (a (g (n 2)) v9) v15) v23)))))) (b 30 (b 28 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (b 29 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))) (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))))) (b 31 (l (L z0 (a (d (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v24)))) (b 32 (l (A (L z0 (d (a (d (g (n 2)) v0) v19) v25)) (L z0 (a (d v0 v19) v25)))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))))))) (b 39 (b 36 (b 34 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (b 35 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 37 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (b 38 (l (L z0 (a (a z1 (m 4 v12)) v18))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d (d (a v0 (m 2 v7)) v17) z1))))))))) (b 42 (b 40 (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4))))) (b 41 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (A (L z0 (g v15)) (L z0 (g v9)))))) (b 43 (l (L z0 (a (a (d v13 v15) v9) v23))) (b 44 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def c:=u 12 2 0xc4684c
def _p:IntSum67.Proof:=(s 41 (s 27 (u 14 5 0x20365040c0a3022052) (s 36 (u 24 22 0x33f03601241c0a54180124003de4141ef43401241a36342e0a545808241e3de42c02142a1b1c3c6a94021b041209dc0806e440ab30481ef454084456143c0c25d428) (s 31 (s 38 c (s 38 (u 21 24 0x120e1410c828830024000a20a0f10d00483434c240a22c12f078f08580442a012071a40f8648040540a0ca180490205084d4c04c1e22a041158b981814428) (s 38 (s 40 (u 12 2 0xc46850) (s 40 (u 21 24 0x120e1410c828830024000a20a0f10d00483434c240a22c12f078f08580442a012071a40f8648040540a0ca180490205084d4c0501e22a041158b981814428) (s 40 (u 14 10 0x3070c003068c24901103e50c084c2140c0c) (s 40 (u 14 10 0x3090c1e9010c3840fa43050190482131050) (s 40 (u 14 8 0x3090c1e901103e50c10482130850) (s 40 (u 13 4 0x60451110a0c0c) (u 14 8 0x309240430e103e90c14068122050))))))) (u 14 6 0x3090c1e901103e50c084c)))) (s 33 (u 12 3 0xc00842848) (s 33 (s 16 (u 18 22 0x210c824182008064340b0882458310b06c38140fa4402050280c12090201c061109818428911b384819150dc56050302428) (s 16 (u 19 24 0x6838290c8220c034002c04091051121a0341a0984411161721609c381207d19008320905426100851111aa0240c4542e8ac190301a0b0a428) (s 39 (s 29 (u 17 24 0x60e110c818004020120a0d0d01834703a121105160c8584438201f5500828141c1212131610a288db84828270d15128ac1428) (s 38 c (s 38 (u 17 17 0x541830103d0509868883a0e2c250b0681cfc020609051021091984c14271315038ac5c28) (s 38 (u 20 24 0x745823456154541884c7744620c3c8703a0e438154341c4324142e2a42c074280e4261c0201941c1941a234182a414044123c40e19c0c5b40219400) (u 14 10 0x3070c00306a03a90b943c3038c12f11104c))))) (u 18 14 0x280d8441c410b8843c030e00c0a050c054120501a044411129004e081487c0c)))) (u 12 2 0x842852)))))) (u 12 4 0xc14c34c2c852))
end _IS222_2
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part4 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases P with P|P
 ·exact tree68QaFlat_part3 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 plusone62 pluspolar62 plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_2._t
    _IS222_2._p
    ⟨⟨⟨⟨⟨I,f⟩,⟨c5,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨a0,⟨h,M⟩⟩⟩⟩,⟨⟨⟨u,F⟩,⟨S,⟨C,c0⟩⟩⟩,⟨⟨K,⟨b6,a4⟩⟩,⟨j,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨c2,b4⟩,⟨g8,⟨E,P⟩⟩⟩,⟨⟨A,⟨e5,rowX63⟩⟩,⟨d2,⟨e7,old62⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusaug32,plusboost63⟩⟩⟩,⟨⟨pluscut0,⟨plusone62,plusred⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
namespace _IS222_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 24 (b 12 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v16))) (l (L z0 v11)))) (b 4 (l (L z0 v3)) (b 5 (l (L z0 (d v3 v6))) (l (L z0 v17))))) (b 9 (b 7 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (b 8 (l (L z0 (d (a v0 (m 2 v7)) v17))) (l (L z0 (a (m (-2) v4) v5))))) (b 10 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 11 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 18 (b 15 (b 13 (l (L z0 v9)) (b 14 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 16 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (b 17 (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17))))))) (b 21 (b 19 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (b 20 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))) (b 22 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (b 23 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (A (L z0 (d v19 v20)) (L z0 v19)))))))) (b 36 (b 30 (b 27 (b 25 (l (L z0 (a z1 v14))) (b 26 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v23))))) (b 28 (l (L z0 (a v14 v24))) (b 29 (l (L z0 (d z1 v25))) (l (L z0 (a (a v14 v20) v25)))))) (b 33 (b 31 (l (A (L z0 (d (a (g v9) v15) v23)) (L z0 (a (d (a (g (n 2)) v9) v15) v23)))) (b 32 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))))) (b 34 (l (A (L z0 (d (g z1) v14)) (L z0 v14))) (b 35 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v24)))))))) (b 42 (b 39 (b 37 (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))) (b 38 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (l (L z0 (d z1 v8))))) (b 40 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (b 41 (l (L z0 (a (a z1 (m 4 v12)) v18))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4)))))))) (b 45 (b 43 (l (A (L z0 (d z0 (d (m 5 v10) (m 1 v12)))) (L z0 (d (d (m 5 v10) (m 1 v12)) (n 4))))) (b 44 (l (A (L z0 (d (a (a (a v15 v3) v10) v4) v5)) (L z0 (d (a (m 4 (d (a (a (a v15 v3) v10) v4) v5)) (m 2 (a (a (d (d (a v5 (m 2 v15)) v3) v16) v7) z1))) v17)))) (l (A (L z0 (g v15)) (L z0 (g v9)))))) (b 46 (l (L z0 (a (a (d v13 v15) v9) v23))) (b 47 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def _p:IntSum67.Proof:=(s 39 (s 31 (u 25 23 0x1191781a48b4011c50245027005112009688c020c4087501f02810e80be87009643606921a00390c80a0858011c2006920c104b051901824016c0e00660601e502079880c33e404) (s 41 (s 30 (s 19 (s 23 (u 18 22 0x240f8443a500987416180f05436170a0b02e0f0a8245e0b1182440090103c14190200c4888138205219168c4181906b2400) (u 18 19 0x203e090710026180f0a436130a0902e091780c2415118440621010240888138645a310600c0e1106b4400)) (s 33 (s 19 (s 23 (u 20 22 0x243a310260d4162403c31436064120243807c280f02e0b04206c2a0c45e18c46564040a448cc04e0c0522445a0c45c7941800c1ae6400) (s 34 (u 16 18 0x4026183c543648442c120c28102e28420c5e2c464c040c08884e08521c5a7418141af400) (u 20 22 0x44200941c04402240261b03c0441e134361904403c280702e0945e09c46084104f404064489904e1b45a0945c5a4180840e8d4000e430))) (s 23 (u 20 22 0x243a310263e4162403c31436064120243807c280f02e0b04206c2a0c45e18c46564040a448cc04e3d0522445a0c45c4841800c1ae6400) (u 20 20 0xa45e0945c1e45a3f052aa04e1bc46050421e03c374360b02e05c28500261b41c1441a3c4185041605412014086c404db400))) (s 23 (u 22 21 0x3383e0290e8054161860f00a43801f0a00f02e1ae10802c2a08317806c324bb0101d41402702016c4886e1382085218716810c5c30d06148c00) (u 19 18 0x5c1f0141c2d078070a018171b8420f8bc070ca3e0206c140581015123e427068522d8b40f1716a0c4bc00)))) (s 19 (s 23 (s 33 (u 21 22 0x5e874640262620b0900f08c86c064120c21c0670a06605c3904201215031178908682344605e200d901046810cc04e060290911683483568400) (u 22 21 0x20c5e04317061c5a08214a1b84e05b1206b8420ce0f86183c0290e80a43830d0d006c3203c0b802c2a01f0a0c841607505009c084bb01148c00)) (u 20 22 0x645e1245a6604e0b446044400603e1203c0843a16436244341502e0442c0ac282802604c240641c0841a1c41604c0e0e4082440490400)) (s 19 (u 18 21 0x245e09170645a8813814480f118f03c050e814381d0d95434030b09026090700c1a5105814120b0382c0a590124400) (s 42 (s 33 (s 23 (u 20 22 0xc45e0c45c2445a3d052cc04e0a44818c460b0422403c0243a0243831436484340f02e06c2a07c283102600c1a864160641256404e6400) (u 20 20 0xa45e0945c1e45a3f052aa04e1bc46050421e03c374363c4340b02e05c28500261b41c1441a8c41605412014086c404db400)) (u 21 20 0xf01f0090e810838764161e01e0090e0900841445e3c21a0110c9a08081141400a160351229809c078520242a0f1168208b8be400)) (u 20 21 0x2843a0e4161e03c174380a45e3c4340243208c408240401c0c014141740a194081442ca604e190520f0541e45a15c0e9c4000a430))))) (u 23 22 0x27a100e143a01283807904868a1c04b45e1c286803d0c80422039d40404b8281310203861600cc489ba09c13d1407d0290e145a1c28302790396820007d430))) (s 19 (u 20 22 0x645e0b45c1245a8304e6644c07446084401043a0e436124340842c200260641c0441a1241801414044120f40e00c0c0fc0a0b4084e404) (s 19 (s 30 (s 23 (u 20 22 0x741c2e0260b4161503c1e4360841205c2801c220b02e05c2a0745e0f4463b40404c1402c487744c8904e1545a0745c5841804c0e0941a) (u 18 21 0x142009070140238098603c05078a436050481c2803088302e09178544651012244cac138645a09171a4180f038341a)) (u 18 24 0x7080343a090701c023409964164c0f01c1e1d0d81c120917994340f1181c40690100c14090281c2c89132884e19168545c150382c1a)) (s 41 (s 30 (u 19 22 0x1a1d0a41c3a04c69058601e114360682411178462301c406880805050220501c2c8889944138b8290c45a0e8b861060220706c1a) (u 19 22 0x1a1d0a41c3a04cc9058601e114360682411178c21a08c4603880d10100a0a0440a0385911132882717052188b41d170220706c1a)) (s 30 (u 18 21 0x5420210e88026180f02c12110e0245e09101a404070502c08110b2244c5e138545028148645a0f170c418290382430) (u 20 22 0xf4202843a0a4161e03c234380a45e3c434024320141002c408240402c0c094081442ca644c6404e0f450320521e45a0445c1bc0e0a430))))))
end _IS222_3
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part5 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases d2 with d2|d2
 ·exact tree68QaFlat_part4 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 plusone62 pluspolar62 plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_3._t
    _IS222_3._p
    ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨d6,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨a0,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨S,⟨C,a9⟩⟩⟩,⟨⟨c0,⟨K,a4⟩⟩,⟨b9,⟨j,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨W,⟨a2,E⟩⟩⟩,⟨⟨P,⟨A,e5⟩⟩,⟨b2,⟨rowX63,d2⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusaug2,plusaug29⟩⟩,⟨plusaug30,⟨plusaug32,pluscut0⟩⟩⟩,⟨⟨pluscut2,⟨plusqrr,plusred⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
namespace _IS222_4
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 row68_104 (b 2 row68_7 row68_9)) (b 5 (b 4 row68_4 row68_115) (b 6 row68_109 row68_105))) (b 10 (b 8 row68_2 (b 9 row68_3 row68_33)) (b 12 (b 11 row68_65 row68_0) (b 13 row68_35 row68_1)))) (b 21 (b 17 (b 15 row68_281 (b 16 row68_731 row68_150)) (b 19 (b 18 row68_116 row68_224) (b 20 row68_129 row68_130))) (b 24 (b 22 row68_151 (b 23 row68_135 row68_179)) (b 26 (b 25 row68_152 row68_153) (b 27 row68_225 row68_282))))) (b 42 (b 35 (b 31 (b 29 row68_369 (b 30 row68_60 row68_223)) (b 33 (b 32 row68_160 row68_119) (b 34 row68_73 row68_733))) (b 38 (b 36 row68_584 (b 37 row68_45 row68_505)) (b 40 (b 39 row68_259 row68_55) (b 41 row68_506 row68_585)))) (b 49 (b 45 (b 43 row68_370 (b 44 row68_233 row68_267)) (b 47 (b 46 row68_12 row68_16) (b 48 row68_235 row68_253))) (b 52 (b 50 row68_184 (b 51 row68_204 row68_328)) (b 54 (b 53 row68_134 row68_332) (b 55 row68_5 row68_434))))))
def c:=u 12 3 0xc00856c5e
def e:=u 12 2 0xc5c860
def f:=u 12 2 0x856858
def _p:IntSum67.Proof:=(s 44 (u 12 3 0xc00858c5e) (s 18 (s 26 (u 18 22 0x91b8646a0918b045e8917034520b1290446291102440400d0a4300d0a86c2858090741881058c412350401c0a070207406) (u 20 19 0x646e0bc6c1246a06462a3c5e6645c164520b44a124461e4381c03403428300240c4182441610c1213c1010c0642402)) (s 44 (s 48 e (s 18 (s 48 (u 20 20 0xc46e1d46c2446a06462cc060b745e1b058084541145208c4a244462c43808c26300240641a78416154121140c114089e402) (s 43 c (s 43 (s 26 (s 48 (u 19 25 0xc1e28860511100600100240482881118060e04c2809844580d00a150446e0d89435149120111c12270b1111729e2f0e860088c4311a88a3650416) (s 39 (u 18 22 0x91b8b46c191a82462c517a245c44160405625148a04e131290446291106034290c0242c07098c02409062c4162d04a0402) (u 14 10 0x4183c5a514204e90f8c1e3070c123038c00))) (s 48 (u 20 25 0x646e1f46c1246a064620f06094c5e6645c1385818056194520cc4a2a446184440643816034184300c42c01c261802407c1e07c1c6c41610c125440207c00) (u 18 25 0x246e1d1b0646a0918850609f17a245c1a1608056151482c4a391188444090e04034210c0442c0309880240b0782c1c910585c12710082c00))) f))) (s 48 (u 19 22 0x22370b46c188d42918a20304145e1a0b01d1481e251c44620888110e082180842c0784c40090520d38416168241d0303a0442402) (s 26 (s 48 (u 19 25 0xc1e28860511100600100242482881118060e04c2809844580d00a150446e0d89435149120111c12270b1111729e2f0e860288c4311a88a3640416) (u 18 23 0x2c1e290c0a4440b0008024411182c1c080d0246e051282452690086c1211020442c1e162245c7b178906029188646a111b20416)) (s 48 (u 20 24 0x7c1e184301844407c00180242a44607c1c1603401c260646e0cc4a194525440210c120c42c138586645c94c5e0f0601e4621246a1f46c5441606438) (u 18 24 0xb0788430211102c0020090e4460b070403403098246e0b1285452710085c12110b06858891727c5e14180a462191a8746c710582438)))))) (s 43 c (s 27 (u 21 24 0xa2370751b0788d51e4627ba2f531171900b00d45203625231118a08880443a0a21c4600d9908651842e1421601b0981c8342d41215a08085030428111e402) (s 18 (s 43 f (s 36 (s 26 (u 18 21 0x246e191a824629917a245c251484c4ad8120c446191104438180d064300709900241106284165904b24102d01a0402) (u 17 19 0x51b868d41462a22f45170a8a42c4ae8240d118a87020340e13200904830e416520965040c80d3402)) (s 48 e (s 16 (s 26 (u 17 21 0x146e0a360d1a828c5445e8a2e2c16050ac145250240d11828845438581a170a8a85040243c102905848247404) (s 52 (u 12 2 0x868858) (u 14 14 0xc121820c0d9034d0f9c2a7140c4a514b432615b45ac1a146c))) (s 48 (u 16 20 0x28481444082020242c463036142a0c6e4c0224320c5410565c5e88600c621c6a0c6c4416140c0c38) (s 48 (s 38 (u 14 14 0x8121444208144680d904c50f8c2a3141432415a45a2180c0c) (u 16 20 0xc6e0c6c1c6a0c625c5e8c5c48581056284c38481c3c103614320c2a202418202c160c12340c6c02)) (u 16 20 0xc6e0c6c1c6a0c6230605c5e8c5c3058105638481c462c38103614320c2a2024182044160c126c02))))))) (s 38 (u 14 9 0x1444409144680d904c30a94325188c18) (u 19 23 0x111b85a360c46a648c50517a222e380580e8a4501301e250c4463006c610c8621503c267004829068a20c0b4121a8201d0303a0442402))))))))
end _IS222_4
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part6 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
  _IS222_4._t
  _IS222_4._p
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨⟨h2,h0⟩,⟨f0,r⟩⟩⟩,⟨⟨d3,⟨a0,h⟩⟩,⟨⟨M,q⟩,⟨u,F⟩⟩⟩⟩,⟨⟨⟨S,⟨C,J⟩⟩,⟨⟨a9,K⟩,⟨b6,a4⟩⟩⟩,⟨⟨b9,⟨j,b0⟩⟩,⟨⟨D,f1⟩,⟨b1,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨⟨b4,g8⟩,⟨a2,E⟩⟩⟩,⟨⟨P,⟨A,e5⟩⟩,⟨⟨b2,rowX63⟩,⟨d2,e7⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusaug0,plusaug2⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusboost63⟩⟩⟩,⟨⟨pluscut0,⟨pluscut2,pluspolar62⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part7 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases pluscut0 with pluscut0|pluscut0
 ·exact tree68QaFlat_part6 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug2 plusaug26 plusaug29 plusaug30 plusboost63 pluscut0 pluscut2 pluspolar62 plusred plusv1 pluszs bad62
 ·linarith only[C,a0,b4,d2,h,plusaug14,plusaug26,plusaug32,pluscut0,r]
namespace _IS222_5
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 21 (b 10 (b 5 (b 2 (b 1 (l (L z0 (a (g v7) v16))) (l (L z0 v11))) (b 3 (l (L z0 (d (d z1 v7) v11))) (b 4 (l (L z0 (d v3 v6))) (l (L z0 v17))))) (b 7 (b 6 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 (d (a v0 (m 2 v7)) v17)))) (b 8 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (b 9 (l (L z0 v15)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))))) (b 15 (b 12 (b 11 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18)))) (b 13 (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18))) (b 14 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15)))))))) (b 18 (b 16 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (b 17 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))))) (b 19 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (b 20 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v15) v22))) (l (A (L z0 (d v19 v20)) (L z0 v19)))))))) (b 32 (b 26 (b 23 (b 22 (l (L z0 (a z1 v14))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))) (b 24 (l (L z0 (d z1 v23))) (b 25 (l (L z0 (d z1 v24))) (l (L z0 v25))))) (b 29 (b 27 (l (L z0 (a (d (a v14 v20) v22) v23))) (b 28 (l (L z0 (a (d (a (g (n 2)) v9) v15) v23))) (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))))) (b 30 (l (L z0 (a (d (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v24)))) (b 31 (l (L z0 (a (d v0 v19) v25))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))))))) (b 37 (b 34 (b 33 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (l (L z0 (d z1 v7)))) (b 35 (l (L z0 (d z1 v8))) (b 36 (l (L z0 (d v7 z1))) (l (L z0 (a (a z1 (m 4 v12)) v18)))))) (b 40 (b 38 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d (d (a v0 (m 2 v7)) v17) z1)))))) (b 39 (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4))))) (l (A (L z0 (g v15)) (L z0 (g v9)))))) (b 41 (l (L z0 (a (a (d v13 v15) v9) v23))) (b 42 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def _p:IntSum67.Proof:=(s 32 (u 12 3 0xc00840c46) (s 39 (s 32 (s 38 (s 37 (u 12 2 0xc4484a) (s 20 (s 14 (u 18 24 0x3060a426290d1a01c410d89420500a0542209152042e290101438090f0ac0a150389c0803018604089113fc460312064500f1489412) (s 14 (u 19 24 0x88a83514862284a44688888481004a1e04c386c86d090b8a2150a0280a84403081500e034180682c110506a094c4102081c19031920103400) (s 37 (u 21 22 0xaa84c554340e00e4ed0414c86c280280da2a5310b808858144381421e4d50088981c16c240561f1181032a88dc304a1b8261451407e8a41d42a) (s 37 (u 19 25 0xc182884c510d006001001ca4820810d8060b04c2009834580a00a11044548085c1b0e06a1e224022381c4e102222253c461d09450130622811452) (u 18 24 0xb060a426290d02c00200720410410d82c16080a02454810b81438090f1a4021b038440811090784089111ec4624128a04c191404452))))) (s 14 (u 20 24 0x1c1818426184341801c244102a4361602801c1e064545442e0cc381943c544020640a0ac0e034080c4240d84066444a544601c48124501f4520642a) (s 14 (u 19 23 0x13060320a04c006003951042121b04c16140500d078322a5442e10870410f2d20110c0e2708199113b623124502c8a42503062091e42a) (s 37 (u 22 22 0x1d50987543460d040fc4360b80a00c41e0b5151f842e0250b0234381190f24f4021570383ac2402b0f851040a9911aeb04a0b4130874501a91485742a) (s 37 (u 20 25 0x7c18184261843407c001801c544102a43607c161602801c1e064545442e0cc381943c5440210c0e0c424138406644494c460f04a1e04c124501f4520642a) (u 18 25 0x2c182109884340b000801c71040e4360b0584028030782454710b82c38150f1c4021703844241a10224449f118504a2813064501d148242a))))))) (u 17 14 0x383054145a18170e81870340a0a190b038280c2840b221071216098c04e)) (u 12 2 0x84084e)) (u 12 4 0xc10c36c2e84e)))
end _IS222_5
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part8 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases P with P|P
 ·exact tree68QaFlat_part7 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_5._t
    _IS222_5._p
    ⟨⟨⟨⟨⟨I,f⟩,⟨c5,⟨h2,h0⟩⟩⟩,⟨⟨f0,r⟩,⟨h,⟨M,u⟩⟩⟩⟩,⟨⟨⟨F,S⟩,⟨C,⟨a9,K⟩⟩⟩,⟨⟨b6,⟨a4,b9⟩⟩,⟨j,⟨D,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,d1⟩,⟨c2,⟨b4,g8⟩⟩⟩,⟨⟨E,⟨P,e5⟩⟩,⟨d2,⟨e7,old62⟩⟩⟩⟩,⟨⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,⟨plusaug30,plusaug32⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,plusred⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
namespace _IS222_6
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 15 (b 7 (b 3 (b 1 (l (L z0 (a (g v7) v16))) (b 2 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11))))) (b 5 (b 4 (l (L z0 (d v3 v6))) (l (L z0 v17))) (b 6 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 (d (a v0 (m 2 v7)) v17)))))) (b 11 (b 9 (b 8 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7)))) (b 10 (l (L z0 v9)) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 13 (b 12 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18)))) (b 14 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))))) (b 22 (b 18 (b 16 (l (L z0 (a z1 v14))) (b 17 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v23))))) (b 20 (b 19 (l (L z0 v25)) (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25))))) (b 21 (l (L z0 (d (a (d (g (n 2)) v0) v19) v25))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14))))))) (b 26 (b 24 (b 23 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))) (b 25 (l (L z0 (d v7 z1))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d (d (a v0 (m 2 v7)) v17) z1)))))))) (b 28 (b 27 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (L z0 (a (a (d v13 v15) v9) v23)))) (b 29 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0)))))))
def _p:IntSum67.Proof:=(s 25 (u 12 2 0xc2e832) (s 25 (u 21 21 0x1e4140620712d0703c8743ec1a2d2110190812c8500a4020b6052590901e8200f408062030510abe40645a4360621c1690486e8186e41e) (s 25 (s 26 (u 12 2 0xc2e834) (s 26 (u 21 21 0x1e4140620712d0703c8743ec1a2d2110190812c8500a4020b6052590901e8200f408062030510abe40685a4360621c1690486e8186e41e) (s 26 (u 14 10 0x3060c003058c1c9011428509083220d0c0c) (s 26 (u 14 10 0x3070c1a9010c2650a2424501943020c9034) (s 26 (u 14 8 0x3070c1a9011428509143020c8834) (s 26 (u 13 4 0x60450b1068c0c) (u 14 8 0x30724043099428909140690c2034))))))) (u 14 6 0x3070c1a90114285090832))))
end _IS222_6
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part9 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases e7 with e7|e7
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_6._t
    _IS222_6._p
    ⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨⟨h2,h0⟩,⟨f0,r⟩⟩⟩,⟨⟨⟨a0,h⟩,⟨q,F⟩⟩,⟨⟨S,C⟩,⟨c0,a4⟩⟩⟩⟩,⟨⟨⟨x,⟨d1,c2⟩⟩,⟨⟨g8,e5⟩,⟨e7,old62⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusboost63⟩⟩,⟨⟨plusone62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68QaFlat_part8 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusred plusv1 pluszs bad62
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part10 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases e7 with e7|e7
  ·linarith only[F,a0,a4,bad62,c0,c2,d1,e7,f,f0,g8,h,h0,h2,old62,plusaug30,plusv1,pluszs,q,r,x]
  ·rcases P with P|P
   ·rcases A with A|A
    ·linarith only[A,C,D,E,P,a0,b4,b6,bad62,c2,d1,d2,e5,e7,f,g8,h,h2,j,plusaug30,plusaug32,plusv1,q,r,x]
    ·linarith only[A,C,F,I,P,S,b4,b6,bad62,d1,d2,e5,e7,f,h,h0,old62,plusaug30,plusv1,pluszs,q,r,x]
   ·linarith only[C,D,E,F,I,M,P,S,a0,b4,bad62,c2,d1,d2,f,f0,h,h0,j,plusaug30,plusv1,pluszs,r,x]
 ·exact tree68QaFlat_part9 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusred plusv1 pluszs bad62
namespace _IS222_7
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 24 (b 12 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v16))) (l (L z0 v11)))) (b 4 (l (L z0 (d (d z1 v7) v11))) (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 9 (b 7 (l (L z0 v17)) (b 8 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 (d (a v0 (m 2 v7)) v17))))) (b 10 (l (L z0 (a (m (-2) v4) v5))) (b 11 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))))))) (b 18 (b 15 (b 13 (l (L z0 v15)) (b 14 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))) (b 16 (l (L z0 (a (a v0 (m 3 v7)) v12))) (b 17 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18)))))) (b 21 (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (b 20 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))))) (b 22 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (b 23 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20))))))))) (b 36 (b 30 (b 27 (b 25 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v15) v22))) (b 26 (l (A (L z0 (d v19 v20)) (L z0 v19))) (l (L z0 (a z1 v14))))) (b 28 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (b 29 (l (L z0 (d z1 v23))) (l (L z0 (a v14 v24)))))) (b 33 (b 31 (l (L z0 v25)) (b 32 (l (L z0 (a (d (a v14 v20) v22) v23))) (l (A (L z0 (d (a (g v9) v15) v23)) (L z0 (a (d (a (g (n 2)) v9) v15) v23)))))) (b 34 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (b 35 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))) (l (A (L z0 (d (g z1) v14)) (L z0 v14))))))) (b 42 (b 39 (b 37 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (b 38 (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v24)))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))))) (b 40 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (b 41 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 45 (b 43 (l (L z0 (a (a z1 (m 4 v12)) v18))) (b 44 (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4))))) (l (A (L z0 (d z0 (d (m 5 v10) (m 1 v12)))) (L z0 (d (d (m 5 v10) (m 1 v12)) (n 4))))))) (b 47 (b 46 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (d (d (d (d (a v5 (m 2 v15)) v17) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v15)) v17) v7) v3) (m 2 v10)))))) (l (L z0 (a (a (d v13 v15) v9) v23)))) (b 48 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def c:=u 21 23 0xab088f08607843e1520a06f0a86e0641e4606921c0190da3080816c0e16a0b0270287885df2450974290ab151180ac5a45c0762f3490687d8201e434
def e:=u 12 3 0xc0284e852
def _p:IntSum67.Proof:=(s 41 (s 32 (s 33 (u 22 23 0x29404200b088284300a10f81e0400290e9ffc14029180284380090d80544a1d1020144442090102843c2db0583040a0510b8a605200b1501e45c19106805410) (s 25 (s 43 (s 35 (s 20 (u 18 21 0x2460191702056881485c4a40118a0424c100f43e2d0e82438340c8f430050b86c2a380a0341ca106844160902b8400) (s 20 (u 18 21 0x34300d0f8241e280a09040250e82414070a8303210118246013129040405058144c88148645c09179c41a050728400) (u 19 21 0x4460088bc31170502b44052158946011918201743e2a8741c0c8ba180842e07854400a0520f4641a0882c19051320256400))) (u 21 19 0x5b1801d8bc43c5c0b42b5d61481e898438461642114a1001e87c04c360781903d0c00f854a541a0c60b00f02995808e6c00)) (u 22 23 0xb1042039088f94303e50f85e41e3281001a42a0d00c8324603150e00a4368810105dc1618b0b800c4ccf81480e4541901589645c0a117a5941a07104208400)) (s 20 (u 18 19 0x246019172205215128204218100a43a240c84c2a400a00c2609078441c310680c10090284408210134400) (s 43 (s 35 (s 20 (s 36 (u 16 18 0xc601c5c085688522c4a484828461840543a10320c2a4028141c741a2c140c0a4c04f400) (u 20 22 0x44220941e04402240281b040044201343a1904803c2a070320946009c4a084124f4040644c990521b45c0945e5a41a084108d4000e434)) (u 20 21 0xa4600945e1e45c17056aa0521bc4a2d046460402843e3743a0b032284301442e05c2a280281b41e8c41a054140140a6c404db400)) (u 19 18 0x3e3003c5e2d8b81a15be4290544c3708c2e108b42001c3606064070a80a0f2d41a0d82c0b02a3e024bc00)) (u 21 23 0x79180308bc5a45c4602b0ab153e40a4260423c21f3490e00c86c1e4341b8191e10c07885c1bc2a156113490684782c0dc141f60805b03a3080938400))))) (s 33 (u 22 23 0xa46007917002c542981480544a065113200421181002843e0c90f00a43a2310e0024360a10c01442e00b088c0c1693f0501940e0510303a40a1d102082404) (s 20 (u 18 21 0xb042310c0c43e0d078c0287906150400d0e83460a90e01c4a9d010441637030140a190bb305225170245e370432400) (s 20 (u 17 20 0xa0f140a1683080401a1d0505028c0b4380e252d010182c1c0c06264414868b8145e0e080307228001434) (u 18 21 0xb042310c0c43e3d078c028a906150400d0e83460a90e01c4a9d010441607030140a190bb305225170245e070426400))))) (s 20 (s 25 (s 43 (s 39 e (s 39 (u 18 24 0x9180645c0815bf05289140804e071281c441d0f8343c0d0e8d438480c87430170b0942a6c0a09c1c35068741619038640c15028a406) (u 18 23 0x2460191702056cc14a2450501381c4a0f110743e1d0f0343a350e0e0321d0c03c2c1d0a970281f070d41a2d058c414250282406))) (u 21 24 0x5230079170280ac07c54990292a9140128883243e0921e1410e0cc064324300d2160cd0a90805007c221720e1410685b82c32c1410a07049030388144a406)) (s 43 (u 19 22 0x22300c45c080adc014a22280a44a06888190f0a21d0c43826064270a9001402c261083831068420c02414038200503852050e404) c)) (s 39 e (s 20 (s 25 (s 32 (u 20 22 0x741e2e0280b418150401e43a0841405c2a01c240b03205c2c074600f44a3b40404c1602c4c77450890521545c0745e5841a04c100941c) (u 19 24 0x88c011178622e51852888a0051304a252e04024874e90e040190442c08854880a00e1101c200883c25072120c04c160d8280d041020201c02)) (u 18 22 0x9180245e19172b05289140544a290e864380c0c81c2a380a00c2405088142009078341c510686418050503c10510101402)) (s 43 (s 32 (s 25 (u 21 21 0x3541e6b0143f90608a0807343a1160a0510a8500641442c0ba300030d873894db4040c60b619143c30a4b805622a2e05b179148344241c) (u 21 21 0x2441e41014209060780806443a03a0a02f0a805848170320a2300050d864894d6404a9228684148e40ac3c45c09a2f1e10680f8202341c)) (s 39 (u 18 22 0xd0c0343e15078d0287106090401d0e82460490e03c4a6901024160f0301c2e0c13a245090148a05619170245e0f0402c1c) (s 33 (u 19 21 0x24600c8b8401594029224500a8941d112e0210e43c14874190e0701400c240683819068920b414140a81c0f03082051a404) (u 19 21 0x304228860510f82a0f230400a874190502a30464380286c0b12a0a02084160f818290b99027534507c0a43d170222f07c10)))) (s 25 (s 39 (s 32 (u 20 23 0x8c22324303243e2441e28028500400542a0a0320a460024446e4040443c20c160e40a1442e2584eaa4506405208c54140561e45ca041a11410) (u 21 23 0xb088c88606443e1920f279061400800a42a0a01905118280870044366e2020530384582c0fc0c1421708213a988a0d00520162a0a0158788b81045e)) (s 33 (u 18 24 0x9180645c101583c545014a245040138444490108a43e210f10438080c8a430110b8142a200a03c2241068fc168b0507410290296404) (u 19 23 0x151802a2f0f45c140ac19151b829554505c09c6c108ca1f2843810064650c046170442a2e05019088720f01c1c508342d058620831404))) c))))))
end _IS222_7
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part11 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases d2 with d2|d2
 ·exact tree68QaFlat_part10 I f c5 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_7._t
    _IS222_7._p
    ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨d3,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨F,⟨S,C⟩⟩⟩,⟨⟨a9,⟨c0,K⟩⟩,⟨a4,⟨b9,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,⟨b1,x⟩⟩,⟨d1,⟨c2,W⟩⟩⟩,⟨⟨g8,⟨E,P⟩⟩,⟨A,⟨e5,b2⟩⟩⟩⟩,⟨⟨⟨rowX63,⟨d2,old62⟩⟩,⟨plusaug2,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug32,⟨pluscut0,pluscut2⟩⟩,⟨⟨pluspolar62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part12 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases E with E|E
 ·exact tree68QaFlat_part5 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 W g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusqrr plusred plusv1 pluszs bad62
 ·exact tree68QaFlat_part11 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 W g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusred plusv1 pluszs bad62
namespace _IS222_8
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 row68_104 (b 2 row68_7 row68_9)) (b 4 row68_4 (b 5 row68_115 row68_109))) (b 9 (b 7 row68_105 (b 8 row68_3 row68_33)) (b 11 (b 10 row68_65 row68_0) (b 12 row68_35 row68_1)))) (b 20 (b 16 (b 14 row68_281 (b 15 row68_586 row68_150)) (b 18 (b 17 row68_224 row68_129) (b 19 row68_130 row68_151))) (b 23 (b 21 row68_135 (b 22 row68_179 row68_153)) (b 25 (b 24 row68_225 row68_282) (b 26 row68_369 row68_60))))) (b 41 (b 34 (b 30 (b 28 row68_21 (b 29 row68_223 row68_160)) (b 32 (b 31 row68_119 row68_73) (b 33 (l (L z0 (a (a v14 v20) v25))) row68_584))) (b 37 (b 35 row68_45 (b 36 row68_574 row68_505)) (b 39 (b 38 row68_259 row68_506) (b 40 row68_585 row68_370)))) (b 48 (b 44 (b 42 row68_233 (b 43 row68_61 row68_267)) (b 46 (b 45 row68_12 row68_16) (b 47 row68_235 row68_342))) (b 51 (b 49 row68_253 (b 50 row68_83 row68_328)) (b 53 (b 52 row68_134 row68_332) (b 54 row68_5 row68_434))))))
def c:=u 12 2 0x852856
def _p:IntSum67.Proof:=(s 41 (u 12 3 0xc00852c5c) (s 43 (u 12 3 0xc00856c5c) (s 48 (u 12 2 0xc5a860) (s 49 (s 43 (s 41 (s 16 (u 18 22 0x91b0ec6a191a02062db172245a0a1588052191387448191088440090c844280d0888020310501c100903024080701a6402) (s 50 (s 16 (s 23 (u 19 25 0x7c1c288803d00098100c4420f8341c0b85a1d04c22088d81713092241044e8c8041b0a1a82902056888b5a517020310a064188d0a11a95a0a01c16) (u 21 25 0xc46c3b2350911a03c0c80c0629da2e3311680c0aca80521d2270551306a89024442182200a90e8188641602e0c2140490886004016c1c0b60d1e1051c88042d400)) (s 23 (u 19 25 0x7c1c288803d00098100c4420f8341c0b85a1d04c22088d81713092241044e8c8041b0a1102902056888b5a5170b8310a064188d0a11a8c20a01c16) (u 21 25 0xc46c3b2350911a03c0c83c0629da2e3311680c0ac780521d2270551306a89024442182200a90e8188641602e0c2140490886004016c1c0b60d121051c88042d400))) (u 15 12 0x1838500060d243e48745088a26244e88050148a2e2064))) c) (s 51 (u 12 2 0x856866) (s 24 (u 12 6 0x830c2ac2c856862866) (s 16 (s 23 (u 21 22 0x78880bc020122210b10383f84852030230170b9098188d821c4803a27079008a48582641027a03028159988b54245c06031028198488d046416) (u 20 19 0x646c0bc6a1246806062a3c5c6645a1644e0b448124421e4321c02e03424300200c4162441410c1013c0e10c0642402)) (s 16 (s 41 c (s 34 (u 19 20 0x9c0881910050103e40e09844091b0321c07c481289cb1008b208114060685089169322e020620c8d0410500a0b04432) (s 15 (s 23 (u 14 13 0x20444078c2440c102e50e94269010c4c50b10524159066) (u 14 14 0xc11181ec0c102ed0e9c267130c48513b42c614b458c19946a)) (s 48 (u 16 20 0x2844081e20201c42203014260c6c4c02242c0c50105210565c5c886008621c680c6a3414140c1c32) (s 48 (u 14 13 0x106621824584159052313204450e903050b0c262078c0c) (u 16 20 0x3844181e20201c4210300c260c6c6c02142c0c10105230568c5a5c5c306008621c680c6a44142c32)))))) (u 13 8 0x81040c184d42c82b418a0ccc16)))))) (s 48 (u 20 23 0x1c1c154401341801c000640e1543e0f46c2d43803434a94020640a07c100b4060ac2806c5092c5c01c5ef90600a0622d4680146a2d41429432) (s 48 (u 16 14 0x1c1c24181c00440e843a444c2448443c44104406ec581c5e60608062) (u 15 15 0x3070600240e487d90e8a11344c489d10092082454f8b031790302062)))))))
end _IS222_8
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part13 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
  _IS222_8._t
  _IS222_8._p
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨h2,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨a0,h⟩⟩,⟨⟨M,q⟩,⟨u,F⟩⟩⟩⟩,⟨⟨⟨S,⟨C,J⟩⟩,⟨⟨K,b6⟩,⟨a4,b9⟩⟩⟩,⟨⟨j,⟨b0,f1⟩⟩,⟨⟨b1,a6⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h1,⟨c2,b4⟩⟩,⟨⟨g8,a2⟩,⟨E,P⟩⟩⟩,⟨⟨A,⟨f5,e5⟩⟩,⟨⟨b2,d2⟩,⟨e7,old62⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug14,plusaug2⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug32⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,pluspolar62⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part14 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases A with A|A
  ·linarith only[A,C,E,F,I,a0,b4,b6,bad62,c2,d1,d2,e5,e7,f,f0,h,h2,j,old62,plusaug30,plusaug32,plusv1,q,x]
  ·linarith only[A,C,F,I,P,S,b4,b6,bad62,c0,d1,d2,e5,e7,f,h,old62,plusaug30,plusv1,pluszs,q,r,x]
 ·exact tree68QaFlat_part13 I f c5 h2 h0 f0 r a0 h M q u F S C J K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A f5 e5 b2 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part15 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases P with P|P
 ·exact tree68QaFlat_part14 I f c5 h2 h0 f0 r a0 h M q u F S C J c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A f5 e5 b2 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
 ·rcases plusred with plusred|plusred
  ·rcases A with A|A
   ·linarith only[A,a0,f0,h0,plusred]
   ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
    ·linarith only[A,C,I,S,b4,c0,d2,h,plusaug2,r]
    ·rcases pluscut0 with pluscut0|pluscut0
     ·rcases rowX63 with rowX63|rowX63
      ·rcases K with K|K|K
       ·linarith only[E,K,M,P,rowX63,b4,b6,bad62,c2,d2,e5,e7,f,h,h0,h2,j,plusaug2,plusaug29,pluscut0,plusv1,r,x]
       ·linarith only[E,K,M,P,rowX63,b4,b6,bad62,c2,d2,e5,e7,f,h,h2,j,plusaug2,plusaug29,pluscut0,plusv1,u,x]
       ·linarith only[C,E,I,K,P,S,rowX63,b4,b6,bad62,c2,d2,e5,e7,f,f0,h,h2,j,plusaug2,plusaug29,pluscut0,plusred,plusv1,x]
      ·linarith only[C,I,S,rowX63,a2,b4,b6,d2,e7,f,h,plusaug26,r]
     ·linarith only[C,F,I,b4,d2,f0,plusaug26,plusaug32,pluscut0,plusred]
    ·linarith only[plusaug2,plusred]
  ·linarith only[M,P,c2,plusred]
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part16 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases e7 with e7|e7
 ·rcases plusaug30 with plusaug30|plusaug30
  ·linarith only[C,E,F,I,S,a0,a4,bad62,c0,c2,d1,e7,f,g8,h,h2,j,old62,plusaug30,plusv1,pluszs,q,r,x]
  ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
   ·linarith only[plusaug29,plusboost63]
   ·linarith only[C,E,F,I,S,a0,a4,bad62,c0,c2,d1,e7,f,g8,h,h2,j,old62,plusboost63,plusv1,pluszs,q,r,x]
   ·linarith only[C,I,S,a4,c5,e5,e7,g8,h2,plusaug30,plusboost63]
   ·linarith only[a4,c0,c5,e7,g8,plusboost63]
 ·exact tree68QaFlat_part15 I f c5 h2 h0 f0 r a0 h M q u F S C J c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
namespace _IS222_9
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 row68_6 (b 2 row68_104 row68_167)) (b 4 row68_7 (b 5 row68_8 row68_4))) (b 9 (b 7 row68_18 (b 8 row68_115 row68_109)) (b 11 (b 10 row68_105 row68_2) (b 12 row68_3 row68_33)))) (b 20 (b 16 (b 14 row68_65 (b 15 row68_0 row68_35)) (b 18 (b 17 row68_1 row68_281) (b 19 row68_586 row68_150))) (b 23 (b 21 row68_116 (b 22 row68_190 row68_224)) (b 25 (b 24 row68_130 row68_151) (b 26 row68_135 row68_225))))) (b 41 (b 34 (b 30 (b 28 row68_369 (b 29 row68_60 row68_412)) (b 32 (b 31 row68_149 (l (L z0 (a v14 v22)))) (b 33 row68_223 (l (L z0 (a (a v14 v20) v23)))))) (b 37 (b 35 (l (A (L z0 (d (a (g v9) v15) v21)) (L z0 (a (d (a (g (n 2)) v9) v15) v21)))) (b 36 row68_45 (l (A (L z0 (d (a (d (g (n 2)) v9) v15) v21)) (L z0 (a (d v9 v15) v21)))))) (b 39 (b 38 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v23)))) row68_259) (b 40 row68_55 (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v22)))))))) (b 48 (b 44 (b 42 row68_370 (b 43 row68_301 row68_233)) (b 46 (b 45 row68_12 row68_266) (b 47 row68_342 row68_83))) (b 51 (b 49 row68_204 (b 50 row68_328 (l (L z0 (d (a (a (a v15 v3) v10) v4) v5))))) (b 53 (b 52 row68_134 (l (L z0 (a (a (d v13 v15) v9) v21)))) (b 54 row68_5 row68_434))))))
def c:=u 24 20 0x7b46c17146819a05e82845a014c52064c4a0eb0461714420a844017143c001c380cd4360b8c321ce02c21542017141c03cc18142c0a5ed406699400
def e:=u 17 17 0x1c6c0635131a050bd9c5a0a2916130908c48444a1e180b0a840f41a0e0c05029f80cfc00
def _p:IntSum67.Proof:=(s 35 (u 22 24 0x8c811800c24059108084200030081443e67f058164400291b01e43c0090e00a4502230207640600904087c180210280b43200d148a645a0031701e46807907002436) (s 47 (s 34 (s 22 (s 26 (u 18 22 0x91b064680817a245a031482c50091289046181104442150f8b0340f0c05c2e500b0641e31070741a0f060640a0901b2400) (u 18 19 0x246c191a2245a15140204618110a43e240d04c2e400b00c2a09080441e310700c120902844082101b4400)) (s 26 (s 48 (s 38 (s 22 (u 20 22 0xc46c0c46a244680c05ecc45a0a45218c500b04c2404402442024403143e0f03406c3007c2e3102c00c1e7941c0d41a0641656406e6400) (u 20 22 0xc46c0c46a244683d05ecc45a0a45218c500b04c2404402442024403143e0f03406c3007c2e3102c00c1e4841c3e41a0641656406e6400)) (u 21 20 0xe4230150686908802c2e0281a0fa1300586011c6c01e1c29f0182083000c0a0662948b1681e0bc028601a6340371a8d2838abc00)) (u 23 21 0x2204622c8840181103722003442e0d00680f11b05721e00c4380a88948410180ba0c0d840a0ae86402d149f222d0ae85e0e50c02d11a05d20e40a400)) (s 38 (s 22 (s 39 (u 19 19 0xd080c016090443287c44138520b02c2e0a068281301a360cc503a80c090299a2d09468028d4a9070320f51400) (u 19 19 0xf09032100740230058481101e112204e0c8d831051f20302418088a59916892340646a788383904a4a0016436)) (u 18 20 0xb1b02c6a1f1a00c644017aac5a1d140184c1e110e43e0c0d01c2e500b06c2015078f41c4f06814166b01b7c00)) (u 19 18 0x5c23014202d088070b8181a1b84c0f8d8070e23e0306c18058141514be62d0685e2d8d00f1a96a0e4bc00)))) (s 22 (s 39 (s 38 (s 26 (u 18 21 0x9442400b0a41a18110c43e191004c2e240d0b04c091b0c43c191401c4a21018540a89168205e0919064681107bc400) (u 18 22 0x9108e02c150686044350f8304e130b8903414130246c310f06c5005128840611028143289168205e1519064680d07bc400)) (u 19 21 0x7c6c018d45b1a03c2f7fc5a098a466130ac2316844068840d1016a1e01c323c058a90683a0c1b4123681c1d02a7e0369c00)) (u 17 20 0xa211c0b0a834304448270510028d8643c220a35018c81c0c328a2d0417868d0146a32090707a48004436)) (s 22 (u 17 23 0x51b028d434688a2d09140208ca0440a2105100887cd43c06191c0b018480c220a1007079883434120a073501828054400) (s 39 (s 26 (s 38 (u 18 22 0x15109002c6506860444d0f8d04e1905854400b0b8503438130246c310f09c504101a245a481783464191a0246a1107bc400) e) (s 38 (u 18 20 0x400b1941a18111343e3413864160b0b8503424130246c310f09c504101a245a481783464191a0246a1107bc400) e)) (u 17 17 0x542030163d0689088884e0e36250f06828fc06060c0514b38b4285e2634071aa18005c36))))) (s 49 (s 22 c (s 22 (u 22 23 0x2a46c1f91a0120624201780dc5cb291687a0460d9108364401f90f09c43606d0c91a02c037090fc4200e50799841c0a10602a40a02902222406037009a7c00) (u 21 22 0x21848424423c210043008bc0580a416212200511b0788781a40882203051028428655445a0862e1201782c0c43c4681e20e01d0797d80022436))) (s 22 c (s 34 (s 22 (u 19 21 0x646c048d4491a018312405e038b999168a0231243c3c86cc00b00e12244201883d090703a0c0341008815390180e013fc00) (s 42 (u 19 21 0x8c2428840600b04022054160c8d8290f1f20308c040483011148882a6645a118b8601788831124680c8d469072120016436) (s 42 (u 20 22 0x11c24204422242011c022002c04416044400846c1843c0e44a684062440a104323a0548845a11c5c4005e0c062184681841c61c0008436) (s 36 (s 42 (u 20 21 0xb04602c24054200602c0946c0943c01c385d4061204805c1805c0a06452028549645a02c5c078621b46804c6a2d41c5bc0021436) (u 20 19 0xb0460f42007c020602c0946c0943c01c3805c085d4061204805c1806452078549645a078621b4682d41c5940021436)) (s 39 (s 51 (u 15 9 0xc241804813862e205e40c491930330c00) (u 15 11 0x3090601204ec879812062e205e40c491930330c00)) (s 42 (s 43 (u 18 20 0xb090802c10110804e090a0246c090f0441469018c0542615a245a0b1704062091906468391a8a41c89000a436) (s 43 (u 22 21 0x5cc241880b0ab0440e51b006c381af0524d40601904026452172152be056ef11685cc5c35c1790f8623a5190ab46823d1a95641caf1000d1436) (u 19 21 0x2c2419840480b048221204e098d8130f1760301c10068a40a150482b4cc5a058b81818826320dc680e8d45b071a20010c36))) (u 17 20 0x3e100b008c05830443027071b03878140c1a0a3f01818201452142a6716840c41c6426341f07218005c36))))))) (u 21 23 0x190908a88438420032011681108a8801e46c5a21e0190e015829644060c20803b0284586408c52f922d019170640bc0f4642d2340271aa5f80040436))))))
end _IS222_9
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part17 {k l s a d o z i b yy R H T v w g e m π₀ xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ k+2*o+2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug32:0≤ 1+4*T+π₀)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf π₀) (.branch 20 (.leaf xr) (.leaf yr))) (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))))))
  _IS222_9._t
  _IS222_9._p
  ⟨⟨⟨⟨⟨vb65,⟨I,g9⟩⟩,⟨f,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨h0,f0⟩⟩,⟨⟨r,d3⟩,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨⟨F,S⟩,⟨C,J⟩⟩⟩,⟨⟨a9,⟨c0,K⟩⟩,⟨⟨a4,b9⟩,⟨j,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,h1⟩⟩,⟨⟨c2,W⟩,⟨a2,E⟩⟩⟩,⟨⟨P,⟨A,f5⟩⟩,⟨⟨e5,b2⟩,⟨rowX63,d2⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusadv12,plusaug0⟩⟩,⟨⟨plusaug26,plusaug30⟩,⟨plusaug32,pluscut0⟩⟩⟩,⟨⟨pluscut2,⟨pluspolar62,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS222_10
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v17
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 (l (L z0 (a (g v7) v16))) (b 2 (l (L z0 (d z1 v16))) (l (L z0 v11)))) (b 4 (l (L z0 v3)) (b 5 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 9 (b 7 (l (L z0 v17)) (b 8 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 c)))) (b 11 (b 10 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 12 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 20 (b 16 (b 14 (l (L z0 v9)) (b 15 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 18 (b 17 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (d (m 4 v7) v16) (m 4 v17)) v18)))) (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17)))))) (b 23 (b 21 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (b 22 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))) (b 25 (b 24 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (L z0 (a z1 v14)))) (b 26 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v21)))))))) (b 40 (b 33 (b 30 (b 28 (l (L z0 (a v14 v22))) (b 29 (l (L z0 v23)) (l (L z0 (d z1 v23))))) (b 31 (l (L z0 (a (a v14 v20) v23))) (b 32 (l (A (L z0 (d (a (g v9) v15) v21)) (L z0 (a (d (a (g (n 2)) v9) v15) v21)))) (l (A (L z0 (d (g z1) v4)) (L z0 v4)))))) (b 36 (b 34 (l (A (L z0 (d (a (d (g (n 2)) v9) v15) v21)) (L z0 (a (d v9 v15) v21)))) (b 35 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v23)))) (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v22)))))) (b 38 (b 37 (l (A (L z0 (d (a (d (g (n 2)) v0) v19) v23)) (L z0 (a (d v0 v19) v23)))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14))))) (b 39 (l (A (L z0 (d (d (a v3 v16) v7) v17)) (A (L z0 (g v17)) (A (L z0 (d (d (a (a c v6) v16) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v16) v7))))))) (l (A (L z0 (g v16)) (A (L z0 (g v15)) (L z0 (d (d v5 (m 2 v4)) z1))))))))) (b 47 (b 43 (b 41 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (b 42 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 45 (b 44 (l (L z0 (d v7 z1))) (l (L z0 (a (a z1 (m 4 v12)) v18)))) (b 46 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d c z1)))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4)))))))) (b 50 (b 48 (l (A (L z0 (d z0 (d (m 5 v10) (m 1 v12)))) (L z0 (d (d (m 5 v10) (m 1 v12)) (n 4))))) (b 49 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (d (d (d (d (a v5 (m 2 v15)) v17) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v15)) v17) v7) v3) (m 2 v10)))))) (l (L z0 (d (a (a (a v15 v3) v10) v4) v5))))) (b 52 (b 51 (l (A (L z0 (g v15)) (L z0 (g v9)))) (l (L z0 (a (a (d v13 v15) v9) v21)))) (b 53 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def _p:IntSum67.Proof:=(s 31 (s 20 (u 20 22 0x1043c0641e200280203e0e43604c140646a1043407446084444e40401c160f40c0bc080842e6645482c56124660ac681441a0f4100441c) (s 20 (u 19 24 0x38440d0f0220f034003a050240f80e101143606828111a81a1a08c4603888d10100a0b0440c0385d11152a22b0c4660e8d0c9068520806c1c) (s 46 (u 19 24 0x58440d0f02a001d02834830300f816101143606828111a8462301c446880805058220601c2e888a959159082e0c4660e8d061068720806c1c) (s 39 (u 12 3 0xc0084ec56) (s 39 (u 18 23 0xc22290f07c1e03000783e290e82c6a030c8341283010240e03020542e5e13a9c54691580c581c1705c621f1981c683d0682c30) (s 40 (u 12 3 0xc00850c56) (s 40 (u 12 2 0x84e850) (s 45 (u 12 2 0xc5485a) (s 45 (u 19 21 0x1243c1183c310d8921d07c6a2d868070c8322359c0407810250b812250304ec58adf2168082e04c622d8cc0b1a0b60d03c30) (s 45 (u 18 22 0xd088843c210783400200a0603e0b050246a11111a404070587c08110ba245467158345830168a05c191982c68310682430) (s 48 (u 21 22 0x6d8444a43c1b6001d80a0188283043a0c2351210d01a88938404192040950bb308a926c561b62c20c168980b81d06024233121068168382e430) (s 47 (s 38 (u 19 23 0x27088721e120281807c19050721d0446a6880813008220b0742e1c09810142222a2c456138b060168802e0c466088d0610680a0e06430) (s 38 (u 14 7 0xc22300204c7148c58a17085e) (s 38 (s 32 (u 18 22 0xb01002c22200a04436810502424091a8643409119a404050387c0225058c408281322454711582c58141806466190686430) (s 33 (s 36 (u 18 23 0x80400b088843c0b00080281b0b0246a230982434341204042150e0442e101381c52891502c584a1682462191982468290682430) (u 18 23 0x80400b088843c200a0c43a090a8246a090d04048890104042110b8284c1013a2454831582c581e1682462191984c68290682430)) (s 50 (u 12 2 0x850864) (u 17 24 0x12110d0f048005028121b0d0e828d494340a2335010c0841c2e10274515228ac2458282d0817060c0546218320d19828d00c1c)))) (u 12 4 0xc00c0a84c85a)))) (u 20 22 0x10c222843c10c0028028054141643a0a46a1e4341140609444824041c4081442eaa454a3c5610c583305a1005e0f0601e4661e41a0a430))))))))))))) (s 50 (s 46 (s 20 (u 20 22 0xe43c22028104181203e10436034140646a2443408446074444e40401c0e16c0c084080742e664548a4560605c124660c468154100541c) (s 20 (u 19 24 0x58440d0f02a001d02864830a40f816101143606828111a9aa1a08c4603888d10100a0b0440c0385d11152b22b0405c188cc1d1a0720806c1c) (u 19 24 0x58440d0f02a001d02864830300f816101143606828111a8c21a08c4603888d10100a0b0440c0385d11152b22b2105c188cc1d1a0720806c1c))) (u 18 23 0xc22290f07c1e03000783e290e82c6a3d0d00c320d04a0c04090380c08150ba9c54691580c581c1705c62221907c66071a02c30)) (u 12 4 0xc1883ec34864)))
end _IS222_10
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part18 {k l s a d o z i b yy R H T v w g e m π₀ xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree68QaFlat_part17 vb65 I g9 f d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K a4 b9 j b1 x d1 h1 c2 W a2 E P A f5 e5 b2 rowX63 d2 old62 plusadv12 plusaug0 plusaug26 plusaug30 plusaug32 pluscut0 pluscut2 pluspolar62 plusqrr plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf π₀) (.branch 20 (.leaf xr) (.leaf yr))) (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))))))
    _IS222_10._t
    _IS222_10._p
    ⟨⟨⟨⟨⟨I,⟨g9,f⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨d3,a0⟩,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨⟨S,C⟩,⟨a9,c0⟩⟩⟩,⟨⟨K,⟨b6,a4⟩⟩,⟨⟨j,x⟩,⟨d1,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨W,⟨g8,a2⟩⟩,⟨E,⟨P,A⟩⟩⟩,⟨⟨f5,⟨e5,d2⟩⟩,⟨⟨e7,old62⟩,⟨plusadv12,plusaug0⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug32⟩,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨pluscut2,⟨pluspolar62,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
namespace _IS222_11
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v17
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v16))) (l (L z0 (d z1 v16))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 10 (b 8 (l (L z0 v17)) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 c)))) (b 12 (b 11 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 13 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 21 (b 17 (b 15 (l (L z0 v9)) (b 16 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 19 (b 18 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (d (m 4 v7) v16) (m 4 v17)) v18)))) (b 20 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17)))))) (b 24 (b 22 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (b 23 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))))) (b 26 (b 25 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (A (L z0 (d v19 v20)) (L z0 v19)))) (b 27 (l (L z0 (a z1 v14))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))))))) (b 42 (b 35 (b 31 (b 29 (l (L z0 (d z1 v21))) (b 30 (l (L z0 (a v14 v22))) (l (L z0 (d z1 v23))))) (b 33 (b 32 (l (L z0 (a (a v14 v20) v23))) (l (A (L z0 (d (a (g v9) v15) v21)) (L z0 (a (d (a (g (n 2)) v9) v15) v21))))) (b 34 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (l (A (L z0 (d (a (d (g (n 2)) v9) v15) v21)) (L z0 (a (d v9 v15) v21))))))) (b 38 (b 36 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v23)))) (b 37 (l (A (L z0 (d (g z1) v14)) (L z0 v14))) (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))))) (b 40 (b 39 (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v22)))) (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14))))) (b 41 (l (A (L z0 (d (d (a v3 v16) v7) v17)) (A (L z0 (g v17)) (A (L z0 (d (d (a (a c v6) v16) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v16) v7))))))) (l (A (L z0 (g v16)) (A (L z0 (g v15)) (L z0 (d (d v5 (m 2 v4)) z1))))))))) (b 49 (b 45 (b 43 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (b 44 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 47 (b 46 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (l (L z0 (a (a z1 (m 4 v12)) v18)))) (b 48 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d c z1)))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4)))))))) (b 52 (b 50 (l (A (L z0 (d z0 (d (m 5 v10) (m 1 v12)))) (L z0 (d (d (m 5 v10) (m 1 v12)) (n 4))))) (b 51 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (d (d (d (d (a v5 (m 2 v15)) v17) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v15)) v17) v7) v3) (m 2 v10)))))) (l (L z0 (d (a (m 4 (d (a (a (a v15 v3) v10) v4) v5)) (m 2 (a (a (d (d (a v5 (m 2 v15)) v3) v16) v7) z1))) v17))))) (b 54 (b 53 (l (A (L z0 (g v15)) (L z0 (g v9)))) (l (L z0 (a (a (d v13 v15) v9) v21)))) (b 55 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def e:=u 24 20 0xeb04217143e2154201ce02a0a843c07b46e171438001c36064c465ed40603cc18142c0a0b8c30014c4e82805a19a06017146a17141c6994000cd434
def f:=u 14 7 0xc24300a0507158c5ca180862
def h:=u 12 3 0xc0285485a
def i:=u 12 2 0x854868
def _p:IntSum67.Proof:=(s 32 (s 45 (s 48 (s 33 (u 25 22 0x3c140840e143e08ea1d589d0580a087800a426039a3705650e002e86c08ec4c3452040123118aaa80c01e410396e0c03b50280e1860020c4e3ba82d01cc1802b28d415941c) (s 36 (s 37 (s 21 (s 25 (u 20 22 0x60421743e3402a0441a120402243a0c43c0dc2c1b0321b0480242e0646e1144c05c46184061140a6605a060601246a2441c0e41eb4400) (u 18 19 0x204209081002a18100a43a130b09032091b80c2815130440821018240a88168646a310700c121107b4400)) (s 21 (s 25 (u 18 22 0x90f9302a0d06860404d0e8a04a19058243c0b0b050322c1201c2e091b89c4c4101a205a08180646a091b1f41c1707bc400) (u 16 18 0x402a1840543a484a2c160c2c103228480c6e2c4c4c060c0a885a08601c6a741c141ef400)) (s 25 (u 18 22 0x90f9302a5906860404d0e8a04a19058243c0b0b050322c1201c2e091b89c4c4101a205a54180646a091b0c41c1707bc400) (u 16 19 0x402a441a1840543a484a2c160c2c103228480c6e2c4c4c060c0a885a48601c6a341c141ef400)))) (s 21 (u 17 20 0xa1f1c0a84080904a0a1e051b8287044146a03190381861105a08300d1a828d8541c32090707a48004434) (s 21 (u 19 19 0xf09032100740230054481001e112204a0c8dc31051f203024180889d9816892350646c788383904a4a0016434) (u 17 17 0x54203015190689080884a0e370d051f80c0c180a276616850c04c6a0e362507218005c34)))) (s 25 (u 22 21 0x338420290f80541a1861000a43c01f0b00f0321ae12002c2e0831b806c364bb0181d41802702816c4e86e168208601871a810c6c30d07148c00) (u 19 18 0x5c21014202d080070b018191b8480f8dc070da3e0306c18058141513be42d068602d8d40f1b16a0e4bc00)))) (s 33 (u 22 24 0x8c810800c240590f8084200030081443a67f0581643c0291b81e4380090d80a44c2230207640600904087c180210280b43000d138a605a0031701e46a07907002434) (s 50 (s 21 e (s 21 (u 22 23 0x7a0420370903643e3f10800dc024680a83643c0a91b87e438029022224060a10602a40a06d0c2ca05a037171080600481907e46a6610703941e69f0009c434) (u 21 22 0x218484243e3c210043008bc0540a4162121e0511b8788701a40882203051028428615405a0862e1201802c0c83c46a1e20e01d0797d80022434))) (s 21 e (s 21 (u 19 21 0x1404203848910800e013002a0c8dc490e27203034100e8301102b302d01c5c480c00c19092350246c8483831079fe001e434) (s 49 (s 34 (s 40 (u 22 23 0x21c242310f8dc4202600a82fc162310f02646e799018720441810101fc181190c00244e2121428605a087170a40600071987246a0991b0e441c6890002e434) (s 40 f (s 40 (u 21 21 0x240420a2120dd080d80541b46e0da1c45d0186c08813c1810a05049138460a1cb05a0a22e0961900f8cc5146a0ea3621d0725680063434) (u 20 19 0xb0420f42007c020602a0946e0943801c3605c085d4061204405c180644e078509605a078641b46a2d41c5940021434)))) (s 52 (u 20 23 0x7c242043e304202bc022002a180402043c0846e2041468406104308805a07c5c318600b8620c06412466a80681846a0846c3041c55c0008434) (s 37 (u 26 21 0x3f04240029080e3c402527812801e46ef9910e00064360069020136406f82811001840a00511381f205a0fc117137c8600f42188a9a064149919bdb006801691a806e434) (s 40 (u 19 23 0x23090c21f2442030054610f0323722438028293901880220ac04188605c143302d08c5c500c02419012331246a0c8d809072120006434) (s 40 f (s 40 (u 17 21 0x443e2a10100a84080604a221e051b828703c146a030302848601050882d0619418cc346a0e361507178001434) (u 21 20 0x362100c9008b4054288403642505b1b8368700ac0c1e20a3a30181e89c21050bf42d012188310c808c6621e351b1071ed80052c34))))))) (u 19 22 0xe121043e308400700880150241620878111b8621c0e4086880c1102842184405a038b8121802c3106064188d4310718e0004434))))))) (s 21 (u 20 22 0x1043e064202002a020400e43a04c160646e104380744c084464e40601c180f40e0bc0a08430664588285a1246a0ac6c1441c0f4120441e) (s 21 (u 19 24 0x38480d0f82210034023a054241000e111143a0682c111b81a1c08c4c0388cd10180a0c0440e0386111162a02d0c46a0e8d8c9070520906c1e) (s 48 (u 19 24 0x58480d0f82a011d02a348343010016111143a0682c111b8462601c466880c05060220701c30888b15816908300c46a0e8d861070720906c1e) (s 47 (u 12 2 0xc5885e) (s 47 (u 22 24 0x30904743e08508004c020481003443a11d0f02346e15d0e00743606913007c1466501816c0a08f0c00bc4e70816800c5c914178024661a51a805c6c1ed0701d434) (s 47 (u 18 22 0xd090843e210803402200a860400b058246e11119a406070607c0a110c2245866168345c30178a060191a82c6c310702434) (s 50 (u 21 22 0x6d8484a43e1b6011d80a81882c3043c0c2371210e01a88d38406192050950c3308b12685a1b62e20c178980c01d064242351210701683c2e434) (s 40 (u 20 23 0x1ac242843e2802a054162843c0a46e1e4388240606c04044181443025050aa4586e05a1ac5c3c05e3806007064024661e46a0a46c1e41c0a434) (s 40 (u 18 22 0x1b090843e1b008802a05058246e190e0444669018940a110c0f05089161b85a1b170805e401803064191a8146c190702434) (s 40 (s 41 (u 12 3 0xc0285285a) (s 41 (u 20 23 0x15c242843e1ec022802a1e0402843c0a46e11414824061740a144300d05076052aa4588285a15c5c2f05e240600f0640b4661e46a3c41c0a434) (s 42 h (s 42 (u 12 2 0x852854) (s 37 (s 34 (s 33 (u 18 22 0xb01082c24200a8443a810582426091b8643809131a406050407c0425060c40a281422458701682c5c14190646a190706434) (u 18 23 0xc0420b090843e13008802a210f0246e090e1a40610110140a110c0705289161985a0b170c05e0c1941466191a8146c290702434)) (s 52 i (u 19 23 0x37090621f0bc0218054bc1284a0b0c43c068dde10e13a036f0442a814190c0902833458530b43717138301c064108cd981a04a3503434))) (u 18 23 0x2c24210f8802a30128843c091b8643869018140a110c048501c148405489161985a0b170785e0c1941466191a85c6c190702434)))))) (u 12 4 0xc02c0c85085e)))))))))))) (s 52 (s 45 (s 48 (s 37 (s 49 (s 25 (s 36 (s 21 (u 21 22 0x5e87c6402a2620d0901008c874064160c21e0670b06606439048012170311b8908702344c05e230d901846814cc05a060300911a83483d68400) (s 21 (u 18 22 0x90f9302a8906990404d0e8a04a19058243c0b0b050322c1201c2e091b9f438271310406881682060191a8246c1707bc400) (u 18 22 0x90f9302a8906860404d0e8a04a19058243c0b0b050322c1201c2e091b8c438271310406881695060191a8246c1707bc400))) (s 33 (u 14 5 0x20425058c10303a068) (u 21 20 0xe4211b90686908002c2c028190fa1200585c11c6e34a1c00f0d94f80c104180060503313a450b40f060014310d31a81b8d8abc00))) (s 36 (s 21 (u 19 24 0xc87c1108012011a02a1483430100821d07c2c1e06408120223702c2830870211301a2316406148140d0c2202d01466188d4070482a0f64400) (s 21 (u 21 23 0xb09016840194022c015129068f208002c2225a1d07412823858230320a02402d1b93487025c4c24a03011029760b40a46610a3501d1b02c83d24400) (u 16 19 0x402a741a1840543a484a2c160c2c103228480c6e34382c4c4c060c0a885a48601c6a141ef400))) (u 25 21 0x39641a19502003c90e801c82c07d42c01d61303e80c867409010e46e32a21c00d90d80f289898e406057e0800a506011a89d18205a0870300ca91a81b08d8cdc400))) (u 20 21 0x2843e0e41a1e0401743c0a46e3c4380243608c468240601c10014181740e1940a14430a605a190600f0621e46a15c129c4000a434)) (s 21 (u 17 20 0xa1f1c0a8a83430404825050f028dc6438220a35018c81c0c30882d0418068d4146c32090707a48004434) (s 21 (u 18 20 0xb090242015009002a7106960400b088e04a091b9c43811051a40609062205a191a8246c29048441e6d000a434) (u 17 17 0x542030153d0689080884a0e37250e06828fc06060c0513b30b428602635071b218005c34)))) (u 20 23 0x24242843e1e4200d4021e0402843c0a46e3c438024360c414054088240602c100840a14430a605a0245c1c06005c66220681e46a684000a434)) (s 42 h (s 42 (s 21 (u 20 22 0x1043e064202002a0e41a120400e43a0646e244380744c084464e40601c1010c0e0a40a0843003054664588405a1246a0c46c0f4120441e) (s 21 (u 19 24 0x38480d0f82210034023a054c9069482001c2222874111b9aa1c08c4c0388cd10180a0c0440e038600c152222c5405a188d41d1b0520906c1e) (s 48 (u 19 24 0x58480d0f82a011d02a648343010016111143a088dc610e0462601c466880c05060220701c30060a911162b02d21060188d41d1b0720906c1e) (s 50 (u 22 23 0x22c242e10f90642011b008c802a2401008443c0c11b9204380310501a4469c10186440a1710c33045889a16822c5c260180280640491989046a01107838434) (u 22 23 0x20c243010f906420253008c002a2401008c43c0c11b9204381710501a4469c10186440a1810c3304589d216820c5c260180480640e9199400682411a830434))))) i))) (u 12 4 0xc1a840c38868)))
end _IS222_11
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part19 {k l s a d o z i b yy R H T v w g e m π₀ xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases plusqrr with plusqrr|plusqrr
 ·exact tree68QaFlat_part18 vb65 I g9 f d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b1 x d1 h1 c2 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusadv12 plusaug0 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusqrr plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf π₀) (.branch 20 (.leaf xr) (.leaf yr))) (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))))))
    _IS222_11._t
    _IS222_11._p
    ⟨⟨⟨⟨⟨vb65,⟨I,g9⟩⟩,⟨⟨f,d6⟩,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨d3,a0⟩,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨⟨S,C⟩,⟨a9,c0⟩⟩⟩,⟨⟨K,⟨a4,b9⟩⟩,⟨⟨j,b1⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨c2,⟨W,a2⟩⟩,⟨⟨E,P⟩,⟨A,f5⟩⟩⟩,⟨⟨e5,⟨b2,rowX63⟩⟩,⟨⟨d2,old62⟩,⟨plusadv12,plusaug0⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug32⟩,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨pluscut2,⟨pluspolar62,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part20 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases d2 with d2|d2
 ·exact tree68QaFlat_part16 I f c5 h2 h0 f0 r a0 h M q u F S C J c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluspolar62 plusred plusv1 pluszs bad62
 ·exact tree68QaFlat_part19 vb65 I g9 f d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b1 x d1 h1 c2 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusadv12 plusaug0 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusqrr plusred plusv1 pluszs bad62
namespace _IS222_12
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 29 (b 14 (b 7 (b 3 (b 1 row68_104 (b 2 row68_7 row68_9)) (b 5 (b 4 row68_8 row68_4) (b 6 row68_115 row68_109))) (b 10 (b 8 row68_105 (b 9 row68_2 row68_3)) (b 12 (b 11 row68_33 row68_65) (b 13 row68_0 row68_35)))) (b 21 (b 17 (b 15 row68_1 (b 16 row68_281 row68_586)) (b 19 (b 18 row68_150 row68_190) (b 20 row68_224 row68_129))) (b 25 (b 23 (b 22 row68_130 row68_151) (b 24 row68_135 row68_179)) (b 27 (b 26 row68_152 row68_153) (b 28 row68_225 row68_282))))) (b 43 (b 36 (b 32 (b 30 row68_369 (b 31 row68_60 row68_223)) (b 34 (b 33 row68_160 row68_119) (b 35 row68_73 row68_733))) (b 39 (b 37 row68_496 (b 38 row68_45 row68_505)) (b 41 (b 40 row68_259 row68_506) (b 42 row68_576 row68_370)))) (b 50 (b 46 (b 44 row68_233 (b 45 row68_61 row68_267)) (b 48 (b 47 row68_12 row68_16) (b 49 row68_31 row68_342))) (b 54 (b 52 (b 51 row68_253 row68_83) (b 53 row68_204 row68_328)) (b 56 (b 55 row68_134 row68_332) (b 57 row68_5 row68_434))))))
def c:=u 20 25 0x1e04a05c20284460b4004604805c1e8c0388c430024400a4720243c014508240264434104140940a1442e6405aa645e6f060960661e46e084701f40e0a43a
def e:=u 20 23 0xc104a14446230488f41246038464300547202c240143c0f44c414020cc0c324341e4422f4140a40a224080a42e5345e300604b0660f46e0543a
def f:=u 18 22 0x91c8646e0819b00608917830520b1310048291182442400d8a4320d0b06c2a58098741a81060c414350481c0c070287408
def h:=u 14 11 0xc205000c1e30aa404313105291094084182064
def i:=u 14 6 0x30a8c2490110525108864
def j:=u 12 2 0x85685a
def _p:IntSum67.Proof:=(s 50 (u 12 2 0xc5e864) (s 48 (s 36 (s 37 (u 21 21 0x1db04a0ca19065118148381e048bb2090291c83287c0243c30203029130f08041444244e0a0710201985c02c54530300791b8aa8301443a) (u 24 21 0x33f04a03ac200a541c0754001ef04803ac1e3634400a5472059c2402143c1b1c506a94021b041406340806e454ab30601ef46e0214703de418143c0e25d43a)) (u 23 24 0xa08e43c11ba980300ff450460090501118ff22046043e0208781410e8a02190a042e02b8481f90803f20f05041c1d682838d048cfa070c840c0b3814101022082010fc400)) (s 45 (u 12 3 0xc0085a860) (s 51 (s 36 (s 43 (u 12 3 0xc00856860) (s 41 (s 50 (u 25 22 0x3c08e45a046e0f00337c801902808a8945052010a26168012130e88406043c37021d128b0a881b848045420022a0f2d010604b0828228412290e0707090201ac80408a400) (s 50 h i)) (s 19 (s 28 (s 37 e (s 45 (s 27 f (u 20 22 0x18446180262a04818038184301403603428064720d44c1a0525a40210c1404c080c42e1385a6645ea38601e0661246e1bc703c4180643a)) c)) (s 27 f (u 21 21 0xae026180240d1048278542e0382d01b05d0b0208e419c4c198292090085c8682c41421a0444117b680c010066182370c90606e8345043a))) (s 37 (s 28 e (s 52 (s 19 (u 18 19 0x2d04a200983048950482c28051c83c4c14149740209108e41421021145e4018010680d1b8e41809068543a) (u 18 23 0x14720d1b9406640181145e0c1484c4cec1288048151186442400e0b434170b01c284c0987c1a39052c4120f0303c0a290213402)) (u 14 12 0x504a4405140c4c51094143029408917086621a0c0e))) (s 43 (s 45 (s 53 (s 19 (s 39 (s 28 (s 27 (u 20 26 0xf420284461e4004e026400480f41e10c2a2803828430360360742c084720ac4c15052264021d4141a0562105a8845eb5060300661406a1846e1d470a64181741a) (u 19 26 0x3e10104461e80040098e02407c1e03854400e0821812036088e41f13078292e40202828210b9402b0305a888bda0180a0330a06a188dc4d1c1c20c0443a)) (u 12 6 0xc4684883884e856c18)) (s 27 (u 20 24 0x84721d4701846e1406a08066b50608845e2105a1a056150522804e0ac4c18048360361b42c10c2a760260f4200f41e2b41aa64181d414264021e400) (u 20 22 0x7c200f400600262404807c1e0e0363c04e0ac280c47211c4c23052c6402214142705acc45efc0600c0662446e2f470a84181e40e1841a))) (s 27 (u 20 25 0xf42028432284461e4004e0260c416400480f41e10c2a360360742c084720ac4c15052264021d4142105a8845eb5060560661406a1846e1d470804181741a) (u 19 25 0x4472268e0311b8503514066d00c111178182d280561e0a41f130e0241044608874480d882190842e03854400983e1007c1e708300505172010f400))) (u 15 12 0x1840500060f2444488050a0a28205288050158830206a)) j) (s 50 (u 19 19 0x1f1c8323816c6e0f0cdf21922030038560a8a80b1409c25168480a880070f0de1d2d4180e828150382a054dc02) (s 45 j (s 50 (u 15 10 0x20250c2028003079220145040acd170832140e) (s 28 c (s 54 (u 12 2 0x85a86c) (s 17 (u 15 14 0x30250c202800408860f2038888050b1228243460add171032206c) (s 19 (u 16 20 0xc720c701c6e0866306458608c5e305a1056384a18482c3a103814340c2c2026182244180c146c02) (u 13 8 0x836419a0b5038a1a30b204cc1a))))))))))))) (s 45 (s 41 (s 50 (u 21 23 0x290803c838144000f20b1681201483c4dc2a0f2390dd0916887c0643c01a0826c1484b8189b44208a040511500a0c1f20642d23701d1c07381c6e43a) (s 50 h i)) (s 27 (s 19 (u 18 23 0x2472151c0646e0819bb06089178605a0c1481c4c40120a446810f92036290c8442c1f0a98026210682416150509c0c270284404) (s 19 (u 19 23 0x111c85a380c46e880c111178682d0705207898b0121c21f1443a07850800980e1001c1e0883821069c20b0b4141a81c1d02a120103400) (s 50 (u 21 22 0xaa864554460e0134ed0594c090280360da395310f8088781444c140294d50088982816c2e0562a11816b2a0c1c30641b8331451b87e8e01d43a) (s 50 (u 20 25 0x542028432284460a4003a026b4416400480541e01c2a22036084728043e0fc4c1f05262402274140342e2b05a8845ebf06014064420661846e274700d41a) (u 19 25 0x2c2028864511182a00100268082c80120160f0403605850111ca021f04c4c120a4f90086a0a0340a1085c3c16a222f4c0601a0c85019862370d470))))) (s 19 (u 20 25 0x3c201e4321e4460740022026164163604803c1e20036084726c43e1044c20052684020e40c084140f42e0c05a8845ee1060080661846e284700141a0a43a) (s 50 (u 22 22 0x1d50c87544660d058fc0480b80d80c4280b51c9f843e0250f02344c11814a4f4021570503ac2e02b1505105aa98182eb0640b41988746e1a91c05743a) (s 19 (u 20 23 0x7c200f40060026a84168404807c1e0e0360ac280c472a843e11c4c23052c6402214142705acc45efc0600c0662446e2f4701e40e1841a3c43a) (s 50 (u 21 25 0x7c20182190c11181e800300265420b1501200f83c22036056140311c95087c1bc4c1b829319008428281842e1382d33117a700c01e0641e0330911b8868e00c43a) (u 20 25 0x7c2030432304460f40030026a84165404807c1e0e0360ac280c472a843e11c4c23052c6402214141842e2705acc45efc0601e0643c0662446e2f4700c43a))))))) (u 20 23 0xa47201c701e46e0a0666b860a645e6405a46048284468c43e0243c0a43a284321442e054200541e16c1415c121e40e0a40a06c08824020a400))) (s 50 (u 22 24 0x1f080a0432281118be41c01f0005c412231100284724610f80843c11914208402079030604140810205042e1111606f86001f18a980642d01987846e4610602843a) (s 50 (u 16 14 0x1c20241c1c00441284404450244c444244144408ec5c1c6260648066) (u 16 12 0xc200c00241264401424345024142458bc5c0c6230642066)))))))
end _IS222_12
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part21 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (d2:0≤ -4-k-2*o-2*R+2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
  _IS222_12._t
  _IS222_12._p
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨⟨d6,h2⟩,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨d3,a0⟩⟩,⟨⟨h,M⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨S,C⟩⟩,⟨⟨J,c0⟩,⟨K,b6⟩⟩⟩,⟨⟨⟨a4,b9⟩,⟨j,b0⟩⟩,⟨⟨D,f1⟩,⟨b1,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨⟨b4,g8⟩,⟨a2,E⟩⟩⟩,⟨⟨P,⟨A,e5⟩⟩,⟨⟨b2,d2⟩,⟨e7,old62⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug14,plusaug2⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug32⟩⟩⟩,⟨⟨⟨plusboost63,pluscut0⟩,⟨pluscut2,pluspolar62⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS222_13
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v16))) (l (L z0 v11)))) (b 4 (l (L z0 (d (d z1 v7) v11))) (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 9 (b 7 (l (L z0 v17)) (b 8 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (l (L z0 (d (a v0 (m 2 v7)) v17))))) (b 11 (b 10 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 12 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 20 (b 16 (b 14 (l (L z0 v9)) (b 15 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 18 (b 17 (l (L z0 (a (d (a z1 (m 4 v10)) v16) v18))) (l (L z0 (d (a (d (m 4 v7) v16) (m 4 v17)) v18)))) (b 19 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17)))))) (b 23 (b 21 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (b 22 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))))) (b 25 (b 24 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20))))) (b 26 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v15) v22))) (l (A (L z0 (d v19 v20)) (L z0 v19)))))))) (b 40 (b 33 (b 30 (b 28 (l (L z0 (a z1 v14))) (b 29 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v23))))) (b 31 (l (L z0 (a v14 v24))) (b 32 (l (L z0 v25)) (l (L z0 (a (d (a v14 v20) v22) v23)))))) (b 36 (b 34 (l (A (L z0 (d (a (g v9) v15) v23)) (L z0 (a (d (a (g (n 2)) v9) v15) v23)))) (b 35 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (l (A (L z0 (d (a (d (g (n 2)) v9) v15) v23)) (L z0 (a (d v9 v15) v23)))))) (b 38 (b 37 (l (L z0 (d (a v0 (m 2 v6)) (m 2 v25)))) (l (A (L z0 (d (g z1) v14)) (L z0 v14)))) (b 39 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (L z0 (d (a (a v0 (m 2 v5)) (m 2 v10)) (m 2 v24)))))))) (b 47 (b 43 (b 41 (l (A (L z0 (d (a (d (g (n 2)) v0) v19) v25)) (L z0 (a (d v0 v19) v25)))) (b 42 (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))) (l (A (L z0 (g v16)) (A (L z0 (g v15)) (L z0 (d (d v5 (m 2 v4)) z1))))))) (b 45 (b 44 (l (L z0 (a z1 v5))) (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1)))))) (b 46 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 50 (b 48 (l (L z0 (a (a z1 (m 4 v12)) v18))) (b 49 (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4))))) (l (A (L z0 (d z0 (d (m 5 v10) (m 1 v12)))) (L z0 (d (d (m 5 v10) (m 1 v12)) (n 4))))))) (b 52 (b 51 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (d (d (d (d (a v5 (m 2 v15)) v17) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v15)) v17) v7) v3) (m 2 v10)))))) (l (L z0 (a (a (d v13 v15) v9) v23)))) (b 53 (l (L z0 (d z1 v6))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def c:=u 22 24 0xab088f04323c11009641e0ab0083c43c0f11aa9443a0310e01e44e01904b0c4040a1038f004608902878430f9116af085c0ab17904060208190b44660391a0b441a
def e:=u 12 3 0xc0285885c
def _p:IntSum67.Proof:=(s 46 (s 33 (s 34 (u 21 21 0x1310440a2190511000a83c0f04202a1e3b50500a8d41443a00a1c00b1387481007c4820a0203d0f8aa82c1340a0521814c1701e8cc3241a) (s 20 (s 26 (s 48 (u 22 22 0xd91a8a24660d81839205c0b314828c4e2c4111060421911005143c0090e0970341910c819c2e12f0b0b00288310683341810f0583440a3790136a400) (u 21 21 0x4a84434a191a51007883c5284203e1603c0d02d8d45a43a0261c41b0104f82c03c0a16a185d61704b0c043c66076343fd069cd80007c36)) (u 18 19 0x246a1919a205c15138204418108a43c240d04c2c400a00c2609078441c310680c10090284408210134400)) (s 26 (s 20 (u 23 24 0x908d41191a06c2334c405c0608a41831383c02211f04208e8803050f00121c04703408e86408f0b07c014001c220038401210799b20d01e41600c82096901001a01497400) (u 21 22 0x248d40a4681b2334c8170038a40944e218221ec1088a8801243c0301a1150c83f8600342c24014169079ec834094180c60b021029b0808e2400)) (s 48 (s 37 (s 20 (s 38 (u 16 18 0x40281842543c484c2c140c2c1034284a0c6a2c4e4c040c0a885c08601c66741a141cf400) (u 19 19 0xf088320f0740230050481081e102204c0c8d431049f20202416088a59817092330646878834390424a0016436)) (u 20 21 0x28432284401b41e28028460423743c0541405c2c0b0342d04a0a46a1bc4e6c4040140a14430aa05c170601e466094688c41adb400)) (u 19 18 0x3e3503c682d8cc1a183e42e05452370942e110b42101c3806068070b00a0f2d41a0d82c0b02a3e024bc00)) (u 19 21 0x158443c86479100aa0f16842038580c0d03e351e43a038716f0105e0b02c0a1e861f21706c3016c66078d12d06a5e0007c36))))) (s 34 (u 22 24 0x291a81e46600b178a605c01513819448c80110460420a11003243e0290f08c43a0090e0284320510c002c2230305a4fc140650380f40c0e902876c0820901002c02) (s 26 (u 20 25 0x1b04401c2228432284400a41e034026d4184604201c200743c04c2c090340a46a8c43a0243803c4e6a4040ec160fc3001c52a605c1e466084680641079400) (u 22 22 0xd4110734321cd1002841e58d060eb0421190f00f42c0780d02846a7590e80843808d139ae40407b0580440a0e70c007c52a60170784660711a228400)))) (s 48 (s 20 (s 44 e (s 26 (s 44 (u 18 24 0x91a8646608183f05c891688058071381c481d100343e0d0f0d43a480d07432170b8942c6c0a09c1c35068741619038640c15028a406) (u 18 23 0x246a191982060cc172245a501601c4e0f12074401d0f8343c350e8e0341d0c83c2e1d0b170281f070d41a2d058c414250282406)) (u 19 22 0x22350c466080c1c0172222d0a44e06890190f8a21e0c43a26068270b1001402c261083831068420c02414038200503852050e404))) (s 44 e (s 20 (s 26 (u 20 24 0x846a084681846608060b305c8845a1444e2843c1843a0e0340742e0742c4e02805c2205c201741c6641a22418084160c414154100140e4c4040b402) (u 20 23 0xa46a094681e4660a060e105caa45a1944e3243c1e43a0b03405c2c5002808422084201441c6e41a14418054141dc1002c0e0140a6c40410402)) (s 26 (u 20 24 0x846a084681846656060b305c8845a1444e2843c1843a0e0340742e0742c4e02805c2205c201741c1841a70418084160c414154100140e4c4040b402) (s 33 (u 21 23 0x2f0882e8048c0284120c0f0108178406443c03a0a02f0b02e0681446a00a1c0c9139ac80802c0ea922d6e0171400c03c46609a341e1068578202841c) (u 21 23 0x511a8268d03c466500306e0172a48b43244e1e0211910f0f0874014380b81a02f0b1180500bc2205e100a1071f48300741415e0800b039ac80817402)))))) (s 20 (s 26 (u 21 25 0xa46a0f2330501800f8bd2785c5522d031120648801843e2821d1800d0648641742e182161f80a00f8442b41c2820d0b1058628281fc0e00e060890287c80c07c02) (u 22 25 0x2846a1e11984806001f17ba385caa11685044e0a1100a043c2810e89c0340a10c8144301390b11802801f0885241e0f1070a041a0510501e40e0a10284c40834101007c02)) (s 44 e (s 20 (u 18 17 0x246a19198a06050172245a190e8a436400a0c41e11071641a110585414070381c0c09029a404) (s 42 (u 12 3 0xc0285485c) (s 26 (s 35 (u 19 21 0x11432228805907880140343c14828030b0081a0446a0389cc9010e8230841608814210c0222b4445a5c0b80818062333a41a) (s 50 (s 34 (u 21 25 0x122044056110790c83c8800ac020c0143890500685806034032350e10e84289042404040231090f89c82c4840a062181991688d0b80ac5e06030038190248cc2841a) (s 33 (s 42 (u 23 24 0x1c00881c3088a521914a4400e18042d00a12c0210a542c2940681691a804a1c10e4040bc82c0950281e2291a4054bd08b503a1703862f0b406012c0c8439198162344b041a) (u 19 24 0x3808807088a219144402c83c0700880141804204858100d022350843a5880811058421808054888b4b61700e2f08060040c83119822343841a)) (u 19 23 0x191a8323412466160c830180562f4c85ccc8b41714838222504226881290e8e01a134320985c390b0c0140ac2236830030584a070ac02))) c)) (s 50 (u 23 25 0x7846a2d08cc398190ec0300acc5ed410b9fe116832227190440190878be10e89e01a1904321908602790b1180140acc2239c83c0a10717c20d03c4140f0814131021d02020acc02) (s 35 (u 19 21 0x546a1e8cc08181e02e5545a098ac0b1391823144400a878040d0a2190a43001858500a0da0f4641a1282c2f0502a053f404) c)))))))))
end _IS222_13
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part22 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases d2 with d2|d2
 ·exact tree68QaFlat_part21 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 g8 a2 E P A e5 b2 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusred plusv1 pluszs bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf π₀)))) (.branch 22 (.branch 20 (.leaf xr) (.branch 21 (.leaf yr) (.leaf uu))) (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))))))
    _IS222_13._t
    _IS222_13._p
    ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨d3,a0⟩,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨⟨S,C⟩,⟨a9,c0⟩⟩⟩,⟨⟨K,⟨b6,a4⟩⟩,⟨⟨b9,j⟩,⟨D,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨W,⟨g8,E⟩⟩⟩,⟨⟨P,⟨A,f5⟩⟩,⟨⟨e5,b2⟩,⟨rowX63,d2⟩⟩⟩⟩,⟨⟨⟨e7,⟨old62,plusaug0⟩⟩,⟨⟨plusaug14,plusaug2⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug32,⟨pluscut0,pluscut2⟩⟩,⟨⟨pluspolar62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part23 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases E with E|E
 ·exact tree68QaFlat_part20 vb65 I g9 f c5 d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 f1 b1 a6 x d1 h1 c2 b4 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusadv12 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusqrr plusred plusv1 pluszs bad62
 ·exact tree68QaFlat_part22 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 c2 b4 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusred plusv1 pluszs bad62
set_option maxHeartbeats 14000000 in
private theorem tree68QaFlat_part24 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w<0) : False:=by
 rcases C with C|C
 ·exact tree68QaFlat_part12 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 h1 c2 b4 W g8 a2 E P A e5 b2 rowX63 d2 e7 old62 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusqrr plusred plusv1 pluszs bad62
 ·exact tree68QaFlat_part23 vb65 I g9 f c5 d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 h1 c2 b4 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusadv12 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 pluspolar62 plusqrr plusred plusv1 pluszs bad62
namespace _IS222_14
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 17 (b 8 (b 4 (b 2 (b 1 (l (L z0 (a (g v7) v16))) (l (L z0 (d (d z1 v7) v11)))) (b 3 (l (L z0 v3)) (l (L z0 v6)))) (b 6 (b 5 (l (L z0 v17)) (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17)))) (b 7 (l (L z0 (d (a v0 (m 2 v7)) v17))) (l (L z0 (a (m (-2) v4) v5)))))) (b 12 (b 10 (b 9 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15))) (b 11 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))) (b 14 (b 13 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17))))) (b 15 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (b 16 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19))))))))) (b 26 (b 21 (b 19 (b 18 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (l (A (L z0 (d v19 v20)) (L z0 v19)))) (b 20 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v23))))) (b 23 (b 22 (l (L z0 (d z1 v25))) (l (A (L z0 (d (a (g v9) v15) v23)) (L z0 (a (d (a (g (n 2)) v9) v15) v23))))) (b 24 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (b 25 (l (L z0 (a (d (d (g (n 4)) v0) (m 2 v6)) (m 2 v25)))) (l (A (L z0 (d (a (d (g (n 2)) v0) v19) v25)) (L z0 (a (d v0 v19) v25)))))))) (b 30 (b 28 (b 27 (l (L z0 (a (a (d (a (d (d (m 4 v0) (m 3 v1)) v3) (m 13 v7)) (m 2 v10)) (m 4 v11)) (m 2 v14)))) (l (L z0 (a z1 v5)))) (b 29 (l (A (L z0 (g v16)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v15 z1))))) (l (L z0 (d z1 v7))))) (b 32 (b 31 (l (L z0 (d z1 v8))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 4)))))) (b 33 (l (A (L z0 (g v15)) (L z0 (g v9)))) (b 34 (l (L z0 (a (a (d v13 v15) v9) v23))) (l (T (a (a (a (a (d (a (d (a (d (a (a (d (d (d (m 6 v0) (m 2 v1)) (m 4 v2)) (m 1 v3)) (m 1 v4)) (m 3 v5)) (m 1 v6)) (m 30 v7)) (m 17 v8)) (m 6 v9)) (m 3 v10)) (m 13 v11)) (m 1 v12)) (m 3 v13)) (m 5 v14)) z0))))))))
def _p:IntSum67.Proof:=(s 28 (u 13 7 0x50028554066183022070c0c) (s 25 (u 14 9 0xc2030724025018c3040c8c0850e940c) (s 18 (s 28 (s 15 (u 15 13 0x1436686190a9012142228408078a0b240c1814b0232034402) (s 15 (u 15 16 0x403c904aa150c20404850892014406486040c8a080c08207090506061416) (s 31 (u 15 16 0x403d104aa150c20404850892014406486040c8a080c08207080f86061416) (s 22 (u 19 22 0x1222064420807c890f0561d028380a868850c030164242a2c0482d0885a100801e1c830310500e0807c0a0f81101018260226402) (u 20 22 0xf418054120f02c9b42a1bc20370241bc22054441e4285f402974060142600c0e04c044dc301440a144080cc340cc3a5343c0a03e0f442))))) (u 15 12 0xa854508060d20242845100aa032c30286c80e0a1d1c0c)) (u 13 5 0x1c2a4125019860832))))
end _IS222_14
set_option maxHeartbeats 140000000 in
private theorem tree68QaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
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
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (b2:0≤ -1-w∨0≤ w)
 (rowX63:0≤ -d∨0≤ -1+d)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut2:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z):
 0≤6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w:=by
 by_contra! bad62
 rcases e5 with e5|e5
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 18 (.branch 17 (.leaf e) (.leaf m)) (.branch 19 (.leaf π₀) (.leaf xr)))) (.branch 23 (.branch 21 (.leaf yr) (.branch 22 (.leaf uu) (.leaf zz))) (.branch 25 (.branch 24 (.leaf rA) (.leaf rB)) (.branch 26 (.leaf rC) (.leaf rD))))))
    _IS222_14._t
    _IS222_14._p
    ⟨⟨⟨⟨⟨I,c5⟩,⟨d6,c6⟩⟩,⟨⟨h0,f0⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨h,M⟩,⟨q,u⟩⟩,⟨⟨F,a9⟩,⟨c0,⟨K,a4⟩⟩⟩⟩⟩,⟨⟨⟨⟨b9,b1⟩,⟨d1,c2⟩⟩,⟨⟨a2,P⟩,⟨A,⟨e5,e7⟩⟩⟩⟩,⟨⟨⟨old62,plusaug14⟩,⟨plusaug2,plusaug26⟩⟩,⟨⟨plusaug29,pluscut0⟩,⟨plusred,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68QaFlat_part24 vb65 I g9 f c5 d6 h2 c6 h0 f0 r d3 a0 h M q u F S C J a9 c0 K b6 a4 b9 j b0 D f1 b1 a6 x d1 h1 c2 b4 W g8 a2 E P A f5 e5 b2 rowX63 d2 e7 old62 plusadv12 plusaug0 plusaug14 plusaug2 plusaug26 plusaug29 plusaug30 plusaug32 plusboost63 pluscut0 pluscut2 plusone62 pluspolar62 plusqrr plusred plusv1 pluszs bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68QaFlat (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0):
 0≤6*k-2*l-4*s-1*a+1*d+3*o-1*(a%2)+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w:=by
 have old62:=row_c r pr
 simp only[grade] at old62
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
 refine tree68QaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - nb;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r40;omega
 ·clear * - r20 r8;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

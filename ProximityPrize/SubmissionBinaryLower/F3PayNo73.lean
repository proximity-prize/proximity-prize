import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
section ProofsF3PayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
namespace _IS329_0
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 12 (b 6 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 v1)) (l (L z0 (d (d z1 v0) v2))))) (b 4 (l (L z0 (d z1 v5))) (b 5 (l (L z0 v4)) (l (L z0 (a v3 v0)))))) (b 9 (b 7 (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1))) (b 8 (l (L z0 v8)) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))))) (b 10 (l (L z0 (a v12 v18))) (b 11 (l (L z0 (d z1 v18))) (l (L z0 (d (n 8) v17))))))) (b 18 (b 15 (b 13 (l (B (L v7 z0) (L z0 v7))) (b 14 (l (L z0 (d (a v4 v0) v6))) (l (A (L z0 v6) (L z0 (a v3 v6)))))) (b 16 (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))) (b 17 (l (A (L z0 (g v2)) (A (L z0 v6) (L z0 (d (a v3 v6) z1))))) (l (A (L z0 (a (d (a v12 v3) v4) v6)) (L z0 (d (a (d v12 v3) v4) v6))))))) (b 21 (b 19 (l (L z0 (a (a (a (a (d (d (d (a v12 v10) v9) v8) (m 2 v7)) v6) v4) v5) z1))) (b 20 (l (L z0 (d (g z1) (a (a (d (d (d (a (a (d (m 92000 v0) (m 108053 v2)) (m 30000 v3)) (m 59300 v4)) (m 29300 v5)) (m 3400 v6)) (m 55225 v7)) (m 30000 v12)) (m 2000 (d v7 v17)))))) (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0)))))) (b 22 (l (A (L z0 (d z0 v17)) (L z0 (d v17 (n 8))))) (b 23 (l (A (L z0 (d (g (n 16)) (d v7 v17))) (L z0 (d (d v7 v17) z0)))) (l (A (L z0 (d z0 (d v4 v5))) (L z0 (d (d v4 v5) (n 2))))))))))
def c:=u 12 3 0xc19c1682c
def e:=u 12 3 0xc1882a82c
def _p:IntSum73.Proof:=(s 20 (u 12 3 0xc06c08828) (s 15 (s 17 (s 21 (u 28 9 0x3e802a7274400393a02867f4c18d30a81e413c41a33f44083a980220000c26) (s 22 c (u 12 3 0xc1882c82a))) (s 14 (s 21 (u 28 9 0x3e802a3e80400753040a393a02867f4c18d30a81e33f401c3a980220000c26) (s 22 c e)) (s 21 (u 28 9 0x3e802a7274400413c40a393a02867f4c18d30a81e33f401c3a980220000c26) (s 22 c e)))) (s 16 (u 27 14 0x1f420b696440012208486311008c62206424a406aba9831bfea0804882073188414e7a403cc6210484882080000c26) (s 16 (s 17 (u 30 12 0x2ee105acb8bc00104f1008413c40c2aeb901937ddc185d0bf0102d50022209e105188c601e209e10480001c26) (u 29 12 0x7d020b15683001a615804d30ac0c727420367f49061776a045742f8201755a0a44e4c0785d568240002426)) (s 23 (u 12 3 0x82ec0681e) (u 30 12 0x2ee105acb8bc00104f1008413c40c2aeb80b937ddc185d0bf0102d500202bf21050afc801e2bf210480001c26))))))
end _IS329_0
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo730 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:g ≤ 0∧0 ≤ g)
 (q27:0 ≤ r+i-w)
 (q28:0 ≤ w∨0 ≤ k+w)
 (q29:0 ≤ -v∨0 ≤ r-2)
 (q31:0 ≤ -v∨0 ≤ w∨0 ≤ k+w-1)
 (q32:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q33:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q34:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra35:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra36:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra37:0 ≤ (-16)-(g-remG)∨0 ≤ (g-remG)-(0))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  _IS329_0._t
  _IS329_0._p
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,extra35⟩⟩,⟨extra36,⟨extra37,extra38⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_1
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 7 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 v1)) (l (L z0 (d (d z1 v0) v2))))) (b 5 (b 4 (l (L z0 (d z1 v5))) (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1)))) (b 6 (l (L z0 v8)) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10)))))) (b 11 (b 9 (b 8 (l (L z0 (a v12 v18))) (l (L z0 (d z1 v18)))) (b 10 (l (L z0 (d (n 8) v17))) (l (L z0 (d v7 (n 8)))))) (b 13 (b 12 (l (L z0 (d v4 v7))) (l (A (L z0 (d (a v6 v4) (m 2 v7))) (L z0 (d (a v4 v0) (m 2 v7)))))) (b 14 (l (L z0 (a (a (a (a (d (d (d (a v12 v10) v9) v8) (m 2 v7)) v6) v4) v5) z1))) (l (L z0 (d (g z1) (a (a (d (d (d (a (a (d (m 92000 v0) (m 108053 v2)) (m 30000 v3)) (m 59300 v4)) (m 29300 v5)) (m 3400 v6)) (m 55225 v7)) (m 30000 v12)) (m 2000 (d v7 v17))))))))))
def _p:IntSum73.Proof:=(s 12 (u 28 12 0x3e84121d4c402393a4061d4c4085ddac043a9840e3a984105d2a4162285c1416a80180000c1cb9a6c00) (u 28 14 0x3e841218c4402424a40618c44086ffac04318840e318841073d2018091040a91cfc14091040c0000c1c091041a658cc00))
end _IS329_1
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo731 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q29:0 ≤ r-g)
 (q30:0 ≤ w+r-2*g∨0 ≤ r+i-2*g)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  _IS329_1._t
  _IS329_1._p
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_2
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 20 (b 10 (b 5 (b 2 (b 1 (l (L z0 v0)) (l (L z0 (d v0 v1)))) (b 3 (l (L z0 v1)) (b 4 (l (L z0 v2)) (l (L z0 (d (d z1 v0) v2)))))) (b 7 (b 6 (l (L z0 (d z1 v5))) (l (L z0 v4))) (b 8 (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1))) (b 9 (l (L z0 v8)) (l (L z0 v9)))))) (b 15 (b 12 (b 11 (l (L z0 (a v13 v0))) (l (L z0 (a v14 v0)))) (b 13 (l (L z0 v15)) (b 14 (l (L z0 v16)) (l (L z0 (d z1 v16)))))) (b 17 (b 16 (l (B (L v4 (a v14 (m 2 v15))) (L (a v14 (m 2 v15)) v4))) (l (B (L (a v8 v13) (a (m 2 v14) v16)) (L (a (m 2 v14) v16) (a v8 v13))))) (b 18 (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))) (b 19 (l (L z0 (d (n 8) v17))) (l (L z0 (d v7 (n 8))))))))) (b 30 (b 25 (b 22 (b 21 (l (B (L v9 z0) (L z0 v9))) (l (B (L v3 (d v4 v6)) (L (d v4 v6) v3)))) (b 23 (l (B (L v10 z0) (L z0 v10))) (b 24 (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))) (l (L z0 (a (a (a (a (d (d (d (a v12 v10) v9) v8) (m 2 v7)) v6) v4) v5) z1)))))) (b 27 (b 26 (l (L z0 (d (g z1) (a (a (d (d (d (a (a (d (m 92000 v0) (m 108053 v2)) (m 30000 v3)) (m 59300 v4)) (m 29300 v5)) (m 3400 v6)) (m 55225 v7)) (m 30000 v12)) (m 2000 (d v7 v17)))))) (l (A (L z0 (d z0 (d v4 v5))) (L z0 (d (d v4 v5) (n 2)))))) (b 28 (l (A (L z0 (d (g (n 2)) (d v13 v6))) (L z0 (d (d v13 v6) z0)))) (b 29 (l (A (L z0 (d z0 v15)) (L z0 (d v15 z1)))) (l (A (L z0 (d (g (n 4)) (d v13 v6))) (L z0 (d (d v13 v6) (g (n 2)))))))))) (b 35 (b 32 (b 31 (l (A (L z0 (d z0 v13)) (L z0 (d v13 z1)))) (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0))))) (b 33 (l (A (L z0 (d z0 v14)) (L z0 (d v14 z1)))) (b 34 (l (A (L z0 (d z0 (d v13 v6))) (L z0 (d (d v13 v6) (n 2))))) (l (A (L z0 (d z0 v6)) (L z0 (d v6 z1))))))) (b 37 (b 36 (l (A (L z0 (d z0 v0)) (L z0 (d v0 z1)))) (l (A (L z0 (d z0 (d (m 2 v3) v6))) (L z0 (d (d (m 2 v3) v6) z1))))) (b 38 (l (A (L z0 (d (g z1) (d v3 v6))) (L z0 (d (d v3 v6) z0)))) (b 39 (l (A (L z0 (d z0 v2)) (L z0 (d v2 z1)))) (l (A (L z0 (d (n 2) (d v4 v5))) (L z0 (d (d v4 v5) (n 4)))))))))))
def _p:IntSum73.Proof:=(s 26 (s 27 (s 28 (u 30 17 0xbb84242bf2108408344082d9b1038afc8036afc800e0afc841a56dd9028afc842257e410796cd842a538b903027b2c26000070c8afc84301a313018b66c404) (s 29 (u 31 17 0x408bc1c280108282045d07ce452e070ff7c83a49fc782083d61088e452e02048c8c0804650848408b80e1c8a5a1507717c260000986483d610c02045e104126240a) (u 31 15 0xfa10903dea01d27e62c1f0f7a883861aeb0585b362080d30ac08415210693f3140e0069de1300000c32075308601ef510801d4c21127e62c0a))) (s 30 (s 31 (u 12 3 0xc0ac0c83e) (s 23 (u 28 12 0x3e84243a9841073d203ed30a82e0000c32b3b04023a984227bd40360d3bc263a984307bd403cb3b0404) (u 12 3 0x83482ec0a))) (s 32 (s 28 (s 33 (s 31 (u 12 3 0xc0c83ec0a) (u 30 17 0xbb84242de6108cb3b040e29e50108afc841056dd80f8b3b040459d801000001c3229e500f1676041e59d810b1676041209ecb098afc84301568301acec0038)) (s 23 (u 29 16 0x1f42120ea610a4f7a8838b66c41069854172cec105b56b00800000c323dea2101cf49028f7a80840d3bc261d4c2158ea610c0e7a48183a9842c) (u 13 4 0x81c210183c82e))) (u 14 8 0x3070c10507d034308083c80e140a)) (s 33 (u 29 17 0xbb84245e88211ad9b10395f90834afc80420000e192d9b101022c40695f90040b66c2165b361048106881027b2c2657e4210abf210c0d18980d6cd840a) (s 34 (s 23 (u 28 15 0x3e84240000c327bd40443a98410d30a82e73d204073d241fb3b04003a9842c0d3bc263a9842b3a98430e7a44183a9842973d240a) (u 12 3 0x82e834c0a)) (s 35 (u 14 10 0x3011423303942940d2406611142c611940a) (u 29 17 0x3e842400006191ef510716cd88203a984297bd420fa0f580d0f7a884186ba84669856040ea610b0f7a80840d3bc261d4c2158ea610c3dea0830f7a840a))))))) (s 36 (u 30 13 0x2ee04249e47f03abf20410afc8108889cf84840387002791fc04f7a810a89eca426000190cabf2043063ce00d3dea040a) (s 37 (u 29 13 0xfa0424c79c0253a981041d4c0844d30ac042ad0600370d6121a61581c34ee42600012193a9810c39e90855cf4840a) (s 38 (u 28 12 0x3e8424d30a84c3a984103a984223dea42ab3b04003dea04a0d3bc260000c323a9843035e80343dea40a) (s 39 (s 34 (u 29 12 0x1f42120ea610b0f7a80883a9841039e901a34c2b0230d758000000c32069de130ea610c075308563a98412) (u 14 10 0x301142c413941230394235029844702384c)) (u 29 13 0xbb842457e42082bf2108b5a6f80889cfc083dea2073dea1029ef5085427b2c260000e192bf210c0c79c09d3163c02))))))
end _IS329_2
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo732 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q29:k ≤ r-w∧r-w ≤ k)
 (q33:u ≤ 0∧0 ≤ u)
 (q34:0 ≤ -v∨0 ≤ r-2)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra39:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra40:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra41:0 ≤ (-4)-(m-w)∨0 ≤ (m-w)-(-2))
 (extra42:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra43:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra44:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra45:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra46:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra47:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra48:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra49:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra50:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra51:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  _IS329_2._t
  _IS329_2._p
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,extra38⟩,⟨extra39,⟨extra40,extra41⟩⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,extra51⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_3
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def c:=d (a v12 v10) v7
@[reducible] def e:=d (m 2 v3) v6
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 31 (b 15 (b 7 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 (d v0 v1))) (l (L z0 v1)))) (b 5 (b 4 (l (L z0 v2)) (l (L z0 (d (d z1 v0) v2)))) (b 6 (l (L z0 v5)) (l (L z0 (d z1 v5)))))) (b 11 (b 9 (b 8 (l (L z0 (d (a (d e (m 4 v2)) (m 3 v0)) v1))) (l (L z0 v8))) (b 10 (l (L z0 v9)) (l (L z0 v15)))) (b 13 (b 12 (l (L z0 v16)) (l (L z0 (d z1 v16)))) (b 14 (l (B (L v4 (a v14 (m 2 v15))) (L (a v14 (m 2 v15)) v4))) (l (B (L (a v8 v13) (a (m 2 v14) v16)) (L (a (m 2 v14) v16) (a v8 v13)))))))) (b 23 (b 19 (b 17 (b 16 (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))) (l (L z0 (a v12 v18)))) (b 18 (l (L z0 (d z1 v18))) (l (L z0 v17)))) (b 21 (b 20 (l (L z0 (d (n 8) v17))) (l (A (L z0 (d (n 7) v7)) (A (L z0 (d v7 (n 9))) (A (L z0 (d (n 5) v4)) (A (L z0 (d v4 (n 7))) (A (L z0 (d (n 9) v6)) (A (L z0 (d v6 (n 11))) (A (L z0 (d (n 4) v3)) (A (L z0 (d v3 (n 6))) (A (L z0 (d v0 z1)) (A (L z0 (d (g v0) z1)) (A (L z0 (d v8 z1)) (A (L z0 (d (g v8) z1)) (A (L z0 (d v5 z1)) (A (L z0 (d (g v5) z1)) (L z0 (d v13 (n 3))))))))))))))))))) (b 22 (l (L z0 (d v7 (n 8)))) (l (B (L v9 z0) (L z0 v9)))))) (b 27 (b 25 (b 24 (l (A (L z0 (g v2)) (L z0 (d v5 z1)))) (l (B (L v6 (d (a (m 2 v7) v8) v4)) (L (d (a (m 2 v7) v8) v4) v6)))) (b 26 (l (L z0 (d (d (a (m 2 v4) v0) (m 4 v2)) v6))) (l (L z0 (d (a (a (d (a (m 4 v7) (m 4 v4)) (m 2 v5)) (m 5 v0)) (n 2)) (m 5 v6)))))) (b 29 (b 28 (l (A (L z0 (g v2)) (L z0 (d v8 z1)))) (l (L z0 (d (g z1) (a (a (d (d (d (a (a (d (m 92000 v0) (m 108053 v2)) (m 30000 v3)) (m 59300 v4)) (m 29300 v5)) (m 3400 v6)) (m 55225 v7)) (m 30000 v12)) (m 2000 (d v7 v17))))))) (b 30 (l (A (L z0 (d z0 (d v7 v17))) (L z0 (d (d v7 v17) (n 16))))) (l (A (L z0 (d z0 (d v4 v3))) (L z0 (d (d v4 v3) z1))))))))) (b 46 (b 38 (b 34 (b 32 (l (A (L z0 (d (g z1) v12)) (L z0 (d v12 z0)))) (b 33 (l (A (L z0 (d z0 v2)) (L z0 (d v2 z1)))) (l (A (L z0 (d z1 v14)) (L z0 (d v14 (n 2))))))) (b 36 (b 35 (l (A (L z0 (d (n 8) (d v10 v18))) (L z0 (d (d v10 v18) (n 10))))) (l (A (L z0 (d (g (n 6)) (d v13 v6))) (L z0 (d (d v13 v6) (g (n 4))))))) (b 37 (l (A (L z0 (d z1 v15)) (L z0 (d v15 (n 2))))) (l (A (L z0 (d (g (n 2)) (d v13 v6))) (L z0 (d (d v13 v6) z0))))))) (b 42 (b 40 (b 39 (l (A (L z0 (d z0 v15)) (L z0 (d v15 z1)))) (l (A (L z0 (d z0 v8)) (L z0 (d v8 z1))))) (b 41 (l (A (L z0 (d (n 4) (d v4 v5))) (L z0 (d (d v4 v5) (n 6))))) (l (A (L z0 (d z0 e)) (L z0 (d e z1)))))) (b 44 (b 43 (l (A (L z0 (d z0 v0)) (L z0 (d v0 z1)))) (l (A (L z0 (d z0 v5)) (L z0 (d v5 z1))))) (b 45 (l (A (L z0 (d (g z1) (d v4 v3))) (L z0 (d (d v4 v3) z0)))) (l (A (L z0 (d (g z1) e)) (L z0 (d e z0)))))))) (b 54 (b 50 (b 48 (b 47 (l (A (L z0 (d (g (n 2)) c)) (L z0 (d c (g z1))))) (l (A (L z0 (d (g z1) c)) (L z0 (d c z0))))) (b 49 (l (A (L z0 (d z0 c)) (L z0 (d c z1)))) (l (A (L z0 (d z1 (d v4 v3))) (L z0 (d (d v4 v3) (n 2))))))) (b 52 (b 51 (l (A (L z0 (d z1 c)) (L z0 (d c (n 2))))) (l (A (L z0 (d (g (n 2)) (d v4 v7))) (L z0 (d (d v4 v7) (g z1)))))) (b 53 (l (A (L z0 (d (n 10) (d v4 v5))) (L z0 (d (d v4 v5) (n 12))))) (l (A (L z0 (d z0 v17)) (L z0 (d v17 (n 8)))))))) (b 58 (b 56 (b 55 (l (A (L z0 (d (n 30) (d v10 v18))) (L z0 (d (d v10 v18) (n 32))))) (l (A (L z0 (d (n 16) (d v7 v17))) (L z0 (d (d v7 v17) (n 32)))))) (b 57 (l (A (L z0 (d (n 8) (d v4 v5))) (L z0 (d (d v4 v5) (n 10))))) (l (A (L z0 (d (n 14) (d v4 v5))) (L z0 (d (d v4 v5) (n 16))))))) (b 60 (b 59 (l (A (L z0 (d (n 9) c)) (L z0 (d c (n 10))))) (l (A (L z0 (d (n 32) (d v7 v17))) (L z0 (d (d v7 v17) (n 48)))))) (b 61 (l (A (L z0 (d (n 24) (d v4 v5))) (L z0 (d (d v4 v5) (n 26))))) (l (A (L z0 (d (n 5) c)) (L z0 (d c (n 6)))))))))))
def f:=u 28 13 0x1b4bc2651ef408573540ec463062509142c15f903e176383adbb8c06393a40c509141e5735404509105e0000c38
def h:=u 32 14 0x1467bc0411393434843c941e16c7a40c49a4903eacd9403a7274003c00008438205aec32843c9420b0c14426843c942c843c90441467bc0e
def i:=u 27 15 0xfa10997f7202254405e5fdc81d3a390412a220fa54441226a58117f710887f1e150000c38bfb88413a390c5c9d2063738854
def j:=u 28 13 0x1b4bc2651ef408573540e509142c15f903e176383adbb8c06c463062393a40c509141e5735404509105e0000c38
def k:=u 12 5 0xc2286083ec2a844
def _p:IntSum73.Proof:=(s 29 (s 30 (s 45 (u 29 12 0x1f42132cec10c86b6c820393a40c1d4c2111dd5816bf76b80c0377c2a000061c0ea610806b6c863294403c) (s 40 (u 29 12 0x1f42132cec10c994b08203a984201d4c211000030e3f76b80d2cbbc2a0ea602d6f79814194b0863f72040c) (s 23 (u 28 11 0x1544340000c38d30a82e6d4483aad0c4003a98422a91a050728840a712cc263a9803c3a98420) (s 27 (u 28 11 0x1544340000c38d30a8363a984206d4483aad0c4003a98422a91a050728802e712cc263a9803c) (s 32 (u 28 11 0x1544340000c38a91a0503a984206d4483aad0c400d30a8403a98422728802e712cc263a9803c) (s 34 (u 29 15 0xfa10996a1c088d30ac085a8720fad4390487274818efa6422573501b3d37f0ab0d758083a984205735218bbe980f30d758040000c38) (u 27 13 0x1a94347530088e3bd0c9d4c2106e9883a0001870d7a0140858c207274404e50184cea6107b93a2013a9842c))))))) (s 31 (s 46 (s 27 (u 27 15 0xfa10997f7202254405c5fdc81d3a390412a220fa54441226a506d7f710887f1e150000c38bfb88413a390c5c9d20623e6400) (u 27 15 0xfa10997f7202254405c5fdc81d3a380d92a220fa54441226a58117f710887f1e150000c38bfb88413a390c5c9d2063738c00)) (s 20 (u 12 2 0x828c2a) (s 20 (u 12 3 0xc2683a828) (s 20 (s 34 (u 14 12 0x50890443039c10507fc06d0a94123011c317022828) (u 33 13 0x811d40c1467b8143613c10b1b09e00888f11003e806f801d07eed70d083e698640000a4386c27821023c4400f1b09e083d05c10426)) (s 20 (s 27 (u 29 14 0x104f08442d5041e209e2074591709ae85f06c413c4048546c1d623180a2aeb8800abae40c0000e1c209e10805aa08582d5005c) (u 28 13 0x2edd03ad30ac04d30ac0e55a0c00e4e840cbbb503c5b18828b87a8363e7d4260002438ea60420b87ac31ea60422)) (s 20 (s 27 (u 29 12 0x1f42130ea610787530858ae6a410698541b0e4e9031df4c050b3b040097bbe15000030e15cd48623a9805c) (u 29 12 0x1f42132b9a80d87274818d30ac081d4c2163be980a0753083d2f77c2a000061c2b9a90c475300b986bac00)) (s 20 (s 40 (s 34 (u 14 11 0x140c4141044303941ff018c0450494227021828) (u 33 13 0x30e1440c1467b8283613c10b083e698648f11003e806f801d07eed70d1b09e008905c104260000521c3613c1081b09e083c8f11003c)) (u 27 12 0x3e8868e291039d4c21136b003cdf890743e17019c522020000c387530840d5481439d66133bc4028)) (s 20 (s 42 (u 30 14 0xfa1098efa64043be99038ae6a4100ea601721b420540ea610b2eb8dc060ea610792f77c2a000030e0ae6a4310e4e9031df4c028) (s 47 (u 30 15 0x1f404266985501116cd85e6985503a87c2c1045b3707d16cdc12182720a2eb8dc222e44f0a80004438bae3708287c2c3172741030ab41054) (s 49 (s 34 (u 13 9 0xc2260fa11182142a8313049862828) (u 33 13 0x811d40c6c27802223c4400fa01be00741fbb5c346c27820f41704109883e698646641903c6c2782103613c10b0519ee0500000a438)) f))) (s 20 (s 27 (u 28 11 0x154434ad0c400712cc266e8203c369240c6d4483aa91a0283a984220000c383a98420d30a836) (u 29 13 0x2edd03a69856072e1ea0da2d9b078d30ac04753021116c620a07cfa84c000243875302102e1eb0c5c9d081855a0c00)) (s 20 (s 47 (u 27 15 0xfa10997f7202254405e5fdc81d3a390412a220fa54441226a58117f710887f1e150000c38bfb88413a390c5c9d2063738828) (s 49 (s 34 (u 29 14 0x7d084cb50e41f77d30223be990895cd4820d30ac081c9d20661aea0a16a1c8252f77c2a77d3031000030e15cd48623a9805e) h) f)) (s 20 (u 12 2 0xc00828) (s 20 (s 48 (u 29 15 0x3e81099a6158085b18860698560744e4c0a0b63183e5b18c12304e41e515e308858778540002438a2bc61044e4d0c5c9d081855a0c00) (s 42 (u 28 13 0x1b4bc265735404573540e51ef05415f903e176383a89c9c06509141e393a40c0000c38509142c5091060c46303c) (s 50 (u 27 15 0xfa10997f720225440645fdc81d3a380a12a220fa54441226a58117f710887f1e150000c38bfb88413a390c5c9d2063738854) (u 31 12 0x2c84b84d0879307a10f26161a61543249a4907c513960e844e4e1a0b63d40c00008870934920f210f24321467b854)))) (s 20 (u 12 2 0x828c10) (s 20 (s 42 (s 51 (s 40 (u 15 7 0x30d142a2c106854f031618c850) (u 12 5 0xc2683a850866828)) (s 27 (u 29 14 0x177084c2d5042cc4630332aeb9030827880882784220000e1c5d0be0d8fc718542d5041e413c2100b540172aeb8800413c40e) (u 28 13 0xfa0426b87ac315b18866e4e840cbbb503c0002438d30ac0eb87a8362c3bc2ad30ac04ea60420ea6042255a0c00))) (s 47 i (s 49 (s 34 (u 29 14 0x7d084cb50e41f77d30223be990895cd4820d30ac081c9d20661aea1516a1c8252f77c2a77d3031000030e15cd48623a9805e) h) f))) (s 20 (u 12 2 0xc0a828) (s 43 (s 45 (s 42 (u 14 5 0x18543010c0e901885a) (s 48 (u 29 15 0x3e81099a615808951006069856074e8e10412a2083e951041209a942d5fdc10887f1c8540002438bfb82104e8e10c5c9d00ac55a0854) (s 40 (u 32 12 0x4e20426493e042c493e041e0000a438bff240568f110410b7e0705041f34c326681042a1fbb5c348f110431493e0060) (u 32 11 0x31e5c34493e042c493e041e452d003a4a0f04260858c40a41f34c320000a4388f11005449a49050493e0060)))) (u 28 13 0x15e05ab3b0404b3b040ea122410ba5403cafc842255a0c060a66c2a0001c38afc8420a122431abae0560bb8426)) (s 42 (s 51 (s 40 (u 15 7 0x30d142a342a7818b0c56084850) (u 12 5 0xc2683a850866856)) (s 27 (u 29 14 0x177084c0001c38209e2072aeb903082788088278422c46303355d71000fc718542d5041e413c2100b5401705aa0859742f836) (u 28 13 0xfa04260002438d30ac0ee4e840cbbb503c5b1886655a0c00b87a8362c3bc2ad30ac04ea60420ea60422b87ac31))) (s 47 i (s 33 (s 49 (s 34 (u 29 14 0x7d084cb50e41f77d30222d4390495cd4820d30ac081c9d20661aea1525eef854efa6062000061c2b9a90c5df4c8443a9805e) (u 33 17 0x811d40c20f9a61940479d078519ee860b7e0703ea93ef01d1467b81083f76b86828cf741c1467b8140000290e16fc0e079011e742c808f3a1055d7f909a023ce08828cf7418)) j) (s 49 (s 36 (s 35 (s 50 (u 15 16 0x38444118e0f986418645074e091416580d012120d0c0818546188e101431) (u 29 16 0x80841d11f8011875300c841eb43223f020e872750d08fc082c51edc068fc002423f0106800018701d4c40809fc6130ea610788fc08623a9842c)) (s 48 (u 29 14 0x7d084cb50e41f5a87030000030e1a615810393a40cc35d42a0ff470a9df4c0c4efa64205735218ab9a90416a1c824efa6422) (s 38 (s 37 (s 50 (u 31 19 0xfa1098a7c6025150ea41f2a1d40c88b2910229f18026150ea41218b82808072750d0a7c620e98b8242253e308341cf170a862e0a0718b8242029f1886253e3105a384ee0300000c38) (u 29 16 0x80841d11f8012875300c81d4c4088fc0026072750d08fc083a41eb43247e020d0ea6107827f184c3a9842c23f021891f81058a3db80c0000c38)) (s 34 k (u 33 19 0xf351d03220f94078d5d41044205aea0e0156830d083e6981c8c96103e8c62b01d40b5d1051aba8283c40b5d04a40b5d20d902d750c1aba82858d5d41420205aea0c4769d90980001487041f34c04))) (s 34 k (u 33 19 0xf351d03205ae809840b5d0466aea0822107cd3039192c207d18c5603a6aea0a160156830d0816ba838d5d4141e883e501e102d750c102d74836d5d41420205aea0c4769d90980001487041f34c04))))) (u 29 13 0x1544341b492061b5120eb002d0a8a91a0426985604548d012075308443a980621d4c2101c4b309952348360000c38)) j)))))))))))))))))))) (u 26 12 0x2bd0cbbab404eead03b5b6410f2f80f3a9803e7977018377c2a00030e35b6431e4e90303e8426))) (s 30 (s 43 (s 31 (s 52 (u 33 12 0x249f02112befc00e883e69865093040566c2782080000290e03f76b868aadd0424249f02103613c10c4927c0079011e7068) (s 23 (s 53 (u 27 13 0x2edd4060fa00d4ea930cbe79e0067f4c107530808ea6103b406c2b0a66868ea608419fd30c7a982110001438) (s 54 (u 28 14 0x393a056f4df83aefa6422b50e06cae6a410b50e41f3a98420b3b0400f0f786ad30a82e0000c38ae6a431efa603cb50e412) (s 41 (s 55 (u 31 13 0xa2fd434a3b3b80d2f84107a5f080361575c0526447e864000130e05e8802b2aeb803e97c208418ce321bb2b5a6134be1042c) (u 29 13 0x151c260000e1c538430194244820abae0564a512020299a1b95f908445d2a43257e4210284890c4797c0a494a240e)) (u 31 14 0xfa02131c9d00561bff30a46ffcd0880a66a0f014cd06c2138b864000110e1389f01719fd24103a98084067f490c649dd600014cd42c)))) (u 12 2 0x82e856))) (u 26 12 0x1c309837783a7531011d4c40ed6d9043a9803e7c390c9e5dc06f2f9000000c38d6d90c793a056)) (s 56 (u 33 12 0x249f02112befc00e883e698641fbb5c346c278208124f81082023ce0e0aadd04240000521c3613c10c4927c00790930440c) (s 27 (s 41 (s 55 (s 53 (u 33 11 0x124f81089b09e00a441f34c32249f02104037c01ba0b8200d587ce9070bfde602b07eed70d3f3b800780000a438) (s 57 (u 33 12 0x249f02113613c104083e69864493e04206c278218aab7401a95f7e0075011e70720fddae1a0000290e212608818493e003c) (u 33 11 0x124f81089b09e00a500df006e82e08213124f8108083e698641fbb5c34bfde602b0000290e3f3b8007987ce9072))) (s 31 (s 58 (u 14 11 0x1c22504086e61d08527081c1f50c4c24a0f1c12) (s 39 (s 42 (s 59 (s 53 (u 16 12 0x106a2854303e3074107618522c322430341e204ea406342c) (s 60 (u 33 12 0x249f02113613c10c400014870493e0420808f383c2ab7401a8927c0078d84f041057df803707eed70d083e698650930440c) (u 33 11 0x124f8108b0f9d20f105c10426249f02103613c014883e69865f9dc003c806f803b0000290e03f76b8697fbcc056))) (u 32 13 0x1356426bd7694100988a076739d740c14e10c34a122042029c2d0527a53d40e7a53d40416c36c32a122042200016438bd769431)) (u 27 12 0xe184ce4e9031d4c01e3a984206b6c8620dde1b9e2d21935b6410eeac0a8797701800061c3a98422)) (u 32 13 0x1356426bd7694310988a06ea12204207a53d40429c2d05216c36c32bd76904e14e10c347a53d40e00016438a1220422739d740c))) (u 32 11 0x8ca426829a34100455606e41f34c32829a34310811d40c1fbb5c34493e003e55b4d052f4a7a03c0000a438))) (s 44 (s 55 (s 53 (u 28 11 0x1544343a98422ad0c400712c86ad30a8366d4486e3a98420a91a07072880563a980580000c38) (s 57 (u 33 12 0x249f02112befc00ea12608818d84f041020f9a6192ab7401a8927c0841011e70720fddae1a0000290e1b09e0862493e0058) (u 28 11 0x1544343a984220000c38712cc26d30a8366d4486e3a98420ad0c40072880563a98058a91a072))) (u 28 12 0x70c26037786e141e4344f1a4005df2410d30a8363a9842010fe40c3a984225df24313a980580000c38)) (s 53 (u 28 12 0x7086a3a98422b3b040035b6410d30a836393a40c3a98420037783a3e1c05835b64313c5a0520000c38) (s 57 (u 33 12 0x249f02113d06c01a800014870fcee0410b77db8395dc351030927c08401fbb5c347c7e801d107cd30c9f9dc0862249f0052) (s 55 (u 28 11 0x1544346d4486ead0c400712cc2672880563a9803c3a984203a98422d30a836a91a0720000c38) (u 28 12 0x70c263a98422b3b040035b64103c5a052393a40c3a98420037786ed30a83635b64313e1c0580000c38)))))) (s 41 (u 32 12 0x8ca4260455603a493e0422829a303641f34c32493e04200811d40c55b4d0521fbb5c34829a3431f4a7a03c0000a438) (s 32 (u 28 12 0x70c26037783a7fee4004a6a036d30a8403a984203a98422248640c0a5a4344a6a4311d4c0520000c38) (u 26 13 0x70c260dde0e9d4c40ef2f90035b60367531013a98420ea6108b93a40c7c390cb5b64317976100000c38)))))) (s 53 (u 26 13 0x7086a0dde0ebbab404eead03b5b6410f2f80f1e5dc0602bd0c8000c38ea610835b6431e4e9033a98422) (s 49 (s 61 (u 29 15 0x182720f0587707400024382d8c43d1568300227268205b18c1f6985607393a103039370d45b18c12a2bc61144e4d0c5a6158094578c20) (s 42 (u 27 15 0xc0c7089c9d20603e84267fa381c299b07a7b8c1e3031c20587780cbb1d041763a188a66c2c0001870ff470105e242a0a6687a) (s 57 (u 33 12 0x249f02112befc00e8000148710930440c6c278208124f810803f76b868aadd006a20f9a6193613c10c4927c00c5011e7072) (u 28 12 0x2edd4067530420753cc3200014380a668727530422f223854680dc0c67f4c1067f4c31753006207d0426)))) (u 26 13 0x70c260dde0ebb53c04ed4f03b665410f03c189a43c06015f0d0000c38ea61083665431e22d033a98422)))))
end _IS329_3
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo733 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ remG)
 (q24:0 ≤ 8-remG)
 (q25:0 ≤ 7-g∨0 ≤ g-9∨0 ≤ 5-r∨0 ≤ r-7∨0 ≤ 9-w∨0 ≤ w-11∨0 ≤ 4-k∨0 ≤ k-6∨0 ≤ i-1∨0 ≤ -i-1∨0 ≤ a-1∨0 ≤ -a-1∨0 ≤ e-1∨0 ≤ -e-1∨0 ≤ m-3)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q30:0 ≤ 2*r+i-4*v-w)
 (q31:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 ≤ -v∨0 ≤ a-1)
 (q35:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra36:0 ≤ (0)-(g-remG)∨0 ≤ (g-remG)-(16))
 (extra37:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra39:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra40:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra44:0 ≤ (1)-(t)∨0 ≤ (t)-(2))
 (extra45:0 ≤ (8)-(u-remU)∨0 ≤ (u-remU)-(10))
 (extra49:0 ≤ (-6)-(m-w)∨0 ≤ (m-w)-(-4))
 (extra50:0 ≤ (1)-(xx0)∨0 ≤ (xx0)-(2))
 (extra51:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra52:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra54:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra55:0 ≤ (4)-(r-e)∨0 ≤ (r-e)-(6))
 (extra56:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra57:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra59:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra60:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra63:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra65:0 ≤ (-2)-(D+u-g)∨0 ≤ (D+u-g)-(-1))
 (extra66:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra67:0 ≤ (0)-(D+u-g)∨0 ≤ (D+u-g)-(1))
 (extra68:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra70:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra72:0 ≤ (-2)-(r-g)∨0 ≤ (r-g)-(-1))
 (extra73:0 ≤ (10)-(r-e)∨0 ≤ (r-e)-(12))
 (extra74:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra75:0 ≤ (30)-(u-remU)∨0 ≤ (u-remU)-(32))
 (extra76:0 ≤ (16)-(g-remG)∨0 ≤ (g-remG)-(32))
 (extra77:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra78:0 ≤ (14)-(r-e)∨0 ≤ (r-e)-(16))
 (extra79:0 ≤ (9)-(D+u-g)∨0 ≤ (D+u-g)-(10))
 (extra80:0 ≤ (32)-(g-remG)∨0 ≤ (g-remG)-(48))
 (extra81:0 ≤ (24)-(r-e)∨0 ≤ (r-e)-(26))
 (extra82:0 ≤ (5)-(D+u-g)∨0 ≤ (D+u-g)-(6)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  _IS329_3._t
  _IS329_3._p
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨extra36,extra37⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra39,⟨extra40,extra44⟩⟩,⟨⟨extra45,extra49⟩,⟨extra50,extra51⟩⟩⟩,⟨⟨⟨extra52,extra54⟩,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra59⟩,⟨extra60,extra63⟩⟩⟩⟩,⟨⟨⟨⟨extra65,extra66⟩,⟨extra67,extra68⟩⟩,⟨⟨extra70,extra72⟩,⟨extra73,extra74⟩⟩⟩,⟨⟨⟨extra75,extra76⟩,⟨extra77,extra78⟩⟩,⟨⟨extra79,extra80⟩,⟨extra81,extra82⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem F3PayNo73 {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1≤D+u) :
 0≤92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeF3PayNo730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - zero; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine treeF3PayNo731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
 ·refine treeF3PayNo732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine treeF3PayNo733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - gd; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73
section ProofsF3PayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
namespace _IS329_4
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 12 (b 6 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 v1)) (l (L z0 (d (d z1 v0) v2))))) (b 4 (l (L z0 (d z1 v5))) (b 5 (l (L z0 v4)) (l (L z0 (a v3 v0)))))) (b 9 (b 7 (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1))) (b 8 (l (L z0 (a v13 v0))) (l (L z0 (a v12 v18))))) (b 10 (l (L z0 (d z1 v18))) (b 11 (l (L z0 (d (n 8) v17))) (l (B (L v7 z0) (L z0 v7))))))) (b 18 (b 15 (b 13 (l (L z0 (d (a v4 v0) v6))) (b 14 (l (A (L z0 v6) (L z0 (a v3 v6)))) (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))))) (b 16 (l (A (L z0 (g v2)) (L z0 (g v6)))) (b 17 (l (A (L z0 (a (d (a v12 v3) v4) v6)) (L z0 (d (a (d v12 v3) v4) v6)))) (l (L z0 (d z1 v20)))))) (b 21 (b 19 (l (L z0 (a (d v19 v13) v20))) (b 20 (l (L z0 (d (g z1) (a (a (a (d (d (d (a (a (d (m 159500 v0) (m 154033 v2)) (m 45750 v3)) (m 77950 v4)) (m 32200 v5)) (m 31350 v6)) (m 45750 v7)) (m 45750 v12)) (m 4250 (d v7 v17))) (m 3600 v19))))) (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0)))))) (b 23 (b 22 (l (A (L z0 (d z0 v17)) (L z0 (d v17 (n 8))))) (l (A (L z0 (d (g (n 2)) (d (d v13 v6) v20))) (L z0 (d (d (d v13 v6) v20) z0))))) (b 24 (l (A (L z0 (d (g (n 16)) (d v7 v17))) (L z0 (d (d v7 v17) z0)))) (l (A (L z0 (d z0 (d v4 v5))) (L z0 (d (d v4 v5) (n 2))))))))))
def c:=u 29 12 0x1194207070800b046508443ee4028042681514439058000184c070842430d42004b362070b2b6040b2b640a
def e:=u 12 3 0xc17c1482e
def f:=u 12 3 0xc1682a82e
def _p:IntSum73.Proof:=(s 20 (u 12 3 0xc06c08828) (s 16 (s 14 (s 21 (s 22 (u 29 12 0x384212021340a84650844232840e1f7201414439058000184c1c2002c30d42004b362070b2b6040b2b6418) (u 29 11 0x1c200b0109a05423284081f7201414439058000184c070842453fc2004b362070b2b60408f8e418)) (s 23 e f)) (s 15 (u 28 15 0x70840e084d414070842287b181c3ee44062cadc0c510e4160000c26108dc1899e8400595b4120708424595b4107a2281e2cadc02) (u 30 12 0x1c21038084d41401c21088f19a01c0fb91018510e4160000309807084249755b000969601e1656c0812cd8c04))) (s 14 (s 21 (s 13 (s 22 c (u 29 11 0x1c200b046500343ee4028042681514439058000184c070842442682004b362070b2b6040b2b640a)) (s 22 c (u 29 11 0x1c200b046500343ee4028042681514439058000184c070842453fc2004b362070b2b60408f8e40a))) (s 23 e f)) (s 24 (u 12 3 0x83081cc06) (u 28 15 0x70840e084d41407084224e5201c3ee4030323240c510e4160000c260708424fdf8c004e524126410c044e524100b090203232402)))))
end _IS329_4
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon730 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q12:0 ≤ m+i)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:g ≤ 0∧0 ≤ g)
 (q27:0 ≤ r+i-w)
 (q28:0 ≤ w∨0 ≤ k+w)
 (q29:0 ≤ -v∨0 ≤ r-2)
 (q30:0 ≤ -v∨0 ≤ -w)
 (q32:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q34:0 ≤ 1-oddM)
 (q35:0 ≤ H-m+oddM)
 (q37:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra38:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra39:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra40:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra41:0 ≤ (-16)-(g-remG)∨0 ≤ (g-remG)-(0))
 (extra42:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2)):False:=by
 exact IntSum73.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 7 (.branch 6 (.leaf e) (.leaf w)) (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf z))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf n)) (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t)))) (.branch 18 (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG))) (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf oddM))))))
  _IS329_4._t
  _IS329_4._p
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q12,q20⟩⟩,⟨q22,⟨q24,q26⟩⟩⟩⟩,⟨⟨⟨q27,⟨q28,q29⟩⟩,⟨q30,⟨q32,q34⟩⟩⟩,⟨⟨q35,⟨q37,extra38⟩⟩,⟨⟨extra39,extra40⟩,⟨extra41,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_5
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 10 (b 5 (b 2 (b 1 (l (L z0 v0)) (l (L z0 v1))) (b 3 (l (L z0 (d (d z1 v0) v2))) (b 4 (l (L z0 (d z1 v5))) (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1)))))) (b 7 (b 6 (l (L z0 v9)) (l (L z0 (a v13 v0)))) (b 8 (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))) (b 9 (l (L z0 (a v12 v18))) (l (L z0 (d z1 v18))))))) (b 15 (b 12 (b 11 (l (L z0 (d (n 8) v17))) (l (L z0 (d v7 (n 8))))) (b 13 (l (L z0 (d v4 v7))) (b 14 (l (A (L z0 (d (a v4 v0) v6)) (L z0 (d (d (a v6 v4) (m 2 v7)) v8)))) (l (L z0 (d (a (m 2 v4) v0) v6)))))) (b 18 (b 16 (l (L z0 (d z1 v20))) (b 17 (l (L z0 (a (d v19 v13) v20))) (l (A (L z0 (g v10)) (A (L z0 (d (a v4 v0) (m 2 v7))) (A (L z0 (a (d (d v19 v13) v10) z1)) (A (L z0 (a (a (a (d (d (m 2 v19) (m 2 v13)) (m 2 v7)) v4) v0) (n 2))) (L z0 (a (a (d v19 (m 2 v4)) v5) v8))))))))) (b 19 (l (L z0 (d (g z1) (a (a (a (d (d (d (a (a (d (m 159500 v0) (m 154033 v2)) (m 45750 v3)) (m 77950 v4)) (m 32200 v5)) (m 31350 v6)) (m 45750 v7)) (m 45750 v12)) (m 4250 (d v7 v17))) (m 3600 v19))))) (b 20 (l (A (L z0 (d (g (n 2)) (d v4 v3))) (L z0 (d (d v4 v3) (g z1))))) (l (A (L z0 (d (n 6) (d v4 v5))) (L z0 (d (d v4 v5) (n 8))))))))))
def _p:IntSum73.Proof:=(s 17 (u 28 17 0x70840c084d414070841e6410c040b090223ee44060000c240b0940a32324020b0940f07084203c28416595b412595b4108d364183232408fdf8c00) (s 17 (u 28 15 0x70840c084d414070841e7a22c043ee44060000c24108dc1c2cadc0207084209d3a416595b412595b41077240222cadc089ce6c00) (s 17 (u 29 16 0x300e0e02135050d82580807080221f72203000030900e108183031c02038420781c21028684c82c595b4122cada08214d1060606381105fac00) (s 17 (s 19 (s 20 (u 12 4 0x828c06c16c18) (u 30 13 0x154a4061656c0992cd8c040a6680a00000c2401c210303d3b41c00e10088084d4141656d048595b410128190621c97c00)) (u 28 14 0x211b026084d41437ecc043ee44060000c24070840c3d3b4020384022299a416595b412595b41073a04183d3b408ad35c00)) (s 13 (u 29 15 0x1c21078109a82807084203d116020fb910180001848070840c1656e01042360686d4782c595b4122cada0821ec7060595b811140ac00) (u 29 14 0x2f2b838084d4143d11602117b10180001848070801a1656e0101c200885a3c82c595b4122cada081c071060595b811140ac00))))))
end _IS329_5
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon731 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q29:0 ≤ r-g)
 (q32:0 ≤ r+i-w∨0 ≤ w+r-2*g-a)
 (q34:0 ≤ 2*r+i-w)
 (q36:0 ≤ 1-oddM)
 (q37:0 ≤ H-m+oddM)
 (q38:0 ≤ -u∨0 ≤ r+i-2*g∨0 ≤ H-m-u+1∨0 ≤ 2*H-2*m-2*g+r+i+2∨0 ≤ H-2*r+e+a)
 (q39:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra42:0 ≤ (6)-(r-e)∨0 ≤ (r-e)-(8)):False:=by
 exact IntSum73.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 7 (.branch 6 (.leaf e) (.leaf w)) (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf z))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf n)) (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t)))) (.branch 18 (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG))) (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf oddM))))))
  _IS329_5._t
  _IS329_5._p
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q11,q12⟩,⟨q19,⟨q20,q22⟩⟩⟩⟩,⟨⟨⟨q24,q26⟩,⟨q29,⟨q32,q34⟩⟩⟩,⟨⟨q36,⟨q37,q38⟩⟩,⟨q39,⟨extra40,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_6
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 13 (b 6 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 v1)) (l (L z0 (d (d z1 v0) v2))))) (b 4 (l (L z0 (d z1 v5))) (b 5 (l (L z0 v4)) (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1)))))) (b 9 (b 7 (l (L z0 v9)) (b 8 (l (L z0 (a v13 v0))) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))))) (b 11 (b 10 (l (L z0 (d (n 8) v17))) (l (L z0 (d v7 (n 8))))) (b 12 (l (B (L v9 z0) (L z0 v9))) (l (A (L z0 (g v2)) (L z0 (d v5 z1)))))))) (b 20 (b 16 (b 14 (l (B (L v3 (d v4 v6)) (L (d v4 v6) v3))) (b 15 (l (L z0 (d (a (a v4 v0) v12) v7))) (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))))) (b 18 (b 17 (l (L z0 (d z1 v20))) (l (L z0 (a (d v19 v13) v20)))) (b 19 (l (L z0 (d (g z1) (a (a (a (d (d (d (a (a (d (m 159500 v0) (m 154033 v2)) (m 45750 v3)) (m 77950 v4)) (m 32200 v5)) (m 31350 v6)) (m 45750 v7)) (m 45750 v12)) (m 4250 (d v7 v17))) (m 3600 v19))))) (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0))))))) (b 23 (b 21 (l (A (L z0 (d (g (n 2)) (d (d v13 v6) v20))) (L z0 (d (d (d v13 v6) v20) z0)))) (b 22 (l (A (L z0 (d (g z1) (d (m 2 v3) v6))) (L z0 (d (d (m 2 v3) v6) z0)))) (l (A (L z0 (d (g z1) (d (a v12 v10) v7))) (L z0 (d (d (a v12 v10) v7) z0)))))) (b 25 (b 24 (l (A (L z0 (d z0 (d v4 v5))) (L z0 (d (d v4 v5) (n 2))))) (l (A (L z0 (d (g z1) (d v3 v6))) (L z0 (d (d v3 v6) z0))))) (b 26 (l (A (L z0 (d z0 v19)) (L z0 (d v19 z1)))) (l (A (L z0 (d z0 v6)) (L z0 (d v6 z1)))))))))
def _p:IntSum73.Proof:=(s 15 (s 19 (u 12 3 0x826c08c06) (s 20 (s 21 (u 29 14 0x2a3081c18e74120a8c210102340a9ae46814211b41a4dc88130000709031ce82829fd81e6b91a010846d0182a308450c1141c) (u 29 14 0x2a3084418e74127f38e105847e07912b5814bcac41a2d820150000709031ce828e95982844ad6012f2b1019fce381d0c1141c)) (s 22 (s 24 (u 31 13 0x1bbb40482c0e8050581d0292dc641306270422229d78340001d0903a1b20a07436412229d780c189c00a11a144184e2fa41c) (u 29 14 0x109a824119402c08ca208cb3620788f8e060070842208ca20600003090109a828232841b1f7201301c200a1992e8006aef41c)) (u 27 15 0x196505865920d6d7081e5fb4814fb90098384211084d41200018481965040426a0a065902c5fb48041c200a2a7b200530241c)))) (s 23 (u 12 3 0x82e81ec06) (s 20 (u 30 14 0x1194108853024128d0a30829a91c0a6de55069562f4040001509053024147b7620a29a91c022f54c0b9b7954068d0a303b7d8e41c) (s 12 (u 27 13 0x6594065fb4815b5c2060384211084d41200018481965068426a0a2fda402711605c1c200a274ea00595b41c) (s 25 (u 30 12 0x21350492cd8c0425a59088595b01800003090084d4141656d06c8f8e032260fc0b8969602882c0f000595b41c) (s 26 (u 30 11 0x84d4124b363010969603400003090084d4141656d06e0b03c00260fc0b8595b01801c200c8595b41c) (u 30 12 0x37770103a1b4126922901a0b03c0a0000f0903a1b41480bc20d1a48a41a04ec80ba0b03c020c4e00ca717d41c)))))))
end _IS329_6
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon732 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:k ≤ r-w∧r-w ≤ k)
 (q30:0 ≤ r+i+D-g)
 (q34:0 ≤ -v∨0 ≤ r-2)
 (q36:0 ≤ 1-oddM)
 (q37:0 ≤ H-m+oddM)
 (q39:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra41:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra42:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra43:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra45:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra46:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra47:0 ≤ (0)-(H)∨0 ≤ (H)-(1))
 (extra51:0 ≤ (0)-(w)∨0 ≤ (w)-(1)):False:=by
 exact IntSum73.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 7 (.branch 6 (.leaf e) (.leaf w)) (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf z))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf n)) (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t)))) (.branch 18 (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG))) (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf oddM))))))
  _IS329_6._t
  _IS329_6._p
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q9⟩⟩⟩,⟨⟨q11,⟨q12,q19⟩⟩,⟨⟨q24,q26⟩,⟨q27,q28⟩⟩⟩⟩,⟨⟨⟨q29,⟨q30,q34⟩⟩,⟨⟨q36,q37⟩,⟨q39,extra40⟩⟩⟩,⟨⟨extra41,⟨extra42,extra43⟩⟩,⟨⟨extra45,extra46⟩,⟨extra47,extra51⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS329_7
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def c:=d (a v12 v10) v7
@[reducible] def e:=d (m 2 v3) v6
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 46 (b 23 (b 11 (b 5 (b 2 (b 1 (l (L z0 v0)) (l (L z0 (d v0 v1)))) (b 3 (l (L z0 v1)) (b 4 (l (L z0 v2)) (l (L z0 (d (d z1 v0) v2)))))) (b 8 (b 6 (l (L z0 v5)) (b 7 (l (L z0 (d z1 v5))) (l (L z0 (d (a (d e (m 4 v2)) (m 3 v0)) v1))))) (b 9 (l (L z0 v8)) (b 10 (l (L z0 v9)) (l (L z0 (a v13 v0))))))) (b 17 (b 14 (b 12 (l (L z0 (a v14 v0))) (b 13 (l (L z0 v16)) (l (L z0 (d z1 v16))))) (b 15 (l (B (L v4 (a v14 (m 2 v15))) (L (a v14 (m 2 v15)) v4))) (b 16 (l (B (L (a v8 v13) (a (m 2 v14) v16)) (L (a (m 2 v14) v16) (a v8 v13)))) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10)))))) (b 20 (b 18 (l (L z0 (a v12 v18))) (b 19 (l (L z0 (d z1 v18))) (l (L z0 v17)))) (b 21 (l (L z0 (d (n 8) v17))) (b 22 (l (A (L z0 (d (n 7) v7)) (A (L z0 (d v7 (n 9))) (A (L z0 (d (n 5) v4)) (A (L z0 (d v4 (n 7))) (A (L z0 (d (n 9) v6)) (A (L z0 (d v6 (n 11))) (A (L z0 (d (n 4) v3)) (A (L z0 (d v3 (n 6))) (A (L z0 (d v0 z1)) (A (L z0 (d (g v0) z1)) (A (L z0 (d v8 z1)) (A (L z0 (d (g v8) z1)) (A (L z0 (d v5 z1)) (A (L z0 (d (g v5) z1)) (L z0 (d v13 (n 3)))))))))))))))))) (l (L z0 (d v7 (n 8))))))))) (b 34 (b 28 (b 25 (b 24 (l (B (L v9 z0) (L z0 v9))) (l (A (L z0 (g v2)) (L z0 (d v5 z1))))) (b 26 (l (B (L v6 (d (a (m 2 v7) v8) v4)) (L (d (a (m 2 v7) v8) v4) v6))) (b 27 (l (L z0 (d (d (a (m 2 v4) v0) (m 4 v2)) v6))) (l (L z0 (d (a (a (d (a (m 4 v7) (m 4 v4)) (m 2 v5)) (m 5 v0)) (n 2)) (m 5 v6))))))) (b 31 (b 29 (l (A (L z0 (g v2)) (L z0 (d v8 z1)))) (b 30 (l (A (L z0 (g v2)) (L z0 (d z1 v8)))) (l (L z0 v20)))) (b 32 (l (L z0 (d z1 v20))) (b 33 (l (L z0 (a (d v19 v13) v20))) (l (A (L z0 (g v10)) (A (L z0 (d (a v4 v0) (m 2 v7))) (A (L z0 (a (d (d v19 v13) v10) z1)) (A (L z0 (a (a (a (d (d (m 2 v19) (m 2 v13)) (m 2 v7)) v4) v0) (n 2))) (L z0 (a (a (d v19 (m 2 v4)) v5) v8))))))))))) (b 40 (b 37 (b 35 (l (L z0 (d (g z1) (a (a (a (d (d (d (a (a (d (m 159500 v0) (m 154033 v2)) (m 45750 v3)) (m 77950 v4)) (m 32200 v5)) (m 31350 v6)) (m 45750 v7)) (m 45750 v12)) (m 4250 (d v7 v17))) (m 3600 v19))))) (b 36 (l (A (L z0 (d z0 (d v7 v17))) (L z0 (d (d v7 v17) (n 16))))) (l (A (L z0 (d (g (n 2)) (d v4 v7))) (L z0 (d (d v4 v7) (g z1))))))) (b 38 (l (A (L z0 (d (g z1) v12)) (L z0 (d v12 z0)))) (b 39 (l (A (L z0 (d (g z1) c)) (L z0 (d c z0)))) (l (A (L z0 (d z0 v5)) (L z0 (d v5 z1))))))) (b 43 (b 41 (l (A (L z0 (d (n 2) v15)) (L z0 (d v15 (n 3))))) (b 42 (l (A (L z0 (d (n 8) (d v10 v18))) (L z0 (d (d v10 v18) (n 10))))) (l (A (L z0 (d z0 v0)) (L z0 (d v0 z1)))))) (b 44 (l (A (L z0 (d z0 v8)) (L z0 (d v8 z1)))) (b 45 (l (A (L z0 (d z0 v14)) (L z0 (d v14 z1)))) (l (A (L z0 (d z0 (d v4 v3))) (L z0 (d (d v4 v3) z1)))))))))) (b 69 (b 57 (b 51 (b 48 (b 47 (l (A (L z0 (d z0 e)) (L z0 (d e z1)))) (l (A (L z0 (d (n 4) (d v4 v5))) (L z0 (d (d v4 v5) (n 6)))))) (b 49 (l (A (L z0 (d (g z1) (d v4 v3))) (L z0 (d (d v4 v3) z0)))) (b 50 (l (A (L z0 (d z0 v2)) (L z0 (d v2 z1)))) (l (A (L z0 (d z0 v16)) (L z0 (d v16 z1))))))) (b 54 (b 52 (l (A (L z0 (d z0 c)) (L z0 (d c z1)))) (b 53 (l (A (L z0 (d (g (n 2)) (d v3 v7))) (L z0 (d (d v3 v7) (g z1))))) (l (A (L z0 (d (g (n 2)) (d v4 v3))) (L z0 (d (d v4 v3) (g z1))))))) (b 55 (l (A (L z0 (d (g z1) v13)) (L z0 (d v13 z0)))) (b 56 (l (A (L z0 (d z1 c)) (L z0 (d c (n 2))))) (l (A (L z0 (d z1 v14)) (L z0 (d v14 (n 2))))))))) (b 63 (b 60 (b 58 (l (A (L z0 (d z1 v15)) (L z0 (d v15 (n 2))))) (b 59 (l (A (L z0 (d (g z1) (d v3 v7))) (L z0 (d (d v3 v7) z0)))) (l (A (L z0 (d (n 3) v15)) (L z0 (d v15 (n 4))))))) (b 61 (l (A (L z0 (d (n 8) (d v4 v5))) (L z0 (d (d v4 v5) (n 10))))) (b 62 (l (A (L z0 (d (n 16) (d v7 v17))) (L z0 (d (d v7 v17) (n 32))))) (l (A (L z0 (d z0 v17)) (L z0 (d v17 (n 8)))))))) (b 66 (b 64 (l (A (L z0 (d (n 14) (d v4 v5))) (L z0 (d (d v4 v5) (n 16))))) (b 65 (l (A (L z0 (d z1 (d v6 v7))) (L z0 (d (d v6 v7) (n 2))))) (l (A (L z0 (d z1 (d v4 v3))) (L z0 (d (d v4 v3) (n 2))))))) (b 67 (l (A (L z0 (d (g z1) e)) (L z0 (d e z0)))) (b 68 (l (A (L z0 (d (n 3) v19)) (L z0 (d v19 (n 4))))) (l (A (L z0 (d z0 v13)) (L z0 (d v13 z1))))))))) (b 81 (b 75 (b 72 (b 70 (l (A (L z0 (d z1 e)) (L z0 (d e (n 2))))) (b 71 (l (A (L z0 (d z1 v8)) (L z0 (d v8 (n 2))))) (l (A (L z0 (d (g (n 6)) (d (d v13 v6) v20))) (L z0 (d (d (d v13 v6) v20) (g (n 4)))))))) (b 73 (l (A (L z0 (d (n 10) (d v4 v5))) (L z0 (d (d v4 v5) (n 12))))) (b 74 (l (A (L z0 (d (n 30) (d v10 v18))) (L z0 (d (d v10 v18) (n 32))))) (l (A (L z0 (d (n 26) (d v4 v5))) (L z0 (d (d v4 v5) (n 28)))))))) (b 78 (b 76 (l (A (L z0 (d (n 32) (d v7 v17))) (L z0 (d (d v7 v17) (n 48))))) (b 77 (l (A (L z0 (d (n 24) (d v4 v5))) (L z0 (d (d v4 v5) (n 26))))) (l (A (L z0 (d (n 9) c)) (L z0 (d c (n 10))))))) (b 79 (l (A (L z0 (d (n 30) (d v4 v5))) (L z0 (d (d v4 v5) (n 32))))) (b 80 (l (A (L z0 (d (n 48) (d v7 v17))) (L z0 (d (d v7 v17) (n 64))))) (l (A (L z0 (d (n 17) c)) (L z0 (d c (n 18))))))))) (b 87 (b 84 (b 82 (l (A (L z0 (d (n 46) (d v4 v5))) (L z0 (d (d v4 v5) (n 48))))) (b 83 (l (A (L z0 (d (n 64) (d v7 v17))) (L z0 (d (d v7 v17) (n 80))))) (l (A (L z0 (d (n 2) e)) (L z0 (d e (n 3))))))) (b 85 (l (A (L z0 (d (n 5) v15)) (L z0 (d v15 (n 6))))) (b 86 (l (A (L z0 (d (n 13) v15)) (L z0 (d v15 (n 14))))) (l (A (L z0 (d (n 4) e)) (L z0 (d e (n 5)))))))) (b 90 (b 88 (l (A (L z0 (d (g (n 7)) (d v3 v7))) (L z0 (d (d v3 v7) (g (n 6)))))) (b 89 (l (A (L z0 (d (n 2) c)) (L z0 (d c (n 3))))) (l (A (L z0 (d (n 5) c)) (L z0 (d c (n 6))))))) (b 91 (l (A (L z0 (d (n 8) v15)) (L z0 (d v15 (n 9))))) (b 92 (l (A (L z0 (d (g (n 2)) (d (d v13 v6) v20))) (L z0 (d (d (d v13 v6) v20) z0)))) (l (A (L z0 (d z0 v15)) (L z0 (d v15 z1)))))))))))
def f:=u 12 5 0xc2486684ac2c852
def h:=u 28 16 0x103604639d004c382740839d042e770b40ece8b08239d04201f8b4223ee440ce77ac06770b4041f8b4240000c44070841403840421883428
def i:=u 34 16 0x298110a23172240c58e1e80a808ca041f1780eb0d06fb1c42404650016008ca04180df638171934fe42c95cec41786fb1c4225b14690cc046500420000291103a32fc36
def j:=u 33 16 0x956a214324331091b1bd80d4a939cc3407e9002121bf150401fa40842118aac3607e9020a045ba10b000024888c90cc422437e2a1983f48104b5858e8006a6bb40c
def k:=u 30 15 0xce724281818c16a69ad04801c20108fa4b03801c210840708414318941183ee440c1656c1280000c443e92d0cc07084124c1f90d3951f862
def o:=u 12 5 0xc24866c2c85284a
def q:=u 12 3 0xc2884682a
def r:=u 15 7 0xf0316080c366859217942a2c33
def t:=u 12 2 0xc0082a
def w:=u 12 2 0x84e830
def x:=u 12 2 0x82ac2c
def y:=u 12 2 0x82ac10
def z:=u 14 5 0x18543010c0e9018884
def D:=u 14 12 0x509282a3010c0e70414217023c06d0b105270cd412
def E:=u 12 2 0xc0a82a
def G:=u 15 7 0xf03242f282a50a8d0b061b2c33
def H:=u 12 5 0xc2884e84685e848
def I:=u 12 5 0xc2484a866c2c852
def J:=u 12 4 0xc0c82a86085e
def M:=u 12 4 0x860c0c82a85e
def N:=u 12 2 0x83a862
def _p:IntSum73.Proof:=(s 33 (u 27 18 0x38420a084d4280e1087d39c10121c28214e7040ea9748210e15086cada1207084407dc881914b9000673e03586642c0001889656d08aa5d219c385412) (s 33 (u 29 16 0xe1020a084d10a0384087cb2b6404595b2070dfb3040f4458681c204407dc82063eba5002cad8849953642c0001222595b10886fd986734ca842) (s 33 (s 35 (s 36 (s 37 (s 38 (u 30 17 0x18e742892f9109159e60484c1f901015180424c1f9039cdb8410553ad084bcac40c054610513b6ec0603a350b00001c4492f91089cdb8433553ad0493fd304c) (s 21 x (s 21 q (s 21 (s 40 (s 41 D (u 30 19 0x84d42801c2107c60630521656d0b80708042841480a80000c44267a1040595b4200fb910300e1041c070801400708418ec4ff018f0d242c1818d088a0f04334de190d0070804a)) (s 41 D (u 33 17 0x12d7fc366031020ea6722c0a8df63885c08ca004237d8e2101780eb0d1762348500000a4445858b023023281053018800a028ed140c3c3de211301881058f0f780a408ca004a))) (s 21 (u 12 4 0xc2884884682a) (s 21 (u 12 5 0x82a848c10c2cc33) (s 21 (s 39 (s 42 (s 43 (u 14 8 0x415982a215204690a240650c8c34) (s 45 (s 46 (s 47 (u 15 7 0xe139619a85490bca15861b342c) (u 15 8 0x4850c17942a285c408d416a2050c36)) (s 24 (s 48 (u 32 16 0x199640a3df3643303f4804204ab542800004c4403f4842103f48414127cd436324334243df360563637b06032433422a939c83003f484124ed6d400045ba42c) (u 30 16 0x639d0a085344330546010927cd05c00007110151842105461050bcac04e4b9c41808534056430450910c11422e1a260c01518412e45e9000173e42c)) w)) (u 27 17 0x2e1c000b9f05592270103840216489c0e109a8501c2108438420a3ee404e510e866a21c15b2a6e03595b424b2b6844000311038420968b005a))) (u 28 16 0x708414574e054429a02a3031c0407080423031c0e595b42407084213ee404e510e046b65bc060000c44595b422595b4280708412489bc34)) (s 40 (s 41 (u 29 20 0x426a1401c210cdaeaa0547c5140403840211f145038b2b60989f47421038420f8f5b50207dc88180e1041c0e1002801c2106203b180cf19a4240b2ea163c6681493e8e8240000c44) (s 42 (s 46 (u 32 20 0x12cd8c0401c204335f63c85caf83442e01c200425bf1804eaf834420f7b1585401c2041f12cd8c0ee81480460384041c0708005001c20418ea27c42835d54436b1454422b1454052000024449aee804a) (s 43 (u 15 8 0x486590a24152056209ca1530230c36) (s 48 (u 33 19 0x4ab510a13120a866d8dec0601343421603f48010992198848a939cc34445f282b03f48107cc6c768181fa4041c1fa4002803f4810601fa40842150eac366486621103f4810bc00024889aa6a7400) (s 49 (u 30 18 0x639d0a0853443300007110173e42c0546010b86898624f394170701c0560546107cf6f94240a8c1070546005005461063a6924004304508815180525b6e4180bcac40c) (u 30 18 0x1494d090070843301c201482cad85c01c201091ff082a0fb91030070841f0000311212c3046038410701c2005001c21061cfc50481656d0893786434ec4fe18a1b10428))))) (u 29 19 0x85350d82a3086767154288608a170546010b9b700a90c114200000e220546107e9c5c08c2a3041c2a300280546106285b580d32594343d09206484a508a42520a4151804a))) (s 50 (u 31 20 0xf58a09044c1105082fd41503031c0400e100840c0c703885fe03200708421217f88641b04b02171e582310bfc41e000018881656d091760c21442ff005042ff083a1656d088038420903ee440c) (s 51 (u 28 16 0x708414d3d102a78cd404070804278cd40eea92424983f42139e9408e2450460000c44f044c06ea924283ee440cea92422983f4129137066) (s 41 (u 12 5 0xc24866852c2c84a) (s 28 (s 46 (u 31 19 0xfb91030966c41c0983f42e00e100840ee490580fb902e0fbf44141e9d8864260fd0811d730230f4ec41e0000188890ccd0a07a7620d44ad405044ad483a27d1d0884fa3829045ec04a) (s 47 (u 31 18 0x109a2140488682aa1ec181807080109d89fe0b413d085e0384083e4b3630d042fe2081494c424038400c800009110595b02e6f1ff0506f1ff83a595b10880e100290a21c433) H)) (s 47 (u 34 19 0xbb11a4283018800e06fb1c42e0232801098317c40c301881068c92c041404b5ff0d86fb1c4202c2c581180000a4441780eb0d0c062041e568aac17b01880050603101074787bc4221e1ef014808ca004a) H))))))) (s 21 (s 42 (u 29 17 0x84d42892e002a0fb910318ed4808070804263b5207244dd0400e10842595b424038420a7c33f019a2c08580000c442cada11244dd0ce5ce2054070842f) (s 51 (u 28 17 0x84d4283c7d0663ee440c4e7040407080424e7040e54ba410438542195d842407084140ce7c061be942c0000c4495d842254ba433452e054438542f) (s 39 (u 28 16 0xe740463b9242e3ee404e0ee4c0407080420ee4c0e16c1428429a0660708414b65bc063b9242016c14240000c4416c142299e805469e8c34) (s 40 (s 41 I (u 29 20 0x25a5a1401c2107c655e0940000c440384021214090b924498683720c0e0e100282302814885fc08c0e1041c038420c7e0ef0190a048403ee440c1b90602230290880e1086699e802a)) (s 41 I (u 34 19 0x4d135410568aac0a96d80b04a000059110135600421344d50689a26a41d93f93d082633af052a66a1811ab07c24284d13501406069541433b5370d06eb07c361344d507a633af42293f93d0b8306df04e)))))) (s 21 (s 24 (s 48 (s 52 (u 30 16 0x1c210508f8e42883590180070804224d110d0595b4243e92d040070842121d041192037c0600003110595b4223e92d0cc07084126b4041a01f72436) (s 53 j (u 29 15 0x21350a015ae86c293640c966c41801c20108b2b68480708421631f03401c2105093a88580000c442cada1101c21049f49680065db06a))) (s 43 (u 29 16 0x1b1982b0fb9103259b106007080422cada1201c210840e1082927cd02a5eba0230d8cd0c80001888595b42262e0a1401c2104a60fc800c76a060) (s 39 (u 29 15 0x2b5d0d8526c09d2cd883003840211656d0900e108420708414631f0151f1a81180001888595b422425ba1401c21049f49680065db060) (s 42 (s 47 (u 14 7 0xc0cc12185e30da856a152c33) (u 12 5 0xc2884884e85e846)) (u 30 16 0x498d30a068e18484b3630d01c20042595b10901c2042107081051818c02a41402118540c85600009111656c422150330cc1c20412e547e150fb9040c))))) (s 28 (s 48 (s 52 (u 34 16 0x232810508f6a9428892a0c1802406f03002328010938ddc410023281084850a50460e547f0d86fb1c4240000291106fb1c4224e37710cc08ca04126b0b1c1a05e03ac34) (s 53 j (u 29 15 0x21350a015ae86c293640c966c41c01c20108b2b68480708421631f03401c2105093a88580000c442cada1101c21049f49680065db06a))) (s 43 (u 29 16 0x1b1982b0fb9103259b107007080422cada1201c210840e1082927cd02a5eba0230d8cd0c80001888595b42262e0a1401c2104a60fc800c76a060) (s 42 (s 47 (u 14 7 0xc0cc12185e30da854a15ac33) (u 12 5 0xc2884883085e846)) (u 30 16 0x498d30a068e18484b3630d01c20042595b10901c2042107081051818c02a41402118000244415032159656c422150330cc1c20412e547e150fb9040c)))) (s 42 (s 47 (u 14 7 0xc0cc12185ea0e285430dac33) (u 12 5 0xc2884883084685e)) (u 30 16 0x498d30a068e18484b3630d01c20042150320e01c2042107081051818c02a414021180002444595b1091656c422150330cc1c20412e547e150fb9040c)))) (s 21 (s 51 (u 28 17 0x84d4283c7d066452e02a4e7040407080424e7040e54ba410438542195d842407084140ce7c061be942c0000c4495d842254ba43343854123ee440c) (s 40 (s 41 o (u 29 19 0x85350d82a3083f0c1142e0000e220546010a182284132594342a30028484a414a9c5c08c2a3041c0a8c20c50b6b01ace2a8507a1240c9094a11054610cf9b70054151804a)) (s 41 o (u 32 19 0x3f37c10259b14342cad842e1f72040c038400422d276c145346d41d2cad84203031805273e6e046780d6428a68da0504900882a25aff43229a36c1e303184220000444429a36c1a0384004a)))) (s 21 t (s 21 (s 54 (s 55 (u 28 17 0x84d428452e06c4e7040407080424e7040e54ba02a43854214c364143ee440c3c7d06e95d84240ce7c061be942c0000c4495d842254ba4334385412) (u 33 16 0x18cae0234b2a2c1b00fd208080fd2004203f482070b68540a97275885d3c7ab4141edf1a062e4eb1081921980dc27e16c36222182140000491105b42a866a150cc34)) (s 42 (s 45 (s 46 (s 47 (u 15 8 0x70b8c17b82d402af0a890b0e1b4433) (u 15 8 0x4850a17282d2854408c30da205305e)) (s 24 (s 39 (s 48 (u 32 16 0x199640a52cb54003637b06003f4804204ab54283df3602a03f48421127cd43600004c443243342403f4806c045ba42ca939c830324334223df3643303f48412) (u 30 16 0x639d0a3a692400430450901518042214d00a815184212f2b01380001c444b9c4180151806c05cf90b386898304304508885344330546104927cd05c)) (s 47 G (u 12 5 0xc2884884685e84e))) (s 47 G (u 12 5 0xc2884884685e830)))) (u 14 10 0x30a18483010c0e20a9854211a4064168c33)) (s 55 (u 28 17 0x84d42895d84244e7040407080424e7040e54ba02a43854214c360543ee440c3c7d06e070806c0ce7c061be942c0000c4495d842254ba4334385412) (u 33 16 0x18cae0233243301b80fd208080fd2004203f482070b68540a97275885d3c7ab0541edf1a062e4eb10801fa400d827e16c36222182140000491105b42a866a150cc34)))) (s 21 y (s 21 (s 42 (s 47 (u 15 7 0x30d9e06285458212179a162c33) (u 12 5 0xc2885e84684882a)) (s 51 (u 28 17 0x84d4283c7d066452e0544e7040407080424e7040e54ba410438542195d842407084140ce7c061be942c0000c4495d842254ba433438542f3ee440c) (s 40 (s 41 o (u 29 19 0x85350d82a3083e0001c440a8c021430450ba64b286854600509094829538b811854608381518418a16d60343045082ce2a8507a1240c9094a11054610cf9b700a8151804a)) (s 41 o (u 32 19 0x3f37c102cad842e1f72040c03840042000044445346d41d2cad84203031805273e6e046780d6428a68da050490088542d276c1425aff43229a36c1e30318422259b143429a36c1a0384004a))))) (s 21 E (s 39 (s 51 (u 28 17 0x84d42895d84244e7040407080424e7040e54ba4104385421070802a3ee404e3c7d0660ce7c061be942c0000c4495d842254ba43343854124c36400) (s 42 (s 45 (s 46 (s 56 (s 47 (u 15 7 0xe13942a485e5820d0b16198c36) (u 13 11 0x30690b8c32415411a0e0c1ea14416b0bdc0a)) (s 57 (s 47 (u 14 8 0x6138854304240650b0c336178c34) (u 34 19 0x6fb1c42402328107c0000a44402328104808ca00424e377017008ca041808ca001c83b13fc365003581181194041c800bb417808ca0421529b690a2ea37405a1bec7108808ca043389ee710285e03ac34)) (u 34 19 0x6fb1c42402328107c0000a44402328104808ca00424e377017008ca0418529b690a1400d6046f74d681ca002ed070023281085ee9ad41d1780eb0d2ea37405a1bec7108808ca043309e2bd0283b13fc36))) (s 24 (s 48 (u 30 16 0x639d0a00001c440546104815180429fb150008534410054600a8bcac04e43045090151842105cf90b1212906043045088853443349f350d118aac06) (u 30 16 0x639d0a00001c44054610481518042e9a490008534410054600a8bcac04e4b9c4180151842105cf90b10c11424430450888534433e1a260c127cd05c)) w)) (u 30 15 0x16c14364304419881e2054054601093ce540e992c8168151802a108741188f2a04e5b42b0185b044283dbe50813ce540400007110f6f942e)) (u 29 16 0xc73a14054601990c11808151804243046071dc910402a30054bcac04e7b7ca124d32b018206c8580001c447b7ca111dc910cd51998696bac054))) (s 42 (s 47 (u 15 7 0x30d9e0628545820d0b242f2c33) (u 12 5 0xc2884685e84884e)) (s 51 (u 28 17 0x84d4284c360544e7040407080424e7040e54ba4104385421070802a95d84243c7d0660ce7c061be942c0000c4495d842254ba433438542f3ee440c) (s 41 o (u 33 16 0x1d1d1a060000491101fa40084c90cc42e134caa0803f4800a9b1bd80a50fba804614d1b61b2a4e730d2870560a8c90cc4206c6f621109a6550ce44cf88500fd2004a)))))))))))))))))))) (s 45 (s 21 x (s 21 q (s 21 (u 30 15 0x84d4281818c16b951fc0601c20108fa4b41001c2108407084144c1f90d0595b04a0fb91031a38842c00003110fa4b43301c2104a69ad02a) (s 21 (u 12 4 0xc2884684882a) (s 21 (u 12 5 0x848c10c2cc3382a) (s 21 (s 43 (u 30 15 0x595b04a1818c1696f6205601c2010b951fc0601c2108407084144c1f90d32fd20460fb91033381f4285bd890c80000c4401c2104a69ad02a) (s 24 (u 30 15 0x18e7428484a4169ad0140005460108173e42c0546108415184140332d0d10c1104a507810cd41e0056179590d80001c440546104b535d830) (s 46 (u 35 15 0x7c8310a260e6102d01a5e004235858e0b80743610b00d2f021081a5e041423415f86853c550128ff366a199fe6cd056157ebd86c000079110360a681801a5e0412) (s 49 (u 30 16 0x639d0a1079305a05460109b9cc40205cf90b0151842105461051b9cc404179590d80ccb05ce1a2618941e0433507801580001c44430441281518412) (u 30 15 0xce724281818c16807080429a6b4120070842101c210503ee440c31894119307e4341656c128fa4b056e547e1880000c443e92d0cc0708412))))) (s 21 (u 34 15 0xa604428892a0c1682406f40a02328010938ddc41002328108408ca04141bec701285e03ac3449c8890b00000a4444e37710cc08ca04120e547f0d9ac2c702a) (s 21 (s 28 (s 48 (u 33 15 0x4ab510a1b1bd80c1ac2c740007e9002121bf150401fa40842a939cc3407e9020a324330128d4d76818116e842c0000922221bf150cc1fa40824118aac36) (u 29 14 0x15ae86c293640c7d25a0001c20108b2b60940708421966c41c01c21050f8d408c65db0600000622212dd0a00e10824c63e02a)) (s 49 (u 32 16 0x2474d4280a73040c03f480426cf5c4021fd4703803f48421a939c86203f484141fc980460c76a4366cf5c4043243304a00004c441fd4743303f484123637b02a) k)) (s 21 (u 33 15 0x4ab510a1b1bd80b4a939cc3407e9002121bf150401fa408420fd20414648660251a9aed03022dd085800012444437e2a1983f4810482315586dac2c702a) (s 21 t (s 21 (s 24 (u 30 15 0x18e7428484a41680ccb43405460109ad01400507800a81518421054610510c1104ad4d760c0173e42c0000711141e0433054610485e56436) (s 46 (u 35 15 0x7c8310a260e6102d06c14d030034bc00846b0b1c170ff36681501a5e0421034bc082853c5501288d057e1a01d0d842c00003c8887f9b350cc0d2f02090abf5ec36) (s 49 (u 32 15 0x4ab54283243304aa939c86203f480422be0d02a03f4842103f4841409738c361b1bd85c1079340c045ba42c00004c442be0d43303f484127c053c00) (u 30 15 0xce724281818c16a69ad04801c20108fa4b02a01c21084070841431894119307e4340fb91030595b04a00003110fa4b43301c2104b951f862)))) (s 21 y (s 21 (s 46 (s 47 (u 33 15 0x298110a0df638094787bc05a1ca8fe1b02328010b104b081938ddc41004650210800029110bc07586808ca0414939112164e37710cc11940825ac2c705e) (u 34 14 0x1bec7012aea37405a889cf00a808ca00427f9b3417808ca04210e547f0d94a99604600002911154f9a4281780eb0d008ca041202328105138ddc05c)) (s 28 (s 48 (u 32 15 0x4ab54283637b0604ed6d40003f480423df3641003f48421a939c83803f484143243304a127cd436045ba42c00004c443df3643303f484120199602a) (u 30 15 0x18e74284304412b917a400054601088534410054610878689838054610512e710602f2b1030173e42c0000711085344330546104927cd05c)) (s 49 (u 32 15 0x4ab54283243304a7c053c0003f480422be0d03803f48421a939c86203f4841409738c361079340c045ba42c00004c442be0d43303f484121b1bd85c) k))) (s 21 (u 12 2 0x82ac0a) (s 39 (u 29 16 0xc73a145767100121298081518042484a607214d10402a308430c1104a0a8c0152f2b01392e7186918aac060b9f216000071110a688661518412) (s 46 (s 47 (u 33 15 0x298110a0f0f780b43b13fc36046500215069f10401194084208ca002a2f01d61a1bec7012b77fce0bd31ae242c000052225069f10cc119408259473840c) (u 34 14 0x5700690a2fbcb405a8c20f013808ca004202328108408ca002a54685811941a7c05c1780eb0d00000a444823e3417808ca04121bec701283b13fc36)) (s 28 (s 48 (u 32 15 0x4ab54283637b060a939c83803f480423df3641003f484210199604e03f4802a3243304a127cd436045ba42c00004c443df3643303f4841252cb5400) (u 30 15 0x18e74284304412b86898380546010885344100546108527cd05c054600a92e710602f2b1030173e42c0000711085344330546104ba692400)) (u 32 15 0x639c4282534f05a38689c3405460042214d003805460421118aa85c0546002a4304404a2f2b040c05cf842c00006444214d043305460412b13bec00)))))))))))))))))) (u 29 16 0xc73a144304412a4f9a808151804293e6a07214d10402a308432e7105a0a8c20a2f2b1030342680118aac060b9f216000071110a688661518412))) (s 28 (u 28 16 0x133c36595b4243031c0407080423031c0e084d42807084218c6904807084143c7d40c6c1283899e8400368d42c0000c44595b4220708412) (s 44 (s 45 (s 49 (u 29 15 0x21350a0c0c60b4293640c03840213e92d0000e10842c63e048038420a4b36218815ae86c49d442c00006221656d088b2b68480708412) (s 58 (s 59 (u 14 9 0xc3420e28626161c1c50b0c0830cf076) (u 32 19 0xad74363e86c05a0293640c0070804240cc0428227238380070842100000c4422e2bc144047304644e4741d89c8e07622723c1e22723c1a12cd8c080595b4220595b4240070841238809074)) (u 30 16 0x639d0a0bcac40c31da90d01518042ccbc700024d10380546108521290740546105068e1c084304509077a142c000071110c11422093450cc1518412))) (u 29 17 0x2134428b2b62124b36301038400852cd8c0e2a0641c0708108631550901c204147dc82063609416a76dd8007c8bc2c0001222595b1088a8198661c20412)) (s 45 (s 37 (s 49 (u 29 19 0x21350a0c0c60b4266640c03840214b362188b2b684807084215ccb02401c2107df4968040c3f436070802c01c21061f496808459c42c00006221656d0880e108660708412) (s 51 (u 30 18 0x21350a1883005a604a108807080423aa480e12ed542149f34198070841f9917b0003ee440c0384016007084184b3630206a5942c0000311181284243c6690cd2ed5412) (s 41 (u 12 5 0xc2485284ac2c866) (u 28 16 0x16c14243b9242e0ee4c0407080420ee4c0e3b9242069e8c34595b422b65b862510e0460000c443ee440c429a05299e8400595b4280708414)))) (u 30 17 0x2134428606301681c200420dfb20e01c20421462aa1201c2041f3ee410312cd8c340e1001601c20418ec4ff0007c8bc2c00009111656c04a150330cc1c20412)) (u 29 19 0x84d10a2cad88492cd8c040e100214b3630386fd90701c204218c554240708107df720818d82505a1c2002c07081062af1d8007c8bc2c0001222595b1088a8198661c20412))))) (s 45 (s 39 (u 29 17 0x1a94280b9f0234304509121298081518042484a607214d10402a308429738c340a8c20a2f2b013a315580d48844000000e22430450890a688661518412) (s 46 (s 60 (u 33 16 0x465020a49c888118df638848787bc05a1ca8fe1b02328010b104b081938ddc410046502109780eb0d23983c84c0000a44437d8e2114e37710cc11940825ac2c7078) (s 61 (s 62 (u 34 15 0x6fb1c424ba8dd016a2273c04e023280109fe6cd0780232810843951fc3652a6581e85e03ac34553e681f06fb1c42202328105008ca041200002911138ddc05c) (s 63 (u 33 16 0x465020a1e1ef016872a3f86c08ca0042c412c2064e3771040119408426fb1c4248e60f03e1780eb0d271bb88672722204637d8e21100002911011940825ac2c707e) (u 34 15 0x8ca0414ba8dd016a2273c04e023280109fe6cd07e0232810846fb1c42452a6581e954f9a4281780eb0d06fb1c4220e547f0d808ca041200002911138ddc05c))) (u 35 16 0x42688500743601ea60e6102d06c14d04e034bc00847f9b350400d2f021094f15442423415f8687f9b350cc0d2f020a14f154422157ebd86c0697810480000f2221ac2c705c))) (s 28 (u 32 16 0x4fb428045ba046324334247c053c0003f480422be0d41003f48421a939c83803f484141079340c09738c3600004c44324334222be0d43303f484121b1bd85c) (u 32 16 0x6a442805cf80462534f05aabf5ec00054600422f2b040c214d0038054604210546041438689c34430444240000644443044422214d043305460412118aa85c)))) (u 29 17 0x1a94280b9f023430450924f9a808151804293e6a07214d10402a308432e7105a0a8c20a2f2b1032315580c1a134000000e22430450890a688661518412))) (s 33 (s 35 (s 51 (s 64 (s 28 (u 28 15 0x84d4283ee440c2cadc042cadc0e94bb4100708414a5488807a22838595b4243a27c2c0000c44595b42294bb4330384042a6f1c00) (u 29 15 0x21350a07dc88182cadc041656e07252ec0e00e10828a5488803d116041656d090744f8580000c442cada11252ed0cc07080852114400)) (s 21 x (s 21 q (s 21 (u 14 13 0x1424a0a8c044198c0e70414217023c0690b142270cd42f) (s 21 (s 49 (u 28 14 0x34fc367a228622cadc042cadc0e877d02a0708414966440057440465f91428384540c595b4240000c44595b4220384042) (u 30 16 0x206c10a1c32c0804b3e90114de30664b3e9038704e02a5378d08415184145378d0bc68c90464b57a188bcac40c967d10900001c44967d10880a8c042)) (s 21 (u 12 3 0x82a880c2c) (s 21 (u 28 16 0x7084143ee440cce8b02a770b40494bb066770b40eee1642494bb4213827408dec1046e77ac060000c44ee16422e70e428038404294bb42f) (s 21 (s 38 (u 29 17 0x18e7428d842a122f2b103259f4808a47404c967d207466f504148e8842a47442f0a8c20a4b57b01961e88580001c44d842a11466f50cc1518084a96f02a) (s 65 (u 13 10 0x1848c2f4153042104c22610b0b1866866) h)) (s 21 (s 44 (s 49 (u 29 15 0x23e390a0af0010094bb066967d200252ed0bd29768420708414000062221d04119dc2c8443ee440c770b01500e10109dc2c8492cd8862) (u 15 17 0xc28510050788334862285e5084a0a141a108c81606071422284850c86022c08)) (u 30 19 0xf53fc28070810ce52988804b36303a36cc066525fb00236cc42f8db310841c2041f00009110d40b8463ee410301c20418e70e10892cd8c0450a1c0a80e100420e1001639c38424)) (s 21 (s 38 (u 28 17 0x84d4289b784243ee440c4dbc404421d04c4dbc40e529e410421d421421d42f07084140a17c06191942c0000c449b78422529e433038404243c602a) (s 65 (u 30 16 0x21350a03ee440c4ad450be59d282a4ad44198ee16410612b02092cd8c0801c210512b5142119b550b00000c44612b1090ee1643300e1010984ac422) h)) (s 21 t (s 21 (s 44 (s 66 (u 29 17 0x18e7428967d2023195c19a59f481cf7da02a632ba10854610518cae85e43c6084e9342122f2b10325abd80c4b4b42c0000e22749a1089efb48660a8c042) (s 38 (u 28 17 0x84d4289182404421d04c4dbc40e529e02a421d4210708414421d42f43c64029b784243ee440c0a17c06191942c0000c449b78422529e4330384042) (s 36 (u 14 11 0xc2850bd066a12182a508884622114215091c33) (s 49 (u 29 16 0x426a1470e40160b2b685c595b4204b3220b4b3621893b3c8283ee440c4b4b2191656c130cdaa8580000c444b4b20d612b01200708084969641e) (u 28 16 0x1036046770b40494bb066770b40eee1642494bb42f0708414ee164223ee440c38274081883428ce8b0800000c4494bb4210384042e77a862))))) (s 66 (u 29 19 0x639d0a0959c1093402404632b8334d009039c584054c6574210a8c20fb195d0bfa4d0848bcac40c0a8c20c525fb01896968580001c44e9342113df690cc15180842a30058) (s 36 (u 14 11 0xc2850bc884419982a50888465085424a121c33) (u 30 19 0x21344283d115084f4450664b363039428704800009110fb9040c0708107d10118803d1150be59b1424070810606e7bc2c525fb00a7657404070810cc0e10042966c50883840058)))) (s 21 y (s 21 (s 42 (s 47 (u 15 7 0x30d9619bc0c6859217942a2c10) (s 49 (u 28 14 0x34fc367a228622cadc042cadc0e0000c440708414966440057440465f91428877d05e595b424595b42203840424f3802a) (u 30 16 0x13179031c32c0804b3e90114de30664b3e90380001c445378d08415184145378d0bc68c90464b57a188704e05e967d109259f442202a3010881b0428))) (s 38 (u 28 17 0x84d4289b784243ee440c4dbc404421d04c4dbc40e529e410421d421421d42f07084140a17c06191942c0000c449b78422529e433038404243c6054) (s 65 (u 30 16 0x21350a03ee440c4ad450be59d28544ad44198ee16410612b02092cd8c0801c210512b5142119b550b00000c44612b1090ee1643300e1010984ac422) h))) (s 21 E (s 66 (s 42 z (u 28 17 0x84d428421d42f4dbc4043ee440c4dbc40e529e410421d421070802a421d0669b784240a17c06191942c0000c449b78422529e43303840424ace054)) (s 56 (s 40 (u 15 12 0x284870cca179066284250894382c1c382090b04425050) (u 31 20 0x1e88a0cca2b622007a22a1792cd8c04259b181c525fb0007a22a1097ac702a1f72081893b4a118000122257a9c0502bd4e83c57a9d0c95ea720ea59b14222bd4e834966c5090070802127006c28)) (s 39 (u 30 19 0x2134428529e10ccfb9004e421d10bd2cd8c044b3630392e58410421d10841c20418421d019a6de042400009111497ec000e1001c0646442c0708107c0a178840384010a6de0422) (s 47 (u 14 11 0x142470cdc105049066508a85eb03242c2211421) (u 30 19 0xf53fc28070810cd428705e3d1150492cd8c044b363038000244407081060f44542144046200d40b846966c508a59b14240e1001c0f4450660708107d497ec000384010846f704e)))))))))))))))))))) (s 21 x (s 21 q (s 21 (s 37 (s 40 (s 41 f (u 30 18 0x21350a0070841f1656c1480000c441656d0b83ee440c1656d082094a02a259910400e1041c070801400708418e8cbf018f0d242c1656d0889d6c43300e101093402434)) (s 41 f (u 32 18 0x12d7fc1a1656c4201656c0521499fc141656c42e2286882a12cd8c343a44b4283831704612d7fc329691e05012d7fc1e0fb9040c259904161656c4220000244400e100424b48f41d))) (u 30 14 0x21350a0595b04a0b2b70114f8c02a0b2b703896644100fb9103007084148868f018e2c242c00003110966443300e10108a6f1c34)) (s 21 (s 28 (u 28 14 0x34fc362cadc042cadc0e384540c07084147a228385744046877d02a5f91428595b4240000c44595b42203840429664400) (s 44 (s 49 (u 30 16 0x259900e0595b0664b3e9068595b42e4b36218934024144775c11a59f40584b3e90792624428612b00a896964320fb910300000c4400e10108595b420) (s 67 (u 30 16 0x21350a0595b06625a590680000c44e9bd90503ee440c4b4b0160969641ec256021bf7a04081656d0b9eb8142c25a590c988300421656d082cac7862) (s 59 (u 13 4 0x83b216183882a) (u 32 18 0x4b5fe4282cad80664c848c0429a36c1400004444259b1434473960464c848c02a68da07629a36c1e5346d41d0384008603f378381f72040c25aff43229a36c1a2cad84202cad842e)))) (s 37 (s 29 (u 28 14 0x34fc365f914282cadc042cadc0e384540c595b4245744046877d02a07084147a2283a0000c44595b42203840429664400) (s 49 (u 29 17 0x126244282cad8331656d080b2b685d2cd88629a0120101c2107d3b3c0751dd7046070802c01c21063095805496964321f722060000311007080853402404) (s 41 f (u 30 18 0x5d4950a10c11052430450800001c44430450ba175a4020546107c542e03a570f81182a3005805461060bcac40ca309a1883f16432612b10d10c1142202a3010a175a404)))) (u 30 16 0x365cd0a1656c04a2cad9010b2b640e0dfb30ccfb9040c0708107cb83f0460e1001601c2041849aea0a81bcc8381e88b0d000024440384010a3dc3c00)))) (s 21 (u 30 14 0x21350a0595b0663b859040595b42001c21050595b42e9674b00184ac02a4b363021eb8142c00003110ee1643300e101083ee440c) (s 21 (s 37 (s 47 (s 40 (s 41 f (u 30 18 0x21350a0070841f1656c148595b42e1656d082482e40c00003112094a05e259910400e1041c070801400708418e8cbf018f0d242c1656d0889d6c43300e101093402434)) (s 41 f (u 32 18 0x12d7fc1a323f8c0c1656c0521656c42e0000244412cd8c342286885e3831704612d7fc329691e0501656c4203a44b4282599041612d7fc1e1656c4221499fc1400e100424b48f41d))) (s 44 (s 54 (u 30 14 0x595b1091494c42857a9c178b2b640e8f70f050631740a1e88b0d221a386c4a060118b2b640400009111656c4220dfb20a80e10042) (s 42 (s 45 (s 24 (u 29 16 0x1e9da0d333250a256a20bc444306c7636a051656c16a59b1060c47c0463d3b02c0f4ed0787a768640000c442cada111656d09007080853402400) (u 13 10 0x183542842f21b106104682c307986482a)) (u 14 13 0x141a90a0c0e41b0c04901a046816141e50c9854416982a)) (u 30 14 0x595b1091494c42857a9c178b2b640e070801b0631740a1e88b0d23dc38544a060118b2b640400009111656c4220dfb20a80e10042))) (s 66 (s 45 (u 34 16 0x1bec7109008ca043302328107dd35bd05e4f87e90a1f924c40a0232810603a32fc364aebb021133bf60460465001605e03ac340000291106fb1c422b1c3d016804650042) (u 29 17 0x8d8105a0a8c2198546107e37300bd340240e2f762050546106292fd80c673908459f10230a8c0162182284934024040000e224304508999928500a8c042)) (s 68 (s 39 (s 45 (s 24 (u 32 16 0x209e40a3b1824333b18241f3723a088a939c83001b8a42c3b1824184fb7d400324334247630405804ab542800004c44324334223243305a01fa404212b51436) w) (u 29 17 0x18e742839d02199ce8107cbd101112b5140e04972161ce810624d7580d4a9105a8608a1239d0016256a28080001c448608a112f2b013815180841a13400)) (s 29 (u 28 17 0x4b7c360708433070841f57214282cadc0e7a2283a0708418595b424456004e4ed40460e100582cadc040000c44595b4227ad505e03840429664400) (u 13 5 0x83a60fa221831058))) (s 45 (s 24 (s 46 (u 30 13 0x595b424522ed0a03d9a43601c202212cd8830501b8119e53c05e8863102a46e905a1656d088f6c705c00e101080000c44) (s 48 (u 29 13 0xc3f43641a7a143db1d0000e101112cd88303d810232f4681792d68814595b0602cada111656d09007080840000c44) (u 29 13 0x211b0602929a144d0090000e101112cd883025030231ce8017869788143d3b05c2cada111656d09007080840000c44))) (s 29 (u 29 13 0xc3f4367b63a004b3620e80e10110834f4283d810232f4681792d68060595b05a2cada111656d09007080840000c44) (u 13 7 0x50a186483a823217906082a))) (u 29 14 0x2cad8849575c05aa4a62144b36303a92fd80000024440e100443ee4017a503008c318b884b2b62111a5e00a81c200852cd8c04)))))) (s 42 (s 43 (u 14 8 0x90a105660aa04690194322150c34) (s 44 (s 45 (s 46 (s 47 (u 15 8 0x70b890b382d1c3680acc17bc2a4433) (u 15 8 0x485030da82d305e408ca17142a440a)) (s 49 (u 32 13 0x4ab542801b8a42c0eb7340c03f484140a548c3675a5fc003243304a2a57105600004c44a939c86201fa40421921985c2a571433) (u 14 11 0x141a50c8c345052046816242860a941e6152062))) (u 27 14 0x426a14595b04a04970559227039f7220607084144a0686792270132a6e0325030560001888028a1501c20216fb805a)) (s 45 (s 46 (s 47 (u 33 15 0x298110a2473c48586fb1c05a0465020f9bec70128119408305e03ac34000052224aebb015b5f60e0bc3a32fc3608ca002c01194010b13cf08193478c433) (u 34 15 0x6fb1c04ab1c3d01680000a44474d6f41793e1fa42802328107d33bf60460232810605e03ac347e49310292baec05c046500160046500420e8cbf0d808ca0433)) (s 49 (u 32 15 0x4ab542801b8a42c0eb7340c1921985c03f4841f0a548c3603f48418a939c8623243304a2662905600004c4407e9005801fa4042799a7c002a571433) (u 28 13 0xb5ef4043ee440c595b05a770b43452534284a06046070841439d002a0000c44b5ef4020384042af53862595b04a))) (u 27 16 0xccb80421350a0125c156489c0e7dc88181c2107ecad8256aef4040e108319537018efd82b0000c44df700b438401601c20212503433)))) (u 28 13 0x7084145c940542cadc0439d002a2cadc0e3ee440c4a06046af53c0652534280000c44595b04a03840424a5dc34))) (s 21 (s 37 (s 41 f (u 15 11 0x30108292408285c5080607202a20959018a110c34)) (u 28 14 0x84d428595b04a569f4043ee440c569f40e4281410291d4340708414d217c063afc42c0000c444281433038404253e302a)) (s 21 (s 24 (s 48 (s 39 (s 52 (u 30 14 0x1c21050ce724280fb9013ab4f80603befd0425b9d06831894118595b42400003110595b4223befd0cc0384042e1c3f0192cfa434) (u 30 14 0x639d0a10c11424347d90d0bcac04e0fac60c01a45410430441a01518414ad3e1000628942c000071110c11422069150cc0a8c042)) (s 52 (u 30 14 0x1c21050ce72428e1c3f018595b422ad3e0180efbf41096e741a12cfa43431894118595b42400003110efbf43300e101083ee440c) (s 53 (s 58 (u 34 14 0x244b250a06fb1c42208913c1385e03ac3483e40c1a92baec41000002911008ca041421b3141186fb1c42467f79c1d12baec4330119401083870fc36) (u 32 15 0x4ab542832433422324334240d1f643667afc4041f2bb41003f484140921840ca939c8301279b42c00004c44324330741f2bb43301fa404267afc402)) (u 29 14 0x109a850595b42277dfa02099990317a340d00708414061fa1b18efc1a884308580000c44966c4181656d0900708084efbf402)))) (s 39 (s 44 (u 29 16 0x1e9da0d3befd00259b10603ee404e68fb0301110d05188f808c7a760581e9da0f4ad440a999928503d3b43200006221656d088b2b68480384042) (s 68 (s 45 (u 32 16 0x209e40a3b1824333243305aa939c83004ab54284fb7d41412b514363b18241f32433424763040583243342201b8a42c00004c4486db70883b18241801fa4042) (u 29 13 0xc3f43677dfa004b3620c0b2b684463bf05a2cada121ec08119069e85007084145e8d015000031104ccc09c0384042)) (s 46 (u 30 14 0x1459701016f340a4506c0c04a5dc362cad9091ce1c4286f6081180e10088a95c40a800014442cad90894ac305c01c201085165c0e) (u 29 13 0x3d3b05c9a012004b3620c07dc809c94bb0602929a14128181180e1011073a002a00006221656d088b2b68480384042)))) (s 47 M (u 29 13 0xc3f4362cad81500003111069e850595b4242cada111ec08118c77e0bcefbf400966c41801c210507ab209c0384042)))) (s 28 (s 48 (s 52 (u 30 14 0x1c21050ce72428e1c3f01ab4f80603befd0425b9d0684b3e90d0c62504600003110595b4241656d088efbf43300e101083ee440c) (s 53 (s 58 (u 34 14 0x23281050912c942808913c0c20f90306a4aebb10419fde70741780eb0d086cc50461bec710900000a4441bec710892baec4330119401083870fc36) (u 32 17 0x4ab54280d1f643663bb44040921840ca939c83803f4841f03f484181b37341007e9041632433424324330741279b42c00004c44324334221f2bb43301fa404263bb4402)) (u 29 14 0x109a85063bf06a966c41c3befd010187e86c07084145e8d0340999903084308580000c442cada111656d0900708084efbf402))) (s 47 M (u 29 13 0xc3f43600006221656c0a80e10828595b4223d8102320d3d0a259b1070efbf4002cada120f5640c0c77e0bc0384042))) (s 44 (s 45 (s 49 (s 54 (u 32 14 0x639c4282746303891cf141438689c3405c1fc3623a7140c0371402a4304442400006444430444222746343302a300428c89106c3f93005a) (s 47 (u 33 14 0x14c088513478c0381d197e1b000029110df6388485e03ac340465003648e7890b35f60e0bc6fb1c4229a3c621981194010b13cf08186fb1c05a) (u 30 16 0x333250a12cd88623befc0e134024143b1b40c0c47c046967d01612cfa41e4b3e90692b5105e0f4ed0c80000c441656d088595b42400e10108595b05a))) (s 67 (u 30 16 0x21350a0595b06600003110969641a1656d0bba6f64140fb910312d2c05825a5907bf7a040825a590c9eb8142c1656d0830958086620c010acac7862) (s 59 (u 14 9 0xc3420e18587070c0850b307630ce862) (u 31 17 0x12d7fc142cad80cc4b3630d0b2b621725aff4280384010c8e72c119224442c5346d07625aff83ca68db07496bfe190fb9040c2cad8840a0f0105896bfe0d00002444)))) (u 31 18 0x861a1656c0669cb6d0b44b3210391f6fa141499fc1425990808876ac1192d7f82c12d7fc1e25aff864a309a0a8b2b621012d7fc1a00004888595b10b807080210fb9040c)) (s 49 (s 45 (s 69 (s 47 (u 33 16 0x5302214000029112575d807008ca041f37d8e02d1780eb0d0df638848119400580465020c48e7890b35f60e0bc6fb1c4229a3c62198119401087465f86d89e7840c) (u 34 16 0x1bec71091f924c03074d6f417808ca041fb1c3d01693e1fa4284cefd8118119400580232810600000a4441780eb0d12baec08a1bec7108808ca04330119401083a32fc36)) (s 48 (u 32 16 0x4ab54280209e030a939c8623723a03803f4841f324330604fb7d4003243342407e9005803f4841812b5143601b8a42c00004c44324334223b18243301fa4042) (u 30 16 0x639d0a39c06400e1a261885e880380546107cbcac40c52a441810c114240a8c016015184184ad44228092e42c000071110c114221ce810cc0a8c042))) (u 29 14 0xe10828834f428966c43118efc169df7e808266640c3d810232f4680a8187e86c0000c442cada111656d0900708084efbf402)) (s 37 (s 41 o (s 29 N (u 30 15 0x3f1603a430441481518414430450b984ac4345d4950a28c26862570f81183f1643200007110bcac40c430450810c11422809090000a8c042))) (u 29 16 0xc73a147aab30110c1181c5e880380a8c20fc9aea189795881964a4402151802c054610621822094092e42c0000e221ce810cc1518084a548c34)))))) (s 21 (s 37 (s 47 (s 40 (s 41 f (u 29 18 0x3bf6820070841f2cad82900003110b2b685c084d4282cada101e1a40a81c208381c20050038420c7062f019bde6818a00f05e2cada110940d0cc0708084bb99434)) (s 41 f (u 32 18 0x12d7fc1a1656c4201656c0521499fc141656c42e323f8c0c12cd8c342286885e3831704612d7fc329691e05012d7fc1e3a44b428259904161656c4220000244400e100424b48f41d))) (u 31 16 0x708082888afd0a037ec8330c62e40a0dfb285d2cc800a89618e1a2bd4e05e25aff81c1bf6508096bfe021e0570464b5fe848000111112d7fa1101c20042)) (u 29 14 0x31ce8510c1104a43046022f2b10310c1181c73a041052a461a054610524d7580c092e42c0000e221ce810cc15180854f8c02a)) (s 21 t (s 21 (s 44 (s 37 (s 39 (s 54 (u 29 15 0x639d0a10c11808bcac04e43046071ce800aac9488294f8c06c8608a12295230d24d7580c092e42c0000e2243045088e7408660a8c042) (s 66 (s 42 (u 14 5 0x18543010c0e2212406) (u 29 15 0x639d0a10c11808bcac04e43046071ce800aac9480a8a548c348608a12054601b24d7580c092e42c0000e2243045088e7408660a8c042)) (s 45 (s 47 (u 33 14 0x14c08851afb0705e1d197e1b4d1e300a8000148885e03ac3437d8e2120232801b2473c48586fb1c05a37d8e2114d1e310cc08ca008589e7804e) (s 24 (u 29 16 0x1e9da0d4d00900256a20bd2cd88306664a143b1b502988f808c444306c1e9da0f0f4ed0c8b2b60b4595b4222cada1200e1010800018887a76058) w)) (u 14 13 0xc28619888450c984a211906c507a85a5069c2070ba058)))) (s 65 (s 55 (s 54 (u 30 16 0x21350a12b514124ad441b8ee1602a9836b0512cd8c080fb910300000c444ad4508466d542c612b020984ac4223b8590cc03840429674a1b184ac424) (s 42 (s 45 (s 49 (u 29 16 0x426a144ad450480e100d8ee1602a95a88374b3621887dc8819340240095a8a1099b550b309580b584ac422770b21980e10108000188984ac424) (s 67 (u 31 17 0x21344282cad80cc96bfc16330f64360fb9040c22e12804000091108b84a025184d08625aff83c4b3630d096bfe192faa242c25aff834595b10814d1b4211656c42e) (s 59 (u 31 15 0x21350a13bde82c137864341f496054ec4fe1881f722060595b4249def40ec9def5070d1c42160595b05a0b2b68443e92d0cc038404300000c44) (u 32 17 0x4b5fe4282cad8066000044445346d41d03f3782a29a3686c473960467627f400a68da07629a36c1e2cad842e1f72040c25aff4322cad842029a36c1a03840086259b1434)))) (u 14 16 0x30a1866615205841b0c0450c8c0e6128846507a406a16941a7081c2e)) (u 30 16 0x21350a12b5141201c201b0ee1602a4ad441b92cd8c080fb9103260da8544ad4508466d542c612b020984ac4223b8590cc03840420000311184ac424))) (s 45 (s 66 (u 35 14 0xf9062140a952ec363c65ba054069781050cfef384214f15442423415f86802de610b24769102d14f1544223c65ba866034bc01080000f222066ced04e) (s 54 (u 32 14 0x639c428a952e86c1ce8002aae98ec142f2b040c43044424126ba884024b842c1e2cf05a430444221ce8043302a300420000644438689c34) (s 47 (u 34 14 0x298110a23172240c5b14680a83a32fc361780eb0d06fb1c4240232801b1934fe42c0df6382106fb1c4225b14690cc0465004295cec41780000a444) (u 30 16 0x8fb7d0a1656c06e96bfc16259904004b3630d1499fc14876ac11800024444b5ff07a8c2685e4b5ff0c92d7fc1a595b10b9656c42003840109909684e)))) (s 29 (u 30 17 0x47e41ab3cf41bacf3d42e2cec10d8047e43206659051c32c04a39a4411808fc058011f9078ff7842870cb016b868983ab3cf50800001c4402a30108aab404e) (u 32 15 0x534cfc28f4fd186ef4fd1c2e259d2c364c0dc43202328414d910a84a50b4e8465e03ac08d910a85a4c0dc03af4fd1c2000002c44011940423793104e)))) (u 30 15 0x502d0464304419888ea408430450b9260b40e4982d01015184141a4510a07d9640c66a330181f8b436430450824c1608202a301080001c44))) (s 54 (u 32 14 0x12ad44286486640468a9b40c6486640e7b8f502ae6a3b414126bac3644b36c34c90cc04ad6d1b06c06e2842c000124447b8f543307e90042) (s 45 (s 46 (s 47 (u 33 13 0xa60442837d8e02d4d1e300a87465f86c6fb1c04a046500361780eb0d2473c4859afb0705e000052224d1e310cc08ca008589e7840c) (u 34 12 0x1bec7012ad8a3405a000029111edb9d05e53ece90a1455360460232801b05e03ac344d1e301721382c40a0119401083a32fc36)) (s 49 (u 32 13 0x4ab54280eb7340c1921985c2a57102a0a548c3603f4806ca939c86201b8a42c00004c443243304a2a57143301fa4042799a7c00) (u 29 14 0x31ce851d594c0452a461a1ce800a90c1181d4f8c4020a8c20a2f2b1030125c8580001c4486088251ce810cc151808526ba862))) (u 29 14 0x9f68012b514045e562064ad45038e7400541518414a54882d4304412831ce85126bac06049721600007110e7408660a8c042)))) (s 45 (s 46 (s 47 (u 33 16 0x53022141bec7016a575d805408ca041f2f01d61a1bec71090232800b008ca0418d7d8382f48e7890b0000148886fb1c4229a3c621981194010b13cf08183a32fc36) (u 34 16 0x1bec71092c70f405a74d6f4179f924c40a02328107d3e1fa4284cefd8118119400580232810612baec05c1780eb0d00000a4441bec7108808ca04330119401083a32fc36)) (s 24 (s 39 (s 48 (s 52 (u 34 16 0x259ca50a21f6230601bec710912baec02a02328107c5e03ac342304941181194005802328106025c8f40a6bec1c1a06fb1c4224d1e310cc046500420000291103a32fc36) (u 32 17 0x4ab54286ba44404324330681b37302aa939c83003f4841f0d1f64360921804e07e9005803f48418324334241279b42c00004c44324334221f2bb43301fa40426ba44402)) (u 30 16 0x639d0a0bcac04e4ad441705e8802a0546107d4a91060430450902a30058054610638689830024b90b00001c444304508873a043302a3010b9c06400)) (s 69 (s 47 i (u 34 16 0x1bec71092c70f405a000029111d35bd05e02328107d3e1fa4284cefd811811940058023281061f924c04e1780eb0d12baec08a1bec7108808ca04330119401083a32fc36)) (s 48 (u 32 17 0x4ab542832433060a939c8303723a02a03f4841f4fb7d4043243342407e9005803f484180209e04e01b8a42c00004c44324334223b18243301fa404212b514364fb7d402) (u 30 16 0x639d0a0bcac40c4ad442285e8802a0546107d4a91060430450902a30058054610638689830024b90b00001c444304508873a043302a3010b9c06400)))) (s 49 (s 69 (s 47 i (u 34 16 0x1bec71092c70f405a000029111d35bd05e02328107d3e1fa4284cefd811811940058023281061f924c0301780eb0d12baec08a1bec7108808ca04330119401083a32fc36)) (s 48 (u 32 17 0x4ab542832433060a939c8623723a02a03f4841f4fb7d4043243342407e9005803f484180209e03001b8a42c00004c44324334223b18243301fa404212b514364fb7d402) (u 30 16 0x639d0a0bcac40c4ad442285e8802a0546107d4a91060430450902a30058054610638689862024b90b00001c444304508873a043302a3010b9c06400))) (s 37 (s 41 f (s 29 N (u 30 16 0xfc580e97525428430441480001c444304508184ac4342f2b10301518414570f81183f16432430450b90c11422809090100a8c042a309a18a0242402))) (u 30 16 0x639d0a10c1105a4ad450d05e8802a0546107cbcac40c430441282a300580546106270b5404024b90b00001c441ce810cc0a8c04249aea18a70b5402))))) (s 37 (s 42 (s 68 (s 36 (u 14 13 0xc2830118483038888307c8464160c18901985430cd05a) (u 29 17 0x2134428966c6023ee4103259b181cf44505ab2b62120dfb307e4d750901bcc88837ec82c0dfb3060dcf78580002444b2b62110dfb30cc1c20085497ec00)) (s 39 (u 28 16 0x103604639d0066770b40439d042e770b40e39d0420311f05418834283ee404eaf53c061f8b4240000c441f8b42207080880384042ce8b05a) (s 70 (u 14 13 0xc286198c0470b8c0e7081854612884650ca406423285a) (s 36 (u 15 8 0x3850b0ce4242854308ca23061b104e) (u 29 15 0x84d10a06fd9866fb9040c966c6070000911259b180926ba8487a2282d0dfb2232cad88486e7bc2ca4bf600595b108838401100e10042))))) (s 65 (s 39 (u 29 17 0x18e742843046022f2b01390c1181c5e8802a0a8c20fa95230d218228482a300580a8c20c49aeb018125c8580001c448608a111ce810cc151808564a4054) (s 55 (u 30 18 0x21350a12b514124b36302184ac08239c380a92b5142101c2107d2b5106e0fb910300e1005801c2106184ac42419b550b00000c44612b1088ee1643300e1010a60da854) (u 29 17 0x4ec2c286e474374b363021b91d840833385a1ce1e1b01c2107d06670944675846070802c01c21060694609c0000c446e4761701c210cc07080854009054))) (u 30 18 0x140b41190c110664199d010687e40c4199d0390c1142012689020151841f833382082a174360a8c01601518418372d3018691442800007110151843302a301090c1142e))) (u 29 16 0xd09a004ad4501179588192b5140e2f440150639d0a02a3083f4a9105a86088250a8c01602a3083126bac06049721600007110e7408660a8c042)))) (s 21 y (s 21 (s 66 (s 42 z (s 37 (s 40 (s 41 f (s 45 (u 28 19 0x1dfb410084d42809538520000c440953c2e0953c206b91c34070841f5007c240e1041c1c200500708418816dc063ee440c500785a595b42225034330384042c870854) (u 32 20 0xf8b240c7d515052000084447d51542e7d51542011ff4c343936dc0e0708041f23f6504a9aa7c0460e10041c1c20005007080418a2f4c4289664005a17ac74367d51542207080433038400423936dc04))) (s 41 f (u 32 18 0x3127c10259b14342cad8052000044442cad842ea309a0502cad84207062e04625aff4321f72040c5184d41d28c26c1a28c26c1e2cad84222c466c1401c20042481f885474896428))) (u 29 14 0x31ce8510c1104a43046022f2b10310c1181c73a041052a461a054610524d7580c092e42c0000e221ce810cc15180854f8c054))) (s 47 (u 30 14 0x21350a0595b4240b2b6213870fc06471b30412cfa43401c210532089c0c7bb4d0b00000c44b86961791c6cc3300e10108595b422) (s 28 (u 28 14 0x34fc362cadc0e877d05e07084145f9142857440469664400595b4227a22838595b4242cadc040000c4403840424f3802a) (s 44 (s 49 (u 29 17 0x126244282cad8334b36218b09580bc9d9e4144b4b20f25a590ca3bae08d2d2c0582cada1725991010b2b68400000c444b3220100e101092d2c83545c802a) (s 67 (u 30 16 0x21350a0595b066c256021ba6f641425a5907bf7a04080fb910312d2c05800003110595b42e1656d0809696432b2b1e18988300427ae050b0969641a) (s 59 (u 13 5 0x107642f216183882a) (u 32 17 0x4c848c002cad80665346d41d2cad842e4b5fe42829a36c1e038400864739604629a36c14a68da07629a36c1a259b143403f378382cad842025aff432000044441f72040c)))) (s 37 (s 29 (u 28 14 0x34fc365f914282cadc0e877d05e595b424070841457440469664400595b4227a2283a2cadc040000c4403840424f3802a) (s 41 (u 12 5 0xc2486685284ac2c) (u 30 18 0xe912d0a1656c052000091128c2685e0708107c3840058595b10bb8317046e8cbf0101c20418595b1089499f83a595b10812d7fc32e8cbf0080e100424b3630d1909682a))) (u 30 16 0x365cd0a1656c04a2cad903926ba85e0708107c38400582e0fc11a3dc3c00070810601bcc8382cad901000024440dfb30cc0e100421e88b0d02b2a82a)))))) (s 21 E (s 45 (s 46 (s 56 (s 47 (u 30 14 0x21350a2af9940c1656c168f6c741001c200a8595b4249c2d4179340243468e210b00000c441656d088f6c743300e1010ba32fc06) (u 13 11 0x306a0b585e61920aa08d07060f2172851c0a)) (s 57 (s 42 (s 47 (u 15 7 0xf03142a2c1090bcd0b16198c36) (u 34 17 0x6fb1c4241780eb0d2c70f405a793bf417808ca041f0232810613e1fa4284cefd81181194041c82ae31028232800724aebb01700000a4441bec7108808ca04330119401083a32fc36)) (u 30 17 0x18e74284e5850d10c1105a0546107c15184182f2b10310c114240a8c10706c98410151801ca62a5054095390b00001c444304508881b043302a301095efac06)) (u 34 15 0x25c8f40ab628d01686fb1c42453ece90a145536046f6dce81c9edb9d0704d1e30171edb9d41d1780eb0d00000a4441bec7108808ca002a0119401083a32fc36))) (s 24 (s 48 (s 39 (s 52 (u 30 14 0x355e90a03ee404eb2840180f6c741001c200a80000c44334b4118595b4249c2d41a0595b4223db1d0cc03840424d0090d3a32fc06) (u 30 14 0x639d0a0bcac04eb28410001a454100fac60c0151802a347d90d10c11424430441a0628942c000071110c11422069150cc0a8c042)) (s 52 (u 34 14 0x259ca50a06fb1c42287d88c1800000a4444d1e3104008ca002a1780eb0d08c1250461bec71091afb0706809723c1393478c4330119401083a32fc36) (s 53 (s 58 (u 34 14 0x259ca50a06fb1c42287d88c1a93478c4100232800a85e03ac342304941180000a4441bec71091afb0707409723c1393478c4330119401083a32fc36) (u 32 15 0x4ab542832433422a939c8301f2bb4103243307403f4802a0d1f64360921840c6ba444041279b42c00004c44324334241f2bb43301fa40426ba44402)) (u 29 13 0x84d4282cada113db1d00259b1060070802a1333206030fd0d97a340d0421842c000062218efc1a8b2b68480384042)))) (s 37 (s 56 (s 55 (u 29 16 0x426a144ad4504b09580b52b5106e770b2084ad450840e100552cd88301f72206612b1090cdaa8580000c44c2562113b8590cc07080853402400) (u 14 13 0xc2861b9c2050c885c40a984a211a070507a8605069c2e)) (s 55 (u 29 18 0x109a8512cd883095a8a09612b016a56a20dc070841f95a8a1081c21061ce1c8203ee440c0708038612b1090cdaa8580000c44c2562113b8590cc07080853402400) (s 39 (u 29 15 0x40d811873a00dc39d042000006221dc2c1707dc809c070802a1ce82174b3620c19d160c01f8b4240fc5a110620d0a007080853402400) (s 47 (u 13 7 0x30410b985ee064182858c33) (u 29 14 0x3c3c86c595b06e2cada104b3620c0b2b685c71704283491823275b1010e5ec09c070802a3acf02f0000311007080849d6c402))))) (u 30 13 0x18e74282f2b10312b5105c1ce81040151802a52a441810c1104ae1a260c0092e42c0000711073a043302a3010b9c06400))) (s 28 (s 48 (s 52 (u 34 14 0x259ca50a21f6230604d1e3104008ca002a1780eb0d08c12504609723c0c06fb1c4246bec1c1a06fb1c4224d1e310cc046500420000291103a32fc36) (s 53 (s 58 (u 34 14 0x259ca50a21f62306a4d1e3104008ca002a1780eb0d08c1250460e8cbf0d825c8f0301bec71091afb070741bec710893478c4330119401080000a444) (u 32 14 0x4ab54286ba444001f2bb410a939c83803f4802a0d1f64360921840c324334241279b42c00004c44324334221f2bb43301fa404232433074)) (u 29 14 0x109a850f6c7404966c41c01c200a84ccc8180c3f43631df835108610b00001888595b4222cada1200e101097a340d0f6c7402))) (s 47 (u 13 7 0x4183818c1042e50b30bcc33) (u 29 13 0x834f4282cad82d2f4681780e100547b020464b5a0184b3620e0187e86c0000c442cada111656d0900708084f6c7400))) (s 49 (s 47 (u 34 14 0x298110a037d8e05c5b14680e008ca002a1780eb0d06fb1c424000029111934fe42c95cec41786fb1c4225b14690cc046500428c5c890303a32fc36) (u 29 13 0x834f4282cad82d2f4681780e100552cd88623d8102325ad00c0187e86c0000c442cada111656d0900708084f6c7400)) (s 37 (s 40 (s 41 f (u 28 20 0x230f424364c052364c42e3ee440c0000c44070841f966440007084181187c043bf60460e1041c6907c34364c4201187c0e1c20050595b42207084330384042bd638624443428)) (u 30 17 0x126244281656c19896964324b3630202bc0038612b1074c95e02a4775c1180000c44c2560140c25641e9836b0003ee440c1656d0b8595b42000e10108c25641a)) (u 29 14 0x31ce8510c1104a52a461a1ce800e02a30055eaacc04b25220121823038125c8580001c4439d021982a3010a4d750c4bcac40c)))))) (s 66 (s 42 z (s 37 (s 39 (u 29 15 0x639d0a10c11808bcac04e43046071ce810402a30054a548c348608a1249aeb018125c8580001c448608a111ce810cc151808564a4054) (s 56 (s 41 f (u 34 18 0x1ecded069afb07052000029111afb0742e1ecded0c88401b02a4fffac12a3bc2c0463d9bd81c07b37b41e0e8cbf0d85e03ac344fffac169afb074206bec1d08a4623042801194010825c8f04e)) (s 57 (s 41 f (u 32 20 0xf8b240c7d51505217ac74367d51542e0708041f3936dc0e0708041823f6504a9aa7c0460e10041c11ff4c34a2f4c4287d515420000084449664005a1c2000727d51542207080433038400423936dc04)) (u 29 16 0x1a7e1b21df5074595b81c595b4243d1160415d101180001888877d0708bc742a17e450a21df40e4384540c2cada1100e101080e100542cadc04)))) (u 29 14 0x31ce8512b514045e562064ad45038e740820151802aa54882d4304412a4d7580c092e42c0000e221ce810cc15180841a13054))) (s 37 (s 70 (u 14 10 0x30a1866211984a221285a70814324231c2e) (u 31 15 0x18e710a1c344e024304442470d1381d4a910168935d4420546002a39d0086600019111ee3de001ce8008c049708590c11108815180212f2b040c)) (u 30 15 0x30a20462b5c019934024042f2b1031340240e126250a0311f084054600aa6ba105a2b5c1081497ec0617a841280001c4402a30108ad7042e))))))))))))))))))) (s 45 (s 39 (s 37 (s 46 (s 72 (u 33 14 0x119408291912204637d8e2121bec7016afb33009d2baec410cfef38481780eb0d21d63c84c0000a44437d8e2114aebb10cc08ca00843870fc36) (s 61 (s 62 (u 34 13 0x6fb1c424b1c3d016808ca041478cb742420572c40a4aebb01705e03ac344f92d81e80000a4441bec71088046500420e1c3f0d948aba07c) (s 73 (u 14 10 0x709285a6249410708485c81f20467049433) (u 32 15 0xe0ce40a6aa8b42e2dbbd43403f4841418b694360db57c0600004c446aa8b0923865804a9128f4286aa8b4208c7da07a6aa8b4221c32c05c01fa4042))) (s 62 (u 30 14 0x3ee41f0bcac04e430441692b514344304509073a041096e750000001c4405461050092e07a4304508873a043302a3010926bac06) (s 74 (u 33 14 0x119408297d99804e37d8e02d1bec71092575d88205e03ac34cfef384a43ac781f2322440f46fb1c42295d76219811940108000148883870fc36) (s 75 (u 34 13 0x6fb1c424b1c3d01680000a444023281051e32dd094522ae90a13e4b60964aebb01705e03ac341bec7108a0572c40a0119401083870fc36) (u 32 15 0x2f2b42815ae04332e1a5c042e1a5c0e01b8a09615ae04101efd9c3400004c4403f484142360404e324334223243342401fa40428b25fc0614f8c05c)))))) (s 24 (s 48 (u 30 14 0x3ee50a0092e0462f2b01390c110604304509073a041049aeb0192b51434054610500001c444304508873a043302a3010a5b9d400) (u 30 14 0x3ee50a0092e04643045090bcac04e4ad4417073a041052a441838689830054610500001c444304508873a043302a3010b86ee400)) w)) (u 29 14 0x1f72850092e0465e56027218230110c1181c73a04108608825054610514a9186926bac06a7c620000007110e7408660a8c042)) (s 46 (s 60 (u 33 14 0x119408291912204637d8e2121bec7016a575d88200000a4442f01d61a67f79c1e21d63c84c6fb1c42295d7621981194010afb3308183870fc36) (s 61 (s 62 (u 34 13 0x6fb1c424b1c3d0169e32dd0781780eb0d008ca04144aebb01720572c04e4f92d81e948aba07c1bec71088046500420000291103870fc36) (s 63 (u 33 14 0xdf6388486fb1c05a95d76219c3ac781f2fb33081808ca0414cfef383f1780eb0d2575d88211912204637d8e211011940108000148883870fc36) (u 34 13 0x6fb1c424b1c3d0169e32dd07e4f92d81e948aba4280232810512baec05c815cb01385e03ac341bec71088046500420000291103870fc36))) (s 37 (s 77 (u 14 11 0x1c2421ea85a62694107085c122170c267089433) (s 43 (s 42 (s 75 (s 62 (u 16 12 0x107c342e309a304a1096342020562432185ca4062c342854) (s 76 (u 33 14 0x119408283870fc3695d76219e7f79c262fb3308186fb1c4248758f03e1bec7016a322440f40000a44437d8e21101194010a575d88205e03ac34) (u 13 8 0xa1461390b8c3242b416a12d898))) (s 78 (u 33 14 0x11940829191220961c387e1b4aebb10ccdf6380b57d99840c37d8e21267f79c270bc0758690eb1e426000052221bec7108808ca00852baec410) (s 79 (s 62 (u 13 8 0x83e613a0b509e42e215986589c) (s 80 (u 14 11 0x1c2450cd8a0708685a217087c2259c225041c12) (u 16 12 0x3428504e942ec85414329420309e2c361056485c90a0904a))) (s 62 (u 34 15 0x2b3cc07cb84bb10925443f4330e80810524769140e3c2345030d6d1b05c064fa027825157c34000109112e12ec42222c97f0d81d0100429510fd04247691404) (s 81 (u 15 8 0x7818b0cd84f307c50a830d960848a2) (s 82 (u 13 8 0xa1441690ad0a4619613b14485c) (u 35 14 0x9d3a2140a952ec3691da440b453c5510888d057e1a00b7980a429e2a884878cb750cc0d2f020a00001e4440cd9da09c034bc0108f196ea0819fde705c))))))) (u 30 14 0x3ee50a073a04101ce810ce5b9d054430441681518414430450900001c44024b81e90c1142249aeb0180a8c0424ad450d0bcac40c)) (u 35 14 0x9d3a21401a5e041429e2a884802de601ea4769102d066ced04e00003c88878cb74158cfef382e14f1544223c65ba866034bc01088d057e1a0a952ec36))) (s 62 (u 34 14 0xacf301f0193e807a0e80810508b25fc369510fd040f08d140c91da45010d6d1b05cb84bb012825157c349510fd0cc1d0100420001091124769140e) (s 76 (u 33 13 0x8ca04148c89103d000029112575d88206fb1c05acfef384c1bec7012870e1f86d0eb1e07c95d76219811940108bc0758697d99840c) (s 75 (u 34 12 0x232810503870fc361780eb0d1e32dd098b1c3d01692baec05c4f92d825a0572c04e522ae90a00000a4440119401086fb1c04a) (u 35 13 0x13a74428152a5d86c4682bf0d0f196ea0848ed2205a33fbce0b853c5501283367682700001e444034bc082878cb750cc0697802100b798096))))))) (s 28 (s 48 (s 83 (s 60 (u 33 14 0x119408291912204637d8e2121bec70182575d88219fde70781c387e1b43ac79098000148886fb1c42295d76219811940108bc0758697d99840c) (s 61 (s 62 (u 34 13 0x6fb1c424b1c3d01820572c04e78cb741e12baec0a60e1c3f0d808ca04144f92d81e80000a4441bec71088046500421780eb0d148aba07c) (s 63 (u 33 14 0xdf6388486fb1c0602f01d61a4aebb10433fbce0fc3870fc360465020a46448811a1d63c0f86fb1c42295d7621981194010afb3308180000a444) (u 34 13 0x6fb1c424b1c3d01820572c04e78cb741f92baec0a60e1c3f0d808ca04141780eb0d13e4b607a1bec7108804650042522ae90a00000a444))) (s 62 (u 35 14 0x9d3a03e14f15442491da440c019b3b41388d057e1a1e32dd410016f300f40697810500000f22214f1544223c65ba866034bc0108cfef38530a952ec36) (s 76 (u 33 14 0x119408286fb1c42437d8e030000029112575d88211912207a1c387e1b43ac781f33fbce1306fb1c42295d76219811940108bc0758697d99840c) (s 75 (u 34 13 0x6fb1c424000029112c70f4060815cb01383870fc3678cb742613e4b60960232810512baec0a61bec71088046500421780eb0d148aba428) (u 35 14 0x9d3a21414f15442491da440c019b3b413805bcc04b1e32dd41023415f8680697810500000f22214f1544223c65ba866034bc0108cfef38530a952ec36)))))) (s 53 (u 32 16 0x2f2b42801b8a04612b514363243306a3723a410a939c83803f4841f3243342407e9041603f4841847ced40000004c44324334223b18243301fa40420209e04e) (u 30 16 0x3ee50a0092e0462f2b1030151841852a441ab86898380546107d2b510a60a8c10590c1142417a210400001c444304508873a043302a3010b71d6400))) (s 69 (s 84 (u 30 17 0x10c1142409538119396105ce1a260e06c98410151802a0bcac40c0a8c10739c0640005461060151841f0319d0990c11422206c10cc0a8c04259ac41800001c44) (s 61 (s 62 (u 33 15 0x2e5690d929ff883a613aa07a07e9c8450f5ba50900000b88929ff80a8026ac20a19bbe41f0282308183d6e9422676a6c1c009ab010929ff882c5d15b05a) (s 63 (u 34 14 0x232810516387a4331bec710905e03ac346230f811a4769107e5f98e81f00000a44458e1e90406fb1c4220df638170046500420e1c3f0da2524240c) (u 30 13 0x595b4244eb381e92cd88383befc2283c32436000031100708414773301f8595b42285930138038404250c6d0a238d905a))) (s 62 (u 30 14 0x3ee41f073a0433430450914a91060024b81eb86ee400e1a260e00001c441ce810410c11422054610500a8c0424ad44170bcac40c) (s 85 (u 30 17 0x10c11424206c10cd66b10602f2b1030254e07ae1a260e01518418e701900054600aa0a8c1071396105c0546107c6c98410430450880c6707c02a301080001c44) (u 29 18 0x109a850070841f2cada120fb9103242b6804250343390ada02024b82a8c47c0b8049741d038420c4b3620e00001888595b422359083000e10108254e82c1dfb410))))) (u 30 14 0x3ee50a0092e0464304509386898384ad4422873a041052a441801518414000071110c114221ce810cc0a8c042e1bb9000bcac40c))) (s 44 (s 49 (s 62 (u 32 14 0x2f2b07c01b8a0460eb7340c1921985c2a57103803f4841475a5fc000a548c36a939c8623243342400004c44324334222a57143301fa4042) (s 54 (u 32 14 0x3ee4428024b80461e2cf05a126ba85c1ce8003838689c34ae98ec142f2b040c4304442400006444430444221ce8043302a30042a952e86c) (s 69 (s 63 (u 34 14 0x1bec71091934fe0460df63817008ca006c5b14680e00000a4440e8cbf0d85e03ac34623be81f2573b107e1bec710896c51a43301194010a3172240c) (s 61 (u 32 16 0x1656c4243870fc328e36405a000024448576b428b681e84e3a32fc1412cd8c3470e1f0583870fc1e8363707a3befc08a1656c422c63ae87e00e100423870fc1a) (u 32 14 0x2f2b42801b8a07a0eb7340c1921985c2a57103875a5fc0003f484140a548c36a939c8623243342400004c44324334222a57143301fa4042))) (u 32 14 0x2f2b42801b8a0460eb7340c1921988a2a57103875a5fc0003f484140a548c36a939c8623243342400004c44324334222a57143301fa4042)))) (s 62 (u 29 15 0x3ee41f0125c08cbcac40c52a461a1ce800e218228481518414430460753e3100000038890c1142239d021982a301090c1180926ba862) (s 86 (s 87 (s 61 (u 14 9 0xc2830d185a302083821e98ae30ce862) (u 32 15 0x2f2b4281efd9c342360440c00004c4415ae003803f4841414f8c0ac2e1a5c0e3243342401b8a07a3243342215ae043301fa40422e1a5c048b25f862)) (u 30 16 0x1656d090c0ad04625c4d0c80000c442579d0d09e1b4140fb910312e2605825c4d078b86007c3befc2b0595b4228e3642b8038404225c4d0692ac3862)) (u 30 15 0xfb9428024b8118bcac40c218222b073a00383c59f0201518414295230d3d30d058430450900001c444304508873a043302a3010bd30d416)))) (s 49 (s 62 (u 32 16 0x2f2b07c01b8a0460eb7340c1921985c2662903803f4841f0a548c3607e9005803f48418a939c8623243342400004c44324334222a57143301fa4042799a7c00) (s 69 (s 63 (u 33 16 0x37d8e21248e788118df6380b52baec0380465020f9780eb0d0232800b008ca041800005222464f781f35f60e0fc6fb1c4229a3c621981194010b13cf08183a32fc36) (s 68 (u 30 16 0x10f190338689862314482200001c44037141f8da2a41fa40cf001b454058368a906018e74280d6430d90c1142443045088da2a43302a30108860885c) (s 61 (u 30 13 0x595b4244b36218a46e905a794f01f80000c44522ed0a1406e07a886301383d9a4361656d088f6c708a00e101080708088) (u 32 17 0x2f2b4280a548c360eb7340c01b8a07a26629038a939c8621921985c07e9005803f48418799a7c043243342403f4841f3243342200004c4401fa40422a571433799a7c02)))) (u 32 16 0x2f2b42801b8a0460eb7340c1921988a2662903803f4841f0a548c3607e9005803f48418a939c8623243342400004c44324334222a57143301fa4042799a7c00))) (s 62 (u 29 17 0xfb907c0497023430450914a918685e880380a8c20ffaab301054600b0151841843046075929100800038890c1142239d021982a3010a4d750c4bcac40c) (s 86 (s 87 (s 61 (u 14 9 0xc28302083830d087a62b8c33a18985a) (u 32 17 0x2f2b42801b8a07a1efd9c3411b980382f6bdc0e03f4841f2f6bdc0407e9005803f4841800004c4432433424164a40ac3243342215ae043301fa4042906bf8622360440c)) (u 30 17 0x1172c04229201191b664343ee410317a200ae0708107f804ac000e1001601c20418595b1090691407c06f322b1656c422070810cc0e10042000091101172c0e)) (u 30 16 0x3ee50a0092e0463c59f020a548c3417a200e0151841ffa0950002a30058054610610c11424000071110c114221ce810cc0a8c042218222b0bcac40c)))))))) (s 37 (s 65 (s 39 (u 29 15 0x3ee50a0125c08cbcac04e95a8a024ad45038e7408210c114240a8c20a52a4416a4d7580c04fb4000000e2243045088e7408660a8c042) (s 46 (s 88 (u 14 11 0x1c24211a88262c1410708485c7048c267089433) (s 62 (u 29 17 0x116207c03c2823013ed08259f48092d5ec06382720841c5909009f6160bcac40ca96f02d0546105009f685c0001c44838b2111c1390cc15180852cfa40e) (s 89 (u 14 11 0x1c242119c12504085ca2098b2708487c7089433) (s 42 (s 44 (s 90 (u 14 14 0x82d084661688b23081058507084a9018c0421f185430b8c0e) (s 61 (u 14 12 0x306885c3050c3250a1c1dc2d0c1e305908241e9054) (u 29 17 0xfb9428049703d49aeb0182a3083ebcac40c95a8a0243045090000388873a04330a8c20c52a44168546082c5e88410080e82a4304508815180852b5140e))) (s 43 (s 61 (u 14 13 0xc286129056a1698b2708087a9018c0450c985470b8c0e) (u 29 17 0xfb9428a54882d022c41702a3083ebcac40c8608a120a8c01602a308305e88410a4bf6031ce810cc125c0f534024048608a11000071101518085340240e)) (u 27 19 0x6590158426a14206c433fafa0b4000311038420f892e0b2125c840384016038420c3ee440cdcf780d9b55012816a12007d054a05a84424b90b81c202166d540e))) (s 63 (u 33 14 0x11940829191220461c387e1b4aebb1040df6388499fde707e37d8e0410000291121d63c0f85e03ac3437d8e2114aebb10cc08ca00857d99840c) (s 61 (u 30 13 0x7084141656d09096b404e4b363020834f4288725e150595b082030fd0d8595b4221ec081e8038404200003110bd1a07e) (u 30 14 0x3ee50a0092e07a4ad450d073a0410430450925b9d05443044208bcac40c054610510c114221ce810cc0a8c0420000711126bac06))))))) (s 28 (u 30 14 0x3ee50a0092e0464304509386898384ad4417073a041052a441681518414000071110c114221ce810cc0a8c042e1bb9000bcac40c) (u 31 15 0xfb910a0125c0234304442470d1380849aea170e74001c52a4405a70d1381c1518105000032224304442239d008660a8c0109c40de002f2b040c)))) (u 29 15 0x3ee50a0125c08cbcac40c95a8a024ad45038e7408210c114240a8c20a52a4420a4d7580c04fb4000000e2243045088e7408660a8c042)) (u 29 14 0x1f72850092e0465e562064ad4501256a281c73a041086088250546105295220b526bac06027da0000007110e7408660a8c042)))) (s 35 (s 42 (s 45 (s 21 x (s 21 q (s 21 (u 14 7 0xc3460a8c10901942c2150c33) (s 21 (s 28 (u 29 13 0x7084332cad82d3cd0d000553c8192cd88383ccd0230369d0d9840c05481e74282cada12000031100e10084595b422) (s 49 (u 29 13 0x81e74282cad82d3cd0d000553c8192cd88623ccd0230369d0d9840c05407084332cada12000031100e10084595b422) (s 41 (u 30 16 0x84d10a078c585a5b42a149578ec0045ec10316d0ac21595b108988d70384b3630112cd8c0eb49db091a4f7433816d90b00002444070801096d0ac12) (u 28 16 0x214d4240000c44380e420c46b862380e42e45ec40c4b4b428380e05242fe04610a6c0499e84006baac34070843310a6c0e0708042595b422)))) (s 21 (u 30 13 0x84d4281656c16a645ec003e2890412cd8c081656d0913ce502a6b9190b00000c443fea90cc0708042117b1030595b422) (s 21 (s 43 (u 14 8 0x90a182a811a40650c905630d0854) (s 24 (s 47 (u 15 7 0xf03242f0c3650acd0b1619a854) (u 29 13 0x81e74282cad82d3cd0d00000018880da74363ccd02325da102a59b1060595b424038421981c20108b2b6844c20605e)) (s 46 (u 14 7 0x2854c16985c30d905650cd030) (s 49 (s 47 (u 34 13 0xa6044288a9a890305e03ac340ec4ff0d86fb1c4221bec710900000a44459fb281598fcbe42c5c2da90cc08ca00420df638172492b105e) (u 29 13 0x81e74282cad82d4b362189e6868000da74363ccd02300003110b2b6844595b424038421981c20109840c0bc9768030)) (u 28 14 0x61da40045ec40c2cadc044fa3c342cadc0e380e02a42fe0464b4b428c46b862595b42407084330708042595b4220000c44))))) (s 21 (u 15 8 0x2815216861b2c106858a151619c82a) (s 21 (s 48 (s 47 (u 15 7 0xf03142a2c10685921796198c36) (u 30 13 0xf5934285b42a179656c060ec4ff0012cd8c34595b1088d45f046000091101bccc101556b02837ecc3307080109656c424)) (s 28 (s 39 (u 29 13 0x81e742861030154b3620e1e686800595b4223ccd0230369d0d8553c09c595b424345583001c210cc0e100840000c44) (s 47 J (u 29 13 0x81e74282cad82d4b3620e1e686800595b4223ccd0230369d0d80001888595b424610302f01c210cc0e10084976804e))) (s 49 (s 39 (u 29 13 0x81e742861030154b362189e6868000da74363ccd0230aa78138b2b6844595b424345583001c210cc0e100840000c44) (s 47 J (u 29 13 0x81e74282cad82d4b362189e6868000da74363ccd02300003110b2b6844595b424610302f01c210cc0e10084976804e))) (s 41 (u 30 16 0x84d10a16d0ac125b42a14917b040c5b42b0852cd8c0e1e31616a8467404595b1089578ec026235c0e205b642cb49db091a4f7433070801080002444) (u 28 16 0x214d424595b422c46b8621eb6c344b4b428380e052070843342fe0465d9ac045d9ac0e380e42099e806045ec40c07080420000c44380e42e))))) (s 21 (u 12 2 0x82a854) (s 21 t (s 21 (s 24 (s 47 (u 15 7 0xf0314150c366858a151619c85e) (u 29 13 0x81e74282cad82d25da1029e6868012cd883006d3a1b1e668118b2b6848c20605e2cada1101c210cc0e100840000c44)) (s 48 (s 49 (u 32 13 0x4ab5428324330600047e0303ca1e02a32433424a939c8624c33d40013ce5436045ba42c00004c44324334224096643303f48042) (u 30 13 0x18e7428430441813ce54341c0700a80001c449a6b50010c1142434711030173e42c5b42a1890c11422214d10cc1518042)) (s 49 (s 47 (u 15 7 0x30d9e06282a50a8d0b242f2c33) (u 29 13 0x81e74282cad82d3cd0d000b2b68452cd886206d3a1b1e6681180001888595b4244bb4018308181780e108660708042)) (s 41 (u 30 16 0x84d10a1578ec025b42a14878c585a6235c0a96d0ac214b363039656c42245ec103205b642c000091116d0ac12693dd0cc1c20042a119d012d276c24) (u 28 16 0x214d4244b4b428380e42e99e806045ec40c070843342fe0465d9ac04c46b862380e4205d9ac0e0000c44595b4220708042380e0521eb6c34))))) (s 21 y (s 21 (s 47 r (s 28 (u 29 13 0x7084332cad82d3cd0d00259b1070799a04606d3a1b3081817903ce850595b4244bb4015000031100e10084595b422) (s 49 (u 29 13 0x81e74282cad82d3cd0d00259b10c4799a04606d3a1b308181780e10866595b4244bb4015000031100e10084595b422) (s 41 (u 30 16 0x84d10a078c585a5b42a149578ec005b42b085656c4226235c0e12cd8c044b36303917b040c693dd0ce05b642cb49db0900002444070801096d0ac12) (u 28 16 0x214d4240000c44380e420380e42e45ec40c4b4b428380e05242fe04610a6c0499e84006baac34070843310a6c0ec46b8620708042595b422))))) (s 21 E (s 56 (s 47 r (s 24 (u 29 16 0x2221a0d1656c168b2b68452cd88307b7ca0532e10119110c0e0444341e22218154f3941787a76864595b424000062234f450a00e100853786400) (u 30 16 0x1110d068595b05a1656d0892cd8c083dbe40c0cb84046222181c0444341e1110c0a93ce505e0f4ed0c8595b42400003110d3d142801c2010a645ec00))) (s 57 (s 47 r (s 24 (u 29 13 0x81e742806d3a1b4b3620c1e686800799a0464bb420530818178b2b60b4595b4242cada1101c210cc0e100840000c44) (s 91 (s 29 (u 29 13 0x81e742806d3a1b4b3620e9e686800799a0464bb401830818178b2b60b4595b4242cada1101c210cc0e100840000c44) (s 49 (u 29 13 0xc3f436038401d3e92d001041408ca140030675702f1656c16914ae850595b4242cada114b3621880e100840000c44) (s 41 (u 14 15 0xc3e22da0724148c1f50854245070830217905a306142c5048c33) (u 28 14 0x267a432701c4342d8203ac76a4009e02046a64f42845ec05e595b42e595b4200000c44595b422595b05207080429397862)))) (s 28 (u 29 13 0xda743640f3a144b3620e1e686800799a0464bb401830818178b2b60b4595b4242cada1101c210cc0e100840000c44) (s 92 (s 49 (u 29 13 0x84b7428038422002b5d0da59b10c501534003e35023274200c18c7c0bc595b05a2cada121656d0880e1016c0000c44) (s 41 (u 30 21 0x21344280708110070800b85b42a1492cd8c0e0708107d6d0ac210708106188d703855e3b0012cd8c040e101071656c422b49db09078c585a3ee4103205b642c5b42b049a4f7433070810f80002444) (u 28 16 0x16c142407084400b60c04429a42e429a052a7f8400510e04607080b6595b428429a4206d6cc340b60c0e3ee440c595b422b65b8620000c44))) (s 41 (u 30 15 0x21344285b42a14988d70385b42b087b13fc00595b10896d0ac124b3630d2d276c24b49da16a05b642c45ec1031a4f7433070801080002444) (u 31 19 0x19d47030a4cfe0f1499fc3c2933f16c4457f0c9656c0292cad8420ec4fe8012acbc119499fa0ed267e0b82933f834b2b610b92cd8a1a1c80e85e595b08453b65d0a01c2002100004444))))))) (s 28 (s 43 (u 30 15 0x3d3b4321656c16937864004b3620e0444305632e1011a79ca0724f3941c13ce541d1656d088595b42400003110d3d142801c2010845ec40c) (s 39 (u 29 15 0x1c210ccb2b60b4f34340040f3a144b3620e0f33408c0da7436c206039308181c1840c83a595b4222cada12000031100e100842a9e04e) (s 47 (u 15 7 0xf03061b285668592179619a854) (u 29 13 0xda74362cad82d3cd0d00103ce8512cd88383ccd02330818178b2b6844595b4244bb402701c210cc0e100840000c44)))) (s 49 (s 39 (u 29 15 0x1c210ccb2b60b4f34340040f3a144b362188f33408c0da7436c206039308181c1840c83a595b4222cada12000031100e100842a9e04e) (s 47 (u 15 7 0xf03061b283868592179619a854) (u 29 13 0xda74362cad82d3cd0d00103ce8512cd88623ccd02330818178b2b6844595b4244bb402701c210cc0e100840000c44))) (s 40 (s 71 (s 41 (u 14 14 0x30f888e6169852307dc217048c185072050709083890b1433) (u 28 16 0x214d424380e42ec46b862380e052595b4224b4b42842fe0466baac34380e42045ec40c10a6c040000c440708433070804210a6c0e99e8400)) (s 41 (u 30 15 0x2134428b49da1696d0a852595b10896d0ac2145ec1033b13fc004b3630d16d0ac126235c0e205b642c00009111a4f74330708010ad276c24) (u 32 19 0xb6084322d276c1e4304442e2d27688e4304405243044422538b804643044420b49da0722d276c3c5a4ed41d2d276c1a1c80e838b13bec000000644459c54428054600423471040c38689c34))) (u 30 15 0xf593428595b016bb13fc00595b10892cd8c343517c11ada150505b42a1c16d0ac1d06f320e1656c4240000911037ecc330708010917b040c)))))))))))))))))))) (s 38 (u 28 16 0x84d4285140404492504c514040e562241049254214925412a28042243c64001827c06202142c0000c44a2804245d2a433070804245ec40c) (s 39 (u 29 14 0x31ce8513ce54049e72a071c071042db720b50c114228608a125b42b0182e7c8580001c44080e82a214d10cc2a30084d1c404e) (s 47 (u 15 7 0x30d96083c0c6859217942a2c33) (u 29 16 0xde661706f3213259b181d88d705e8808c2d5267f089e05708d578ec0088afe144b3630103799840712704e0001222070810cc3840085499fc24))))) (s 37 (s 51 (u 28 16 0x84d42851404044925066514040e56224104925421a280424492541243c60541827c06202142c0000c44a2804225d2a433070804245ec40c) (s 41 f (u 29 14 0x429a86d0c110528608a174304508000038894e2e046479520650b6b01ace2a851cdb8054992ca1a430450882a308661518042))) (u 29 13 0x18e7428430460221823038e038820b6dcc34aece02a4304412ada1580c173e42c0000e22214d10cc2a30084d1c440c))) (s 42 (s 45 (s 39 (u 29 14 0x352850173e046430460221823038e038820b6dcc34aece2005b42b01a18228480001c448608a11214d10cc2a30084d1c404e) (s 60 (u 15 8 0x7818c1196082854186cd09a43c2c33) (s 28 (s 46 (s 61 (s 62 (u 15 8 0x40f8a17282d285440f4c1e061b404e) (s 63 (u 15 8 0x7818b0cd42a304660f921f861b2c10) (u 34 13 0x8ca04334c04f0172cfd9405a7ba6b41f80000a4441780eb0d20d5bc04e5003581e94a6da4280ec4ff0d86fb1c4220232801086fb1c424))) (u 34 14 0x124310a023537c34b84bb109000042444924ac503a6bfef410424a45030d893b05c26f63f0da492b1404b84bb108aa600f4330e80801083fea807a)) (u 32 13 0x4fb428324334241921985c76167c002be0d4101079340ca939c838045ba046324334222fd5543303f480420b6dcc3600004c44)) (u 33 13 0x13ec42808b74023324330168df636819a1a07400549ce61a05b42b0d9036ca070c90cc424648662112462150cc1fa4008400012444)))) (u 29 14 0x352850173e0469e72a024f395038e038820101d054b6dc82d5b42b01a18228480001c448608a11214d10cc2a30084d1c440c)) (u 29 14 0x352850173e046430460221823038e038820b6dcc34aece02a5b42b01a18228480001c448608a11214d10cc2a30084d1c440c)))))))
end _IS329_7
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon733 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ remG)
 (q24:0 ≤ 8-remG)
 (q25:0 ≤ 7-g∨0 ≤ g-9∨0 ≤ 5-r∨0 ≤ r-7∨0 ≤ 9-w∨0 ≤ w-11∨0 ≤ 4-k∨0 ≤ k-6∨0 ≤ i-1∨0 ≤ -i-1∨0 ≤ a-1∨0 ≤ -a-1∨0 ≤ e-1∨0 ≤ -e-1∨0 ≤ m-3)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q30:0 ≤ 2*r+i-4*v-w)
 (q31:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 ≤ -v∨0 ≤ a-1)
 (q33:0 ≤ -v∨0 ≤ 1-a)
 (q34:0 ≤ oddM)
 (q35:0 ≤ 1-oddM)
 (q36:0 ≤ H-m+oddM)
 (q37:0 ≤ -u∨0 ≤ r+i-2*g∨0 ≤ H-m-u+1∨0 ≤ 2*H-2*m-2*g+r+i+2∨0 ≤ H-2*r+e+a)
 (q38:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra39:0 ≤ (0)-(g-remG)∨0 ≤ (g-remG)-(16))
 (extra40:0 ≤ (-2)-(r-g)∨0 ≤ (r-g)-(-1))
 (extra41:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra42:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra43:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra44:0 ≤ (2)-(xx0)∨0 ≤ (xx0)-(3))
 (extra45:0 ≤ (8)-(u-remU)∨0 ≤ (u-remU)-(10))
 (extra46:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra47:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra48:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra49:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra50:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra51:0 ≤ (4)-(r-e)∨0 ≤ (r-e)-(6))
 (extra52:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra53:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra54:0 ≤ (0)-(yn)∨0 ≤ (yn)-(1))
 (extra55:0 ≤ (0)-(D+u-g)∨0 ≤ (D+u-g)-(1))
 (extra56:0 ≤ (-2)-(k-g)∨0 ≤ (k-g)-(-1))
 (extra57:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra58:0 ≤ (-1)-(m)∨0 ≤ (m)-(0))
 (extra59:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra60:0 ≤ (1)-(t)∨0 ≤ (t)-(2))
 (extra61:0 ≤ (1)-(xx0)∨0 ≤ (xx0)-(2))
 (extra62:0 ≤ (-1)-(k-g)∨0 ≤ (k-g)-(0))
 (extra63:0 ≤ (3)-(xx0)∨0 ≤ (xx0)-(4))
 (extra65:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra66:0 ≤ (16)-(g-remG)∨0 ≤ (g-remG)-(32))
 (extra67:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra68:0 ≤ (14)-(r-e)∨0 ≤ (r-e)-(16))
 (extra69:0 ≤ (1)-(w-g)∨0 ≤ (w-g)-(2))
 (extra70:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra71:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra72:0 ≤ (3)-(H)∨0 ≤ (H)-(4))
 (extra73:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra74:0 ≤ (1)-(2*k-w)∨0 ≤ (2*k-w)-(2))
 (extra75:0 ≤ (1)-(a)∨0 ≤ (a)-(2))
 (extra77:0 ≤ (-6)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(-4))
 (extra78:0 ≤ (10)-(r-e)∨0 ≤ (r-e)-(12))
 (extra79:0 ≤ (30)-(u-remU)∨0 ≤ (u-remU)-(32))
 (extra80:0 ≤ (26)-(r-e)∨0 ≤ (r-e)-(28))
 (extra81:0 ≤ (32)-(g-remG)∨0 ≤ (g-remG)-(48))
 (extra82:0 ≤ (24)-(r-e)∨0 ≤ (r-e)-(26))
 (extra83:0 ≤ (9)-(D+u-g)∨0 ≤ (D+u-g)-(10))
 (extra84:0 ≤ (30)-(r-e)∨0 ≤ (r-e)-(32))
 (extra85:0 ≤ (48)-(g-remG)∨0 ≤ (g-remG)-(64))
 (extra86:0 ≤ (17)-(D+u-g)∨0 ≤ (D+u-g)-(18))
 (extra87:0 ≤ (46)-(r-e)∨0 ≤ (r-e)-(48))
 (extra88:0 ≤ (64)-(g-remG)∨0 ≤ (g-remG)-(80))
 (extra89:0 ≤ (2)-(2*k-w)∨0 ≤ (2*k-w)-(3))
 (extra90:0 ≤ (5)-(xx0)∨0 ≤ (xx0)-(6))
 (extra91:0 ≤ (13)-(xx0)∨0 ≤ (xx0)-(14))
 (extra92:0 ≤ (4)-(2*k-w)∨0 ≤ (2*k-w)-(5))
 (extra93:0 ≤ (-7)-(k-g)∨0 ≤ (k-g)-(-6))
 (extra94:0 ≤ (2)-(D+u-g)∨0 ≤ (D+u-g)-(3))
 (extra95:0 ≤ (5)-(D+u-g)∨0 ≤ (D+u-g)-(6))
 (extra96:0 ≤ (8)-(xx0)∨0 ≤ (xx0)-(9))
 (extra97:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra98:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1)):False:=by
 exact IntSum73.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 7 (.branch 6 (.leaf e) (.leaf w)) (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf z))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf n)) (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t)))) (.branch 18 (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG))) (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf oddM))))))
  _IS329_7._t
  _IS329_7._p
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,⟨extra39,extra40⟩⟩,⟨extra41,⟨extra42,extra43⟩⟩⟩,⟨⟨extra44,⟨extra45,extra46⟩⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra50,extra51⟩,⟨extra52,⟨extra53,extra54⟩⟩⟩,⟨⟨extra55,⟨extra56,extra57⟩⟩,⟨extra58,⟨extra59,extra60⟩⟩⟩⟩,⟨⟨⟨extra61,⟨extra62,extra63⟩⟩,⟨extra65,⟨extra66,extra67⟩⟩⟩,⟨⟨extra68,⟨extra69,extra70⟩⟩,⟨extra71,⟨extra72,extra73⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra74,⟨extra75,extra77⟩⟩,⟨extra78,⟨extra79,extra80⟩⟩⟩,⟨⟨extra81,⟨extra82,extra83⟩⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩,⟨⟨⟨extra87,⟨extra88,extra89⟩⟩,⟨extra90,⟨extra91,extra92⟩⟩⟩,⟨⟨extra93,⟨extra94,extra95⟩⟩,⟨extra96,⟨extra97,extra98⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem F3PayNon73 {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (floor:m-(m-w)%2≤H)
 (fee:0<u → r+i<2*g → min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)≤H) :
 0≤159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-g%16)+3600*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeF3PayNon730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - ml; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - zero; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - ord; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - gd; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73

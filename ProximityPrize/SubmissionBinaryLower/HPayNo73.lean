import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option linter.all false
set_option Elab.async false
section ProofsHPayNo73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeHPayNo730 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 (q23:0 ≤ k-a-2*g+2*w∨0 ≤ 2*k-r+2*w)
 (q25:g ≤ 0∧0 ≤ g)
 (q26:0 ≤ r+i-w)
 (q28:0 ≤ -v∨0 ≤ r-2)
 (q30:0 ≤ -v∨0 ≤ w∨0 ≤ k+w-1)
 (q31:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q32:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q33:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra34:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.var 3) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1))))) (.branch 8 (.leaf (.le (.num 0) (.var 8))) (.branch 9 (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 12) (.var 18)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.num 1) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.var 3) (.var 8)) (.mulL 2 (.var 7))) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.sub (.mulL 2 (.var 3)) (.var 4)) (.mulL 2 (.var 6))))))) (.branch 13 (.leaf (.both (.le (.var 7) (.num 0)) (.le (.num 0) (.var 7)))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.var 4) (.var 0)) (.var 6)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 4) (.num 2)))))))) (.branch 17 (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.var 6)) (.le (.num 0) (.sub (.add (.var 3) (.var 6)) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.var 12) (.var 3)) (.var 4)) (.var 6))) (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 4)) (.var 6)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.sub (.sub (.add (.var 12) (.var 10)) (.var 9)) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.var 5)) (.num 1)))) (.branch 19 (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.sub (.add (.add (.sub (.mulL 800 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 400 (.var 3))) (.mulL 800 (.var 4))) (.mulL 400 (.var 5))) (.mulL 775 (.var 7))) (.mulL 400 (.var 12)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 0))))))))))
  (.step 19 (.sum 12 3 0xc06c08826) (.step 14 (.step 16 (.sum 22 8 0x321068c8026b58070c840032102183c1832008000c24) (.step 11 (.sum 22 9 0x6440e320098640161910012c40ab58070c80202ef06000c24) (.sum 22 9 0x64016320098c840032102ad601c3200806440860f06000c24))) (.step 15 (.sum 21 13 0x2840e782030a1088a08045040c502092810532c03ca0400c800e4cf0605082000c24) (.step 15 (.sum 21 11 0x1900799080c64402322063210499082946404d52006400730783000c24) (.sum 23 11 0x3200792c2030c84021908189610492c20a562404f748012c00724560c001c24)))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,extra34⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo731 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-16)
 (q28:0 ≤ r-g)
 (q34:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q35:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.branch 5 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1)))) (.leaf (.le (.num 0) (.var 8)))))) (.branch 9 (.branch 7 (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 12) (.var 18)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 18)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.var 7) (.num 16)))) (.leaf (.le (.num 0) (.sub (.var 4) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.sub (.sub (.add (.var 12) (.var 10)) (.var 9)) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.var 5)) (.num 1)))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.sub (.add (.add (.sub (.mulL 800 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 400 (.var 3))) (.mulL 800 (.var 4))) (.mulL 400 (.var 5))) (.mulL 775 (.var 7))) (.mulL 400 (.var 12))))))))))
  (.sum 22 13 0xa04108d9000f040614102196404141008a040e6410502840a1730482840c00306028416)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo732 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 (q25:0 ≤ g-16)
 (q28:k ≤ r-w∧r-w ≤ k)
 (q32:u ≤ 0∧0 ≤ u)
 (q33:0 ≤ -v∨0 ≤ r-2)
 (q34:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q35:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra37:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra38:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra39:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra40:0 ≤ (-4)-(m-w)∨0 ≤ (m-w)-(-2))
 (extra41:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra42:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra43:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra44:0 ≤ (-1)-(k)∨0 ≤ (k)-(0))
 (extra45:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra46:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra47:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra48:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra49:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra50:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.sub (.var 0) (.var 1))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 5))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1)))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 13) (.var 0))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 14) (.var 0)))) (.branch 13 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.leaf (.both (.le (.var 4) (.add (.var 14) (.mulL 2 (.var 15)))) (.le (.add (.var 14) (.mulL 2 (.var 15))) (.var 4))))) (.branch 17 (.leaf (.both (.le (.add (.var 8) (.var 13)) (.add (.mulL 2 (.var 14)) (.var 16))) (.le (.add (.mulL 2 (.var 14)) (.var 16)) (.add (.var 8) (.var 13))))) (.branch 18 (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 16))))))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 (.leaf (.both (.le (.var 3) (.sub (.var 4) (.var 6))) (.le (.sub (.var 4) (.var 6)) (.var 3)))) (.leaf (.both (.le (.var 10) (.num 0)) (.le (.num 0) (.var 10))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.sub (.sub (.add (.var 12) (.var 10)) (.var 9)) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.var 5)) (.num 1)))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.sub (.add (.add (.sub (.mulL 800 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 400 (.var 3))) (.mulL 800 (.var 4))) (.mulL 400 (.var 5))) (.mulL 775 (.var 7))) (.mulL 400 (.var 12))))))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 0)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 15))) (.le (.num 0) (.sub (.var 15) (.num 1))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.neg (.num 2)))))))))) (.branch 34 (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 13))) (.le (.num 0) (.sub (.var 13) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 1)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 2))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.var 3) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 1)))))))) (.branch 36 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 2 (.var 3)) (.var 6)))) (.le (.num 0) (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.num 1)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 0))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 4)))))))))))
  (.step 24 (.step 25 (.step 26 (.step 27 (.sum 12 3 0xc0a836c0c) (.sum 22 15 0x190036321084c8408321038c8032c800d1124063210899041e3210699042603309000c2e3210b0c8404)) (.step 28 (.sum 15 9 0xc0438283038c1c340820615018a13140a) (.sum 24 14 0xc842219003878641f19041c4664162584101904202d64085f6030f0c03400cc24000c2e0c842c78640a))) (.step 29 (.step 27 (.sum 12 3 0xc0cc0a836) (.step 21 (.sum 22 10 0xb580a8c84106400e800c2e6400d990032033090c842c32108990400) (.sum 12 3 0x83082ac0a))) (.step 30 (.step 26 (.step 31 (.step 27 (.sum 12 3 0xc0c836c0a) (.sum 25 16 0x23320223310a08cc81c24203e2bc2082bc00d9198078003c2e12101d23310784848108cc41202be120d5108caf0859198034)) (.step 21 (.sum 22 13 0x2d602a641072584106410332003c0030b9904203210880cc246400f8c842c64102990400) (.sum 13 4 0x81a20a9078c1e))) (.sum 14 8 0x3070c10507d030308083a80d140a)) (.step 31 (.step 32 (.sum 14 9 0xc1f303bc0620f14186101c083010c27) (.step 33 (.sum 21 15 0x30bb20850c840e6420d3200f89480cc8404c801e641049900840cc2464211b210b1908439040a) (.sum 23 15 0xb590212c2140c841a19007d1981086401819003c4b0824960100066121904231908583210840061725840a))) (.step 34 (.step 21 (.sum 22 12 0x6400f19004432104000c2e64107f2041864102ad602a033090c842c32108990400) (.sum 12 3 0x82ac0a830)) (.step 33 (.sum 14 8 0x3010c0e611140a5099030610a406) (.sum 23 14 0xc820e25841000185cc8107d6b204190420c80830c81028c801800cc2432007c3210b064211466042))))))) (.step 33 (.step 35 (.sum 22 12 0x6c610a20c0e9610425842288301090846c8109825c240070ba5842c6400c32040a) (.step 36 (.sum 24 12 0x242408af004857841057842268a04646640446640e057c24003c2e57842caf0426af040a) (.step 37 (.sum 22 11 0xc8426b58128c8410321088c80486410000cc240030b8c842c3200c0c840a) (.step 38 (.step 34 (.sum 23 11 0x119900064214000c2e19082032109d6b204190030019848640110642160c8412) (.sum 14 10 0x3011428508dc085048c0e502904c611384a)) (.sum 22 12 0x90900b2040a961042584229090232042664103825c240070ba5842c640133d2404))))) (.sum 22 12 0x9090219040e9610425842264101242042c8109825c240070ba5842c6400c32040a)))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨extra36,extra37⟩,⟨extra38,⟨extra39,extra40⟩⟩⟩⟩,⟨⟨⟨extra41,extra42⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo733 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-16)
 (q28:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q29:0 ≤ 2*r+i-4*v-w)
 (q30:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 ≤ -v∨0 ≤ a-1)
 (q34:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra38:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra39:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra40:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra41:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra42:0 ≤ (16)-(g)∨0 ≤ (g)-(32))
 (extra43:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra44:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra45:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 14 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.branch 13 (.leaf D) (.leaf m)))) (.branch 16 (.branch 15 (.leaf t) (.leaf xx0)) (.branch 17 (.leaf yn) (.branch 18 (.leaf remG) (.leaf remU))))))
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.branch 5 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 8))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 12) (.var 18)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 18)))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.var 7) (.num 16)))) (.branch 11 (.leaf (.both (.le (.var 6) (.sub (.add (.mulL 2 (.var 7)) (.var 8)) (.var 4))) (.le (.sub (.add (.mulL 2 (.var 7)) (.var 8)) (.var 4)) (.var 6)))) (.leaf (.le (.num 0) (.sub (.sub (.add (.mulL 2 (.var 4)) (.var 0)) (.mulL 4 (.var 2))) (.var 6)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.mulL 4 (.var 7)) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 5 (.var 0))) (.num 2)) (.mulL 5 (.var 6))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 8) (.num 1))))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.sub (.add (.add (.sub (.mulL 800 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 400 (.var 3))) (.mulL 800 (.var 4))) (.mulL 400 (.var 5))) (.mulL 775 (.var 7))) (.mulL 400 (.var 12)))))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 2))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.mulL 2 (.var 3)) (.var 6)))) (.le (.num 0) (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.num 0)))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 1))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.sub (.num 8) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 10))))) (.leaf (.alt (.le (.num 0) (.sub (.num 16) (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 32))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 1))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 2 (.var 3)) (.var 6)))) (.le (.num 0) (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 0))))))))))
  (.step 15 (.step 16 (.sum 20 11 0xc8410c80206440ac840c64416c840e0cc1200c1c64402c84154a404) (.step 17 (.step 18 (.sum 14 5 0xc0230288229011824) (.step 19 (.sum 25 11 0xfa10400058396fa408aff2066f780987d081c3e801e9696091199061c5c80d5fe415) (.step 20 (.sum 23 9 0x1838280018389600996b2030c840e19003c32104233012190020) (.sum 20 11 0xc841000c1c4a404c840cc8408c840ec801e0c828c8024c8416c8415)))) (.step 21 (.step 19 (.sum 24 11 0x3e8410002c1cea84089c440cc750263e840e38bc1688cc120dac189c44151f4022) (.step 13 (.step 22 (.step 20 (.sum 25 10 0x7d08210d70261f4207036b061d48040afb8283e80160e2f05800583938802a) (.sum 22 12 0x9610427d4159f503119c0246702801c1c9610390741604b062334080940a825828)) (.step 23 (.sum 25 11 0x4e30222080340708263c8e0612c10383078304b04100e76001e4705496005c00341c) (.sum 23 11 0x5ab022d600d025826307818641038bb81719041064080060f054c1c1600141c))) (.sum 22 11 0x25841088305812c189f406a3340896103825c128cd0027d4159600a801c1c))) (.step 13 (.sum 22 12 0x90806a5840864102a5840c9600a99040209704801c1c32008a5841596103a58410) (.sum 23 12 0x48480d5e10223320557801aaf00551990082be09003c1c2240455e1056bc207578410))))) (.sum 21 12 0x6420832102190814c840c642033200799081c0cc120060e3210099082b12404))
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨extra36,⟨extra38,extra39⟩⟩⟩,⟨⟨extra40,⟨extra41,extra42⟩⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem HPayNo73 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4≤j) (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1≤D+u) :
 0≤800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeHPayNo730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - ms; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
 ·refine treeHPayNo731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
 ·refine treeHPayNo732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - ge gd; omega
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
  ·clear * - er gd zd par; omega
 ·refine treeHPayNo733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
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

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNo73

section ProofsZ5PayYes73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes730 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q21:0 ≤ remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ k-a-2*g+2*w∨0 ≤ 2*k-r+2*w)
 (q24:0 ≤ g-1∨0 ≤ -g-1∨0 ≤ -r∨0 ≤ r-2∨0 ≤ -w∨0 ≤ w-2)
 (q25:g ≤ 0∧0 ≤ g)
 (q26:0 ≤ r+i-w)
 (q28:0 ≤ -v∨0 ≤ r-2)
 (q29:0 ≤ -v∨0 ≤ -w)
 (q31:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q33:0 ≤ 15-remY)
 (q38:0 ≤ remT)
 (q39:0 ≤ 1-remT)
 (q40:0 ≤ feeY+8)
 (q41:0 ≤ remY-8∨0 ≤ feeY+4)
 (q42:0 ≤ remY-4∨0 ≤ feeY)
 (q44:0 ≤ -v∨0 ≤ k-1+2*w∨0 ≤ 2*k-2-r+2*w)
 (q45:0 ≤ -v∨0 ≤ 1-2*w-k∨0 ≤ 2*k-2-r+2*w)
 (q50:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra51:0 ≤ (-16)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(0))
 (extra52:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra54:0 ≤ (-2)-(u-z-remU)∨0 ≤ (u-z-remU)-(0))
 (extra55:0 ≤ (12)-(remY-remT)∨0 ≤ (remY-remT)-(16))
 (extra56:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4))
 (extra59:0 ≤ (-6)-(u-z-remU)∨0 ≤ (u-z-remU)-(-4))
 (extra60:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra61:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra63:0 ≤ (-1)-(w)∨0 ≤ (w)-(0))
 (extra64:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra65:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra66:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra71:0 ≤ (0)-(k)∨0 ≤ (k)-(1))
 (extra74:0 ≤ (2)-(m-w)∨0 ≤ (m-w)-(4))
 (extra75:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra81:0 ≤ (0)-(yn)∨0 ≤ (yn)-(1))
 (extra85:0 ≤ (6)-(u-z-remU)∨0 ≤ (u-z-remU)-(8))
 (extra86:0 ≤ (0)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(16))
 (extra87:0 ≤ (2)-(u-z-remU)∨0 ≤ (u-z-remU)-(4)):False:=by
 exact IntSum73.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf n))))) (.branch 18 (.branch 15 (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t))) (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG)))) (.branch 21 (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf feeY))) (.branch 23 (.branch 22 (.leaf remY) (.leaf remN)) (.branch 24 (.leaf remT) (.leaf remO))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.sub (.var 0) (.var 1)))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.branch 8 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 3) (.var 0)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1)))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.both (.le (.var 4) (.add (.var 14) (.mulL 2 (.var 15)))) (.le (.add (.var 14) (.mulL 2 (.var 15))) (.var 4)))) (.branch 15 (.leaf (.both (.le (.add (.var 8) (.var 13)) (.add (.mulL 2 (.var 14)) (.var 16))) (.le (.add (.mulL 2 (.var 14)) (.var 16)) (.add (.var 8) (.var 13))))) (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.var 12) (.var 18)))) (.leaf (.le (.num 0) (.var 18)))) (.branch 19 (.leaf (.le (.num 0) (.sub (.num 1) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.var 3) (.var 8)) (.mulL 2 (.var 7))) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.sub (.mulL 2 (.var 3)) (.var 4)) (.mulL 2 (.var 6))))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.sub (.var 7) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 7)) (.num 1))) (.alt (.le (.num 0) (.neg (.var 4))) (.alt (.le (.num 0) (.sub (.var 4) (.num 2))) (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 2))))))))) (.branch 22 (.leaf (.both (.le (.var 7) (.num 0)) (.le (.num 0) (.var 7)))) (.leaf (.le (.num 0) (.sub (.add (.var 4) (.var 0)) (.var 6)))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.neg (.var 6)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.var 12) (.var 3)) (.var 4)) (.var 6))) (.le (.num 0) (.sub (.add (.sub (.var 12) (.var 3)) (.var 4)) (.var 6))))) (.leaf (.le (.num 0) (.sub (.num 15) (.var 21))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.var 23))) (.branch 29 (.leaf (.le (.num 0) (.sub (.num 1) (.var 23)))) (.leaf (.le (.num 0) (.add (.var 20) (.num 8)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.num 8))) (.le (.num 0) (.add (.var 20) (.num 4))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.num 4))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.var 3) (.num 1)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.sub (.sub (.mulL 2 (.var 3)) (.num 2)) (.var 4)) (.mulL 2 (.var 6)))))))))) (.branch 36 (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.num 1) (.mulL 2 (.var 6))) (.var 3))) (.le (.num 0) (.add (.sub (.sub (.mulL 2 (.var 3)) (.num 2)) (.var 4)) (.mulL 2 (.var 6))))))) (.branch 35 (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1294 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 363 (.var 3))) (.mulL 888 (.var 4))) (.mulL 443 (.var 5))) (.mulL 4 (.var 6))) (.mulL 726 (.var 7))) (.mulL 363 (.var 12))) (.mulL 41 (.var 13))) (.mulL 363 (.var 20)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 16)) (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)) (.num 0))))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.sub (.var 10) (.var 9)) (.var 18)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 9)) (.var 18)) (.num 0)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.num 12) (.sub (.var 21) (.var 23)))) (.le (.num 0) (.sub (.sub (.var 21) (.var 23)) (.num 16))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 4))))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 6)) (.sub (.sub (.var 10) (.var 9)) (.var 18)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 9)) (.var 18)) (.neg (.num 4)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1))))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 2)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 1)))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 3))) (.le (.num 0) (.sub (.var 3) (.num 1))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 0))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 16))) (.le (.num 0) (.sub (.var 16) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.sub (.sub (.var 10) (.var 9)) (.var 18)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 9)) (.var 18)) (.num 8)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)) (.num 16))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.sub (.var 10) (.var 9)) (.var 18)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 9)) (.var 18)) (.num 4)))))))))))
  (.step 31 (.step 35 (.step 19 (.step 38 (.step 39 (.sum 24 19 0x14c180b5c2494d0462d64084ba4147e042b94d04c0b5c3a94d41f55d4100b5c20052416014c1c02941b94d4384a58260b5c0a000c447ba04e) (.step 40 (.sum 24 18 0xcd41b066c1c300412453c0c56a826066c1838bc3ab6ac245d14147df41f38bc205d140219a41622e4087df0508d14043be42b002c44) (.step 42 (.sum 23 18 0x3da0da20c3a16f8240f706220a1556a84eadd8040f7050b7a126264041ec82d6901501ee0e0b18505a481488308058e0f001c44) (.step 32 (.sum 12 2 0x840854) (.step 32 (.step 43 (.sum 23 19 0xa506c0a60e1930465ac8102d7090b5a1519343832683e64c1300a60a55d40016b8741490580a60c3000564910802d70285ae10000c44) (.step 33 (.sum 12 2 0x842854) (.step 33 (.sum 14 6 0x4108c1270238543012856) (.sum 23 20 0xf68368830934242328741207b8311050ab4261c684c1fd090980f7050e5c2119a0544418743d90581ee0e287404add0acfb102910610001c44)))) (.sum 24 20 0x3dc18220c24a238460b7c1244142aa23c38a23c1fa2384c03dc14220c3ab12c025a44080f641603dc1c07b41bbca40456a84078b40a220c20001c44)))))) (.sum 12 3 0xc36c3484c)) (.step 37 (.step 42 (.step 41 (.step 38 (.sum 22 19 0x14c142d7093db846053063dbc382de14bdb84cf6f07c2941b2d7080524160530716b42a2d70eafe40aa1d002d605492209800c44) (.sum 12 3 0xc3684cc34)) (.step 46 (.step 47 (.sum 14 6 0x4178c1290188526170c04) (.step 39 (.sum 12 6 0x84e846c34c1f85285e) (.sum 22 18 0x8128b5c200530719104eb5815014c1800907cb5c3a14905814c145ad0a8b7c242cf02a874020a506cb785e00311287404))) (.step 38 (.sum 24 20 0x7b41b220c20a2384603dc1ca23c38220c3a03dc18a2384ca23c1f0b7c120f641603dc1444142a0b7c0478b40a220c245a440856a826001c44b1285c) (.sum 12 3 0xc3684cc34)))) (.step 32 (.sum 12 2 0x840854) (.step 32 (.step 43 (.step 38 (.sum 23 20 0x528362d7090c9823014c1c326870b590200a60c19304c32683e2d70802920b014c142d68542d70e85ae0555d4026000ad57501000622248840) (.sum 12 3 0xc36c3484c)) (.step 33 (.sum 12 2 0x842854) (.step 33 (.sum 14 6 0x4108c12e151c083012856) (.step 24 (.sum 24 19 0x7b41b220c24a2384603dc1ca23c340b7c1203dc18a23c1f220c200f641603dc1444142a220c3a78b40a5a403056a842626404001c4456ec02) (.step 38 (.sum 23 20 0x298282d7081edc23014c187b78702de0c1edc263dbc1f0528362d70e82920b014c1c2d68542d70917f2052d64084910855750100062255d402) (.sum 12 3 0xc3684cc34)))))) (.step 24 (.sum 24 19 0x7b41b220c24a2384603dc1ca23c340b7c1256ec0203dc18a23c1f220c200f641603dc1444142a220c3a78b40a6264045a403056a840001c44) (.step 38 (.sum 23 20 0x298282d7081edc23014c187b78702de0c2aea013db84c7b783e0a506c5ae1d0524160298385ad0a85ae122fe40aaba808b5902124420000c44) (.sum 12 3 0xc3684cc34)))))) (.sum 12 5 0xc2284a846c34c0a))) (.step 23 (.step 49 (.sum 12 3 0x862c0ec0c) (.step 30 (.step 51 (.step 20 (.sum 12 2 0x828c2a) (.step 20 (.sum 24 19 0x2412220c2003dc1c44102856ec0203dc1821cc1e03dc1407b41b21c83c0f641621c8464b5062220c3a570c0487a02e220c24220c2c001c44) (.step 20 (.sum 12 6 0x82886683c846862c24) (.step 20 (.sum 22 19 0x14c142d708014c1c5ad0a9cfc02053060b5c1e2d70e82941b2d60f0524162d61199340c2d7091cfc04b580b9910282df0b000c44) (.step 20 (.step 48 (.sum 22 15 0x16b42a2d7082874022d7078de8666500f1940469c6188b5c3a05218287404b580b9944243300a000c44) (.sum 22 19 0xb5c242d7080cc4142de182874023310716b42a2d70799841b2d60f0d9862cc1058b58462d70ea87404b580b8cc4182e703000c44)) (.sum 22 18 0x53050b5c200530716b42a053060b5c1e64d0302941b2d60f0524162d61183ec002d709191028b580b8b5c3a9230b000c44)))))) (.step 52 (.step 44 (.sum 22 13 0x148582d70816b42a6ed008b5c1e321038b5c3a2d6198dd8626ed012d602e3310b000c44) (.sum 24 19 0x4434220c2025e41c44142a78f40225e41821cc1e25e4144bc41b004068002412978416220c3a22086629486279140487a02e220858001c44)) (.sum 24 19 0x2412220c2003dc1c44142a56ec0203dc1821cc1e03dc1407b41b21c83c21c8680f6416220c3a220c244b5062570c0487a02e220c2c001c44))) (.step 53 (.step 20 (.sum 12 2 0x828c2a) (.step 20 (.sum 24 19 0x2412220c2003dc1c44102856ec0203dc1821cc1e03dc1407b41b21c83e0f641621c8464b506222083c570c0487a02e220c24220c2c001c44) (.step 20 (.sum 12 6 0x82886a83e846862c24) (.step 20 (.sum 22 19 0x14c142d708014c1c5ad0a9cfc02053060b5c1e2d60f02941b2d60f8524162d61199340c2d7091cfc04b580b9910282df0b000c44) (.step 20 (.step 48 (.sum 22 15 0x16b42a2d7082874022d7078de86a6500f9940469c6188b583c05218287404b580b9944243300a000c44) (.sum 22 19 0xb5c242d7080cc4142de182874023310716b42a2d70799841b2d60f8d9862cc1058b58462d60f287404b580b8cc4182e703000c44)) (.sum 22 18 0x53050b5c200530716b42a053060b5c1e64d0302941b2d60f8524162d61183ec002d709191028b580b8b583c9230b000c44)))))) (.step 52 (.step 44 (.sum 22 13 0x148582d70816b42a6ed008b5c1e321038b583c2d61a8dd8626ed012d602e3310b000c44) (.sum 24 19 0x4434220c2025e41c44142a78f40225e41821cc1e25e4144bc41b00406800241297841622083c22086a29486279140487a02e220858001c44)) (.sum 24 19 0x2412220c2003dc1c44142a56ec0203dc1821cc1e03dc1407b41b21c83e21c8680f641622083c220c244b5062570c0487a02e220c2c001c44))))) (.step 24 (.step 30 (.sum 22 19 0x14c142d708014c1c73f01014c182d70796b42a0a506cb583c2d70e8524162d6118b5c2464d030b7c2c73f00ad60306440b800c44) (.sum 22 19 0x14c142d708014c1c73f01014c182d70796b42a0a506cb583e2d60f0524162d6118b5c2464d030b7c2c73f00ad60306440b800c44)) (.step 30 (.step 36 (.sum 12 3 0x848c0c82e) (.sum 23 19 0x530505ae1055d4040298380530605ae0f16b42a16b0782d70e82920b0b584616b8480a506cc98240b7830aba804b590205ac17000c44)) (.step 36 (.sum 12 3 0x848c0c82e) (.sum 23 19 0x530505ae1055d4040298380530605ae0f16b42a16b07c2d60f02920b0b584616b8480a506cc98240b7830aba804b590205ac17000c44)))))) (.step 23 (.step 49 (.sum 12 3 0xc0c862c0e) (.step 25 (.step 44 (.sum 22 10 0x52160b583e2d60c8c840e376188cc42cb580b9bb4005ad0a800c44) (.sum 22 17 0x242400908001404325060b583e005048b3832325050dd862c91058c941c2d2162d202ea110016b42a64906c00c44)) (.step 19 (.step 44 (.sum 22 12 0x521611bc1013e098b583e2d60c82940e37618ad602e5af000cc42a13f05000c44) (.step 37 (.step 50 (.sum 22 17 0x2941b0990acddc1f601040c8826376128b583e377030ddc2405219052416053070b5832b580b90740037505000c44) (.step 45 (.sum 23 17 0xb58326f085641b07d43a0227182620d0942d60f86ee0628740220d848cf70633d82d33dc1c5ac05cca4162d7a0a000c44) (.step 48 (.sum 21 17 0x294025ac1941b07c7b820c9026834252d60f9bb818b5c1283612325075bd8082742b64832376180018899205a) (.sum 23 17 0x16b42437883828f04063c1316b4202d607c6ed030a3a1537841b3788311ab0137820b5ac02e8d5804a0f05000a22193060)))) (.sum 22 18 0x40c8b4c205ad0a8014042d3078b583e2d2160014123250632441664906cc941c2d212ad202ea11000dd86232505000c44))) (.step 44 (.sum 22 11 0x14858331040b583e2d60c878c0e37618ad602e6ed0016b42a13e09800c44) (.sum 24 16 0xb9c041cfc141cfc1838b83e1690580b9c1238b83245386273e41639f41b1cfc1cb4802ea76c0071742a2d2026002c44))))) (.step 19 (.step 32 (.sum 21 17 0x14c185ae100530716b07c494126ee0664c0bb640805241614a0d8e10504704cb5c24d62004910a89280800c44) (.step 32 (.step 25 (.sum 24 17 0x3dc1816f42003dc1c22083e0b7c12298c0c56a82e5a440803dc1407b41b0b18320f641616f424b12c0044142a0b7c04001c44) (.sum 24 16 0x66c18066c1c38b83e222c12453c0c45382e5a4408066c140cd41b2d204019a41638b832bdfc0071742a222c04002c44)) (.sum 25 17 0x7b418220a1001ed07088207c16f412298a06288e0b969081007b41407b20d82c61003d882c441424b12a0022090a82de808003444))) (.step 32 (.sum 24 17 0x7b41444142007b41844103e16f41253140ca2382eb480401ec4160f641b07b41c0b1826441424add40088242a16f404003444) (.step 32 (.step 25 (.sum 24 17 0x3dc1416f42003dc1822083e0b7c12298c0c56a82e5a44080f641607b41b03dc1c0b183216f424b12c0044142a0b7c04001c44) (.sum 24 16 0x66c14066c1838b83e222c12453c0c45382e5a440819a4160cd41b066c1c2d204038b832bdfc0071742a222c04002c44)) (.sum 25 17 0x7b414220a1001ed06088207c16f412298a06288e0b96908101ec41607b20d81ed070163080441424b12a0022090a82de808003444))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q20,q21⟩,⟨q22,q23⟩⟩⟩,⟨⟨q24,⟨q25,q26⟩⟩,⟨⟨q28,q29⟩,⟨q31,q33⟩⟩⟩⟩⟩,⟨⟨⟨⟨q38,⟨q39,q40⟩⟩,⟨q41,⟨q42,q44⟩⟩⟩,⟨⟨q45,⟨q50,extra51⟩⟩,⟨⟨extra52,extra54⟩,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨extra59,⟨extra60,extra61⟩⟩,⟨⟨extra63,extra64⟩,⟨extra65,extra66⟩⟩⟩,⟨⟨extra71,⟨extra74,extra75⟩⟩,⟨⟨extra81,extra85⟩,⟨extra86,extra87⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes731 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ r-g)
 (q42:0 ≤ feeY+8)
 (q46:0 ≤ H+xx0+1)
 (q47:0 ≤ D+u-z-a-2*g+w+r-4*xx0+e+yn∨0 ≤ D+u-g-H)
 (q50:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY)):False:=by
 exact IntSum73.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf n))))) (.branch 18 (.branch 15 (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t))) (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG)))) (.branch 21 (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf feeY))) (.branch 23 (.branch 22 (.leaf remY) (.leaf remN)) (.branch 24 (.leaf remT) (.leaf remO))))))
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 15)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.branch 9 (.leaf (.both (.le (.var 4) (.add (.var 14) (.mulL 2 (.var 15)))) (.le (.add (.var 14) (.mulL 2 (.var 15))) (.var 4)))) (.leaf (.both (.le (.add (.var 8) (.var 13)) (.add (.mulL 2 (.var 14)) (.var 16))) (.le (.add (.mulL 2 (.var 14)) (.var 16)) (.add (.var 8) (.var 13))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 12) (.var 18))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.num 1) (.var 18)))) (.branch 14 (.leaf (.le (.num 0) (.sub (.var 7) (.num 32)))) (.leaf (.both (.le (.var 9) (.num 0)) (.le (.num 0) (.var 9))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.sub (.var 4) (.var 7)))) (.leaf (.le (.num 0) (.add (.var 20) (.num 8))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 19) (.var 15)) (.num 1)))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.var 12) (.var 10)) (.var 9)) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.mulL 4 (.var 15))) (.var 5)) (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 12) (.var 10)) (.var 7)) (.var 19))))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1294 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 363 (.var 3))) (.mulL 888 (.var 4))) (.mulL 443 (.var 5))) (.mulL 4 (.var 6))) (.mulL 726 (.var 7))) (.mulL 363 (.var 12))) (.mulL 41 (.var 13))) (.mulL 363 (.var 20)))))))))))
  (.step 18 (.sum 22 18 0xa5044924164050183840e125008924182d7080e040c053048238240e1028494081bd06823c146c90119341ed7900000c26) (.sum 24 20 0x44c0c16f4160b1824298c060b1c1c03dc0e0b7c0216f418220c200b1c2203dc1207b41103dc0a0b7c081db41a0b1c145a440456ac1eb12c00001c26))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,q14⟩,⟨q16,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨q19,q20⟩,⟨q22,⟨q25,q26⟩⟩⟩,⟨⟨q28,q42⟩,⟨q46,⟨q47,q50⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes732 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q27:0 ≤ -v∨0 ≤ e-1)
 (q28:k ≤ r-w∧r-w ≤ k)
 (q29:0 ≤ r+i+D-g)
 (q31:0 ≤ n-a-2*g+w+r∨0 ≤ 2*n-2*g+r+i)
 (q32:u ≤ 0∧0 ≤ u)
 (q33:0 ≤ -v∨0 ≤ r-2)
 (q34:0 ≤ remY)
 (q35:0 ≤ 15-remY)
 (q36:0 ≤ remN)
 (q37:0 ≤ 15-remN)
 (q38:0 ≤ remO)
 (q39:0 ≤ 1-remO)
 (q40:0 ≤ remT)
 (q41:0 ≤ 1-remT)
 (q42:0 ≤ feeY+8)
 (q46:0 ≤ feeY-n-e+remN)
 (q47:0 ≤ 13-remN∨0 ≤ feeY-n-e+remN-12)
 (q48:0 ≤ D-n+remO)
 (q49:0 ≤ -remO∨0 ≤ n-1-D)
 (q51:0 ≤ H+xx0+1)
 (q52:0 ≤ D+u-z-a-2*g+w+r-4*xx0+e+yn∨0 ≤ D+u-g-H)
 (q55:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra56:0 ≤ (-2)-(n-g-remO)∨0 ≤ (n-g-remO)-(0))
 (extra57:0 ≤ (-16)-(n+e-g-remN)∨0 ≤ (n+e-g-remN)-(0))
 (extra58:0 ≤ (-16)-(D+2*e-g)∨0 ≤ (D+2*e-g)-(0))
 (extra59:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra60:0 ≤ (-4)-(n-g-remO)∨0 ≤ (n-g-remO)-(-2))
 (extra61:0 ≤ (0)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(16))
 (extra62:0 ≤ (0)-(remY-remT)∨0 ≤ (remY-remT)-(4))
 (extra63:0 ≤ (0)-(k-w)∨0 ≤ (k-w)-(1))
 (extra64:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra67:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra69:0 ≤ (6)-(r-e)∨0 ≤ (r-e)-(8))
 (extra72:0 ≤ (-16)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(0))
 (extra73:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra74:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra75:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2)):False:=by
 exact IntSum73.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf n))))) (.branch 18 (.branch 15 (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t))) (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG)))) (.branch 21 (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf feeY))) (.branch 23 (.branch 22 (.leaf remY) (.leaf remN)) (.branch 24 (.leaf remT) (.leaf remO))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.sub (.var 0) (.var 1)))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.branch 5 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 5))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1)))) (.leaf (.le (.num 0) (.var 8))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 13) (.var 0))))) (.branch 12 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.both (.le (.var 4) (.add (.var 14) (.mulL 2 (.var 15)))) (.le (.add (.var 14) (.mulL 2 (.var 15))) (.var 4)))) (.branch 15 (.leaf (.both (.le (.add (.var 8) (.var 13)) (.add (.mulL 2 (.var 14)) (.var 16))) (.le (.add (.mulL 2 (.var 14)) (.var 16)) (.add (.var 8) (.var 13))))) (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.sub (.var 7) (.num 32)))) (.leaf (.both (.le (.var 9) (.num 0)) (.le (.num 0) (.var 9))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.both (.le (.var 3) (.sub (.var 4) (.var 6))) (.le (.sub (.var 4) (.var 6)) (.var 3))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.add (.var 4) (.var 0)) (.var 12)) (.var 7)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.sub (.var 11) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4))) (.le (.num 0) (.add (.add (.sub (.mulL 2 (.var 11)) (.mulL 2 (.var 7))) (.var 4)) (.var 0))))) (.leaf (.both (.le (.var 10) (.num 0)) (.le (.num 0) (.var 10)))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.le (.num 0) (.var 21)))) (.branch 26 (.leaf (.le (.num 0) (.sub (.num 15) (.var 21)))) (.leaf (.le (.num 0) (.var 22)))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.sub (.num 15) (.var 22)))) (.branch 29 (.leaf (.le (.num 0) (.var 24))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 24)))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 23))))) (.branch 33 (.leaf (.le (.num 0) (.add (.var 20) (.num 8)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.var 20) (.var 11)) (.var 5)) (.var 22))))))) (.branch 37 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.num 13) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.sub (.var 20) (.var 11)) (.var 5)) (.var 22)) (.num 12))))) (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.var 12) (.var 11)) (.var 24)))) (.leaf (.alt (.le (.num 0) (.neg (.var 24))) (.le (.num 0) (.sub (.sub (.var 11) (.num 1)) (.var 12))))))) (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.var 19) (.var 15)) (.num 1)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.var 12) (.var 10)) (.var 9)) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.mulL 4 (.var 15))) (.var 5)) (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 12) (.var 10)) (.var 7)) (.var 19)))))) (.branch 40 (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1294 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 363 (.var 3))) (.mulL 888 (.var 4))) (.mulL 443 (.var 5))) (.mulL 4 (.var 6))) (.mulL 726 (.var 7))) (.mulL 363 (.var 12))) (.mulL 41 (.var 13))) (.mulL 363 (.var 20)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.sub (.var 11) (.var 7)) (.var 24)))) (.le (.num 0) (.sub (.sub (.sub (.var 11) (.var 7)) (.var 24)) (.num 0))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 16)) (.sub (.sub (.add (.var 11) (.var 5)) (.var 7)) (.var 22)))) (.le (.num 0) (.sub (.sub (.sub (.add (.var 11) (.var 5)) (.var 7)) (.var 22)) (.num 0))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 16)) (.sub (.add (.var 12) (.mulL 2 (.var 5))) (.var 7)))) (.le (.num 0) (.sub (.sub (.add (.var 12) (.mulL 2 (.var 5))) (.var 7)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 0))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.sub (.var 11) (.var 7)) (.var 24)))) (.le (.num 0) (.sub (.sub (.sub (.var 11) (.var 7)) (.var 24)) (.neg (.num 2)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)) (.num 16)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 21) (.var 23)))) (.le (.num 0) (.sub (.sub (.var 21) (.var 23)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 1)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 1))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 8))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 16)) (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 21)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 2)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 4) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 5)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 13) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 13) (.var 6)) (.num 2)))))))))))
  (.step 21 (.sum 23 19 0x19b0613a6131acc4071788d745001802071df44219a8375aa0a83360e22e40633482c9d3029df2105d141071787400b139802021df436) (.step 38 (.sum 25 20 0x7b20d96d10b09788302da4042da20905cd07c00689c441442298a0508820a833b81807b41c2208260b690388828412f0416220a1b12f104142f80059c406) (.step 40 (.step 36 (.step 41 (.step 34 (.step 42 (.sum 24 20 0x3dc100f642c03dc180b7c0e0b1c275a84008b4c46e9c408220c4207b41b56a82a03dc1c0b7c040f644a0f604c78a054001c4e5a44062208448b4848) (.step 18 (.step 44 (.sum 23 20 0x88003d90b01ee0c2cd05216384f690092f3c2c5e78484418841ed06eb541503dc1c16f8083d91287b0260b7c0e00389c0f70409542a4ed844) (.sum 12 5 0x858852c38c08844)) (.step 45 (.step 46 (.step 47 (.step 48 (.step 49 (.sum 25 22 0x80bc19a05a03360c39fe14824d84e134c040cd02e2dba09019a83638bc420cd21f24160a80cd838066c100cd211066813026981c19a44a00162725701883e30a920b044) (.step 50 (.sum 13 6 0x10c905241220a90c1044) (.sum 24 22 0x23c1f3fb85a4aa0540f64188b14043fb85c7470241ec41b8824423fbc3e44102a0f641c8b140e3d84223d804c0f64103d844a8bc85e88204400644e0bc062e7f864))) (.sum 24 22 0x3dc100f605a03dc188b48520b1c275a80600f605c6dd82407b41b220c420f643e56a82a03dc1c0b7c040f64220f604c0b7c0e0f644a001c4e5a440612a854ad5044)) (.step 48 (.step 50 (.sum 13 6 0x10c905241220a90c1044) (.sum 25 22 0xf68201ec05a03da0c09541502c684f573c040f602e141a0901ec8364414420f621f08820a80f683816f40e0f621107b013169080c1ec44aa02601000d1388820888b4864)) (.sum 23 21 0x294101480b40a5063240290b3c27dc10c02901728701205241b2d68842910f9ecc1502941c16f0bc291088520260a444a00289d6b10186382a7b3044))) (.step 51 (.sum 12 5 0xc2d866c32824c22) (.sum 24 22 0x3dc105e78666ddc1e03dc188b48525e7c3c5a840062c4265e785c220c4207b41b56a82a03dc1c0b7c040f64220f604c0b7c0e0f644a001c4e5a440612a854ad5044))) (.sum 24 21 0x3dc105e7c126ddc2c5e785a03dc188b48520b1c275a84005e7c30220c4207b41b56a82a03dc1c0b7c040f644a0f604c0b7c0e001c4e5a440612a854ad5044)))) (.sum 24 20 0x3dc10220c3603dc180f642c0b1c275a840078a050001c4e22084407b41b56a82a07840a0b7c040f644a0f604c0b7c0e03dc1c5a440612ac468b4848)) (.sum 24 20 0x3dc100f642c03dc180b7c040b1c27298c0a9aa850001c4e220c4207b41b56a82a03dc1c5a84000f644a0f604c0b7c0e2208525a440612ac46ad5048)) (.step 41 (.step 34 (.step 42 (.sum 26 19 0x2de4049aa90b3a7040826ab0409aac180b790382c642722d30509aac1c220910969040611040aa6aa04c220811000644e4d5506e6aa44a7d53001e28054) (.sum 12 5 0xc0a854852848844)) (.step 43 (.step 42 (.sum 26 20 0x1bf904b77242c0025138cc34361bf907cc1d4185bb8150b8a4063075040c1d41c330c111b66c14278303b07404c330c1210ba85660e906f07444a2783012b0c408) (.sum 26 20 0x1bf904b77242c002513b7cf4361bf907cc1d4182e29018c1d4103075070cc30446d9b0509e0c0ec1d01337cf04842ea15941e05460e906f07444a2783012b0c052)) (.step 18 (.step 42 (.sum 23 19 0x33104198216000c4e1988309ea1505ae138fd85016f0ac2d61106620e0d982a5ac048cc013266a040b5c36330836cc1128d6e000fdc3a) (.sum 25 19 0x110081ec858001c4e01ee0c3a7014816384e0b7c0e01ee08088211007b83856a82a2d201203d8130bcf0910bcc3603da0d83d9128177808712054)) (.sum 23 18 0x6620833042c00189c331061bc0290b5c2716f0ac2d61106620e0d982a5ac80ccc01313d42442dc36330836cc112a41e00350024)))) (.step 52 (.sum 27 20 0x25582822090b016f2070220c1004418300b1909cb48203563f050000c89c22091091166052b1f82a11040980b7901044102917ca8680882836220912811060e563f43a) (.sum 26 20 0x4ab0502de40422090b02de40e0883040220c180b1909c44141b23cc14000644e2209108220c1cac7f00088204c5a4101917505223cd0d088244a4d541a08f343a)))) (.step 41 (.sum 12 5 0xc38c36852c08850) (.step 18 (.step 53 (.sum 12 3 0xc0cc0a86a) (.step 54 (.sum 21 12 0xa4362d70a0ad81844404006272d7109bb0d5c6024222074170016b0a42dc27) (.sum 22 17 0x1404325060b58502d7118c94102d21b000c4e2d71099241b325070dd86ac9105ad202400503a844002d6148b3c27))) (.step 53 (.sum 12 3 0xc0a86ac0c) (.step 23 (.sum 23 19 0xf7042b76000b1c1e1638440f70605be02220c46b4805c2df0391062107b41b07b8382c70b47b20b2208525a40480071391042856a86a) (.sum 24 19 0x3dc10b12c000b1c1e0b1c2203dc180b7c04220c46298c0a0b7c0e220c4207b41b03dc1c0b1c2d0f64162208525a4406001c4e22085056a82e))))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q9,q10⟩⟩,⟨⟨q11,q12⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q25,q26⟩,⟨q27,q28⟩⟩⟩,⟨⟨q29,⟨q31,q32⟩⟩,⟨⟨q33,q34⟩,⟨q35,q36⟩⟩⟩⟩⟩,⟨⟨⟨⟨q37,⟨q38,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,q46⟩⟩⟩,⟨⟨q47,⟨q48,q49⟩⟩,⟨⟨q51,q52⟩,⟨q55,extra56⟩⟩⟩⟩,⟨⟨⟨extra57,⟨extra58,extra59⟩⟩,⟨⟨extra60,extra61⟩,⟨extra62,extra63⟩⟩⟩,⟨⟨extra64,⟨extra67,extra69⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes733 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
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
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q27:0 ≤ -v∨0 ≤ e-1)
 (q28:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q29:0 ≤ 2*r+i-4*v-w)
 (q30:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 ≤ -v∨0 ≤ a-1)
 (q32:0 ≤ -v∨0 ≤ 1-a)
 (q34:0 ≤ 15-remY)
 (q39:0 ≤ remT)
 (q40:0 ≤ 1-remT)
 (q41:0 ≤ feeY+8)
 (q42:0 ≤ remY-8∨0 ≤ feeY+4)
 (q45:0 ≤ H+xx0+1)
 (q47:0 ≤ z+a+2*g-w-r+4*xx0-e-yn-D-u∨0 ≤ z+a+g-w-r+4*xx0-e-yn-H)
 (q48:0 ≤ H+g-D-u∨0 ≤ H-g-z-a+w+r-4*xx0+e+yn)
 (q49:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra50:0 ≤ (-2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(0))
 (extra51:0 ≤ (-4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(0))
 (extra52:0 ≤ (0)-(e+u-z-g-remY)∨0 ≤ (e+u-z-g-remY)-(16))
 (extra53:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra54:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra55:0 ≤ (0)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(4))
 (extra56:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra57:0 ≤ (-4)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(-2))
 (extra58:0 ≤ (0)-(remT)∨0 ≤ (remT)-(1))
 (extra59:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra60:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra62:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra63:0 ≤ (8)-(remY-remT)∨0 ≤ (remY-remT)-(12))
 (extra64:0 ≤ (-16)-(e+u-z-g-remY)∨0 ≤ (e+u-z-g-remY)-(0))
 (extra67:0 ≤ (-8)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(-4))
 (extra68:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra69:0 ≤ (0)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(2))
 (extra70:0 ≤ (-1)-(H)∨0 ≤ (H)-(0))
 (extra71:0 ≤ (-2)-(H)∨0 ≤ (H)-(0))
 (extra72:0 ≤ (2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(4))
 (extra73:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra74:0 ≤ (7)-(xx0)∨0 ≤ (xx0)-(8))
 (extra75:0 ≤ xx0-8∨0 ≤ 6-xx0∨0 ≤ xx0-g∨0 ≤ -H-xx0-1)
 (extra76:0 ≤ (-8)-(H)∨0 ≤ (H)-(-6))
 (extra77:0 ≤ (32)-(g)∨0 ≤ (g)-(64))
 (extra78:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra81:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra82:0 ≤ (-4)-(H)∨0 ≤ (H)-(-2))
 (extra83:0 ≤ (6)-(t)∨0 ≤ (t)-(7))
 (extra84:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra85:0 ≤ (4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(8))
 (extra86:0 ≤ (12)-(remY-remT)∨0 ≤ (remY-remT)-(16)):False:=by
 exact IntSum73.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf n))))) (.branch 18 (.branch 15 (.branch 13 (.leaf D) (.branch 14 (.leaf m) (.leaf t))) (.branch 16 (.leaf xx0) (.branch 17 (.leaf yn) (.leaf remG)))) (.branch 21 (.branch 19 (.leaf remU) (.branch 20 (.leaf H) (.leaf feeY))) (.branch 23 (.branch 22 (.leaf remY) (.leaf remN)) (.branch 24 (.leaf remT) (.leaf remO))))))
  (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.sub (.var 0) (.var 1))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 0)) (.var 2)))) (.leaf (.le (.num 0) (.var 5)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.mulL 4 (.var 2))) (.mulL 3 (.var 0))) (.var 1))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 13) (.var 0)))) (.leaf (.le (.num 0) (.var 15))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16))))) (.branch 15 (.leaf (.both (.le (.var 4) (.add (.var 14) (.mulL 2 (.var 15)))) (.le (.add (.var 14) (.mulL 2 (.var 15))) (.var 4)))) (.branch 16 (.leaf (.both (.le (.add (.var 8) (.var 13)) (.add (.mulL 2 (.var 14)) (.var 16))) (.le (.add (.mulL 2 (.var 14)) (.var 16)) (.add (.var 8) (.var 13))))) (.leaf (.both (.le (.var 10) (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6))) (.le (.add (.sub (.add (.var 9) (.var 3)) (.var 4)) (.var 6)) (.var 10))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.var 12) (.var 18)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 18))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.var 7) (.num 32)))) (.leaf (.both (.le (.var 9) (.num 0)) (.le (.num 0) (.var 9)))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.both (.le (.var 6) (.sub (.add (.mulL 2 (.var 7)) (.var 8)) (.var 4))) (.le (.sub (.add (.mulL 2 (.var 7)) (.var 8)) (.var 4)) (.var 6))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.sub (.add (.mulL 2 (.var 4)) (.var 0)) (.mulL 4 (.var 2))) (.var 6)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.mulL 4 (.var 7)) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 5 (.var 0))) (.num 2)) (.mulL 5 (.var 6)))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 8) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.num 15) (.var 21)))) (.leaf (.le (.num 0) (.var 23))))) (.branch 31 (.branch 30 (.leaf (.le (.num 0) (.sub (.num 1) (.var 23)))) (.leaf (.le (.num 0) (.add (.var 20) (.num 8))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.num 8))) (.le (.num 0) (.add (.var 20) (.num 4))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.var 19) (.var 15)) (.num 1)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.var 9) (.var 8)) (.mulL 2 (.var 7))) (.var 6)) (.var 4)) (.mulL 4 (.var 15))) (.var 5)) (.var 16)) (.var 12)) (.var 10))) (.le (.num 0) (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.var 9) (.var 8)) (.var 7)) (.var 6)) (.var 4)) (.mulL 4 (.var 15))) (.var 5)) (.var 16)) (.var 19))))))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 19) (.var 7)) (.var 12)) (.var 10))) (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.var 19) (.var 7)) (.var 9)) (.var 8)) (.var 6)) (.var 4)) (.mulL 4 (.var 15))) (.var 5)) (.var 16))))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1294 (.var 0)) (.mulL 1452 (.var 2))) (.mulL 363 (.var 3))) (.mulL 888 (.var 4))) (.mulL 443 (.var 5))) (.mulL 4 (.var 6))) (.mulL 726 (.var 7))) (.mulL 363 (.var 12))) (.mulL 41 (.var 13))) (.mulL 363 (.var 20))))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))) (.num 0))))))) (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 7)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 7)) (.var 21)) (.num 16))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))) (.num 4)))))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))) (.neg (.num 2))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 23))) (.le (.num 0) (.sub (.var 23) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 8))) (.le (.num 0) (.sub (.var 8) (.num 1))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 1)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.num 8) (.sub (.var 21) (.var 23)))) (.le (.num 0) (.sub (.sub (.var 21) (.var 23)) (.num 12))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 16)) (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 7)) (.var 21)))) (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.var 10)) (.var 9)) (.var 7)) (.var 21)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))) (.neg (.num 4))))))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 2 (.var 3)) (.var 6)))) (.le (.num 0) (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))) (.num 2)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 0))))))) (.branch 57 (.branch 56 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.var 4) (.var 5))) (.mulL 2 (.var 7))) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.mulL 2 (.var 3)) (.var 6)))) (.le (.num 0) (.sub (.sub (.mulL 2 (.var 3)) (.var 6)) (.num 0)))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.sub (.num 7) (.var 15))) (.le (.num 0) (.sub (.var 15) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.var 15) (.num 8))) (.alt (.le (.num 0) (.sub (.num 6) (.var 15))) (.alt (.le (.num 0) (.sub (.var 15) (.var 7))) (.le (.num 0) (.sub (.sub (.neg (.var 19)) (.var 15)) (.num 1)))))))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.neg (.num 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 32) (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 64)))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1))))))) (.branch 65 (.branch 64 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.neg (.num 2)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 7)))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 4) (.var 3)))) (.le (.num 0) (.sub (.sub (.var 4) (.var 3)) (.neg (.num 1)))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))))) (.le (.num 0) (.sub (.sub (.mulL 3 (.sub (.add (.var 5) (.var 10)) (.var 23))) (.mulL 4 (.var 7))) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.num 12) (.sub (.var 21) (.var 23)))) (.le (.num 0) (.sub (.sub (.var 21) (.var 23)) (.num 16))))))))))))
  (.step 34 (.step 31 (.step 36 (.step 37 (.step 39 (.sum 15 12 0x909d3030e074c1068424129424341268747012616e406) (.step 33 (.sum 25 19 0x99d0757ac84459d40c48020745cd040ebb84220e04a34520418a90497ac848133c1e31521d04ce10860484c007c4648020245cd0b554587917304e) (.sum 25 20 0x133a0eaf59088b3a81813384448020745cd040ebb84220e04a34520418a90497ac848133c1e31521d04ce10860484c007c4648020245cd0b554587917304e))) (.step 40 (.step 33 (.step 41 (.step 42 (.sum 26 16 0x99d074bd6422c2d015283241004cf0841338423fc8120bd605004cf078aa2c3c2f59090302426001f118aa2c2ea0c90b4574c30) (.step 25 (.step 43 (.sum 24 16 0x220c3c7d2c22b6441d5b241e220c2ed7ec105b24215b204255f0567d28507d2c2409a426001c46d7ec2d574c14d03c0c) (.step 44 (.sum 24 18 0x7b41d25e4226a20587174106dfc21236052220c3c88203290005003dc1e25e42403d84209a426001c4671742d6a2429447054795400) (.step 45 (.sum 24 18 0x7b41d25e42230005625e42825e058220c3c88203203dc1e25e4241e905a03d8421e942c09a426001c46220c200ca04a447054795400) (.sum 13 8 0xe1d7085090852c2d6143853c2d)))) (.sum 13 8 0xe1d60cb842852424614385bc29))) (.step 25 (.step 46 (.sum 24 16 0x2540c4944224e741d273c1e8820324e141023641427384249405c49442409a426001c464e142d220c3c273c2155f400) (.sum 24 17 0x220c3cea3428975422ea941d754c1e88203252e05cea34387548424e105274ec2097542409a426001c469e740c71741407e400)) (.sum 24 18 0x220c3c7d2c287d2c22b6441d5b241e220c2e5ac0327d2c385b204229b852220c207d2c2409a426001c465ac42dd03c0c574c142c3848))) (.step 41 (.step 42 (.sum 26 17 0x26741d2f5908b0b405404ce11283241004cf0841338423fc8120bd605004cf078aa2c3c2f59090302426001f118aa2c2ea0c90b4574c30) (.step 25 (.step 43 (.sum 24 17 0x220c3c7d2c22b6441d5b241e5b2044220c2ed7ec105b24215b204255f0567d28507d2c2409a426001c46d7ec2d574c14d03c0c) (.step 44 (.sum 24 19 0x7b41d25e42203d8446a20587174106dfc21236052220c3c88203290005003dc1e25e42403d84209a426001c4671742d6a2429447054795400) (.step 45 (.sum 24 19 0x7b41d25e42203d84430005625e42825e058220c3c88203203dc1e25e4241e905a03d8421e942c09a426001c46220c200ca04a447054795400) (.sum 13 8 0xe1d7085090852c2d6143853c2d)))) (.sum 13 8 0xe1d60cb842852424614385bc29))) (.step 25 (.step 46 (.sum 24 17 0x2540c4944224e741d273c1e2738448820324e141023641427384249405c49442409a426001c464e142d220c3c273c2155f400) (.sum 24 18 0x220c3cea3428975422ea941d754c1e75484488203252e05cea34387548424e105274ec2097542409a426001c469e740c71741407e400)) (.sum 24 19 0x220c3c7d2c287d2c22b6441d5b241e5b2044220c2e5ac0327d2c385b204229b852220c207d2c2409a426001c465ac42dd03c0c574c142c3848)))) (.step 33 (.sum 22 19 0x7b41d3cd0a25e422d390328740e8250425e4248830f3a30503cd0e03dc1e2d70803d84226909801c46a1d0120942d1441299a406) (.sum 22 20 0x1ed074f342897908b4e40c0f61128740e8250425e4248830f3a30503cd0e03dc1e2d70803d84226909801c46a1d0120942d1441299a406)))) (.step 25 (.step 38 (.step 37 (.step 33 (.sum 24 19 0x17141d71a42286a03244740e71a41022cc211df04807c04a17441271a4240b8c1e17443a0b88421ce426004c4644740471a42d661c3c9ea400) (.sum 24 20 0x17141d71a42286a0320b884444740e71a41022cc211df04807c04a17441271a4240b8c1e17443a0b88421ce426004c4644740471a42d661c3c9ea400)) (.step 47 (.step 48 (.sum 13 5 0x1860e146131094c26) (.step 49 (.sum 13 6 0x386dc28e1c6189094c26) (.sum 24 19 0x6e4044d00625ac4224d04380a442c5ac43c3e90484d006014805e5ac4240a441e000c305ca0320a441a0044464d04203cbc2e06e40ef20400))) (.step 33 (.sum 25 20 0x5c60f1b550a154e844aa742436aa1c07a50383d28084458421b9824091c12871a83071a05e8f1019222d07439c84c004c46147e100e350b4cc3879104400) (.sum 25 21 0xb8c1e36aa142a9d08954e8486d5438222c2207a50383d28084458421b9824091c12871a83071a05e8f1019222d07439c84c004c46147e100e350b4cc3879104400)))) (.sum 24 19 0x11e42d44142259c032148c0e1b04201b004c24b0481b003e19941044142407b41e191c2e1ec41607b41a003446148c040f641d44143c9bf400)) (.step 33 (.sum 22 17 0x7b41d97908a1ac0c4bd03a958320f7084158489790903dc1e3c70b83d84226909801c464bd01295c2d8830f316c00) (.sum 22 18 0x1ed0765e42286b0303d8444bd03a958320f7084158489790903dc1e3c70b83d84226909801c464bd01295c2d8830f316c00)))) (.step 33 (.sum 24 17 0x17141d71a4226e640c38d40e82c4100b8c21015c3071a4240b8c1e2d4c2e0b88421ce426004c4638d40482c42d66183e8d8400) (.sum 24 18 0x17141d71a4226e640c0b884438d40e82c4100b8c21015c3071a4240b8c1e2d4c2e0b88421ce426004c4638d40482c42d66183e8d8400))) (.step 31 (.step 41 (.step 38 (.step 36 (.step 43 (.step 44 (.sum 16 12 0x30584c0c1c0e4c10342110524c08285634121c044c2dac06) (.step 37 (.sum 16 12 0x343a4c0c1c0e4c103421104a4c08285634121c044c2dac06) (.step 40 (.sum 13 8 0xe1d704384285242b70a70a1c2d) (.sum 15 10 0xe044c0c30a070a0e17185820ac2128e107c06)))) (.step 37 (.step 44 (.step 33 (.sum 25 19 0x5c5074e348449ea40c05c60f1e5503a2088208c8c211580250e8c120cc387881041238d21202e210839c84c004c463caa0244110b50200b04ce406) (.step 48 (.sum 27 22 0x5c60d1fe7c220e6a83abac10301cd60f25e940eaa28820afab08407b025290884c245e0900b89100ff3e1e29088603fcf8480b88108a63e130016c464bd2809516f0b55f542c1806406) (.step 49 (.sum 27 21 0xb8c1a3fcf8441cd5075758206039ac1e4bd281d54510415f5610abea862245e0900b890a0ff3e1e02e24403fcf8480b88108adee130016c464bd2809516f0b55f561b1806406) (.sum 27 22 0x5c60d1fe7c220e6a83abac10301cd60f25e940eaa28820afab084adec25154e060245e0900b89100ff3e1e3e56c123fcf8480b88108aa70310016c464bd2809516f0b55f542c1806406)))) (.step 39 (.sum 15 12 0x68753030e074c1068432138825284868247012616e406) (.step 42 (.sum 14 7 0xc086150c10b01884830b4c2e) (.step 33 (.sum 23 17 0x7b41d4bc844f1902097a071a441007b84241c15be7027220c3c07b83c9790901ec2109a42600388c4bd010d22168ba054) (.step 50 (.sum 16 12 0x4c082848343a1c0e4c1034214c0c1064ac061c044c2d3412) (.step 45 (.sum 25 20 0xa60d0e2f08819a83ae2e4081eee140e2f08025d0c85000561c5c2c6b441380a488038bc3c03360f0e2f0900a4084343c2c065213000b11865e0b4773054) (.sum 25 19 0xa5068e2e84419a41d71720402910a071781c41bc2d20bc2b734613814888071743c066a0f1c5d09014808444485a0ca2130015118717808443854))))))) (.step 39 (.step 40 (.step 42 (.sum 14 6 0x30c1848b043854a13ac2d) (.step 44 (.sum 13 8 0x4247043843850429704b85b858) (.step 51 (.sum 15 8 0x38747086428085290a870a4c331056) (.step 45 (.step 46 (.sum 13 8 0x424704384385c42970a785bc3a) (.sum 13 8 0xc2e70a385985ac2c212b840856)) (.sum 15 9 0x343a68432168c332848685330326169052))))) (.sum 14 9 0x10502120c0e3041c0c6138c0430b6406)) (.step 33 (.sum 24 17 0x7b41d25e4220ca04a03dc1e25e42817405625e438a2c04e220c3c100c2e25e42403d84248040809a426001c46220c2002ec30) (.step 42 (.sum 23 20 0x29834e2f08bc682a12e84a0cd83c335075eee145d2406717871e8c1382922038bc3ca0085ce2f090290211d141019484c00b119c5e101bcc2d) (.sum 28 21 0xb8c1a1fe7c22098d404044484a039ac1e00b8c2c073541d0fafc281d150560ccdc38ae7e04e02e24401fe7c3c26640541fe7c2402e2042596a408071a4260016c460ccdc20098d40e)))))) (.step 50 (.step 52 (.step 39 (.sum 15 12 0x68753030e074c1068424192427286868247012616e406) (.step 33 (.sum 25 19 0x5c5074e3484486a40805c60f111d038e3482022cc2103e0324950138cc387817441238d21202e210839c84c004c46223a021c690b42e88741df048) (.sum 27 21 0xb8c1a3fcf8441cd507531d204039ac1e2cb281c99910406656108443864a9d409c0b89100ff3e1e09e8c123fcf8480b8810838d2130016c462cb280896af0b466561d07c1048))) (.step 25 (.step 33 (.sum 24 19 0x17141d71a42286a0320b8c1e44740e71a41022cc2107c0649ea400661c3c17441271a4240b88421ce426004c4644740471a42d17443a1df068) (.step 53 (.step 54 (.step 42 (.step 56 (.step 39 (.sum 14 5 0x184e30388709018c04) (.sum 23 19 0xa506b8ba110a442819a83dc5d03a2260838b870148881c5d0f0cd20ec0104e14808465109802a2371740483785b10f02b8ba12417868)) (.step 55 (.step 57 (.step 58 (.sum 12 2 0x874872) (.step 58 (.sum 17 13 0x343a260c070a09880106426080d08450dc48422613250b6d0e81870) (.step 58 (.sum 12 3 0x874c26872) (.step 59 (.step 60 (.sum 17 13 0x4878b43b0419090884c101a10c910050dc7c291a1d1306920a81870) (.sum 26 21 0x7b41a55150881ec43a029019026741e2e6303995c41007b108410006855150f131d0541339075f5c40207b01084bc078003d11aaf4c0463850b49acc2e07b1101545424)) (.sum 28 18 0x19a41d0717422a9360742b1ac282a4dc181d8ac10071743c0de886e2b1a84203a343000cd41e2c0ac260005446071742e47d842d0717424d450876038b870))))) (.sum 21 21 0x2941d5ae110601b0790c8180445ae075f70416b842b5c3c5903919b0099b8255142d0a60f2d70e80188d1c4041660d0ba1b9970a8b5c24)) (.sum 25 19 0xa5068e2e8440a4428066a0f0e2f038889820ea3c020522201c5d0f033483a717424052021065109800a88d22f40420de16910f029c5c06441786e))) (.step 49 (.sum 26 21 0xb8c1a7f9f08873541d0b890a165940e9991040ccac21332b0d8cca862bac10002e24407f9f0f039ac1e7f9f0902e20422d77098016c4659650125abc2d98e80c87c1068) (.step 45 (.sum 25 21 0x12dc0438ba11066907414885012dc0e25e21012f01896bb0a84bc03eadee000291100e2e8780cd41e38ba1202901085fd85802941a002a230b5616af4c064809868) (.sum 24 19 0x2941a71742219a41d0a442838bc0e41bc2d443854ea3c000a444071743c0cd41e7174240a404244485a19442600544638bc04e2e032417868)))) (.sum 12 2 0x86c86a)) (.sum 22 20 0xf61aa20c221ed0767c0320f707981c0ea6f040e2c2112e19310c008830f0a54128830903d84221709801c466070129bc2d38b0e87d868))) (.step 33 (.sum 25 19 0x99d0757ac84459d40c099e0f240103a2e606475dc2110703245cd00154587862a4125eb21204ce10860484c007c4648020245cd0b4d1481062a43a) (.step 61 (.step 21 (.sum 25 21 0x3dc1a551611099d074f820f4133c1e3b9a0752340c98098424018647c820003d9101545878b0ec1255161203d81084bc84c007c463b9a02513f0b597c054c04c3a) (.sum 25 20 0xa60d0e2f08819a83af0007a03360f2f440c96e98423d1864d68a000149100717878b22c121c5e12014810819484c002c463b98152ef30b5c5c810b74c3a)) (.sum 23 21 0x14c1a71784433507597e06066c1e71781d2e80c869210846064401800149101c5e1e08041271784814810865213002c467178092970b55cc3d0d243a))))) (.step 42 (.step 37 (.step 52 (.step 44 (.step 33 (.sum 25 19 0x5c5074e348449ea05405c60f1e5503a2088208c8c211580250e8c1a0cc387881041238d21202e210839c84c004c463caa0244110b50200b04ce406) (.step 39 (.sum 15 12 0x909d2150e074c10684241294343412380930b582c6406) (.sum 27 21 0xb8c1a3fcf8441cd50743e0824039ac1e2cb281c9991040665610844384a4c748100b89100ff3e1e09e8c123fcf8480b8810838d2130016c462cb280896af0b466542c54ea04e))) (.step 40 (.sum 13 8 0xe1d704384284ac2821a3825c2d) (.step 33 (.sum 25 18 0x2e283a71a4224f502a02e3078f2a81c20904847a21423d01622080a0661c3c17e0321c690901710841ce4260026231e550110778404ce406) (.sum 27 21 0xb8c1a3fcf8441cd507575802a039ac1e4bd281c28b4121605e142929858aa280a00b89100ff3e1e0db88643fcf8480b8810805c616071a426002d88c97a5011494e101806406)))) (.step 21 (.step 33 (.sum 25 18 0x2e283a71a42208c03202e30783d281d1e202a147e101c69028ba20d034843888220119870f0e348480b88420e7213001311a5da808348428) (.step 45 (.step 40 (.sum 26 21 0x3dc1a2a8b08826741d0172190133c1e2634142a8a02a045708165940a2f441a0115c3897a50080f64402a8b0f0aa2c2403d810803dc2c0979098007c4697a501020bc28) (.sum 13 8 0xc2821930b5c2043470e3859c28)) (.step 40 (.sum 25 21 0x3dc1a551611099d07561d824133c1e3b9a07513f0b5545878c04c2160261d1006129f208040f64403e082832f80a81ec08548d05a12f213001f11ae06808aa2c24) (.sum 23 21 0x14c1a71784433507440209066c1e71781d2970b5c5e1e0d24211a48741181290060105244065f0a8ae6140290214ba05a19484c00b11ac620238bc24)))) (.sum 12 2 0x85482a))) (.step 48 (.sum 13 5 0x18604256133850c26) (.step 49 (.sum 13 6 0x385084ae1c618b86cc26) (.step 60 (.sum 13 5 0x878e14e18b0c0852) (.sum 13 6 0x385084ae1c613386c878))))) (.step 25 (.step 45 (.step 51 (.sum 15 9 0x186620c92169a102848687130b1a144854) (.step 37 (.step 52 (.step 44 (.sum 15 9 0x30589818619a608104a50d130b5a10b412) (.step 33 (.sum 24 18 0x7b41d25e4220ca06403dc1e1e905a220c2088203230004825e058795400220c3c25e42403d84209a426001c461e942c25e428447054) (.step 40 (.sum 26 20 0xf7068aa2c22099d07405c86404cf07898d0500457082a8a0322f4412011585897a50000f64402a8b0f0aa2c2403d810825e426001f11803dc2c082f0a1659054) (.sum 13 8 0xc2821930b5c204246163859c28)))) (.step 33 (.sum 24 18 0x7b41d0ca06425e42230006803dc1e1e905a25e428882032795400220c3c25e42403d842220c2009a426001c461e942c44705425e438) (.sum 24 20 0x14c1a12e86438bc220cd41d500068066c1e32f05a3ddc28e2e032ca340005244038bc3c38bc2405204238bc200ca426002c46343c2c77305438bc38))) (.step 33 (.sum 24 18 0x7b41d25e4220ca04a03dc1e1e905a220c2088203230004825e438795400220c3c25e42403d84209a426001c461e942c25e428447054) (.sum 24 20 0x14c1a38bc220cd41d12e84a066c1e32f05a38bc20e2e03250004838bc38ca340005244038bc3c38bc240520420ca426002c46343c2c3ddc28773054)))) (.step 33 (.sum 23 17 0x7b41d4bc8440f707897a071a442d07b84241c121e30194084004418789790901ec211a405a13484c00711897a020ba054) (.step 37 (.step 52 (.step 56 (.step 39 (.sum 14 5 0x184e303a4063010870) (.sum 23 19 0xa506b8ba1119a41d14888033507b8ba0741bc2d8870a9c5d0905221471743c82f0910041385202144485a32884c01511b8ba0238b870)) (.sum 15 9 0x1870682530b5a10b43a2095303242d2868)) (.sum 25 19 0xa5068e2e84419a41d052220033507871781c41bc2d221c2a1c5d09014885071743c20bc343a8f00814808444485a0ca213001511a45e808e2e032)) (.step 48 (.sum 13 5 0x1c28c306131094c26) (.step 49 (.sum 13 6 0x3851c36c31212b870c26) (.sum 25 21 0x2941a38ba1106690748308240cd41e1c5e07106f0b5c5c064417848751e01065014814888071743c25e0301c5d09014808444485a25e031001511a45e808443854)))))) (.step 51 (.step 33 (.sum 22 17 0x7b41d9790883dc1e883039a40320f7085070483c619933c008830f25e4240f61089a42600711a20c046910b4ba054) (.step 37 (.step 52 (.step 56 (.step 39 (.sum 14 5 0x184e30388709018c04) (.sum 23 19 0xa506b8ba1119a41d14888033507b8ba07444832e2e848e2e1c05221471743c82f0910041385202119442600a88dc5d0120de16c43854)) (.sum 15 9 0x1870682520c9a10904a50d13032616b43a)) (.sum 25 19 0x1ed06aa8a8444ce41d0f6220099d07b28c81cccd832aa2a123a8e1983d885154543c62343440110183d80844bc426007a2365190118a585acca854)) (.step 48 (.sum 13 5 0x1c28c306131094c26) (.step 49 (.sum 13 6 0x3851c36c31212b870c26) (.sum 25 21 0x7b41aaa2a11133907589082426741eca320733360c988d09154542425e0293a8e1983d888154543c71a03040110183d8084e34062007a2365190118a585acca854))))) (.step 52 (.step 40 (.step 62 (.step 33 (.sum 24 16 0x7b41d25e42203dc1e07503203dc21447054236048795400220c3c25e42403d84209a426001c4688207c07542d25e050) (.sum 24 18 0x14c1a38bc220524280cd41d066c1e05c8327730543d1848ca340005244038bc3c38bc240520420ca426002c46e2e07c04842d38b850)) (.sum 14 7 0xc0820ca87c703086830b8c2d)) (.sum 13 6 0x20a0832433703185a868)) (.step 37 (.step 62 (.step 33 (.sum 24 16 0x7b41d25e42203dc1e1a403203dc21795400220c3c25e42403d84209a426001c4612f0661a442d0ba05488207c107068) (.sum 25 18 0x52834717422052214066907419a83c444832ca32000291100e2e878717424052021065109800a88c38b86620de16910e1538b80f8417868)) (.step 44 (.step 33 (.sum 25 19 0x99d0757ac84462a412099e0f240103a2e606475dc2110702545cd001545878bd6424099c210c0909800f88c9004048b9a169a29020b3a81862a058) (.step 48 (.sum 25 22 0x7b834aa2c22133a0e999e18026783c90040e8b98191d770840a409466784c8b9a0003d9101545878aa2c2407b021120309800f88c90040489ae169a2902094e81875d858) (.step 49 (.sum 23 21 0x14c1a71784433507429220066c1e60081d7440c93a610a74862ba28001490a1c5e1e38bc240a408466f09801623300404b7985a8b9020c6a06274c36) (.sum 23 22 0xa60d38bc2219a83b2030483360f30040eba20649d3084cdc2525e060ba2800149101c5e1e38bc240a408497818801623300404b7985a8b9020c6a06274858)))) (.step 40 (.step 33 (.sum 25 18 0xf683a25e42235120900f7078e2e0646dfc2111b025240014202e800220c3c12f21200f610813484c001c464412041c5d0b4d44874447054) (.sum 25 20 0xa60d0e2f08819a83ab22c1203360f2f440c96e98423d184a7800286b450000a488038bc3c1c5e12014810819484c002c467172042ef30b56e9874773054)) (.step 33 (.sum 24 18 0x7b41d25e4221558643c342038bc0e03dc1e4008588b9850220c3c25e42403d84209a426001c4638bc0430dc08400c2865bc0c8b987c) (.sum 24 21 0x14c1a38bc220cd41d2170646454205e8c0e014c2c066c1e645058e8a85005244038bc3c38bc240520420ca426002c465e8c04516c08697428a46c0ce8a87c))))) (.step 40 (.step 44 (.step 33 (.sum 25 18 0xf683a25e42235121480f7078e2e0646dfc2122382a240014202e800220c3c12f21200f610813484c001c464412041c5d0b446c0a46a2058) (.step 55 (.sum 13 8 0x43770a7065c21c2870b50a5858) (.sum 25 18 0x2983438bc22066a0e81491000cd83c05c8323b982a0e2e1435a28000524281c5e1e0e2f0900a40840ca42600162338b902009085a3d186e))) (.step 26 (.step 33 (.sum 24 17 0x7b41d25e42202704a03dc1e882034447054075428795400220c3c25e42403d84209a426001c46037c201e905007505825d068) (.sum 26 20 0xf7068aa2c22099d07405c84a04cf07803dc2caa280d1659054082f0a25e940003d9100aa2c3c2a8b0900f60420979098007c46045708098d0500456160bd1068)) (.step 46 (.step 33 (.sum 25 18 0xf683a25e42235121480f70792000b871703222382a1b7f08602e800220c3c12f21200f610813484c001c4638ba16a20902046c0a46a243a) (.sum 25 20 0xa60d0e2f08819a83ab22c2903360f3c001717a20647730545ba610eb450000a488038bc3c1c5e12014810819484c002c465de616b8b90207a30a4b74c3a)) (.sum 13 8 0xc2e212b069c2ce1470830b0868)))) (.step 33 (.sum 23 18 0x3da0ea95c284bc8443721281ee0f220c0e8f10a0a570e099e00220c3c4bc8480f61084d213001c464418089610810d6060f2068) (.sum 25 21 0x3dc1a6572142a8b0884ce83a3e804a099e0f2a8b03807b85965a8505dc21c18070001ec880aa2c3c55161203d81084bc84c007c465516022ee108131d8184ba068)))))))))) (.step 33 (.sum 21 18 0x30808ca4229e2060530783081ca441009e182680f93b85d404004d026329090290842941d006232170814885ab5c3c) (.sum 27 22 0xb8a0d3fcf4221cd483b85ed03039aa0f0d7bc0e7c4882016f10c00f60292a9c03e64a785db0110006bde022a9c04c0b88880ff3d0902e202105c443a005a88c9361081e59a16bfcf43c))) (.step 38 (.step 43 (.step 33 (.sum 25 18 0xf683a220c2012f21149e103007b83c5ac41012f2141e550b892a0ac0ca052ae9203097909007b08409a426000e2309790e0b5885a220c3c) (.step 63 (.step 64 (.step 57 (.sum 24 19 0x14c1a0b5c200b5c2219340c014c1e1e44100b5c2828742e8d807249508003c8527464060b5c2446c41c326426000c460b5c381cfc2d0b5c3c) (.sum 24 20 0x2941e16b42016b42239f07eac8c0c39f0443c841016b43c50e42e1568564d3072079052e8c4065268804d4c1c16b42400144616b4383c841a234412)) (.step 58 (.sum 23 19 0x530685ae100b5c2209a83b931030120401e441016b850a1d0b8c982b014c1e0790a5d190185ae1209a07400188c2d70e0e7e168b5c3c) (.step 58 (.sum 25 20 0x14a0e82d708016b845e7607431402118a110002983c1e441036ee140a1d0b830e0ac03c8523a320302d7090c2783064042600062302d70e0fef85a0b5c3c) (.step 58 (.sum 14 6 0xc1d1c1d7031880215a426) (.step 59 (.step 60 (.sum 14 12 0x21e287690308443040c2e215a440b018c083068c12) (.sum 27 21 0xb8c1aa8b785a7f9f0881712142eb040c073583cafab086a8a208122f05657d5098afab0d81712201fe7c3c300c80c0b8810839aa0ea5e940e002d88c7f9f0912f4a0215bd878)) (.sum 25 20 0x14a0e82d708016b84584e074314021184f063cec0ec1e441036ee140a1d0b830e0ac03c8523a320302d709002983c64042600062302d70e0fef85a0b5c3c)))))) (.sum 23 19 0x521f85ae100b5c2205283b84f0300a60f1e4410194850a1d0b8c382b03c852e8c80c2d70900a42102cc2600188c2d70e0f22168b5c3c))) (.step 42 (.step 33 (.sum 23 18 0x3da0ea20c204bc8452e41501ee0f1174104bc850c010ba4aa000ca0526fc80c9790901ec2109a42600388c9790e08ba16a20c3c) (.step 65 (.sum 24 18 0x14c1a38b88238bc220cd41d401854066c1e42e4103d1c2e8d1c000524400520421184060524280ca426002c4638bc24419c2d38bc3c) (.step 52 (.sum 27 20 0x7b8349bfb080551611026741db6c40a804cf078e2e04127f4c28154584897a50b801ee1600f644019ff0a5b4690186ba83400f604215458780979098003e2326fec38) (.sum 25 21 0x3dc1a5dc2102a8b0884ce83a98e854099e0f6d1b00822b104cae4285516122a8b0b807b8580f64401f402912e81a368d8080f604255161e097909800f88cbb8438)))) (.step 25 (.step 51 (.step 45 (.sum 15 9 0x485a684130b142b342830cc414a42a3438) (.step 36 (.step 33 (.sum 26 18 0x99d074aa2c202f59089c5c05a04cf079fb040c2f590a2a8a0321efc1203f205271710b4bd642404ce108302426001f118bd64381e550c0aa2c3c) (.step 39 (.sum 14 6 0xa13a85af031848b0b4c30) (.sum 27 20 0x11f8346343080c68611059b41d1dec0b40b3707865382b1b0ec28c684064ccd813811f22008458521ccd85a634309011f0210586426002388c63430e03b9a1818d0c3c))) (.step 33 (.sum 23 18 0x3da0ecccc204bc8440f61081ee0f1ad048a148519280c8f20331ae05211c8089790904720709a42600388d4290e097a18220c3c) (.sum 27 21 0xb8c1a99938407f9f0882f5a0202e2042073583c1cd5074c688244fabc28cfe4064717019817122019988523fcf84817ad03838d2130016c46999387002e30b09992181fe7c3c)))) (.step 45 (.step 46 (.step 66 (.step 44 (.step 33 (.sum 24 18 0x7b41d25e4226dfc2103dc1e6a20582360848820327954006a241244705425e42403d84209a426001c4671741071742d90005c220c3c) (.sum 24 20 0x14c1a38bc220cd41db74c21066c1eb748583d1884e2e032ca3400052440b22c1277305438bc240520420ca426002c46bd1410bbcc2df0005c38bc3c)) (.step 33 (.sum 24 18 0x7b41d220c2025e4221e942c03dc1e30005625e0588820327954000ca05244705425e42403d84209a426001c4625e4281e905a220c3c) (.step 65 (.sum 24 20 0x14c1abd141038bc220cd41d066c1eb74c3ab22c12e2e032ca3400052440b74c2177305438bc240520420ca426002c463d1884bbcc2df0008238bc3c) (.sum 13 8 0xc417083858856c2c214b85185a)))) (.step 67 (.sum 13 5 0x1886e146131108c26) (.sum 12 3 0xc36886c38))) (.sum 13 8 0xc2e7083858856e14214b87185a)) (.step 36 (.step 33 (.sum 26 16 0x99d076e1d42d2f5908ae1d05a1e550c2a8a032467012317140c04cf078bd642404ce108302426001f118133c2117ac198aa2c3c) (.step 46 (.sum 24 18 0x14c1aceb42d38bc220cd41dcff85a052428287430e2e0323c3848052440a3e40c066c1e38bc240520420ca426002c4638b85c38bc3c) (.sum 13 6 0x20b8c2d42d2123818866))) (.step 33 (.sum 25 17 0x17141d147e101c690886908505d104808c02966180cad7e8000b8c1e38d21202e210839c84c004c461a421c1c681503d20cc661c3c) (.sum 27 20 0x1718343337080ff3e11073541d01718583ebf0a0e8a8240444852ff3c065c6ed000171220039ac1e3fcf8480b8810838d2130016c46199b87099901504c68331fe7c3c))))) (.step 36 (.step 39 (.sum 14 6 0xa13ac2df031848a0c8c30) (.step 33 (.sum 27 17 0x26741d15458402f59088099e0f094505603d28602f590a040202a46e604e07e40a4aa290205eb2120133842060484c001f1185eb21c0aa2c3c) (.sum 25 20 0xa60d0e2f0807178440cd41d03360f0c5c1581468603ddc2817f02a5e881380a488012e8527172040e2f0900a40840ca4260016230e2f0e002985838bc3c))) (.step 26 (.step 33 (.sum 26 17 0x26741d2a8b080bd642204cf0789450482f590a2a8a03471710003f20522f590901338420c09098007c462f590e01e94302010150aa2c3c) (.step 40 (.sum 26 20 0xf7068115c202a8b08826741d04cf078bd1048082f0a2a8a03497a50000f6440017214803dc2c2a8b0900f60420979098007c4604570e098d0505964150aa2c3c) (.sum 29 20 0xd760d1dd4f08094e384410d141d043460f0d3ac120fc1b85129c60344cd120001ae91004f8d0a401aec2c2538e1201ae8108212484c0034c463ba9e1c059650c059c40a04a71c3c))) (.step 62 (.step 33 (.sum 24 18 0x7b41d220c2025e4221e903403dc1e30004825e42888207c7954000ca0521e942c25e42403d84209a426001c4625e438447054220c3c) (.sum 24 20 0x14c1a38bc2038bc220cd41d32f034066c1e5000483ddc28e2e07cca340005244012e852343c2c38bc240520420ca426002c4638bc3877305438bc3c)) (.step 33 (.sum 23 18 0x3da0ea20c204bc844df81f01ee0f11742d4bc850c010ba4aa000ca0529728189790901ec2109a42600388c9790e08b819220c3c) (.step 63 (.step 57 (.step 58 (.sum 12 2 0x874872) (.step 58 (.sum 23 20 0x5283a2d70805ae1117ec183260844a81f3c683a1dbc2d4918504010b8c3a0003c8523268802d70900a60f1ab42600188c2d70e02e8190b5c3c) (.step 58 (.sum 12 3 0x874872c26) (.step 59 (.step 60 (.sum 14 8 0x21e28762110c1a30b24403030c12) (.sum 13 6 0x385184c42970d90f1c38)) (.sum 23 20 0x5283a2d70805ae115fa0743260844a81f3c683b1dbc2d4918504010b8c3a0003c8522fd8302d70900a60f1ab42600188c2d70e02e8190b5c3c))))) (.sum 21 20 0x18616ad70816b8441807e9503e060110598342941d8021761d001640e43c852d5a062770a02983cb5c24006232d70e0ba064b5c3c)) (.sum 21 19 0x521f96b840b5c2214a0eca81f02983c5d42d652144010bb0e8003c852bf6062d7090290842cc26006232d70e0ba064b5c3c))))))))) (.step 33 (.sum 21 18 0x3080885c20652114f10303081ca44104d01f2770ba808002941d09e183290902983c14842006232681314885ab5c3c) (.sum 26 21 0x388c0438d108154542207b010a1fd40c07b10a007b41a4f71040e3403e46f30ba4dc4000e230384ce41d08810c1545424099d0781ec440003d118e3404c4d850b554543c)))) (.step 33 (.sum 24 17 0x17141d71a4226e640c38d40e82c4100b8c212d4c2e8d840066183e0b8c1e71a4240b88421ce426004c4638d40482c42d015c30) (.sum 25 19 0x1ed06aa8a8444ce41db78a0607b10a154581da2c4105516177a310003d888154503e133a0f55150903d80844bc426007a232a8b01336285a08c430))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q9⟩⟩⟩,⟨⟨⟨q10,q11⟩,⟨q12,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,⟨q18,q19⟩⟩⟩⟩⟩,⟨⟨⟨⟨q20,q22⟩,⟨q25,q26⟩⟩,⟨⟨q27,q28⟩,⟨q29,q30⟩⟩⟩,⟨⟨⟨q31,q32⟩,⟨q34,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,⟨q45,q47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q48,q49⟩,⟨extra50,extra51⟩⟩,⟨⟨extra52,extra53⟩,⟨extra54,extra55⟩⟩⟩,⟨⟨⟨extra56,extra57⟩,⟨extra58,extra59⟩⟩,⟨⟨extra60,extra62⟩,⟨extra63,⟨extra64,extra67⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra68,extra69⟩,⟨extra70,extra71⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩,⟨⟨⟨extra76,extra77⟩,⟨extra78,extra81⟩⟩,⟨⟨extra82,extra83⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem Z5PayYes73 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:FlatExactF373 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4≤1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ feeY)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ feeY) :
 0≤1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold FlatExactF373 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeZ5PayYes730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine treeZ5PayYes731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - far; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
 ·refine treeZ5PayYes732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - nder near; obtain ⟨_,_,_,uo,_,_⟩:=near; specialize nder uo; omega
  ·clear * - odd near; obtain ⟨_,_,_,uo,_,_⟩:=near; specialize odd uo; omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine treeZ5PayYes733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh qodd qlo; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73

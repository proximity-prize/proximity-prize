import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree69eb_part0 {k l s a d o z i b R H T v e m π₀ xr rA:ℤ}
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (G:0≤ 2*a+2*i+4*R+m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (t:0≤ -R-T+2*v+rA)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut5:0≤ (0)-(R-1*T+rA))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))))) (.branch 13 (.branch 11 (.branch 10 (.leaf R) (.leaf H)) (.branch 12 (.leaf T) (.leaf v))) (.branch 15 (.branch 14 (.leaf e) (.leaf m)) (.branch 16 (.leaf π₀) (.branch 17 (.leaf xr) (.leaf rA))))))
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 13)))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 10)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 14)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 14)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 2)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 11)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 9))) (.var 13)) (.var 15)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 9))) (.var 14))))) (.branch 14 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 16))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 16))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 9)) (.var 11)) (.mulL 2 (.var 12))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 11)) (.mulL 2 (.var 12))) (.var 17)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 12))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 15)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 15)) (.mulL 4 (.var 14))) (.mulL 4 (.var 7))) (.var 13))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.mulL 2 (.var 14))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 9) (.num 0)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 14)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 9) (.mulL 1 (.var 11))) (.var 17))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 16))) (.le (.num 0) (.sub (.var 16) (.num 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))) (.branch 29 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 10))) (.mulL 8 (.var 12))) (.num 0))))))))
  (.step 27 (.step 23 (.sum 16 14 0x54184402143a34123c0c7c264428c02e4432683674384422540a0c0e) (.step 21 (.sum 17 15 0x390087874ac123e0419018a820b40c7015480b928658c382a1225088f8140c0e) (.step 26 (.sum 17 15 0x590087834243a320937020e81824264214080b908647034721c21089b814140e) (.sum 17 14 0xa83904040a1d0d049b80c3c0c2214720ab805c4432501a1d0e088440c0e)))) (.step 27 (.step 24 (.sum 12 2 0xc28830) (.step 26 (.sum 17 16 0xb2010f068487464125e041d030483c44264214190c8e068e438120a190897814140e) (.step 22 (.step 21 (.sum 15 16 0x88049000a1d3412a8109059e061c26805480b22191836e871108aa050c0e) (.sum 17 16 0x2a0e41010e800143a1a091d0587818442874151c0b08864a034341b1d0e088440c0e)) (.step 22 (.step 24 (.sum 15 16 0x28311009200143a68245059e061c26205900c22191836e871108aa050c0e) (.step 21 (.sum 15 16 0x28311009200143a68245059e061c26805440b22191836e871108aa050c0e) (.step 24 (.sum 17 17 0x541c820239000287434123a0b0f0308850e82a3816700c08864a0346c1b1d0e088440c0e) (.sum 15 16 0x28311009200143a68245059e061c26885040b28184432306dd0e22110c0e)))) (.step 24 (.sum 17 17 0x141c42011d000687494123a0b2b030984c702c6018310c840685836aa1c31089c8141c0e) (.step 21 (.sum 15 16 0x88049000a1d341228109059e061c26805480b22191836e871108aa050c0e) (.step 24 (.sum 17 17 0x541c82021d000287434123a0b0f0308850e82a3816380c08864a034341b1d0e088440c0e) (.sum 17 17 0x141c42011d000687494123a0b2b030984cc4283816380c1886420342c1b550e188441c0e)))))))) (.sum 18 15 0x5c18490084c3a350480c200f020441047030fc26490a0b432880d8b42225028240e)))
  ⟨⟨⟨⟨a7,⟨J,E⟩⟩,⟨⟨d8,d3⟩,⟨w,e0⟩⟩⟩,⟨⟨⟨y,d9⟩,⟨d0,r⟩⟩,⟨⟨d4,G⟩,⟨L,B⟩⟩⟩⟩,⟨⟨⟨h,⟨d1,t⟩⟩,⟨⟨score62,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plusaug33,plusaug55⟩,⟨plusboost63,pluscut5⟩⟩,⟨⟨pluscut8,plusparA⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (J:0≤ H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf uu) (.branch 21 (.leaf zz) (.leaf rA))))))
  (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 2)))) (.branch 11 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))) (.branch 15 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.num 2) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.neg (.var 8))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))) (.leaf (.le (.num 0) (.sub (.var 17) (.neg (.num 4))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.num 4)))) (.leaf (.le (.num 0) (.sub (.neg (.num 4)) (.var 17))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.branch 34 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 32 (.step 22 (.sum 16 15 0xc4021c1c1c44702c4c1634084404642874346436343eac426418340c2c10) (.step 25 (.step 24 (.sum 19 16 0xa08041f07182000cc444b82c5d04932071b428600600c0c9921b0f43eaf88461060ba1700c10) (.step 28 (.step 13 (.sum 14 16 0x3078c0a3111420b058c08503901a50a103290da03850ebc4250b8c10) (.step 13 (.sum 16 12 0x1c0a3420202c34161c086412c01ac4141434603850401410) (.sum 19 18 0x420f104022581431110ca101802c7a82c4b0217a071801a2c850b80c9821b320382087460102a2211a42e))) (.step 24 (.step 19 (.sum 12 7 0xc2a826c22c24c14830c3c) (.sum 17 18 0x348044c1c101309110c82c24227604210390850403030190d0d1086c20384a1f04101c884ec0c)) (.sum 15 15 0x19008a0e0c4420587059e042428506080c861a2436487c2101e213c0c)))) (.sum 17 14 0x208041c1c1622140b0f82c4c046607290a080649c34521b0d0fa3884e418))) (.step 32 (.sum 18 15 0x204020d070842a15110f416470394428570d14436210f0643e2e1023442710602c10) (.sum 16 15 0x8402141c1444341624083c0e44281c063c344436243e88404418240c0c10)))
  ⟨⟨⟨⟨⟨a7,J⟩,⟨d8,n⟩⟩,⟨⟨d3,V⟩,⟨w,e0⟩⟩⟩,⟨⟨⟨y,d9⟩,⟨p,d0⟩⟩,⟨⟨r,f⟩,⟨L,⟨B,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨d2,e2⟩,⟨b4,h⟩⟩,⟨⟨Q,c4⟩,⟨score62,⟨plusaug0,plusaug105⟩⟩⟩⟩,⟨⟨⟨plusaug26,plusaug30⟩,⟨pluscut0,pluscut2⟩⟩,⟨⟨pluscut5,pluscut8⟩,⟨plusparA,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0))
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.branch 2 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 11 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13)))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 22)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 8)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.num 4) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18))) (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 4)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.var 9)) (.mulL 2 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)))))))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.neg (.var 8)))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.sub (.var 22) (.num 2))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 41 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.num 0)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 0)))))))) (.branch 45 (.branch 43 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 22)) (.num 4)))) (.branch 44 (.leaf (.le (.num 0) (.sub (.var 18) (.num 0)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 47 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 21 (.step 29 (.step 27 (.step 34 (.step 39 (.sum 15 11 0x90106100c32205500d9a082c46509c315060d1412) (.sum 18 14 0xb08884060317b9036070615408090ba94100811024483813854560f170ec12)) (.sum 15 10 0x12020c20205500d9a080844588cb14060d1412)) (.step 33 (.step 44 (.sum 14 10 0x9010c2030c902a7001842b140c544160c1a) (.step 44 (.sum 18 16 0x810103420210c8602a57000545e3d0611c0e510b958425112084542e162345c710682c12) (.sum 21 16 0x6820204d0804c0549dc0010a2f17d060088602041440e071310b84f8149d8424222448a160988340ec12))) (.step 33 (.sum 14 4 0x20ea4168108c56) (.step 44 (.step 32 (.step 37 (.sum 18 16 0x1f088ec1c6101b4432071783036130605408190b8784219120e84a4114344543d158ac5c) (.step 37 (.sum 14 8 0x3072432700a040212a4509152058) (.sum 18 18 0xb088ec1c2101b843203178103607061d402090b9d0400a10824483a12ac450e11505456941603c5c))) (.step 32 (.step 37 (.sum 18 16 0x1f088ec1c6101b4432071783036130605408190b8784219120e84a4114344543d158ac5c) (.step 37 (.sum 18 18 0x1f088ec1c6101b44323b0001c5e0c0d84c184f020642ee8100784219120e84a4114344543d158ac5c) (.sum 18 17 0x7c223b0718406d10c81c5e0c0d84c1815020642e74100784219120e84a4114344543d158ac5c))) (.step 32 (.step 34 (.sum 15 16 0xc80850810153c0018bc40d8e0c3408485ce1014212044188c9121e2e3c0c) (.sum 14 8 0x9010c2040a8844711ac504160c1a)) (.step 37 (.sum 18 16 0x1f088ec1c6101b4432071783036130605408190b8784219120e84a4114344543d158ac5c) (.step 37 (.sum 14 8 0x3072432700a040212a4509152058) (.sum 18 18 0xb088ec1c2101b843203178103607061d402090b9d0400a10824483a12ac450e11505456941603c5c)))))) (.step 44 (.sum 17 15 0x410103840443218150b178a06c7c18521732109388ca448222a1216238b8e41a) (.sum 20 15 0x6840409c201302a10c5e1d0362fc1802430104142642e0cc0a5684247c46424488a0582641a)))))) (.sum 15 5 0x4432305490f0c1d2454)) (.step 15 (.sum 17 19 0x9088880c94327815150f028bc7c24560c3c078885c44107a0b1112228a04454222b1d17068348412) (.step 15 (.sum 17 19 0x9088880c94327815150f028bc7c24560c3c078885c4410f20b1112048a04454222b1d17068348412) (.step 29 (.step 28 (.sum 15 17 0x44044864c0a8a2f1c2440713061204240e603d10bb20b44468891d172a0d2412) (.step 45 (.sum 14 4 0x20ea416315a05a) (.step 34 (.sum 15 5 0x20383075011122a1c56) (.step 22 (.sum 13 6 0x3058838e1370a1088c54) (.step 38 (.sum 15 17 0x4404605490f0a2f1c2498309021207301ec82d111a224604ce8b9506a21a2412) (.step 41 (.sum 15 17 0x4404486490f0a2f1c2498309021207301e885d905a223444860a5d172a0d2412) (.step 33 (.sum 17 19 0x490104840b40014160b178e070403a3e0c0b098c810a40e1a172c10948902852282d47171d8347434) (.step 33 (.sum 14 4 0x20ea4168108c56) (.step 27 (.sum 15 14 0x12020c20505940d981c103a584c70216081c466098a14a82d0c1a) (.sum 16 16 0x44042432302a243c145e1c2480364c18301e442e6416804224464448745c541a)))))))))) (.sum 19 18 0x36110c40652864980a94a1e03c5e26848340e8ee0c2101e1285c0d0402a1f424161c890771700a0d13c12)))))
  ⟨⟨⟨⟨⟨a7,⟨d7,J⟩⟩,⟨E,⟨d8,n⟩⟩⟩,⟨⟨w,⟨e0,j⟩⟩,⟨y,⟨d9,p⟩⟩⟩⟩,⟨⟨⟨d0,⟨r,C⟩⟩,⟨f,⟨L,B⟩⟩⟩,⟨⟨c2,⟨d2,e2⟩⟩,⟨a2,⟨b4,h⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨Q,t⟩⟩,⟨c4,⟨c5,c7⟩⟩⟩,⟨⟨a3,⟨old62,plusadv14⟩⟩,⟨plusaug0,⟨plusaug105,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug30,⟨plusaug33,plusaug42⟩⟩,⟨plusaug55,⟨plusaug56,pluscut0⟩⟩⟩,⟨⟨pluscut5,⟨pluscut8,plusparA⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (a3:0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 22))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.sub (.sub (.add (.mulL 3 (.var 9)) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.var 9)) (.mulL 2 (.var 13)))))))) (.branch 37 (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))))) (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.neg (.var 8)))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.sub (.var 22) (.num 2))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.num 0))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 2)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 0))))) (.branch 50 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 22)) (.num 4)))) (.leaf (.le (.num 0) (.sub (.var 18) (.num 0)))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9)))))) (.branch 54 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 26 (.sum 13 6 0x1878c40c1a70bb861462) (.step 52 (.step 48 (.sum 18 19 0x542a39018940e0b0e22034231b1f42ccb062242e0d07a9c12890d9ac5075148245a70180a464a81a3e46a) (.step 42 (.sum 17 19 0xb0a8e8388408d61e020d018d81c18061709048486c6c5012291c151b8b40860d6311519020d03c6a) (.step 42 (.step 19 (.sum 16 16 0x2406343c402628340c6c1c182c2e44122436145024522860346290683c6a2c1a) (.step 36 (.step 46 (.sum 25 22 0x2ec8542abc1c12820444710f02ec04c86e03407123601c10b05f483001c43a4372170e8301040086c9380481c42290aae151b200b878e06088e2310bb11937580d06ba46a) (.step 47 (.sum 20 20 0x442a06c1c68406040261e46c1042c664180443a07c04c641240436160485045078452068547405c2005e08464e646a2641a) (.sum 14 19 0xc1c901b43c20d0c6c7060c2e701241290da0485142452215085ed189068f1aac1a))) (.step 36 (.sum 14 8 0x307243c300a0487140854916a462) (.step 36 (.sum 16 20 0x1c1c4406343c10261034146c3418142e1c04240a64124436504844521854145a10603462a068246a) (.step 17 (.step 37 (.step 51 (.sum 14 8 0x307243c701204a215245a918a066) (.step 51 (.step 44 (.step 46 (.sum 22 21 0x7c2a03b070184082bf0f03a02620b0087b8340071b004c181ef0b8064360191480e8541f2160f405c1ee180afc6203d1901b066b1c1a00ac6a) (.step 47 (.sum 20 20 0x442a06c1c68406040261e46c1042c664180443a07c04c6412404361604a5045078452068547405c2005e08464e646a2641a) (.sum 15 20 0x1839101a21e0826206851b1a0c142ea82510d8c253c5088a4215082f446230cd81a3a35541a))) (.sum 19 19 0x370a81e0001c3c37068371b042162ec18048746f0b9e2091a4366c8a5961605c3001c62368c8f4199383468c6a)) (.sum 12 4 0xc02848866c10))) (.step 37 (.sum 14 8 0x307243c300a04a7140854916a462) (.step 37 (.step 46 (.sum 15 8 0x10442099a01140a4094916902e6068) (.step 39 (.sum 20 19 0x40406128265f4020c0341046c0642c34c1801c3a0c42e37c0a784122b4363a04a1f04e404521d05ca006877c6a27c10) (.sum 17 17 0x1c1c420304088604c7c02123619061c824843640272314108a41854622d701a1c8d4a41a))) (.step 51 (.sum 14 8 0x307243c701204a215245a918a066) (.step 51 (.step 44 (.step 46 (.sum 22 21 0x7c2a03b070184082bf0f03a02620b0087b8340071b004c181ef0b8064360191480e8541f2160f405c1ee180afc6203d1901b066b1c1a00ac6a) (.step 47 (.sum 20 20 0x442a06c1c68406040261e46c1042c664180443a07c04c6412404361604a5045078452068547405c2005e08464e646a2641a) (.sum 15 20 0x1839101a21e0826206851b1a0c142ea82510d8c253c5088a4215082f446230cd81a3a35541a))) (.sum 19 19 0x370a81e0001c3c37068371b042162ec18048746f0b9e2091a4366c8a5961605c3001c62368c8f4199383468c6a)) (.sum 12 4 0xc02848866c10)))))) (.step 37 (.step 46 (.sum 23 22 0x2761509c41c15c810b010f0b001184e8260ef8041400d011a3602842c10e8300290e8282170ad8482de0942311484e02a28e05c5808c4275192c20341d4c6a) (.sum 16 16 0xc2a240620220826146c341884124436104a24504452605c1464746a441a0c10)) (.step 37 (.sum 14 8 0x307243c300a04a7140854916a462) (.step 37 (.step 39 (.step 46 (.sum 20 20 0x1c4061043c2b023118265fc02100340746c0842c1b4180243a1042e34c0a1f412130482984a1c4524c05c10462f20684e46a) (.sum 15 14 0x12031822682c31b0e0c4412486c4138a28245280b8f1a8a0d1c10)) (.sum 18 17 0x1c1c210182023100989c02091b06418410488436201386c502114818543116a4068391a8a41a)) (.step 46 (.sum 23 22 0x2761509c41c15c810b010f0b001184e8260ef8041400d011a3602842c10e8300290e8282170ad8482de0942311484e02a28e05c5808c4275192c20341d4c6a) (.sum 16 16 0xc2a240620220826146c341884124436104a24504452605c1464746a441a0c10)))))))))) (.step 17 (.sum 17 18 0x58548c1c1203590f03044346c4a0c170298824c4365e283114910a964622a32181a2a8d4cc10) (.sum 17 18 0x28548c1c4203590f06046346c4a0c170298824c4365e283114910a964621232181a2a8d4e410))))) (.step 17 (.step 48 (.sum 16 21 0x242a24082822144018341c6c542c4c181c2e2c1e6412543654506452445a886044643068ac6a5c1a143e) (.step 18 (.sum 14 10 0x50f1440c0d1c2c706342ec09345a918b068) (.step 18 (.sum 14 8 0x50f1440c0d1c2c706342ec092462) (.step 42 (.sum 19 20 0xf85455070c2044dc3c02880060d00e3604c180385c19048321b13c500c8a454151462d018609d8c43d19018340ac6a) (.step 42 (.step 46 (.step 19 (.sum 23 22 0x5ba150b441c1dc8103c00897c01324d44016880405e0d03de36172c1802f85cda9048f72290b40541568b405e1802fa3116e464dce0d0d831a8d960d1ee43e) (.step 51 (.step 37 (.sum 14 8 0x307243c701204a215245a918a066) (.step 37 (.sum 14 8 0x307243c300a04a7140854916a462) (.step 37 (.step 39 (.sum 23 21 0xc04061680440de098c82203394020480680c11b00921609dc180098740910b9616052ca04a5f809c3011493c82e10f4629600d059b1a840a1f076c10) (.sum 19 19 0x5b07182031e022508805b00862362441848814210d9f0275bc50608a45a151b22d6005cf00d1511a9e20d2843e)) (.sum 14 8 0x307243c701204a215245a918a066)))) (.step 51 (.sum 25 23 0xc070a88228384da40829f01102280992088805254020e201a072d1b01c485860ac1801c61d07110b860a8a072c45220882a474c1709de8c4603464429c336c301a1b4f8d441543e) (.sum 22 22 0x550710e40606e08801826129100184021900d043c6c0c90b0f04180330e86442e4db0482443615d03104c504391481505403d18a6e0663781a03b43e)))) (.step 39 (.step 37 (.step 47 (.sum 16 15 0x44066416146c1c2c4c18841230244436204e24504452805c305e746a541a) (.sum 20 21 0xec1c6c4061a43c1c4403e0341b46c1442c604180543a3e42e2bc047b412264363a04a4f4506c4520e8541605e3646254068d646a)) (.step 37 (.sum 14 8 0x307243c300a04a7140854916a462) (.step 37 (.step 25 (.sum 15 16 0xc80c50a10193c0218d87061a052c12486ce1290270c5048a44171e353c10) (.sum 14 12 0x408b032d00a41670b1c18504b024c12b04ed16a05c)) (.step 47 (.sum 16 15 0x44066416146c1c2c4c18841230244436204e24504452805c305e746a541a) (.sum 20 21 0xec1c6c4061a43c1c4403e0341b46c1442c604180543a3e42e2bc047b412264363a04a4f4506c4520e8541605e3646254068d646a))))) (.step 25 (.sum 16 14 0xa4061c283032146c341854124436284e6c5044524c5a205c746a6c1a) (.sum 17 19 0x13072080c602260191300888d8642c920c510498049043650275714208a44854922d2017388d5441a)))) (.sum 17 19 0xb0a918382406921e060884880346c4a0c170298824c4365e283114910a944622a32181a2a8d4cc10)))))) (.step 48 (.sum 23 18 0x25820340382317488047f1b17661639e4182ad83c41d02a28a093ab4366c88a101914aec830247068f058d547d068006220ba43e) (.step 46 (.step 37 (.sum 20 20 0x364063643c5a82237440b70340dc6c0a42c3041802c3ab742e5ac04134365a84a27c50364527b05ca30606d462a50686b46a) (.step 37 (.sum 12 9 0xc3c822834c2e84ac50c5a860c62) (.step 37 (.step 36 (.sum 12 2 0x84884a) (.step 36 (.sum 12 4 0xc02c0a84884a) (.step 36 (.step 19 (.sum 16 20 0x44062c003822502644408034146c142c3418842e0c1e54040c0a6c12504844526060c068246a443e) (.sum 17 19 0x290183800e82210131d10220682c6c3e0c450b91808640a72090d0d99090a4528830541a0a8d4743e)) (.step 39 (.step 19 (.sum 15 10 0xe001823604c9100e011c12309501392316068) (.sum 22 21 0x5440620408c348263c91011ec020c00d01546c0610b0514180190e83042e2770285d4120e41207c84a6d013854452390170f2462b581a0ea46a)) (.step 44 (.step 43 (.step 38 (.sum 23 19 0xb410186081116d40230406829f1b060a162b7c1830485c681048b68262264523040ac0641a21d635000c4420688c6090f860a0804fc14) (.step 38 (.sum 28 21 0x37cc4060b50c0e02c98230e1a40202e243854f10340b43c6c2a78c2c4c4341854f142e0e1a04887c604c2d4204e259f4500d8245227af056581205c055f0684c7ec6a001bc4427af43e) (.sum 24 19 0x119c2066c406024c0e0da4401fc03416946c0fe42c5394181fc42e4f004c34a4503c44524660562f206887746a41e41a00244454043e0f5410))) (.step 19 (.sum 13 8 0x4133101068c2e42b21710c1868) (.step 38 (.sum 17 20 0x32031008c104c64405601180d038d8342c3e0c190b838141c42242414130c8a46056582e4e1a218d44c46) (.step 38 (.sum 15 11 0x20884131402306870bb026184e18a0616102e1860) (.sum 18 20 0x7101818220209864400500910341d1b08c2c77061142e07028543652130ec50711492068c51a91446190f81410))))) (.sum 16 18 0x6406544078341c6c4c187c2ec40a1436404e34506452c058c05c7860f068ac6a7c1a543e)))))) (.sum 20 20 0x364063643c5a82237440b70340dc6c0a42c3041802c3ab742e5ac04134365a84a27c50364527b05ca30606d462a50686b46a)))) (.step 39 (.sum 15 14 0x12031822682c31b0e0c4412486c4138a28245280b8f1a8a0d1c10) (.step 19 (.sum 15 13 0x2406104440986361c18882490d8a28245260b8f1a920d0c10) (.step 38 (.sum 16 15 0x6406202208264c021c6c4c181c0aac126436384c6452705cac6a641a1c10) (.step 38 (.sum 16 18 0x240610221026240218340c6c1c181c2e44122436904c204e24502452345a18603c6a2c1a) (.sum 16 15 0x64062022082614021c6c4c181c0a6436a84c3c506452705cac6a641a1c10))))))))))
  ⟨⟨⟨⟨⟨N,⟨a7,d7⟩⟩,⟨J,⟨E,d8⟩⟩⟩,⟨⟨n,⟨V,w⟩⟩,⟨⟨e0,y⟩,⟨a9,d0⟩⟩⟩⟩,⟨⟨⟨r,⟨C,d5⟩⟩,⟨⟨G,W⟩,⟨f,rowX63⟩⟩⟩,⟨⟨L,⟨B,c2⟩⟩,⟨⟨d2,e2⟩,⟨a2,b4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h,⟨b1,d1⟩⟩,⟨⟨Q,t⟩,⟨a3,old62⟩⟩⟩,⟨⟨score61,⟨score62,plusadv12⟩⟩,⟨⟨plusadv14,plusaug0⟩,⟨plusaug105,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug30,⟨plusaug33,plusaug42⟩⟩,⟨⟨plusaug55,plusaug56⟩,⟨plusaug75,plusaug95⟩⟩⟩,⟨⟨pluscut0,⟨pluscut5,pluscut8⟩⟩,⟨⟨plusparA,plusred⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases a3 with a3|a3
 ·exact tree69eb_part2 a7 d7 J E d8 n w e0 j y d9 p d0 r C f L B c2 d2 e2 a2 b4 h d1 Q t c4 c5 c7 a3 old62 plusadv14 plusaug0 plusaug105 plusaug26 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·exact tree69eb_part3 N a7 d7 J E d8 n V w e0 y a9 d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug26 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases plusaug56 with plusaug56|plusaug56
 ·exact tree69eb_part4 N a7 d7 J E d8 n V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug26 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·linarith only[B,N,bad62,d0,d8,e0,h,plusaug30,plusaug56,pluscut8,plusyz,r,y]

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases pluscut8 with pluscut8|pluscut8
 ·exact tree69eb_part1 a7 J d8 n d3 V w e0 y d9 p d0 r f L B c2 d2 e2 b4 h Q c4 score62 plusaug0 plusaug105 plusaug26 plusaug30 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusyz bad62
 ·exact tree69eb_part5 N a7 d7 J E d8 n V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug26 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.branch 2 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 11 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.sub (.var 20) (.var 21))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 8)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.num 4) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 22))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13)))))))) (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))) (.branch 34 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.branch 35 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4)))))))) (.branch 45 (.branch 43 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 22)) (.num 4)))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 47 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 28 (.step 45 (.sum 13 5 0x143441c70598a985a) (.step 31 (.sum 12 3 0xc0083ec48) (.step 31 (.sum 13 5 0x143441c705b07cc54) (.step 32 (.step 43 (.step 44 (.sum 22 17 0x36040420f0884845e3610616d40c1fd051074303cc0f9070401f1110a844641c158b10580641699e45c0030e96d40e) (.step 44 (.sum 18 15 0x204040d088843415178f418510c1183e5711144462115060562e162345c710682c12) (.sum 21 15 0x341010268442145e2fa0c0110c8408284c43013e052060f93b888844461302b48a160988340ec12))) (.step 38 (.step 22 (.step 27 (.sum 15 11 0x90106110c34205900d9a082c445098315060d1412) (.step 40 (.sum 12 2 0xc46850) (.step 40 (.sum 16 15 0xa4041c222c34302c145e203634184430503e6c44484c40502c54745c6c1a) (.step 40 (.step 37 (.sum 17 16 0x16121b071080d8434062f040d838302430141f15110488c684a602661150a0ac3c5c) (.step 37 (.sum 14 8 0x30724343001c44212a04c8142454) (.sum 17 17 0x2c24360e2101b08680c5e081b070604860283e2a2209118d094c04c682861150a0ac3c5c))) (.step 37 (.sum 17 16 0x16121b071080d8434062f040d838302430141f15110488c684a602661150a0ac3c5c) (.step 37 (.sum 18 18 0x1b072840419088a434300b06c00111788036310610430500f93c4441118684a48131a05029151c45c) (.sum 17 17 0x6c1c62020308a0868102c162f140d8f830a430641f35111488c684a40263414208a91c5c))))))) (.step 16 (.sum 17 19 0x15092080ce434d81605179b84c9038860c6c0808860a410da0b11119e891a04c2a2a28158e8b8e412) (.step 16 (.sum 20 19 0xc42424406254344502c0345e22c26170382bc18450200c430184108a4160c4461e4480e454180561545c0341a24412) (.sum 20 19 0xc424244062e4344502c0345e22c262e0382bc18450200c430184108a416200400c4461e448180561545c0341a24412)))) (.step 40 (.sum 12 2 0xc46850) (.step 40 (.sum 17 14 0xa84904060a2f0d061b81044301c1f101039891c04c202828158e8b80c12) (.step 40 (.step 37 (.sum 17 16 0x2a121d072080d84340a2f0d060d81044301c1f11118f890704ac22a28158e8b80c12) (.step 37 (.sum 17 18 0xa848741c8203610d0e800145e1a0c370208860383e22231f120e095c050c22a28158e8b80c12) (.sum 17 17 0x54243a0e4101b0868145e1a0c1b0208860383e22231f120e094e050c22a28158e8b80c12))) (.step 37 (.sum 17 16 0x2a121d072080d84340a2f0d060d81044301c1f11118f890704ac22a28158e8b80c12) (.step 37 (.step 30 (.sum 19 18 0xa2120dc1c8080c990d0222f0c41851804410c1b01e0e03e2088dc91206c253a04c4c8a8a0158e22e02412) (.step 30 (.sum 17 18 0xa848741c8203610d0e800145e1a0c370208861c03c1c1f11118f890704ac22a28158e8b80c12) (.step 30 (.sum 16 17 0x2c1c84042434245e64187c0274088430a03c703e84465448284a604c2454445c1412) (.sum 12 4 0xc0083c850c5c)))) (.sum 17 17 0x14243a0e210120868345e4a0c170218860a83e5e2231118e094e050822a0815aa8b81c12)))))))) (.step 40 (.sum 12 2 0xc46850) (.step 40 (.step 39 (.step 22 (.step 44 (.sum 14 8 0x9010c2240b0840711284e4160c1a) (.step 44 (.sum 18 14 0x810103422180b0545e3d0614430460f880405711140502e162345c710682c12) (.sum 18 14 0x810103422180b0545e3d06144302f029183e201015c4450142e858710682c12))) (.step 16 (.sum 16 18 0x4404702c742e145e3c266c187428742a70204430741680406444b04e4050745c541a4412) (.step 16 (.sum 16 18 0x4404702c742e145e3c266c187428742a70204430e41680406444404e4050745c541a4412) (.sum 16 18 0x4404702ce42e145e3c266c18e428e42a70204430e41680406444404e4050745c541a4412)))) (.sum 15 13 0x440428bcd061e044430707c4101622304e80a1d172a0d0c12)) (.step 40 (.step 37 (.sum 23 17 0xe9c242da8389510182422f0d84181788101fd05083a180f303e95a0802a111835a2416d04a3a68a4064168cf22e000c3a) (.step 37 (.sum 23 19 0x3a7090b6a0e2544062da8001211786c20c2294080fe82841d0c07981f4ad04015088c1ad120b68255b40503a68a4064168cf22e000c3a) (.sum 23 18 0x74e1216d41c4a880c1211786c20c0bc4080fe82841d0c07981f4ad04015088c1ad120b68252da0503a68a4064168cf22e000c3a))) (.step 37 (.sum 23 17 0xe9c242da8389510182422f0d84181788101fd05083a180f303e95a0802a111835a2416d04a3a68a4064168cf22e000c3a) (.step 37 (.step 22 (.sum 18 17 0x741c810103422180b0740015178f4182f0214430460f880403b11144461c129c0508d1702c12) (.sum 25 22 0x70683968a4045448160e0d00151285c4ce45e2a26134a87061512850086c1e544a15463d0c11c082cb7a03e383020205d11168088c38304a7cfc286ea11700118744c1412)) (.sum 16 16 0xc243c1c44041c5e4c1824086430603e80401c4254446446384a70501452ac5c)))))))))) (.sum 13 6 0x1869c2e41c70a3855454))
  ⟨⟨⟨⟨⟨a7,⟨d7,J⟩⟩,⟨E,⟨d8,n⟩⟩⟩,⟨⟨d3,⟨w,j⟩⟩,⟨y,⟨d9,p⟩⟩⟩⟩,⟨⟨⟨d0,⟨r,C⟩⟩,⟨d5,⟨f,L⟩⟩⟩,⟨⟨B,⟨c2,d2⟩⟩,⟨e2,⟨a2,b4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h,⟨d1,Q⟩⟩,⟨c4,⟨c5,score61⟩⟩⟩,⟨⟨plusadv12,⟨plusaug0,plusaug105⟩⟩,⟨plusaug14,⟨plusaug26,plusaug29⟩⟩⟩⟩,⟨⟨⟨plusaug30,⟨plusaug33,plusaug55⟩⟩,⟨plusaug56,⟨plusboost63,pluscut2⟩⟩⟩,⟨⟨pluscut5,⟨pluscut8,plusparA⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf rA))))))
  (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2)))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16)))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 32 (.branch 26 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 24 (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 21))))))) (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))))) (.branch 37 (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.neg (.num 4)) (.var 19))))))) (.branch 40 (.branch 38 (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4))))) (.branch 39 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.num 4)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.branch 42 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 29 (.step 18 (.sum 17 17 0x542882020f02828a8742a520d0f020680ce0242218100e8887d9440722429128e8a44412) (.step 18 (.sum 17 20 0xa1409010e8647c2e062a1f0a928347c2c0a0b4009048602410820c090f8f890244a3a260f14838384412) (.step 26 (.sum 17 18 0x585084043a0503150e855d034460d1d021c0482430a208400e8487c744072241512878a47c12) (.step 17 (.step 39 (.step 34 (.sum 17 15 0x59008784c5c32122a19068e81c84307e1e210f970885c4c382739149b8381412) (.step 40 (.sum 17 18 0x585084043a0503150e8541034460d1d020581ce0241218400e8487cec40722415128f0a03c52) (.step 40 (.sum 17 14 0xa85104040a2a0d068781c4430201d110fb9881c044522536140e8a40c12) (.sum 20 19 0x44285040202c0a1842e184541d42a6541a1842c02c083740e264300e03a3043c6043e224480844aa80503a4360c412)))) (.sum 15 16 0x28504088a2a242a68345080e033c0e8860f0f221f4448409dd14a20e0c12)) (.sum 15 16 0x8804808ca2a242a68345080e033c0e8860f0f221f4448e8a51070a060c12))))) (.step 33 (.sum 17 15 0x150a0e83d04040a2a0d068d80c3c0e2218600e8887c7c40382129128e8a40c12) (.step 33 (.step 17 (.step 39 (.step 35 (.sum 12 2 0xc3e846) (.step 35 (.step 28 (.sum 12 3 0xc00838c40) (.step 28 (.sum 20 18 0x7c1e68402064260a02207c00144543c41a304065040e50430280383803a50c3c07842500460c04e8c4526a41c) (.sum 18 14 0x81008342615150f41a2f0194430460e0803a570f140461813a3452710702c12))) (.step 35 (.sum 17 17 0x54283a0f41010e80014541a0d37018781c4430c01d110f8f8807042e02329128e8a40c12) (.sum 18 17 0x741e8100834261d00054543d068bc06470394430200e8ec3c510f8704270118604e8d1482c12)))) (.sum 15 16 0x28504088a2a242a68345080e033c0e8860f0f221f4448409dd14a20e0c12)) (.sum 15 16 0x8804808ca2a242a68345080e033c0e8860f0f221f4448e8a51070a060c12)) (.sum 17 16 0xa141d079080434544a0d17019581cc430801d2f0f1887c7042122555149c8181c12))))
  ⟨⟨⟨⟨⟨a7,J⟩,⟨E,⟨d8,d3⟩⟩⟩,⟨⟨V,w⟩,⟨e0,⟨j,y⟩⟩⟩⟩,⟨⟨⟨a9,d9⟩,⟨p,⟨d0,r⟩⟩⟩,⟨⟨C,⟨d5,W⟩⟩,⟨f,⟨L,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨c2,d2⟩,⟨b4,⟨h,Q⟩⟩⟩,⟨⟨c4,⟨score62,plusaug0⟩⟩,⟨plusaug105,⟨plusaug26,plusaug29⟩⟩⟩⟩,⟨⟨⟨plusaug30,plusaug33⟩,⟨plusaug56,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨pluscut2,⟨pluscut5,pluscut8⟩⟩,⟨plusparA,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf rA))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 16))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.var 2))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13)))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.num 2) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 21)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 8)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.num 4) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13)))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 34 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 2))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.branch 40 (.leaf (.le (.num 0) (.sub (.var 19) (.num 0)))) (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4)))))))) (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.num 4)))) (.branch 43 (.leaf (.le (.num 0) (.sub (.neg (.num 4)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 46 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 29 (.sum 12 3 0xc0083ac42) (.step 38 (.sum 12 2 0xc4084c) (.step 44 (.step 30 (.step 36 (.sum 18 19 0x224021b0882430290a8245c19068a428430283406210b0743e211010048291382452351514058391690c0c) (.step 37 (.step 43 (.step 16 (.sum 16 18 0x2c2484044414242a0c5c44265c1a24280c068c0e8020242c2440ec42d048604a54503c5a) (.step 16 (.sum 13 9 0x1430a15309983542881050628a5058) (.sum 17 17 0x2c2442027105018b87426460d43039c040242c801e09101d885d048702515140f0ac3c5a))) (.step 43 (.sum 17 18 0x2480424223a180b0a858b87c1a1614290394858b43e52200b138e8a44454302b1416238b4ec1c) (.sum 20 18 0x52402024220e42a12c5c0e4264241a03c2e0e42871c0e1942c064080b03c3cc3e4a4403a0480e04a0445499056))) (.sum 15 18 0x3201142218543170e0d0c2868149039216103c287c9100425245420b0f16860e340c))) (.sum 17 17 0x1240212110b0a858b87c1a161419019481ca42c381e2d0f948802c4e222a1416238b4ec1c)) (.step 29 (.step 30 (.step 27 (.sum 13 5 0x143041b7063074c52) (.step 35 (.sum 17 19 0x49008684444300e1507170206c4c1a0e1419038c858c43e322024118389c5452322a0c16158b4ac1c) (.step 36 (.sum 18 19 0x224021b0882430290a8245c19068a428430283406210b1403a1d0f8844040120a44e09148d454391690c0c) (.step 37 (.step 43 (.step 16 (.sum 16 18 0x2c2484044414242a0c5c44265c1a24280c068c0e8020242c2440ec42d048604a54503c5a) (.step 16 (.sum 14 10 0x5050c263069416503a02090620484129056) (.sum 17 17 0x2c2442027105018b87426460d43039c040242c801e09101d885d048702515140f0ac3c5a))) (.step 43 (.sum 15 17 0x1424480830a862e1c1a18509039216103a4881110b8230c4e48a10159e2d1c1c) (.sum 18 17 0x12402090a84c5c09098f41a030b8242867038b42c1d020bc3e49100704630120204aa4158941c))) (.sum 15 18 0x3201142218543170e0d0c2868149039216103a207850f9220084a48a8f16860e340c))))) (.sum 17 17 0x1240212110b0a858b87c1a161419019481ca42c281d1c0f1687ca44016271115238b4ec1c)) (.step 35 (.sum 17 15 0x5900878445c30122e190690858703a7e1f21101708c5c523a2a39169b8381412) (.step 30 (.step 26 (.sum 22 17 0x1684020bf0881e45c9c00d05a41a11d0287f41617d0b17441017c0f0d943e17d150190581e116800c3811d03087412) (.step 43 (.sum 15 15 0x19008a110c5c20687069e05242c507480f061f244048a82159e2d3c0c) (.step 43 (.sum 15 13 0xc2418b840d0e0d242c50749100621404628a0a159e2d241c) (.sum 18 14 0x690086c5c300d1341a030b844164d0b0f408860e8fc3e691013046fc159341c)))) (.step 26 (.step 38 (.sum 18 14 0x81008342215170f41a2f019442c460e8803c570f9404c19152345a710702c12) (.step 34 (.sum 24 17 0x29ac2443dc1e5f84040eac5c06b0342bfc1a1af4061fc41634642c2c083adb003c1ca44043d844535450064058501c5a002438) (.step 27 (.step 34 (.step 38 (.sum 25 19 0xa6b09087b83c5f840421ee0003ab1700d60682bfc1a2f660307f105868c8582c083a6d801e072910087b0890f604c29aa280190160a038b4002438) (.sum 18 17 0x741e8100834221d000545c3d068bc06510b1183a200f0ec3e5110070447013064548d1682c12)) (.step 38 (.sum 24 18 0x29ac2443dc1e5f84040eac5c06b0342bfc1a1af4061fc41634642c2c083adb003c1ca44043d84487b04c535450064058501c5a002438) (.sum 17 16 0xa121d0790804345c4a0d170198858a83a801e2f0f988807044702609142a8b41c12))) (.sum 18 19 0x36402190887c2a1f17050365b0687c2849019942c780e9003c850f9e4401f138c4543c1634c5aaf0705432)))) (.sum 17 14 0x208041c22162e140d0f8344c065216320e880789c3e52200d15238b4e41c))))))))
  ⟨⟨⟨⟨⟨a7,J⟩,⟨E,⟨d8,n⟩⟩⟩,⟨⟨d3,⟨w,e0⟩⟩,⟨j,⟨y,a9⟩⟩⟩⟩,⟨⟨⟨d9,⟨p,d0⟩⟩,⟨r,⟨C,f⟩⟩⟩,⟨⟨L,⟨B,c2⟩⟩,⟨d2,⟨b4,h⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨Q,t⟩⟩,⟨c4,⟨c5,score61⟩⟩⟩,⟨⟨plusaug0,⟨plusaug105,plusaug26⟩⟩,⟨plusaug29,⟨plusaug30,plusaug33⟩⟩⟩⟩,⟨⟨⟨plusaug56,⟨plusaug75,plusaug95⟩⟩,⟨plusboost63,⟨pluscut0,pluscut2⟩⟩⟩,⟨⟨pluscut5,⟨pluscut8,plusparA⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part10 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (w:0≤ k+2*i-m)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf rA))))))
  (.branch 22 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))) (.branch 9 (.leaf (.le (.num 0) (.var 2))) (.branch 10 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.branch 18 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))))) (.branch 20 (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))) (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 21))))))))) (.branch 33 (.branch 27 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 8)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.num 4) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7))))))))))) (.branch 30 (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 32 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 39 (.branch 36 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1))))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 2))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.var 19) (.num 0))))))) (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.num 4)))) (.branch 41 (.leaf (.le (.num 0) (.sub (.var 18) (.num 0)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 44 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 27 (.sum 12 3 0xc00836c40) (.step 27 (.sum 14 4 0x30ca41280d8c50) (.step 24 (.step 36 (.step 13 (.sum 18 19 0x7c1e61018842a07160ac201c0c0f41413021501a190a154122b0e8643e97101504805138f4502b158640e) (.step 13 (.sum 20 19 0xc41e244062542a0345822c20170302bc144501a0c4281840c8a4120c43e1e440450480e44e1845015456034162440e) (.step 35 (.step 33 (.sum 17 16 0x2a0f1d062080d842a0a2c0d050d81044281c1b110f8f8807042c22729140e8ac0c0e) (.step 33 (.step 37 (.sum 12 2 0xc3e84a) (.step 37 (.sum 15 17 0x440448545160e1020309828902180d4428c82480da21e30488095d15aa0b240e) (.step 37 (.sum 21 22 0x4183c29418342032410a85280006c5825a102400c0bd828844108d00d0690a04f819b04120ce1d0690f85208496048520251051405b8ac41c0e) (.sum 16 20 0x2c188404442a2c0024583420403094144408601a8428c41240365c3c843e28426048a04ae456440e)))) (.sum 20 21 0x1041e13c18144064442a0b4583342044030544146601a2c4280cc0ccc4121e43c2c43e138421c04666048204504d4562740a38c0e))) (.sum 16 13 0x141e145834145c0844283836443e0c4080462450745644160c0e)))) (.step 33 (.sum 17 16 0x2a0f1d062080d842a0a2c0d050d81044281c1b110f8f8807042c22729140e8ac0c0e) (.step 33 (.step 26 (.step 23 (.sum 17 18 0x583c3c184203310a818b1d02e0e0a2b0084851440c701a090f8e880384262271514078ac7c0e) (.step 37 (.sum 12 2 0xc3e84a) (.step 37 (.sum 16 16 0x1c188404842a2458402e64144c0284286034a036443c1842804a844ee456a416) (.step 37 (.sum 16 18 0x2c1e3c188406c42a0c58102e1c143408242838342836243e44403842a84ac44e54503c56) (.sum 14 16 0x506240490a8c5840b9c14300a42860d283650f243e410a84a913bc56))))) (.step 26 (.sum 17 18 0xa83c74188203610a8e80014581a0a370208851c0341c1b110f8f8807042c22729140e8ac0c0e) (.step 26 (.step 18 (.sum 18 18 0x1d06204040d070842a1809054583d05154022f0214428700d11836510f86c401c108844e1d1582c0e) (.sum 12 2 0x824848)) (.step 37 (.sum 12 2 0xc3e84a) (.step 37 (.step 18 (.step 28 (.step 34 (.step 23 (.sum 15 11 0x901060e0c2a204900b9a062c3c5088313860b140e) (.sum 16 15 0xa4041c1c2c2a30241458202e3414442850366c3c4844404a2c4e74566c16)) (.sum 17 14 0xa83d04060a2c0d051b81044281c1b100e39881c044202529140e8ac0c0e)) (.step 35 (.step 41 (.sum 14 8 0x9010c1c409083870f28464148c16) (.step 41 (.sum 18 14 0x81010341c1809054583d0514428460d88038570f1404a2e14a3456710582c0e) (.sum 12 4 0xc00834852c0a))) (.sum 16 13 0x141e145834145c0844283836443e0c4080462450745644160c0e))) (.sum 12 2 0x824848)) (.step 37 (.sum 14 13 0xc1e306240690a940050208347100842a12a44e5140c56) (.sum 12 4 0xc0083484ac56))))))) (.step 37 (.sum 12 2 0xc3e84a) (.step 37 (.sum 17 17 0x141e3a0c21012085434584a0a170218850a8365e1e1c1098095044e122855159c8141c0e) (.step 37 (.sum 17 17 0x541e3a0c4101b085414581a0a1b02088503836221f1f100e084e04ac22729140e8ac0c0e) (.sum 17 17 0x141e3a0c21012085434584a0a170218850a8365e1e310f8e084e04a822709142a8ac1c0e))))))) (.step 42 (.sum 14 4 0x30ca4123142054) (.step 28 (.sum 15 5 0x2030386500e12271c50) (.step 35 (.step 33 (.sum 18 15 0x541e370610406051603414110a03836c80e0c43c110f8d84268118a4501d1580c0e) (.step 33 (.step 37 (.sum 12 2 0xc3e84a) (.step 37 (.step 23 (.sum 15 18 0x22020c1c284c3160817203028647050a111c08306cb0f1025144c40a8f159a0b242c) (.sum 17 15 0x4101038382c582817100c068647c142604190a1906c9c3c502547159c82c442c)) (.step 37 (.sum 14 7 0xc18300203870f0842811a04a) (.sum 19 21 0xec18908082107076000a426148b0700c082191e41414844610206214280363b878a10f874213a04a1489850152322b1c42c)))) (.sum 18 21 0x15418c10104c1c1f0987c58440c094325b0507c22350a1e036b20e31c3c790f950428a1187c4c3c1534c56450b2a40a))) (.sum 16 13 0x141e145834145c0844283836443e0c4080462450745644160c0e)))))))
  ⟨⟨⟨⟨⟨a7,d7⟩,⟨J,⟨E,d8⟩⟩⟩,⟨⟨w,⟨j,y⟩⟩,⟨d9,⟨p,d0⟩⟩⟩⟩,⟨⟨⟨r,C⟩,⟨f,⟨L,B⟩⟩⟩,⟨⟨c2,⟨d2,a2⟩⟩,⟨b4,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨t,c4⟩,⟨c5,⟨c7,plusadv12⟩⟩⟩,⟨⟨plusaug0,⟨plusaug105,plusaug14⟩⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug33,⟨plusaug55,plusaug56⟩⟩,⟨plusaug95,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨pluscut5,⟨pluscut8,plusparA⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part11 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c7:0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.branch 2 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19)))))) (.branch 26 (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13)))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))) (.branch 29 (.leaf (.le (.num 0) (.sub (.num 2) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 21)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.sub (.neg (.num 4)) (.mulL 3 (.var 9))) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21))) (.le (.num 0) (.sub (.sub (.sub (.add (.mulL 3 (.var 9)) (.var 10)) (.var 12)) (.mulL 3 (.var 14))) (.var 21)))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4)))))) (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.sub (.var 21) (.num 2))))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 2)))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.branch 49 (.leaf (.le (.num 0) (.sub (.var 19) (.num 0)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.num 4)))))) (.branch 52 (.branch 51 (.leaf (.le (.num 0) (.sub (.var 18) (.num 0)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9)))))) (.branch 53 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 3 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 5))) (.mulL 7 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 4 (.var 11))) (.mulL 8 (.var 13))) (.num 0)))))))))
  (.step 32 (.step 24 (.sum 15 5 0x443830608100e1f2462) (.step 36 (.sum 12 3 0xc00848c50) (.step 36 (.sum 13 5 0x1438420705b090c62) (.step 18 (.sum 19 20 0x1e854c101b021c1c03050080710c81a351c42c3c87c95060e2171ac0870048310d01e080c44e8f8a0e1188aa340fc12) (.step 18 (.sum 18 20 0x90a86406690e0b8306f0c80c6a4f0b0443e55061bc2e9c0902434110417416091385450691883c68030686412) (.step 30 (.sum 17 18 0x58548406821c380c200800c6a3a16040f0a87c8c187012090d0c821c41612271d14078d07c12) (.step 41 (.sum 19 17 0x7c2a158386101a621c14040038d40c0f07a1f04c1812810190d03c240644e188a02a149c2310ac68) (.step 41 (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.sum 16 16 0x4404243830302040146a1c2c803c4c183024443464168048244c405e7468541a) (.step 47 (.sum 19 19 0x1f0a8560e184069887050100560001c6a060783d0f8260c13c080c8681e12032270c450150a4a8179c2310ac68) (.sum 17 19 0xb071080844383018101005800246a1a16400f128306024421a3105a00901c4c42270a14940bce468)))) (.sum 18 21 0x2c2a1f0704404810e08030301003c6a110b1703c150f8ec1820090e4344105998481d130e44e1e1494462631a0f40c))))))))) (.step 51 (.step 43 (.step 45 (.step 19 (.sum 13 8 0x61c2099864c2e42d31818c5866) (.sum 20 21 0x2c2a0840624c380d8261b40026c3200c6a0942c01c1826c2e04c1e0243403c4c0244e258563a05a14c6024c6205464a706603c68)) (.step 37 (.step 46 (.step 18 (.sum 13 9 0x1438a1930b183142e812415a8c5066) (.step 18 (.sum 14 8 0x50e1040d0c9c2c706342ec092462) (.step 41 (.sum 17 16 0x16151b071080d8438063507060581c24342a2609138d0a4c056082d61188a8c83c68) (.step 41 (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.sum 16 15 0x44046414146a1c2c4c18840e30244434204a244c805a305c405e7468541a) (.step 47 (.sum 14 8 0x30724383001c4c214a056817a462) (.sum 17 18 0x5838840416003105048d4342c4a0c41038c0488434202507131089c2852802d1817140bce468)))) (.sum 17 20 0x16151f07088088438820a0f1a88858ec18ce0720091c868744c72271e14ae0b4805c42311519318d0f40c))))) (.step 41 (.sum 17 16 0x16151b071080d8438063507060581c24342a2609138d0a4c056082d61188a8c83c68) (.step 41 (.step 19 (.sum 16 16 0x2404343840262c320c6a1c182c2e440e2434144c244e285c346290663c682c1a) (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.sum 22 21 0xec1c3610106a4380e809882c001f10c83646a0a10b0c04180290d87c42e5a90384c4343271300e8522b81582c05c3601786a4629e0199ac468) (.step 47 (.sum 14 8 0x30724383001c4c214a056817a462) (.sum 18 20 0xf0708404210e040262f0002432091a86418090b9040e210d04c4c21138385230158205c28178846290198e468))))) (.step 19 (.sum 16 16 0x2404343840262c320c6a1c182c2e440e2434144c244e285c346290663c682c1a) (.sum 17 20 0x3a0e29012987018261a000b0c858d47c181617350394868dc4c52271c14970ac285ca6314419a38d0cc0c))))) (.step 41 (.sum 17 15 0xb0a8d8388406063507060581c2434c02515130489c6852602b04168a8c83c68) (.step 41 (.step 19 (.sum 16 15 0x240440262c320c6a1c182c2e440e2434304a144c244e2c6090663c682c1a) (.sum 17 19 0x3070880820262600050c828d434180a17210388868404a1e261113810a460560a3048198e8d0541a)) (.sum 15 15 0xb072202146a68303022a074434c0953132227285240ac816ba34540c))))) (.step 41 (.sum 18 19 0xa42a3b0720406d10e02432091a86418090b8dc0821038843421138ec503a1482460d1189446410198e468) (.step 41 (.step 35 (.sum 17 21 0x542a1e0e41019687014320a350d060285cac022207110d1c08c444eea280e149e0ac14605a312919040cc7468) (.step 35 (.sum 18 21 0xa42a3b0720406d10e0ec00090c8246a19060242e71020840e210d3a04621138ec503a1482460d1189446410198e468) (.step 35 (.sum 16 20 0x2c1c840444382432246a6418242e7c028408840e8434a046844e6450285280562460446240664468) (.step 19 (.sum 17 18 0x585484062e1c38098f8640c6a0e0c1f0b9281c243412273b140f0ac7c602e3115193a0cc3c68) (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.step 17 (.step 45 (.sum 16 13 0x242a840608220826340034082046c4506056205a446460662468) (.step 37 (.sum 16 14 0x2c2a84060c6a1c186c082c0e2434204aec50e056105a205e54643c68) (.step 44 (.sum 17 17 0x1c1c420204088604c7c00123519061c81c843440252313030a4c058402f70199c8d0a41a) (.sum 15 17 0x142a480c30c86351c18185d1021207243488a1c16102f0c6048c84199e341c1a)))) (.step 45 (.sum 16 13 0x1c2a6406102308262c0034081846a4506056205a346460661c68) (.step 37 (.sum 16 14 0x2c2a84060c6a1c186c082c0e2434204aec50e056105a205e54643c68) (.step 44 (.sum 18 17 0x1c1c210102023100989c00091a86418410388434201286c4c06148c0582017a4066391a0a41a) (.sum 15 17 0x142a480c30c86351c18185d1021207243488a1c16102f0c6048c84199e341c1a))))) (.step 47 (.sum 14 13 0xc2a307240690e140050208467140852a17a4625190c68) (.sum 12 4 0xc0084685ec68)))))))) (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.step 17 (.sum 16 18 0x242a5c1ce4381022246a64184c08840e84346c4c58522056805ee46244644066e468840c) (.sum 15 18 0xa152c1cc870408ca3534187811103a21a1c4c50a5015a02f646248c8819ba34440c)) (.step 47 (.sum 18 20 0x290a8ec1c8101b4438090c8246a19060242e37020840e210d0844e3b140e852741782460d1189446410198e468) (.sum 18 20 0x50a8ec1c510128438190c8646a49060642e2f021840e610d17c4c61138e852741786460a118824643019aa468))))))) (.step 41 (.sum 20 20 0x1e42a2bc1c604069443804040064320646a124180642e28c081840e184341844e2bc502b85206460984623c4640c0662a468) (.step 41 (.step 19 (.step 44 (.step 36 (.sum 12 3 0xc00848c50) (.step 36 (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.sum 15 17 0x2404804ca1016190c6a3830b0ba2071848289881796300c62f0ccf1a160d243a) (.step 47 (.sum 14 8 0x30724383001c4c214a058817a462) (.sum 17 20 0x160e21012004ca0401600290c848d46418521741038c0901c4c42270a14940bca460123178199c8d0843a)))) (.sum 26 21 0x4fc1c3ce101013e40a4660098e0c040013f000ac84320e711a80fe42c2f49060ac842e5a20120760c4c324113804f8522331182a880665f711a101241a0009108e0c43a))) (.sum 17 18 0xa85504063013110c828d43c3e1a0c110b96810740e221a1113ba8a1a05822301b191c0cc7468)) (.step 35 (.step 45 (.sum 22 22 0x890a831c1c161018220262c0100804320311a8244182010b82ec022901183044e101140318523a01688046020118844464840198544680690683043a) (.step 43 (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.step 46 (.sum 20 20 0x442a06c1c68404040261e46a1042c664180443607c02c640e40434160465044c068527405a2005c7805e08464e64682641a) (.sum 20 21 0xec1c6c4041a4381c0403e4321b46a1442c60418054363e42e2bc027b40e264343a0464f44c0e8521605c6c05e3646254066d6468)) (.step 47 (.sum 14 8 0x30724383001c4c214a056817a462) (.sum 14 16 0x507240490e0c6a7060c02b03a434611944c9139052416a85e918bc68)))) (.sum 18 18 0x290a86c1c810192438091a864184f008a40e210d1a0462113ba4501a149e05610169246251190e468))) (.step 35 (.sum 20 22 0x1e42a2bc1c6040694438040402bc00064320646a124180642e544081840e18434ae0461844e2bc502b85206460984623c4640c0662a468) (.step 35 (.sum 19 20 0x1d838a101040131c04014864291a8f20c0a42e2780461021c2070c4346408ca113832280e852148c150198a2341c43a) (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.step 17 (.step 43 (.step 42 (.sum 18 19 0x1c1c0d08184040c088404007000646a49060c408610396c4c06149c0546017884623019aa46879069843a) (.step 45 (.sum 27 23 0x123d0a843020e0dd440611af0441be6098fdb0201653400044086404691a80122160369418001286c08810b84300291bcc054438c0ac93b016823402f01d8460123c8c97c881983f1a3403ea43a) (.step 24 (.step 46 (.sum 22 20 0xb071e04040890a00a0261100c016c001591a82842c4810600a436899038cc43452f130028522101593805a1401715805ea311a0c241a) (.sum 21 20 0xb72020af0a0ae060350403ce190c11a854858afc180561b1e70b9bf81c0fc348ba2620a1584b0b8c005e0be3127c19b098d01dc3a)) (.sum 22 21 0x1fc1c5510102a0221e00c01004007f0005546a0f10b12c41803d0d9eb40e1c90d153c4c07e1487e0563501695405e0c019a9e4680510681043a)))) (.step 37 (.sum 19 19 0x4f0aa12030182204080130001a35094186081031038521a048461c095c9143302b0c05e4e8c818198ce340243a) (.step 44 (.step 36 (.sum 12 3 0xc00848c50) (.step 36 (.sum 17 17 0x1c1c420204088604c7c00123519061c81c8434e0242012918981852602c20179c8d0a41a) (.sum 19 19 0x13071820206022100801300062352441848810a10d180241604a4b89812148902b3005e300cd511a1e20d0843a))) (.sum 16 18 0x242a44061432146a0c3e3418142e8408440e44348450e058405e14603c6420667468341a)))) (.step 43 (.step 36 (.sum 12 3 0xc00848c50) (.step 36 (.step 45 (.sum 16 12 0x1c1c4023202630405c00f0480c4c18526056805a34629066) (.sum 16 16 0x64042822102624001c6a4c18c40e64343048444c3056805a605eac68641a1c0c)) (.sum 18 20 0x7101018220209860400500114321d1a88c2c77061142e07020543452120ec4c701792066c51a11444190e8140c))) (.step 37 (.sum 18 19 0x942a790181823041001c00071a84c1861020640e150d018461c12b6450cc158605e491903066311a0143a) (.step 44 (.step 36 (.sum 12 3 0xc00848c50) (.step 36 (.sum 18 17 0x1c1c210102023100989c00091a8641841038843490120804a1b130185230160805e391a0a41a) (.sum 18 19 0x1c1c610106023101001c00191a9241861021443460120804a2b130185260159805e3019aa46879068443a))) (.sum 16 18 0x242a44061432146a0c3e3418142e8408440e44348450e058405e14603c6420667468341a))))) (.step 47 (.sum 14 13 0xc2a307240690e140050208467140852a17a4625190c68) (.sum 12 4 0xc0084685ec68)))))))) (.step 47 (.sum 12 2 0xc4e85e) (.step 47 (.step 17 (.sum 17 19 0xb0a918382404921c060884080346a4a0c17021881cc4345e262214980bd44622a321819aa8d0cc0c) (.sum 17 19 0x50a918388404921c0c08c4080346a4a0c17021881cc4345e262214980bd446212321819aa8d0e40c)) (.step 47 (.sum 20 21 0x1e42a2bc1c604069443804040064320646a124180642e28c081840e184341844e2bc502b8525705e06460984623c4640c0662a468) (.sum 18 21 0x142a3b0714404810e04040190c8646a49060642e2f021840e610d17c4c61138e8527417864609118824643019aa468))))))))
  ⟨⟨⟨⟨⟨a7,⟨d7,J⟩⟩,⟨E,⟨d8,V⟩⟩⟩,⟨⟨w,⟨e0,j⟩⟩,⟨⟨y,a9⟩,⟨p,d0⟩⟩⟩⟩,⟨⟨⟨r,⟨C,d5⟩⟩,⟨⟨G,W⟩,⟨f,rowX63⟩⟩⟩,⟨⟨L,⟨B,c2⟩⟩,⟨⟨d2,a2⟩,⟨b4,h⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨Q,t⟩⟩,⟨c4,⟨c7,a3⟩⟩⟩,⟨⟨score61,⟨score62,plusadv12⟩⟩,⟨⟨plusaug0,plusaug105⟩,⟨plusaug26,plusaug29⟩⟩⟩⟩,⟨⟨⟨plusaug30,⟨plusaug33,plusaug42⟩⟩,⟨⟨plusaug55,plusaug56⟩,⟨plusaug75,plusaug95⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,pluscut5⟩⟩,⟨⟨pluscut8,plusred⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part12 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (yr)-(0))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases c7 with c7|c7
 ·exact tree69eb_part10 a7 d7 J E d8 w j y d9 p d0 r C f L B c2 d2 a2 b4 h Q t c4 c5 c7 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug55 plusaug56 plusaug95 plusboost63 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·exact tree69eb_part11 a7 d7 J E d8 V w e0 j y a9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c7 a3 score61 score62 plusadv12 plusaug0 plusaug105 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut5 pluscut8 plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part13 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases pluscut8 with pluscut8|pluscut8
 ·exact tree69eb_part9 a7 J E d8 n d3 w e0 j y a9 d9 p d0 r C f L B c2 d2 b4 h d1 Q t c4 c5 score61 plusaug0 plusaug105 plusaug26 plusaug29 plusaug30 plusaug33 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·exact tree69eb_part12 a7 d7 J E d8 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part14 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases pluscut0 with pluscut0|pluscut0
 ·exact tree69eb_part8 a7 J E d8 d3 V w e0 j y a9 d9 p d0 r C d5 W f L B c2 d2 b4 h Q c4 score62 plusaug0 plusaug105 plusaug26 plusaug29 plusaug30 plusaug33 plusaug56 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusyz bad62
 ·exact tree69eb_part13 a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part15 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases b4 with b4|b4
 ·exact tree69eb_part7 a7 d7 J E d8 n d3 w j y d9 p d0 r C d5 f L B c2 d2 e2 a2 b4 h d1 Q c4 c5 score61 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug55 plusaug56 plusboost63 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·exact tree69eb_part14 a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part16 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree69eb_part6 N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug26 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62
 ·exact tree69eb_part15 a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 plusadv12 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree69eb_part17 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut5:0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 rcases pluscut2 with pluscut2|pluscut2
 ·linarith only[J,L,bad62,d0,d3,d8,e0,h,plusaug26,plusaug29,pluscut2,plusyz,r,w,y]
 ·exact tree69eb_part16 N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62

set_option maxHeartbeats 140000000 in
private theorem tree69eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (n:0≤ a-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug42:0≤ -rA∨0≤ rA-2)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (pluscut2:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut5:0≤ (0)-(R-1*T+rA)∨0≤ (R-1*T+rA)-(4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v:=by
 by_contra! bad62
 rcases pluscut5 with pluscut5|pluscut5
 ·exact tree69eb_part0 a7 J E d8 d3 w e0 y d9 d0 r d4 G L B h d1 t score62 plusaug26 plusaug29 plusaug30 plusaug33 plusaug55 plusboost63 pluscut5 pluscut8 plusparA plusyz bad62
 ·exact tree69eb_part17 N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug42 plusaug55 plusaug56 plusaug75 plusaug95 plusboost63 pluscut0 pluscut2 pluscut5 pluscut8 plusparA plusred plusyz bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤5*k-3*l+6*s+3*a-8*d+2*o+7*(a%2)+13*i-4*b+4*H+8*v:=by
 have old62:=row_g r pr
 simp only[grade] at old62
 have score61:=row_g61 r pr
 have score62:=row62g r pr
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree69eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

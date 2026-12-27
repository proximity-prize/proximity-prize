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
private theorem tree72QaFlat_part0 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf rA) (.branch 21 (.leaf rB) (.leaf rC))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 3 (.leaf (.le (.num 0) (.var 3))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 10 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 16)))))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 19))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.var 14) (.var 20)))) (.branch 25 (.leaf (.le (.num 0) (.var 21))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 18)) (.var 21)))) (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 19))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 19))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 17)) (.var 21)))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 20))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.neg (.var 8)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 1))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 19)))) (.branch 46 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 43 (.step 30 (.sum 21 19 0x6d0607e85c6940e0da2e00b079408008703c0fe2000d048818203c4061b6212f51290e8b01545a94a0a00b0303382c11428) (.step 39 (.step 41 (.step 40 (.sum 20 18 0x4418144380b40e0445c1bc1e384000541000c081c44a8604e180503a052144584645a2c4141c40c044161c428) (.step 29 (.step 19 (.sum 18 19 0x2418290e0c026390b92c0e09171541ea60e9c4001d100fc103912ba04e7a148a4589316ae414550302416) (.step 42 (.sum 14 8 0x4098c1e40e8c0a4141052815145a) (.sum 20 22 0x4c4185442e27c0e0d4200b41c0c45c8442c0542aae83a744002140a4803c2a4401a43e1a43024c1017c064a44a400543c45807c5a3e416))) (.step 27 (.sum 18 17 0x2418290e05c0e091700c1e3a0d82c1013018744297120e44a24140a458071696414030302416) (.step 19 (.sum 18 18 0x9060a43830098bc0e09170341e960e9c4002c0d88c10391281852291607c5ab9050340c09058e428) (.step 42 (.sum 20 19 0x1e4381f02610c0e02c1c0645c0841e9e83a544000fc0a3003607c102a44a14852440541e45826c5a42414064162a428) (.sum 21 22 0xb8868a0418242170cd038b886417c1c1122e5d90b04207548400236053300f0488803d40617211095109dc8947e0540f02b2a9160528b422416)))))) (.sum 16 16 0x14185438242e4c0e145c6400144034102442744a305218565458b41414161428)) (.step 38 (.sum 20 23 0x2a4340e42e0140e154200845c0342a224041c4000bc0a3003c074402a43e0641232c0819406154222a44a5804c8604e284582740c0444423416) (.step 42 (.step 29 (.step 13 (.sum 23 20 0x3480344b10e0d221700ec0e1a48400f11701c215055c04feb074349100d221f4d84123488601af0404d2030f844a70809c4b11614a20a01e444) (.sum 19 21 0x1c01a98870710b91e070e420088b893012a41d0e4403887c21048e2181ec101c80c61129c0263c04e288b191051c20602444)) (.step 18 (.sum 16 19 0x343454381c0e34203024145c64023404c03a343e340624422c46744ab04e10545458b4141416) (.sum 20 21 0x124340243806c0e1e4202a0240445c1242c544023fc049283a1243e00c100c40609422054421c44a9204e04054144581a41404416))) (.sum 19 20 0x64868bf0605a0719420148b8c90b00615364046487c8b018ca110a44219890ed12b84272f854648b0f10502a220f416))))) (.sum 17 21 0x2418521c190b8881c0c20122e05079480034400a1f050c028200c0822213912920aca458322d5905038182416))
  ⟨⟨⟨⟨⟨f,c5⟩,⟨d6,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,a0⟩⟩,⟨h,⟨g6,q⟩⟩⟩⟩,⟨⟨⟨u,⟨F,J⟩⟩,⟨a9,⟨c0,a4⟩⟩⟩,⟨⟨j,⟨b1,Q⟩⟩,⟨x,⟨d1,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨W,⟨g8,a2⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨e3,⟨f5,g2⟩⟩,⟨f7,⟨old62,score62⟩⟩⟩⟩,⟨⟨⟨plusaug14,⟨plusaug26,plusaug30⟩⟩,⟨plusaug42,⟨plusaug64,plusaug93⟩⟩⟩,⟨⟨plusaug98,⟨pluscut0,plusintO2⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part1 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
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
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf rA) (.branch 21 (.leaf rB) (.leaf rC))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.branch 2 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 5 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 16)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17)))))) (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.var 18))) (.le (.num 0) (.var 18)))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))) (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 9)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15))))))) (.branch 26 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.var 19))) (.branch 29 (.leaf (.le (.num 0) (.sub (.num 1) (.var 19)))) (.leaf (.le (.num 0) (.add (.var 14) (.var 20)))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 18)) (.var 21))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 19))))))) (.branch 37 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 19))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 19))))) (.branch 36 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 17)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))) (.le (.num 0) (.sub (.var 10) (.var 12))))))) (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14)))))) (.branch 40 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 43 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 19))))) (.branch 54 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 51 (.sum 12 2 0xc54866) (.step 51 (.step 48 (.sum 12 2 0xc54860) (.step 50 (.step 45 (.step 46 (.sum 17 18 0x4834a4422e08091b2c8002c1242040713288ac905a3c2e3819948d0646ab20b210304830b432) (.step 32 (.sum 18 17 0x241a291085c10091b00c203a1002c1213018744c97148905c38198a468071a96416030302418) (.step 14 (.sum 19 21 0x343e0e834a2071022112c10038481d1b01a1c5c400650800d118420901c28e48ac781698833234682a8d5290583a0c2e432) (.step 44 (.sum 20 20 0x2e43e2041a304102e43c09c1e2046cf84001cc0a1804020406174283244cf0456a0058e0066a04684046ac0416204184e432) (.step 34 (.sum 19 20 0x1283406070aa1d24410128d803081c20030044158945b048aa0311c4c060b0fc1996a340646acc82c0f0304a0c07432) (.step 49 (.step 24 (.sum 19 19 0x14070f221130302e820111b02610384002308045049fa2b0a058080c470198a2340c46ab882c3b030220c1c432) (.sum 18 19 0x22442300c0e410091b03c2071000c8402d04a745660161a06214190e066291a0646ab90583c0c09060e432)) (.sum 21 22 0xb887ca041a2421d0cd040b887817c1e112365d90e29080046c0a660220911287a80c2e42812a26085158fc0c41e064770332a91a0528d422418))))))) (.step 21 (.sum 21 21 0x5c43e3a2210f3040a08484402a0e2360610e1108046bc042e223067048c480c0c4281a2263a315a600b4a8066462344710581c89c1c418) (.sum 18 20 0x250f814420b040d424440a8246c250e224026b01094461d0184c280b133ac56fc168c066291a0d416051382418))) (.sum 16 16 0x141a5442243a1c10146c6400144a244c3456486470665468346ab41614181432))) (.step 51 (.step 47 (.sum 12 3 0x85e866c6a) (.step 48 (.sum 12 2 0xc54860) (.step 48 (.sum 17 17 0x241a5221110e8f820246c6200091289824444c0e2b12179c0c0a4680e355905848302432) (.step 34 (.sum 18 17 0x843a37040446c610014044111288c1221131845407158885e511a05c6ab1058244e110604432) (.step 32 (.step 36 (.step 46 (.step 21 (.sum 20 22 0xa43e1441414442104100a43c204244002a1b4260446c484020404808c0a0a41208c081c454be4563305c0c05e144682c4160441812432) (.step 50 (.sum 18 19 0xa442210407424380a8246c130802048150484c0839152045630170605e14190a46859058940c09060e432) (.sum 18 19 0xa4420d0407424380a8246c13080204813020e45495158c05c041785064291a0546a59058940c09060e432))) (.sum 18 17 0xa44217040246c050802048341002c121d1321c5239150905c0e178a4680b1a96416050302418)) (.step 21 (.sum 19 20 0x1887c41068a22100c1018848300a822361840250090b0100622301c12108998f148cc2f14468018d4b1058722704418) (.sum 20 18 0x2241a284420141018c243102a0846c324025204872840034121044ccb4523405e28468584161c44e0841818432))) (.step 48 (.sum 19 22 0x321f0e442108200d090560f0446c0c870b1000f82006446068240d0a0c22a454560e0bc7e180a2340746a4c82c09138220c16432) (.step 36 (.sum 19 22 0x521f1e4422782015090ae0f0846c1487020122e200048401488c1f0482a1438454438ac2e17a043028468198d539058420c2e432) (.step 45 (.step 23 (.step 14 (.sum 20 21 0x443e2b81c1844210c10024240746c0b4380382e5a4003a04004446064120242831454834561a05a234681546a42416074182d432) (.step 50 (.step 49 (.sum 17 21 0x543e140e291090820543c1e0f091b3880008402a090b0a1c8a89456302f3e18040c4506452345905848309432) (.sum 19 22 0xd21f1e43a49820690f08e0f0846cb0871c10007e05300441e8948d0486a14464521c8a8b4179283022062950c8a11a0aa2708418)) (.sum 16 21 0x243e181c5442243a1c10243c241e146c082ee400144a142874543456906048645468346ab41614183432))) (.step 14 (.sum 20 21 0xa43e2b01c1644213c10054240846c124380402e5c400450400a44607c120bc060542838454a2c56284680cc6a4e416084182e432) (.step 50 (.step 49 (.sum 17 21 0x543e140e291090820543c1e0f091b3880008402a090b0a1c8a89456302f3e18040c4506452345905848309432) (.sum 13 4 0xa1c20ba089062)) (.sum 17 20 0x2a1f0e071488434102a1e0d07848d8102ee2000b0a1c8a8d456082f40180c0c8a4682a356105848309432)))) (.sum 20 19 0x3243e0b410194240a46c3243800c34364042f8403244622c06194280a44c3b45482456a005a324683c4160544e0f418))))))))) (.step 51 (.step 34 (.sum 18 17 0x843a37040446c610014044111288c1239018844c611501c56161994468b1058244e110604432) (.step 48 (.sum 12 2 0xc54860) (.step 50 (.step 49 (.step 24 (.step 45 (.sum 17 17 0x544230180704028d8842072000d01918a07454c82d0418aa0cc5468ba0b2103028307432) (.step 32 (.step 21 (.step 46 (.sum 20 22 0xc43e1444209c100c43c1c4243802a164260446c384020b40a04c120b4080e40618454a5c562e05c05866144682c4160244e0441810432) (.sum 13 5 0x83062841690b9416)) (.sum 20 21 0x1c43e03c102d4243e02a0446c1c4387c4020143460c04080441c44600c120b4060e4281a454c9c56d805a0406214468104160e418)) (.sum 20 19 0x3243e0b410194240a46c3243800c34364042f8403244622c06194280a44c3b45482456a005a324683c4160544e0f418))) (.step 32 (.step 46 (.step 21 (.sum 20 22 0xc43e1444209c100c43c1c4243802a164260446c384020b40a04c120b4080e40618454a5c562e05c05866144682c4160244e0441810432) (.step 45 (.sum 19 19 0x29108601805c10048d859080e2000640a058241901876290e454940b4681899c330a4682c82c41030120c0e432) (.sum 20 21 0x1c43e03c102d4243e02a0446c1c4387c4020143460c04080441c44600c120b4060e4281a454c9c56d805a0406214468104160e418))) (.sum 14 7 0x10303080c0a514905c8189066)) (.sum 20 19 0x1e4421f0302541002c1e0646c08420544000fc0a300401c4122a4548a45644062290641e4681246a42416064182a432))) (.step 22 (.sum 22 22 0x2a90f92c41a1b90e92402c0f50882a46c7390e00ac0ec91000fc0440dd128aa446445018e742801d132a44528a018859864028198d246824d1382a418) (.sum 20 21 0x3c43a01c101702c0a41e0d46c8f438784001e40a4e0441e44a4b4060bc280fc4c034504dc52134543b0623e866414682444e0d418))) (.sum 20 19 0x324424643a0a46c02c200643405c0e8c4002344a0cc081d40632452304547a86448066324686e4160f40c0544e46418)))) (.step 51 (.step 32 (.sum 12 2 0x840866) (.step 48 (.sum 12 2 0xc54860) (.step 45 (.step 48 (.step 24 (.sum 17 18 0x2834544224181504028d8142062001010078240c4c7a2b1c180a8d0346aa20b0503028306432) (.step 47 (.step 23 (.step 49 (.sum 20 19 0x1e4421f03010c1002c1e0646c08420544000fc0a3004007c122a4549ec561485e440621e46826c6a42416064182a432) (.step 34 (.sum 21 20 0x1e0181a10e88d8200341e0a236015081a08000e40a520220d1128978244043615e030491316b8a4644682b6354710588c89c14418) (.sum 19 23 0x190f8921d0f410068480f0785236564382605c9100056052404412894191187a03034282e8981d15a30301c062648d03d1a8c20b0a418))) (.sum 17 19 0x5068a88448302a08051b02840482e62001010078240c4c7a2b1c180a8d0346aa20b0503028306432)) (.sum 17 17 0x241a5221110e8f820246c6200091289824444c0e2b12179c0c0a4680e355905848302432))) (.step 23 (.step 48 (.sum 21 22 0x1087c3044210a080110905783c0e46c0b21c01c0b968800740400422303104808850624548322b0d0169050c046468152352110581c8305a432) (.step 14 (.sum 20 21 0x443e2b81c1844210c10024240746c0b4380382e5a4003a04004446064120242831454834561a05a234681546a42416074182d432) (.step 50 (.step 24 (.step 47 (.step 44 (.sum 18 19 0xd03027040246c0f080102e71000240a3a1006c1239152fc5628160485e06180a4682b1aa641609060e432) (.sum 18 19 0x701c5910860302f040246c040b9c400081008c1213018e45437158c05838180a468071aae41609060e432)) (.sum 18 18 0x29108603037040341e091b1c40014100b4123115104561c17890602e190a46889058144e09060e432)) (.step 49 (.sum 20 19 0x1e4421f0302541002c1e0646c08420544000fc0a300401c4122a4548a45644062290641e4681246a42416064182a432) (.step 34 (.sum 21 20 0x1e0181a10e88d8200341e0a236015081a08000e40a520220d1128978244043615e030491316b8a4644682b6354710588c89c14418) (.sum 18 22 0x350f8f43a1f040d43c39078446cb10e0a82ee10002c0a601107c4a070486c061b0a08c52711527860441894468171a84418)))) (.sum 16 21 0x243e181c5442243a1c10243c241e146c082ee400144a142874543456906048645468346ab41614183432)))) (.step 48 (.sum 20 22 0xa43e1644213c100542415c1e0846c124380402e5c400450400a44607c120bc060542838454a2c5640860284680cc6a4e416084182e432) (.step 14 (.sum 20 21 0xa43e2b01c1644213c10054240846c124380402e5c400450400a44607c120bc060542838454a2c56284680cc6a4e416084182e432) (.step 24 (.step 50 (.step 47 (.step 44 (.sum 18 19 0xc03027040246c0f080102e71000240a3a1006c1239152fc5628160485e06180a4682b1aa641609060e432) (.sum 18 19 0x701c5910850302f040246c040b9c400081008c1213018e45437158c05838180a468071aae41609060e432)) (.sum 18 18 0x29108603037040341e091b1c40014100b4123115104561c17890602e190a46889058144e09060e432)) (.sum 16 21 0x243e281c2414544208301c10243c141e146c082ee400142874547456806048645468346ad41614185432)) (.step 34 (.sum 19 17 0x1803019820111b060173840008080b01106e09184360b80c43158a23414c6ab882c39138220c1c432) (.step 49 (.step 50 (.sum 20 19 0x1e4421f0302541002c1e0646c08420544000fc0a300401c4122a4548a45644062290641e4681246a42416064182a432) (.sum 16 21 0x143e544208301c100c242c1e146cc400104014460c28745474567860206228645468346ab41614186432)) (.sum 13 4 0xa1c20ba089062)))))))) (.sum 20 19 0x3243e0b410194240a46c3243800c34364042f8403244622c06194280a44c3b45482456a005a324683c4160544e0f418)))) (.step 48 (.sum 12 2 0xc54860) (.step 51 (.sum 13 4 0x60451490ccc0c) (.step 21 (.step 24 (.sum 20 22 0x1c43e144423403023c10384245402a1c4260446ca840240c040e40a1c4461ec120e4080e40618454fbc56c006614468944160244e04418) (.sum 21 22 0xa487c46442150181010905c0540e46c2e2010e3010188145244601e09031020b680c124280422600f140b38ad04066232342690586289c0e418)) (.sum 21 20 0x1921f02d040918485f02a052360c90e17c80400c344aa020c91184580c19428052260ed152808ad5e066192340f10580a89c0f418)))))))))
  ⟨⟨⟨⟨⟨f,⟨c5,d6⟩⟩,⟨h2,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨d3,a0⟩⟩,⟨⟨h,M⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨J,a9⟩⟩,⟨⟨c0,b6⟩,⟨a4,b9⟩⟩⟩,⟨⟨j,⟨b1,a7⟩⟩,⟨⟨e1,Q⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h1,⟨c2,W⟩⟩,⟨⟨a2,E⟩,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨g2,d9⟩⟩,⟨⟨f7,old62⟩,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug42,plusaug64⟩,⟨plusaug93,plusaug98⟩⟩⟩,⟨⟨plusboost63,⟨pluscut0,plusintO2⟩⟩,⟨⟨plusone62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part2 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (g2:0≤ -k+xr-rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree72QaFlat_part0 f c5 d6 h2 h0 f0 r a0 h g6 q u F J a9 c0 a4 j b1 Q x d1 c2 W g8 a2 E f2 P e3 f5 g2 f7 old62 score62 plusaug14 plusaug26 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62
 ·exact tree72QaFlat_part1 f c5 d6 h2 h0 f0 r d3 a0 h M q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W a2 E f2 P f5 g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part3 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -2+k-xr+rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf rA) (.branch 21 (.leaf rB) (.leaf rC))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16))))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9)))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18)))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 14))))))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 19))))) (.branch 22 (.leaf (.le (.num 0) (.add (.var 14) (.var 20)))) (.branch 23 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 18)) (.var 21))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 19)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 17)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 20))))))))) (.branch 34 (.branch 31 (.branch 30 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12)))))) (.branch 32 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2)))))))) (.branch 36 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1)))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 19)))) (.branch 38 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 32 (.step 33 (.step 25 (.step 35 (.step 26 (.sum 23 20 0x2870680190600f21800e42a006858007070032260154268b006408900803a1c0034363608240d90400721d00a04217c08c07912003a25042414) (.step 17 (.sum 18 20 0x3a0d02418290c0c022390a92c0e350b06c1c0913364021d0e0d4363f040e04006108a4481f12ae4140905aac00) (.step 34 (.sum 18 22 0x460d0a43024088e42a33038b42c070685c1c0913324021302874382d0d89c1038100584250110a4482f12964140905b0c00) (.sum 21 22 0x4485c644182fa183150a94681c2242c01a0d0851308c85011c26948197390081281462c38532081470102283cc4040218222951224a828d0416)))) (.sum 19 21 0x64183c860710a826070342c03838191300e133e4021c8700d0d822040743a4e0803210994231e4483a89509050220615416)) (.sum 18 22 0x490b84418090c06c0e750b05c1c111312428b60cba4022d0d80c100b0204c0425078543a7010144481f129a4140b0304416)) (.step 35 (.sum 19 22 0x9217024306281c750b02e0e0444c2485089019d2010b436588200b0204a0f0543a3087cc010ac02314448348280b030121e04416) (.sum 17 21 0x24185218190a9081c142c060e09131c80434380a1b150401810443a702010108208ca44812255905018182416))) (.step 17 (.step 16 (.sum 19 21 0x1642e0a830650c0b4110842a3a81ce90b0b0100741c0a89961008221c244362b8200b0e91a1f5b040328903d12b220a05416) (.sum 17 20 0xa0c150c09044642a42072b0b0b0402c1c0a26590086870ac363608030e8e87d00402a240d12a88281416)) (.sum 17 18 0xe85c343014112d0b04838144c121459008886c14041e0f050f9608054482a252505068781416)))
  ⟨⟨⟨⟨⟨vb65,f⟩,⟨h2,c6⟩⟩,⟨⟨h0,f0⟩,⟨r,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨g6,q⟩,⟨u,⟨F,a9⟩⟩⟩,⟨⟨b6,j⟩,⟨b1,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,c2⟩,⟨W,⟨a2,E⟩⟩⟩,⟨⟨P,e3⟩,⟨B,⟨g2,f7⟩⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨plusaug29,⟨plusaug30,plusaug98⟩⟩⟩,⟨⟨pluscut0,plusintO2⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part4 {k l s a d o z i b yy R H T v w g m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases g2 with g2|g2
 ·exact tree72QaFlat_part2 f c5 d6 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W g8 a2 E f2 P e3 f5 g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62
 ·exact tree72QaFlat_part3 vb65 f h2 c6 h0 f0 r a0 h g6 q u F a9 b6 j b1 Q x d1 c2 W a2 E P e3 B g2 f7 old62 score62 plusaug29 plusaug30 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part5 {k l s a d o z i b yy R H T v w g e m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e)))) (.branch 20 (.branch 18 (.leaf m) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf rA) (.branch 22 (.leaf rB) (.leaf rC))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 6 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 2)))) (.branch 14 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 17))))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17)))))) (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))) (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 9)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))))) (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 21))))))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 (.leaf (.le (.num 0) (.var 22))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 19)) (.var 22)))))) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 20))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0)))))))) (.branch 42 (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 18)) (.var 22))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 18)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))) (.le (.num 0) (.sub (.var 10) (.var 12)))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))))) (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7))))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.sub (.var 20) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4)))))))) (.branch 58 (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.sub (.var 10) (.var 12)) (.mulL 2 (.sub (.sub (.var 15) (.var 9)) (.var 20)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 2 (.sub (.sub (.var 15) (.var 9)) (.var 20)))) (.num 6)))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 20)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 20)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.le (.num 0) (.sub (.add (.mulL 4 (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.mulL 2 (.add (.add (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 3)) (.var 16)) (.var 7)) (.num 1)))) (.var 17))))))) (.branch 60 (.branch 59 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 20))))) (.branch 61 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 26 (.step 47 (.step 38 (.step 51 (.step 49 (.sum 18 21 0x241e29110c0340d0487428450f0247a330908c5038130e43e38179b0623c198a476551e2e41a33038241c21000e436) (.sum 19 21 0x14444300681504872142143c088f40d09086281c04c3887c5b02872041805e460c4511dae20d19c0e048a811071ca001c436)) (.sum 16 21 0x141e544418341c122428443c147a14242450404c443e1c52705e186654761c78e41a140e141c5c004436)) (.step 53 (.step 54 (.sum 21 21 0x4b44221c1a04f04896880d243c07a3d12d0e802870d240434a280c90605481025c2c3382f03c1a9450d84b4760123c38506b5c8001e436) (.step 23 (.step 39 (.sum 19 21 0xdc423c888540d04a091444007850360b9221e0647a0c09cc901092280684c0a8a4a8178f23b12478d883419073fa0012c36) (.step 49 (.step 37 (.sum 20 22 0x6b84a2a4424041e1e4161e444330340941248440154284802e5143c0f42a0647a3a04e28c501e04c2a05e310621e47612478a841a0641c) (.step 16 (.sum 17 20 0x382509108c04054440e09091002850202e0a3d29010e0bc106208350a1b0a8ec34785a0d0507288005436) (.sum 19 22 0x4825074420704051110701a064120e880610f0223d34404188a00f0b00a291c05e080d4511d8623c4841a0e81c11072f20013436))) (.sum 19 21 0xe4421282c29110841a034122e8801d0a0b81704c2a048f4241300a040e05e420c4081a8d0360a4760a8f0dd068120e40400))) (.step 37 (.sum 12 4 0x84ac4082e84c) (.step 16 (.sum 17 18 0xe09458202a22020d0382414281017051e94808705e08350c1b0a8ec3478620d05072a8007436) (.sum 19 22 0x4825074420704051110701a064120e880610f0223d34404188a00f0b00a291c05e080d4511d8623c4841a0e81c11072f20013436))))) (.sum 19 20 0x8884110788222160341582411100223d0443a708082f0503e040242c380d4511d8963c5441a1c8a811070360018436))) (.sum 18 22 0xd108241e1d11078340d04834402d0f0247a0d0e98404171404c0a070b0145239172405e291d86478890684c0e090709436)) (.step 38 (.step 39 (.sum 19 22 0x2fa0b234445f06805048c6143243c0e8f447092002719450620982d0618a1f0b45c468eca11e26a0d11c0e268a807070aa0031436) (.step 49 (.step 57 (.step 37 (.sum 19 22 0xe025154428083c79110cc1a0ac285a878191e832080704e548085b140a8260ac2c548b888188f0391e476248f109068320e15436) (.step 47 (.step 16 (.sum 18 21 0x1f84a110798020511106412390a0a43c111e85c2415141c04c710f894087017944760d1e2c41a17038441cb9001c436) (.step 53 (.sum 19 21 0xd84a0e88471058f22211834128241d100ea1e0647a808083b1401e1605452540bca41a8f23b124788483419073fa0019436) (.step 35 (.step 36 (.sum 17 20 0x722109078a0404c123a14091e96848443a8c2318121c0981c141e041d0b1c0bca476163c4906aa81c241c) (.sum 19 21 0x384424083c710a0423d22c24b0874090e00a084504609818c0121c0260740838858d0178c0350e072508ec3d1e0f2071c41c)) (.sum 18 21 0xb442190780834170a0f43c151e9943a9811904041f140b04c150205c2c2114a305e3c1c99476291e1e41a150708436)))) (.step 48 (.sum 18 21 0xb442190780834170a0f43c151e904041f140b04c150205c2c2114a345c9817990603c1c99476291e1e41a150708436) (.step 16 (.sum 19 22 0x15c250b4423d0404d1103e0905c2810878191e85a1d3e404088a02c130520405c2c488b9b8178f23b0b4786e8340d150320e1f436) (.step 52 (.sum 12 2 0xc5c868) (.step 52 (.sum 18 22 0x2d108541e020805c283d0f0547a650e904041f140b04c150205c2c2114a605e8c1a0f072651d8a47879068140e150708436) (.step 52 (.sum 20 23 0x3a84a244422a02049444124283b43c0a47a444041dc502404c1b4081242c3c45cc905e17060540681907232476084788541a054540a41c22436) (.sum 19 22 0x18a2111820628800d088c21e0847a508740d04382020c4500e810630b1822e5d05e580d0681c9423b154786083411150420e07436)))))))) (.step 47 (.step 51 (.step 50 (.sum 18 21 0x241e2911034120d0a0543c091e8ec24410102c5018130643e3817bf06230191b066291da147859068ec0e09070e436) (.step 35 (.step 36 (.sum 17 20 0x722131078a0684c123a14091e96848443a8c2318121c0981c141e041d0b1c0bca476163c49069681c241c) (.step 53 (.sum 24 24 0x704421fb40207844442e03405442822843c01847a0fdc240d24101144500a804c03843e10541403842c0a805e3d606420906687406a0fd87207847625147810841a01841c038436) (.sum 19 22 0x1c2212041e0e804710a0423d22c24b0874090e00a084504602818c0121c0260e40838858d0178c03503872508ec211e0f2071c41c))) (.sum 19 23 0x69109720f0f40224068350a016111e43c148f4c90ea2023384041e8a068130ca040d42c108a5181783c39324760a8f0f1068520e1c436))) (.sum 16 23 0xb442f41e340268346428643c247a5c24a43a44043450c04c143e5c2ce05e50661872a4761478c41a440e241c3436)) (.step 53 (.sum 18 22 0x91089c1e51058a4442c0d03412050a0f43c091e984041f140204c050b0e45c8e17848623a1a8a476191e1641a09070c436) (.step 16 (.sum 15 21 0x1442383ca080e220c2818f450eaa02104c281030b222d0c5c60c501a963b24789834715060e2c36) (.step 52 (.sum 12 2 0xc5c868) (.step 52 (.sum 16 23 0x5442241e340238202c28643c247aa43aa4043450504c54082c2c2452e05ee0681872a4761478c41a5c0e241c5436) (.step 52 (.sum 20 24 0x654423ac1e114025482070c4432c283643c16c7a13c10714041b4506504c8c40832c2c8445a0cc5ca0868b506a0887270c76f7c1a48c5416c1c38c36) (.sum 17 23 0x2d108483c34023410291001850643c123d290eb48083450082615020b858e45cb02f2e1a030e4a4760a3c3106848383436)))))))) (.sum 21 23 0x25d1087883c52416502221d20d0978504143c1023d03d090108201304e492020831412e098d040825e16430189408ed6041a07a071c11504083849436))) (.step 47 (.step 35 (.step 53 (.step 37 (.step 23 (.sum 18 22 0x4e128e4421507ac4162911110340d04984401d0a1802e6d0f0542a091e8dc5028130e05e7c1a8a476191e1641a090731400) (.sum 12 4 0x84ac4082e84c)) (.sum 19 21 0xd84a0e88471058f22211834128241d100ea1e0647a808083b1401e1605452540bca41a8f23b124788483419073fa0019436)) (.step 16 (.sum 16 19 0x6442841e282008341c126440147a543a1406e4043408342c705e606a5476641a141c34001436) (.step 36 (.step 48 (.sum 18 21 0xc44219078dc12411002426191eb440448120404c13050ac08190b0a452a8178c060791d87c78d9068641c9f000a436) (.step 56 (.sum 18 21 0x24422008030342b0482440091e9c404181207c1417020142c381794060201c0a476031e2a41a41038241c23000c436) (.step 54 (.step 24 (.sum 17 21 0x74422a0f020801824744020180909828f4a43ab2024c120a8105c2c182f0e1b100e054760a0d0503848a8141c) (.step 58 (.sum 12 4 0x848860874c1a) (.sum 19 21 0x154421a83c130495a200f0301684c0d1e9221d56404120905813042041242c2a0bc2a1b05038030741e8ec051e01a0e39400))) (.step 55 (.sum 16 21 0x1442202008341c121440147aa40450480c2c1452705e4060486c206e54763478f41a440e141c74004436) (.sum 19 21 0x1b4421683c250494a20074260c8f46d0ea92020d0481c098230206e1607c52540bc061b028371e476138f09d068320e3dc00))))) (.step 49 (.step 25 (.step 48 (.sum 22 21 0xd744200d049184400830982347a0430e03e8329b1010a50481041301ec081af0b0d405e5501805a06a2bd1d83a4780b5068c841c49d0001e436) (.step 43 (.step 57 (.step 58 (.sum 12 4 0xc44860874c1a) (.step 24 (.sum 18 20 0x111096c1e0e0d0341211100d0301b098247a290e83846d90108c2c381791862361a8a476191e0c41a09070a436) (.step 44 (.sum 17 21 0xa442420f120806824a4400818091e948744032a202170b048a49056482c38179c0d4a476323c310684838e400) (.step 44 (.sum 12 4 0xc44858860c1a) (.sum 16 20 0x2c42241e2c4028300c7abc3a1032540490482c2c0c521858385e386a487260742c761c780c1c3c00))))) (.sum 18 21 0x1c44267078a02071100447ab10eb840460120341415020e42c24159c05e1e189586a121c944761d1e06c0e11070fc00)) (.step 43 (.sum 13 6 0x1040832823415a0c506a) (.step 43 (.step 57 (.step 58 (.sum 12 4 0xc44860874c1a) (.step 24 (.sum 18 20 0x111096c1e0e0d0341211100d0301b098247a290e83846d90108c2c381791862361a8a476191e0c41a09070a436) (.step 44 (.sum 17 23 0x1d1087040944030180509828f5743a1a08100ca4809204810261b0b0e0ac7058382f1c1a920e4c0742a3b291e028392400) (.step 44 (.sum 12 4 0xc44858860c1a) (.sum 16 20 0x2c42241e2c4028300c7abc3a1032540490482c2c0c521858385e386a487260742c761c780c1c3c00))))) (.step 58 (.sum 12 4 0xc44860874c1a) (.step 44 (.sum 20 22 0x46442220204644007c220a47a8643a06410180328c404540481d4082342c500563b0584605e2606a0a8721807432476514780a41c79400) (.step 44 (.sum 12 4 0xc44858860c1a) (.step 24 (.sum 18 20 0x111096c1e0e0d0341211100d0301b098247a290e83846d90108c2c381791862361a8a476191e0c41a09070a436) (.sum 19 22 0xe2210641e270407110030180447af8874320c9c202680482285868158a02c1c05e460c46c1a8683950074288ec991e0220e13400)))))) (.step 51 (.step 55 (.sum 19 23 0x39108fa010503406824c51008e130247a14875890100e0618048460981d0b0f82b0e05e540c46419860370a4761883477038120e43400) (.sum 22 23 0xd74420e90080f44400d049184400830982347a5510e810c380fa0ca6c4041041301ec081af0b03a0563501785a06e2bd1d82d41a0e9038c841c49d0001e436)) (.step 57 (.sum 19 22 0x11a2115c020f8248d100623d6643a260651901012062a0482385863148ac2b5405e1d0cc681a8a8393c4763c8344f038620e45c00) (.sum 18 22 0x51108d41e270081c1251100547ac50e82832a10118048290b07c520e15a305e2e198d06a0c1c99476190680c0e15071dc00))))))) (.sum 13 4 0xa1d20ca09106a)) (.step 24 (.sum 18 21 0xb4423107838200d048b440180c03426091e8a43a0501a8404190208c2c38178a06a291d8c41a1d038241c1d0003436) (.sum 17 20 0x7221250787040341272200c0c048f4a43a3a0371010c8108c2c702f3c188e0d4a476620d1d03848390400)))))) (.sum 22 22 0x2bd1087841e0b51102f834085049044400790f02ac260651e85043a0070e16d0468210100f45015413023c0815f0b0ac05e1f51d82647830d0682841c)) (.sum 17 18 0xe8843444141a2d100484c147a121d59010809814081e160517160bc54762a3c2506868a8141c))))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨⟨d6,h2⟩,⟨h0,f0⟩⟩⟩,⟨⟨⟨r,d3⟩,⟨a0,h⟩⟩,⟨⟨M,g6⟩,⟨q,u⟩⟩⟩⟩,⟨⟨⟨⟨F,J⟩,⟨a9,c0⟩⟩,⟨⟨b6,a4⟩,⟨b9,j⟩⟩⟩,⟨⟨⟨b1,a7⟩,⟨e1,Q⟩⟩,⟨⟨x,d1⟩,⟨c2,b4⟩⟩⟩⟩⟩,⟨⟨⟨⟨g8,⟨a2,E⟩⟩,⟨⟨P,e3⟩,⟨f5,B⟩⟩⟩,⟨⟨⟨g2,d9⟩,⟨f7,old62⟩⟩,⟨⟨score62,plusadv12⟩,⟨plusaug0,plusaug26⟩⟩⟩⟩,⟨⟨⟨⟨plusaug29,plusaug30⟩,⟨plusaug42,plusaug64⟩⟩,⟨⟨plusaug93,plusaug98⟩,⟨plusboost63,pluscut0⟩⟩⟩,⟨⟨⟨plusintO2,plusqhero25⟩,⟨plusqhero28,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part6 {k l s a d o z i b yy R H T v w g e m xr yr rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases f7 with f7|f7
 ·exact tree72QaFlat_part4 vb65 f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusv1 pluszs bad62
 ·exact tree72QaFlat_part5 vb65 I f d6 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 c2 b4 g8 a2 E P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part7 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf m)))) (.branch 20 (.branch 18 (.leaf xr) (.branch 19 (.leaf yr) (.leaf zz))) (.branch 21 (.leaf rA) (.branch 22 (.leaf rB) (.leaf rC))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 2))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.var 9))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 16)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 19))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15))))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.var 14) (.var 21)))) (.branch 31 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.add (.var 14) (.var 18)) (.var 19)) (.var 20)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 20)))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 17)) (.var 22))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 17)) (.var 22))))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 21))))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.branch 41 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))) (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.neg (.var 8))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.sub (.var 20) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 20))))) (.branch 52 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 49 (.step 47 (.step 48 (.step 45 (.step 46 (.sum 20 18 0x441e144440b412044681bc24384020541400c0c1c4568605a1805c3a05e14464464662c41a1c4100441c1c434) (.step 33 (.sum 18 17 0x241e291105c12091a00c243a1082c1413020744e97150e45624170a46407199641a03040241c) (.step 44 (.sum 22 21 0xe142e3851002841e1c90482846826309004c367090083240e10f05070c2c06f1390f4566a41623a05a4be178c846468d199d141a19b0405541c) (.step 16 (.sum 18 17 0x441ede08144442d0484468e1009c04215051c45660169f85c0c17944643d19ac41a11071c434) (.step 35 (.sum 22 20 0x18c0815744432d0e8e34120751a01742401f0d95304665900865c4c3390504fc082f1158c60580881681d0602451920541a3750406841c) (.sum 18 21 0x842e21100802069110bc12091a07846710088c1413020442c391588058081682060291901c66b90690410090706434)))))) (.step 37 (.step 44 (.sum 22 23 0x11442e451100454122290a04a46803d0d85cc0e4501299e4184510f0034141c7030cf4082290b07944e7a115a86058af01684a0605c9192d041a0550401141c) (.step 35 (.step 16 (.sum 23 20 0x3480404b1110d221d00ec121a48500f11a01c21b055c06feb08c349130d20254d84183488781af0504d2040f84567080b44b11914a20d01e450) (.sum 19 21 0x1c02098888710e91e090e428088d09301aa4230e44c3809421060e21e1ec141c81061159c02c3c05a288c991069c20802450)) (.step 24 (.sum 21 22 0xb885c5c440612221c10484a8503b0300da340850e14408c244020782503d0f08f82851408086160c31397a8ac5405a0d83021d193808341b41c) (.sum 18 21 0x942e25100a4440d0486428300c02468250e064041301a5846190204c2c0b1389c5239159c05a08180a4647d068241c)))) (.step 25 (.step 24 (.step 35 (.step 36 (.sum 21 22 0xe2090054160522200d0e80487c01c280281800b0a8048d007436bbc2300713004094904180920a017138070bc020601f431029190058cc1641a) (.sum 18 20 0x40120a444300c8e43a4b048e43e1d0982468e1008744c38128fc1439158285e08180a4642319ae41a090730c00)) (.sum 20 23 0x2a42e2a440484442803239c122e43e02428320300442a064688f8464c4020240e2e04a30c140240c2a4560985e060601e4641bc66e641a0641c)) (.sum 18 20 0x29110c032390e92c12790f900301d0982468e1008744c78128fc1439158285e08180a4642319ae41a090730c00)) (.step 24 (.step 35 (.step 36 (.sum 21 22 0xe2090054160522200d0e80487c01c280281800b0a8048d007436bbc2300713004094904180920a017138070bc020601f431029190058cc1641a) (.sum 18 22 0x46120a444240c8e43a33048b43e070885c26091a3240213038744c2c1289c1439158585e50180a4642f199641a090730c00)) (.sum 20 23 0x2a42e2a440484442803225c122e43e02428320300442a06468a38464c4021640e2e04a1cc141640c2a4561d85e560601e4642fc669641a0641c)) (.sum 18 22 0x291109032390e8cc12730f81c22460c05c26091a3240213038744c721289c1439158585e50180a4642f199641a090730c00))))) (.step 35 (.step 36 (.sum 22 18 0x4481204241e2951104d43a09b048214680370db4f84626900826c4c5410601dc14135138cc456084180a54641571996b41a) (.sum 21 18 0x190903041e3ea222bd0e9288241946807a1b40411abc80457c4c4e20a0f50211e8ac190603ea3244d068028a0af41c)) (.sum 18 21 0x1242e49100841e51110fc12111a124385611a440227050440c1b020942c15139c4561018144641719be41a11040441c))) (.sum 16 16 0x141e5444243a4c1214686402144c3414244e7456305e18625464b41a141c1434)) (.sum 17 19 0x90794888643a2209091a01848c4021a26050501818444e722b2418948c86466b20d0504048382400))
  ⟨⟨⟨⟨⟨vb65,⟨f,c5⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨a0,h⟩,⟨M,g6⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨J,⟨a9,c0⟩⟩⟩,⟨⟨b6,⟨a4,b9⟩⟩,⟨⟨j,D⟩,⟨b1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,⟨d1,c2⟩⟩,⟨W,⟨g8,a2⟩⟩⟩,⟨⟨E,⟨f2,P⟩⟩,⟨⟨e3,B⟩,⟨g2,f7⟩⟩⟩⟩,⟨⟨⟨old62,⟨score62,plusaug14⟩⟩,⟨⟨plusaug26,plusaug30⟩,⟨plusaug42,plusaug64⟩⟩⟩,⟨⟨plusaug93,⟨plusaug98,pluscut0⟩⟩,⟨⟨plusintO2,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part8 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB:ℤ}
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf zz) (.branch 21 (.leaf rA) (.leaf rB))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.branch 2 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))) (.branch 4 (.leaf (.le (.num 0) (.var 6))) (.branch 5 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))) (.branch 10 (.leaf (.le (.num 0) (.var 15))) (.branch 11 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 16)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 19)))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.var 17) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.var 18))) (.le (.num 0) (.var 18))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 14))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 27 (.leaf (.le (.num 0) (.sub (.num 1) (.var 20)))) (.leaf (.le (.num 0) (.add (.var 14) (.var 21)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.var 14) (.var 18)) (.var 19)) (.var 20)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 20))))))) (.branch 34 (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 20))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 20))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))) (.le (.num 0) (.sub (.var 10) (.var 12))))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 21))))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.sub (.var 20) (.num 1))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2)))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 20))))) (.branch 49 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 42 (.sum 20 22 0x18428184382c43c15c0e1c4223842a1042404462384020840a10c100840808c041844c99c4e280541445e05c605c414024460441604430) (.step 32 (.step 43 (.step 23 (.step 46 (.sum 12 2 0xc4c85c) (.step 46 (.sum 20 20 0x8428084384443c0302e26c0e044220842a0c4620c0403c40014c1013c041744440c4e5405c3c45e10c609a4140c4161e430) (.step 46 (.sum 12 3 0x85685cc60) (.step 46 (.step 41 (.sum 18 18 0x290f0c02e2f0382462410782040710008c10190108c4a39133205286170a45eb9051040c09058e430) (.sum 13 5 0x82e62441490a9414)) (.step 46 (.step 29 (.sum 12 2 0x83a85c) (.step 44 (.sum 12 2 0xc4c858) (.step 44 (.sum 18 18 0x290f0c02e2f03824620f078204071000c83a230429c4e0a158e058291788c60b90503c0c09058e430) (.step 44 (.sum 18 18 0x290f0502e210383c1c09188204071001003a15040140439132d44e2a160a45e15182041409058e430) (.sum 18 18 0x290f0c02e2f03824620f078204071000c83a23040e44ca713828560e160a45e23182e41409058e430))))) (.step 46 (.sum 13 4 0x60451290b8c0c) (.sum 13 5 0x82e62421520b9414))))))) (.sum 14 8 0x40b8c1e8100c0a51290544159460)) (.step 29 (.sum 16 21 0x5412543c440e2c22542a2c2414620c1ea4021040903a2c103c44844a744c20543056545eb4140c0c1416) (.step 44 (.sum 12 2 0xc4c858) (.step 44 (.sum 18 20 0x190a06438510f0cc0e11188643410101c400100e86c100d09874447b138585670161445e1b1832414110588430) (.step 44 (.sum 18 19 0xa43c290d8ac0e19070246208101c400540e854421f040e44c83138385648160a45e0b1816414090584430) (.sum 18 21 0xa428290e0a43c210383c1c09188a43408101c400160e8541015098e44c6113810562a160a45e151820414090584430)))))) (.step 43 (.step 45 (.step 23 (.step 31 (.sum 20 20 0x22428224381802e2dc0e114222242a064620f41e4003e24c10044442a44c2bc4e018560605a1e45e13c60b64140f40c06416) (.step 41 (.step 29 (.step 46 (.sum 12 2 0xc4c85c) (.step 46 (.sum 18 17 0xa43c17038246205078d03a0b0403c041d1121c4a24150205a38170a45e0b1816414050302416) (.step 46 (.sum 12 3 0x85685cc60) (.step 46 (.sum 14 6 0x307883a912a0524170c0c) (.step 46 (.sum 12 2 0x83a85c) (.step 46 (.sum 13 4 0x60451290b8c0c) (.sum 12 2 0x85285c))))))) (.step 40 (.sum 20 21 0x2a4282a4380502e0940e0541c0646205c1e5440014c0a3003a3403e154262a44ca144e7c050170560605a1e45e294602441406416) (.step 13 (.sum 18 17 0x3d81a510f0b40e1118b8400800e8541071131405296150305610169445e3d182c41411059c430) (.step 44 (.sum 12 2 0xc4c858) (.step 44 (.sum 18 18 0x290f0c02e2f03824620f079c400320e88c10a7138285638160205a291788c60b90503c0c09058e430) (.step 44 (.sum 18 19 0xb81a710f08c0e05188141e39000803a1d04034041d131705024148585460160105a1517a2414050587430) (.sum 18 21 0xa428290e0701a610f0bc0e09189c400080e88c1013010542639130dc4e10140e05808168a45e07182e414090584430))))))) (.sum 13 5 0x82e62441490a9414))) (.step 40 (.step 46 (.sum 12 2 0xc4c85c) (.step 46 (.sum 17 21 0x6428321c13038183824620a0f3100058141c101a1311110d89d0050202a0215840b4e05c522f1b18248282416) (.step 46 (.sum 12 3 0x85685cc60) (.step 46 (.sum 14 7 0x102e3078c0a5129054816905c) (.step 46 (.sum 18 21 0xe428390e0402e1b0380c1c09188341e710004c0a0f0407426391334c4e60140685628169005c29178cc60690502416) (.step 46 (.sum 13 4 0x60451290b8c0c) (.sum 14 6 0x40b8c0a3021054816a05c))))))) (.sum 18 19 0x2a43c4a0b8c40e05188841e39000ac102b128744c94140c8541e15a605a15178ac60c1050840c050587430))) (.step 29 (.sum 21 16 0x521e007038048c4054322d81d03b040058080744498e250ec150040b40a45e006300590500488c34416) (.step 22 (.sum 17 20 0x3a141d0e0581c502c16100518988698400441d07040c84c544cbe270215820b4545e263035050288c1416) (.sum 23 21 0x2764284ec8700ff0386901601441c0b48c50e10d0042194ec40007881419b040366021a442601c898317138ff02d1c245e38b8c1249050962230aa416)))) (.step 29 (.sum 16 20 0x6412543c3c0e3422642a34241462c4021040b03a2c103c44b44a544c18544056545eb41414461416) (.step 40 (.sum 20 21 0x4a4284a438044121e40e05c1c0e4620e0409440010c0a2403a10410254260c4444644c9c44e900504645e384609e4140e4460e416) (.step 13 (.sum 18 21 0x1181a550f0c436370385c222d0a85c240918864003a0e864422d040c44c2d138b0501c158a45e850501446090582430) (.step 44 (.sum 12 2 0xc4c858) (.step 44 (.sum 18 20 0x310a0c43809060601a590f0bc0e09189c400080e88c1019098dc4e12158e058291781c60b9050c40c090582430) (.step 44 (.sum 14 11 0x101a90f0c0e3018c10b12a05041508568162414) (.sum 19 22 0x82141043820034d10f0421b19c0e088c4e1000222114c101084c0b128c22610050190ac80160a22f01c60b882809118220b04430))))))))))
  ⟨⟨⟨⟨⟨f,⟨c5,h2⟩⟩,⟨c6,⟨h0,f0⟩⟩⟩,⟨⟨r,⟨a0,h⟩⟩,⟨M,⟨q,u⟩⟩⟩⟩,⟨⟨⟨F,⟨J,a9⟩⟩,⟨c0,⟨b6,a4⟩⟩⟩,⟨⟨b9,⟨j,D⟩⟩,⟨⟨b1,a7⟩,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,W⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨d9,f7⟩⟩,⟨old62,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusaug30⟩⟩,⟨plusaug42,⟨plusaug64,plusaug93⟩⟩⟩,⟨⟨plusaug98,⟨plusboost63,pluscut0⟩⟩,⟨⟨plusone62,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part9 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e)))) (.branch 20 (.branch 18 (.leaf m) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf zz) (.branch 22 (.leaf rA) (.leaf rB))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.branch 2 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 17)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))) (.branch 12 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 17)))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 20)))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.var 18))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 14))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.leaf (.le (.num 0) (.add (.var 14) (.var 22)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.add (.var 14) (.var 19)) (.var 20)) (.var 21)))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 21))))))) (.branch 35 (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 21))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 21))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))) (.le (.num 0) (.sub (.var 10) (.var 12))))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 22))))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12)))))) (.branch 38 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 41 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.sub (.var 21) (.num 1))))))) (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.num 1))) (.le (.num 0) (.sub (.var 1) (.num 2)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1)))))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.le (.num 0) (.sub (.add (.mulL 4 (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.mulL 2 (.add (.add (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 3)) (.var 16)) (.var 7)) (.num 1)))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21))))) (.branch 52 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 48 (.sum 12 2 0xc4e860) (.step 48 (.step 45 (.sum 12 2 0xc4e85a) (.step 46 (.step 30 (.step 43 (.step 33 (.step 42 (.sum 17 16 0x521f1704048d0204262010b048581044464e2808151c0c0a4641e335906048346432) (.step 24 (.sum 18 18 0x150f86030070408426410b0146849010b4060d0208c4a1d13b24509c150105c151917418050687432) (.sum 18 20 0x150f87030070408426410b0146849010b4060f03024160f028340807128744ec914290543c17054642d0607432))) (.sum 19 19 0x29070a21f0b4101c84c710b0223406c220c084150480e050c408808a060158e030144645883021038220d1c432)) (.sum 18 17 0xa43e17040246805088d03c0b0483c081d11a1c4c24158205c38180a4640b199641805038241a)) (.sum 18 21 0x1242a490e9443e3f040446809089243691008a03c270482c08250a05446b7140405c7018144642719be41809038441a)) (.step 23 (.sum 21 20 0x462152310e8488380cc10320171110b020848144687821b561008238242dc083c214063141380b8644642a6334110608c8901441a) (.sum 23 21 0x27642a4ec8740ff040690170144200b48d10e10d80421a4ec40207881819b048366041a442801c89c317140ff02e1c246438b8cd249060962240aa41a)))) (.step 48 (.step 44 (.sum 12 3 0x858860c66) (.step 45 (.sum 12 2 0xc4e85a) (.step 30 (.step 33 (.step 43 (.step 47 (.sum 18 19 0xa43e210407426390b02468130882042150484c0a3913a045030158605814178a46459060940e09068e432) (.sum 18 19 0xa43e0d0407426390b0246813088204213028e44e95140c05604160505e29190546659060940e09068e432)) (.sum 18 17 0xa43e170402468050882042340f02c121d11a1c4c3913890560e160a4640b199641805038241a)) (.sum 20 18 0x2241c2843e0141018c263142c0846832404520427283c0341210446cb44c3405828464584181c4480841a18432)) (.step 41 (.sum 20 21 0x4542a4543a1441426410034200e46803c228a4020cc0c2803c14c1222c280ec465444eab4508b052464643146699418074480e41a) (.step 33 (.step 15 (.sum 18 18 0x30078a43e170402c26150b02468081092402360f02c123913a5c500e160a4640b199641809068e432) (.sum 20 22 0x2a42a2a43a2701e8043e39c10024260442c0a4680a042844022ac12154284644e2bc50240521a8583246403c66e64184e40e0a41a1c432)) (.step 46 (.step 15 (.sum 18 18 0x30078a43e170402c26150b0246849008d83c0b048e44e97140385808170a4640b199641809068e432) (.step 45 (.sum 18 21 0xa42a290e8701e610f8bc10091a1c402080f08c12150a0dc5010148485838168205c291901c66b9060e40e090684432) (.step 45 (.sum 18 20 0x3007a243e2f0402c26150b0246849008d83c23048e44e7f141805218161805a08170386029192e41809068e432) (.sum 18 21 0xa42a290e8701e610f8bc10091a1c402080f08c1213020542839138dc5010148e05a08170a4640719ae418090684432)))) (.step 23 (.sum 21 20 0x462152310e8488380cc10320171110b020848144687821b561008238242dc083c214063141380b8644642a6334110608c8901441a) (.sum 23 21 0x27642a4ec8740ff040690170144200b48d10e10d80421a4ec40207881819b048366041a442801c89c317140ff02e1c246438b8cd249060962240aa41a)))))))) (.step 48 (.step 45 (.sum 12 2 0xc4e85a) (.step 46 (.step 42 (.step 24 (.sum 17 17 0x543e30180704028d0842272010d0211894744ec82a04172a0c05464ba0c2103828347432) (.sum 18 19 0x543e180c01c10051a0b42239008340c0d0202c4a19130744e94150d05c6c18054642d060840e050687432)) (.step 24 (.sum 18 18 0x150f86030070408426410b0146849010b4060d0208c4a1d13b24509c150105c151917418050687432) (.sum 18 20 0x150f87030070408426410b0146849010b4060f03024160f028340807128744ec914290543c17054642d0607432))) (.step 23 (.sum 21 20 0x462152310e8488380cc10320171110b020848144687821b561008238242dc083c214063141380b8644642a6334110608c8901441a) (.sum 23 21 0x27642a4ec8740ff040690170144200b48d10e10d80421a4ec40207881819b048366041a442801c89c317140ff02e1c246438b8cd249060962240aa41a)))) (.step 48 (.step 30 (.sum 12 2 0x83c860) (.step 45 (.sum 12 2 0xc4e85a) (.step 41 (.sum 20 21 0x4542a4543a1441426410034200e46803c228a4020cc0c2803c14c1222c280ec465444eab4508b052464643146699418074480e41a) (.step 46 (.step 15 (.step 42 (.sum 19 18 0xc00f1443e16820070981a1604468648047a0f02a091c44e968a038150202e14464188ccb1060220d1c432) (.step 24 (.sum 18 18 0x150f86030070408426410b0146849010b4060d0208c4a1d13b24509c150105c151917418050687432) (.sum 18 20 0x150f87030070408426410b0146849010b4060f03024160f028340807128744ec914290543c17054642d0607432))) (.step 45 (.sum 18 21 0xe42a390e8501e510f8bc10091a01422110d9c402140f08c120b020742857140e05a08170a4640f19ae4182d038241a) (.step 45 (.step 42 (.sum 18 19 0xc01e890f8bc10091a1c402400f08c1213020e44e7f141805228151805a08170a4640719ae41809068e432) (.step 24 (.sum 18 18 0x150f86030070408426410b0146849010b4060d0208c4a1d13b24509c150105c151917418050687432) (.sum 18 20 0x150f87030070408426410b0146849010b4060f03024160f028340807128744ec914290543c17054642d0607432))) (.sum 18 21 0xa42a290e8701e610f8bc10091a1c402080f08c1213020542839138dc5010148e05a08170a4640719ae418090684432)))) (.step 23 (.sum 21 20 0x462152310e8488380cc10320171110b020848144687821b561008238242dc083c214063141380b8644642a6334110608c8901441a) (.sum 23 21 0x27642a4ec8740ff040690170144200b48d10e10d80421a4ec40207881819b048366041a442801c89c317140ff02e1c246438b8cd249060962240aa41a)))))) (.step 48 (.sum 13 4 0x60551310c0c0e) (.step 45 (.sum 12 2 0xc4e85a) (.step 42 (.sum 12 2 0x854860) (.step 46 (.step 24 (.sum 18 18 0x150f86030070408426410b0146849010b4060d0208c4a1d13b24509c150105c151917418050687432) (.sum 18 20 0x150f87030070408426410b0146849010b4060f03024160f028340807128744ec914290543c17054642d0607432)) (.step 23 (.sum 21 20 0x462152310e8488380cc10320171110b020848144687821b561008238242dc083c214063141380b8644642a6334110608c8901441a) (.sum 23 21 0x27642a4ec8740ff040690170144200b48d10e10d80421a4ec40207881819b048366041a442801c89c317140ff02e1c246438b8cd249060962240aa41a)))))))))))
  ⟨⟨⟨⟨⟨I,⟨f,c5⟩⟩,⟨d6,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,a0⟩⟩,⟨⟨h,M⟩,⟨g6,q⟩⟩⟩⟩,⟨⟨⟨u,⟨F,J⟩⟩,⟨a9,⟨c0,b6⟩⟩⟩,⟨⟨a4,⟨j,D⟩⟩,⟨⟨b1,a7⟩,⟨Q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,W⟩⟩,⟨E,⟨f2,P⟩⟩⟩,⟨⟨f5,⟨d9,f7⟩⟩,⟨⟨old62,score62⟩,⟨plusaug14,plusaug26⟩⟩⟩⟩,⟨⟨⟨plusaug29,⟨plusaug30,plusaug42⟩⟩,⟨⟨plusaug64,plusaug93⟩,⟨plusaug98,plusboost63⟩⟩⟩,⟨⟨pluscut0,⟨plusintO2,plusone62⟩⟩,⟨⟨plusqrr,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part10 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB:ℤ}
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases b1 with b1|b1
 ·exact tree72QaFlat_part8 f c5 h2 c6 h0 f0 r a0 h M q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusone62 plusv1 pluszs bad62
 ·exact tree72QaFlat_part9 I f c5 d6 h2 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part11 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree72QaFlat_part7 vb65 f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 Q x d1 c2 W g8 a2 E f2 P e3 B g2 f7 old62 score62 plusaug14 plusaug26 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 pluscut0 plusintO2 plusv1 pluszs bad62
 ·exact tree72QaFlat_part10 I f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W E f2 P f5 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part12 {k l s a d o z i b yy R H T v w g m xr yr zz rA rB:ℤ}
 (vb65:0≤ i)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (f7:0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 16 (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g)))) (.branch 19 (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf zz) (.branch 21 (.leaf rA) (.leaf rB))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 16)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.var 2))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 16)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 19))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.var 18))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 20))))))) (.branch 32 (.branch 30 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.var 14) (.var 18)) (.var 19)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 20)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 21))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))))) (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 40 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 20)))) (.branch 46 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 25 (.step 40 (.step 43 (.step 23 (.step 15 (.sum 18 19 0x742c1d0f0281e3110038320f0403c261c0b8943a051704c460904870500415854580d16a0418050699400) (.sum 19 23 0x5d0b0ba1e0501e56880380c8720806c261a05c7d0e8222e1e4021f88c210482a151c050080ac51160622d76418148181106ad20005434)) (.step 41 (.step 42 (.sum 18 19 0x241c29100c0320d041143a091705c22710088c4638141b0523c150a4585516ae41817030241a91000e434) (.step 15 (.sum 20 19 0xe41c2881e464401541016c262d02e2343a0e45c3040211c460ec48620501f854464580ac5a9a4180e41a88c0045434) (.sum 18 23 0xc42c310f0601e591008c1005098202e190e8245c61008344617048642a38140385408158a4580b16ae41831030241a5b0002434))) (.sum 20 20 0x28440300320a41016c262d02e4243a0845c00c2216402214461c406300504605228458b841800c0c0444a0841ae240038434))) (.sum 19 17 0x441c28880680c866080445c70804110586e0905c06380ac51160a62d604181c8940906826001c434)) (.sum 17 19 0x5070a88048321a08110e828b8c40212230704868100c483a273c140a8b0345aa20c0d03028346434)) (.step 23 (.step 40 (.step 43 (.sum 19 22 0xe2161c43c14838490518220108321c8201b09868171f43a088b8790087e23084120f85470140d82b14458188b591060220d5a400) (.step 33 (.step 34 (.sum 22 19 0x15f0441350b04d43c109070f244009b04026c261340b82145c0370db4f8425410581dc12135120cc050084158a545815716a05418) (.step 24 (.sum 18 21 0xf844390b0e43c150702440020c87410240c04c24091716438b900844122f0a8e05008158a45819169c4180906ad400) (.sum 23 21 0x27642c4ec878961070906080d20300288401691721c21c0084369d88040f102858e090b7c06348854998140ff02b1c245809d8b52490605520d1a6c00))) (.sum 20 21 0x2a42c2a43c2e41c444401103224c10024260402e0645c044381a8424c4021bc120fc061342a2a050060561e45802c5a924180641a))) (.step 31 (.sum 18 21 0xa440140c8e426700b8243a390a0245ce10109c0a9c0f814462702034061d120d44c09138a45825169641819128241a) (.step 24 (.sum 18 22 0x550b1543c3910038322104080300d0e844240d1716438e9009083e0711864123b0a8b44edc140f4583916b541815128341a) (.sum 20 22 0x4d42c4d43c4e440138320441005c261b0300b02e4143a0b45c364388440220c46054062ec2a1b44eb1050374583545add4181944a0b41a)))) (.step 40 (.step 43 (.step 34 (.sum 20 22 0x388443842c3843c0841c604401c03214c262902e3643a0845c094220240e1e4021b44610416074061c42a284582d45ac84180940c1c44a) (.sum 18 22 0x2110c42c310f0541c5910060320d0402426100b9143a09171440223118642a38140905629160645ab9060241ac50002434)) (.sum 20 21 0x4642c4643c4e41c644401903239c10024260402e0a45c14438844022ac121ac062342a46050120563245803c5ae64180a41a2bc00)) (.sum 21 23 0x24d0b126878724401441902d0402584c064201281717d0e82a8b88a4386e2010490285f88c0541224e150b513a3c0a0694583922d60d060668941541a))))
  ⟨⟨⟨⟨⟨vb65,f⟩,⟨c5,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨a0,⟨h,M⟩⟩⟩⟩,⟨⟨⟨g6,⟨q,u⟩⟩,⟨F,⟨J,a9⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨b9,⟨j,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨b1,⟨a7,Q⟩⟩,⟨x,⟨d1,c2⟩⟩⟩,⟨⟨b4,⟨E,f2⟩⟩,⟨P,⟨e3,B⟩⟩⟩⟩,⟨⟨⟨f7,⟨old62,score62⟩⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug64,⟨plusaug98,pluscut0⟩⟩,⟨plusv1,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part13 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases f7 with f7|f7
 ·exact tree72QaFlat_part11 vb65 I f c5 d6 h2 c6 h0 f0 r a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62
 ·exact tree72QaFlat_part12 vb65 f c5 h2 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 b4 E f2 P e3 B f7 old62 score62 plusaug26 plusaug29 plusaug30 plusaug64 plusaug98 pluscut0 plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part14 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 rcases E with E|E
 ·exact tree72QaFlat_part6 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j b1 a7 e1 Q x d1 h1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62
 ·exact tree72QaFlat_part13 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 Q x d1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusv1 pluszs bad62

set_option maxHeartbeats 14000000 in
private theorem tree72QaFlat_part15 {k l s a d o z i b yy R H T v w g e m xr yr zz rA rB rC:ℤ}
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
 (g6:0≤ s)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -2+yy-g+rA)
 (e3:0≤ -i∨0≤ -1+i)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z)
 (bad62:8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf zz))) (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 17)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 2))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))) (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 9)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.num 1) (.var 14)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.branch 30 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.add (.var 14) (.var 22)))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 23))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.var 14) (.var 19)) (.var 23))) (.le (.num 0) (.add (.sub (.add (.var 14) (.var 19)) (.var 20)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 9)) (.var 15)) (.var 21)))) (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))))) (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 18)) (.var 23))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 18)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))) (.le (.num 0) (.sub (.var 10) (.var 12)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 22)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 22)))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 13 (.var 7))) (.mulL 2 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 14))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.branch 44 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1)))))))))) (.branch 53 (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.le (.num 0) (.sub (.add (.mulL 4 (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.mulL 2 (.add (.add (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 3)) (.var 16)) (.var 7)) (.num 1)))) (.var 17))))))) (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 21))))) (.branch 56 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 8 (.var 0)) (.mulL 7 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 3 (.var 6))) (.mulL 32 (.var 7))) (.mulL 7 (.var 8))) (.mulL 11 (.var 9))) (.mulL 6 (.var 10))) (.mulL 14 (.var 11))) (.mulL 1 (.var 12))) (.mulL 5 (.var 13))) (.mulL 7 (.var 14))) (.num 0)))))))))
  (.step 53 (.step 25 (.step 39 (.step 40 (.step 45 (.step 47 (.sum 18 20 0xa1118e032390f05414091c08422c90e0204e71010dc0e1c140441a09059cc0c38169205e101a8a46c611b97410) (.sum 20 20 0xb0418604462a43c414141047006c22b04381004e6040415050294160ec0c204527005a1c05e5046c1446e154101041c06434)) (.step 47 (.sum 18 19 0xc41891118c0320d05024700f08ae43808139c40423039540c39161905a2c178a46c451b9041009070e434) (.step 50 (.sum 18 19 0x2e41891118c0325105024700f08ae43808139c40445058cc0c39160805a181791064291b1041009070e434) (.step 23 (.sum 19 20 0x9a830ad1181c1909c140484c100b81214064709287018138f20200c16178a4a9161502d138643c8d8491b8320e13434) (.sum 20 20 0x9041854446060321241404c260902e0c47003c22904380c04e3e40416452544585405a240643c46c2446e03c100c41c28434))))) (.step 23 (.sum 20 21 0x8e4185f4461d8321041408c261102e2743a08c28064707d4380604e1e4041385007416054522a4581e46c1246e0641c7840020434) (.sum 21 20 0x820f4f5061da88c4683209e0a0430984205c7643a082384f50e00386c904041d82800f148da8b05046c1763707d072af80069434))) (.sum 19 19 0x1107ab20c504463806425050223801422c887070139c20203c0e108342905816061446c348dc3915032001c434)) (.step 33 (.step 39 (.sum 18 19 0x3241831118e0321d050247007089643848139c4041106874160b0302458291b0c46e11040645411000e434) (.step 40 (.step 24 (.step 47 (.step 38 (.step 46 (.step 36 (.sum 21 20 0x242230800c8a88780c47025e112110e00886c0d412768242a10109381c2a0509102e2ec178c40d43c46c80a370090404c8a83441c) (.step 51 (.sum 12 2 0xc58866) (.step 51 (.sum 17 18 0x18830c4461a0a0308048e164380818281218808240e06061114880b8e0665236191b848386434) (.step 51 (.sum 12 3 0x85e866c6e) (.step 51 (.sum 21 20 0x242230800c8a88780c47025e112110e00886c0d41254202127038540a04640a76a2b488172020cc6206a1e2360090404c8a83441c) (.step 51 (.step 34 (.sum 12 2 0x844866) (.step 52 (.sum 19 22 0x70210c446028801b0981a10024702c870490480818340480480825038b4220d04c0e85439160982f2a068900d4291b0ca370241c) (.sum 19 24 0x180845500862230243c0c84c0f08012381643824824040c19024044042e0880414060260642a1c8b010170082f0a868980d4291b03a370241c))) (.step 51 (.sum 13 4 0x60651590ccc10) (.sum 12 2 0x85c866)))))))) (.sum 17 18 0xe084941832230a0c8784c14705a1c19020e0985c0c32050f0a828b1605c2a361704068a8141c)) (.step 45 (.step 50 (.step 36 (.step 37 (.sum 22 19 0xa304a06d060124460150f0034700850e00ac3600c138030308c01200a40400a140d841a06d0580845200a1786406403d1b00146e) (.sum 18 20 0x5c128c446390f034141b0802470030896438040c1c40451038705038168505e58193c06a291b0b46e090725400)) (.sum 17 21 0x8042620c311186828d4401612091c2c8701030b02469010a0981c0c1205110a868a4e05a5236111b83820241c)) (.sum 21 21 0x6e41ecd20c2d1118500648c43c1160a03d1000f8481e470a521c00f0da6c808460500782608d149960b43285e884322591b1128dc4141c)) (.sum 17 18 0xe084941832230a0c9688024240a382d0e2c808404c0a050f0a828b0b05a2a36151b868a8141c))) (.step 45 (.sum 19 20 0xa8830f1118c21e2141401840291c3721c0a04e14060c10100e070c0502482c5d14a302d1505e648d8251b8520e01400) (.step 38 (.step 50 (.sum 18 21 0x1a042611186414691005c20111c2c438781383030d10110c0e1d058d42a05148c4566817bc064d81a9446c39150441c) (.step 34 (.sum 22 22 0x1cc108ca41e3f9060c04460220c81943c0e7098204705810e0084125e4138324044301100c8501cc13039c2a0a914b90456340178a046c1c11502041c) (.step 48 (.sum 12 2 0xc58860) (.step 48 (.sum 16 19 0x1042941864461c1414401470b438083064040c2a2452605a105e70601864546c246e141c2434) (.step 48 (.sum 17 23 0x14109888c943c1a0a0b09938402470b21c4413930612404b82212140a0982c2a722c68168c0bdc8601032081a948d8241c) (.sum 16 21 0x3042741864461c1434402c201470b4380830e40408441c2a7458705a105e78600864546c246e141c4434)))))) (.sum 17 18 0xe084941832230a0c9688024240a382d0e2c808404c0a050f0a828b0b05a2a36151b868a8141c)))) (.sum 13 4 0xa2350e209c830)) (.step 38 (.step 46 (.step 52 (.step 45 (.sum 16 21 0x7042741e644628323c26643a14701c22b4383412104e3050704c3c2a705a9068546c346e1c10141c5400) (.sum 18 22 0x6c10a041e29061e446360c8dc268d0e85470dd0e0f4123101118506c130dc2a0514a3458cc16ad068651b0f46e150706434)) (.step 45 (.sum 20 24 0x570427941e2d4020e41860446348322bc263143a1047030c22b04381541232404188505704c2bc2a7005a5105c168685046c3046e1a4101041c19434) (.sum 21 24 0x418215150795c80508446464191070983a840b943a162387910e0d8825624042e42820c13083855344589e82d444170ae0d03e06a6e2362111b858838b1434))) (.sum 17 18 0xe084941832230a0c8784c14705a1c19020e0985c0c32050f0a828b1605c2a361704068a8141c)) (.step 45 (.step 49 (.step 23 (.step 37 (.sum 19 22 0x9c250e0420a83d0906062231103206828611003a131802e36874150a01238164381b0a028130702d1f062148d8191b8120e31400) (.sum 19 21 0xd84a0e08579061222311832128281d100ea1d064708487101010742803c2a0a8a4a816948311e46c248dc19073fa0019434)) (.step 37 (.sum 12 4 0x84ac4082e84c) (.sum 19 21 0xd84a0e08579061222311832128281d100ea1d064708487101010742803c2a0a8a4a816948311e46c248dc19073fa0019434))) (.sum 25 22 0xb7c08424e41e17720c13b1118144828848440003e1005150901a48e0906438019a1b424101002d81c28a04c07ba050b7d0a8ab00b417c06220d23605311b85a0838942400)) (.sum 17 18 0xe084941832230a0c9688024240a382d0e2c808404c0a050f0a828b0b05a2a36151b868a8141c))))) (.step 39 (.sum 18 19 0x3241831118e0321d050247007089643848139c4041106874160b0302458291b0c46e11040645411000e434) (.step 40 (.step 24 (.step 38 (.step 45 (.step 46 (.sum 24 23 0x21c42c21c0420f441848c44602a414072426033c200684708b04380264362ce04e19b03027040409ac0e0e404c0e443e10e42a05e45228c05a09e05c20846c11246e1e441c) (.sum 17 22 0xe85870420a0c35118684c1470ca1c030d8809c283012020d038c098643e36060b0287854605a482e151b07820641c)) (.step 23 (.step 34 (.step 47 (.step 51 (.sum 12 2 0xc58866) (.step 51 (.sum 19 21 0xe42c1c084910619223094140e84c380b832385e4380c09c180c05e070f044178180902872290a05a540cc791b082370641c) (.step 51 (.sum 12 3 0x85e866c6e) (.step 51 (.sum 24 21 0x2bc42c2bc04238a41851444612803215e4260844202bc02e0644700194229c4438004436023412222c0e12e04407dc0c28240a3880661f446c15a45408c41c) (.step 51 (.sum 12 2 0x844866) (.step 51 (.sum 13 4 0x60651590ccc10) (.step 49 (.sum 14 11 0x832309902e30a24063038844303205a4189066) (.sum 19 21 0xe42c1c08471061322307414088e1210e020181c4040b81c050584e060742a0e8a471160e02d04062288d8311b822080441c)))))))) (.sum 19 21 0x764183088c280c89a0a1c4267005c710a022382c438e080c101380607500442882c0303072293c456340bc511b0722a0441c)) (.sum 21 21 0x3c42c1e0211e10612088c1e41402e100391c2248700e04e070181e10102181c2404404a0b0790a8268a4624585502d1191b0548dc0e41c)) (.step 34 (.step 51 (.sum 12 2 0xc58866) (.step 51 (.sum 21 22 0x6c858360424e20c3491184e82812c26128170691c3148706404e1f8180890101d81c42844076060c502836854404525b0332091b03a8dc1a41c) (.step 51 (.sum 15 8 0x483c30988172406409ca11222b1066) (.step 51 (.sum 19 22 0xe2161c0424c830d111850190e4263805c111c072116443802824101386e070a84434814390a8082d22066288d803040722a0441c) (.step 51 (.sum 12 2 0x844866) (.step 51 (.sum 13 4 0x60651590ccc10) (.sum 17 21 0x742c382125061a88c28322213200b828e1943812030f03840883c0c32050f0a828b0d05a8833151b068a8141c))))))) (.sum 21 21 0x3c42c1e0211e10612088c1e41402e100391c2248700e04e070181e10102181c2404404a0b0790a8268a4624585502d1191b0548dc0e41c)))) (.step 45 (.step 49 (.step 47 (.step 36 (.step 37 (.step 50 (.sum 22 19 0xa304a06d060124460150f0034700850e00ac3600c138030308c01200a40400a140d841a06d0580845200a1786406403d1b00146e) (.sum 18 20 0x390b0e042b9061a446140c82470c90e00c1208139c40409030742a10178d864291b1146e09040745409070b400)) (.sum 20 22 0x4f84a30446110323843c0c414194400fc200cc240847058438a24042ec0e1c0501904c3805a2905e2a0624006a2846c4146e0841cc2400)) (.sum 18 23 0xe42c38108c4186911850320d05074400f0902470c90e27048a90108c0e1c131540c1d0a8e05a2c178c062291b1146e33040241c)) (.sum 19 20 0xa8830f1118c21e2141401840291c3721c0a04e14060c10100e070c0502482c5d14a302d1505e648d8251b8520e01400)) (.sum 18 20 0x3d061e446310f07c140b0805470dd0e05030610107c0e18140941a07028bc528c1685062651b0dc6e030700c00)) (.step 49 (.step 23 (.sum 19 22 0x821610042a8830891185019154141a880050987817034708287071010682610c16018540b148aa2c2f05a2e0c43d1b04a370341c) (.sum 20 22 0x2042c200426c41844446050321b41421c401682e05c240647082438564042184c124161042a054522a4586d05a100621e46c1246e0641c)) (.sum 19 21 0xe42c1c08471061322307414088e1210e020181c4040b81c050584e060742a0e8a471160e02d04062288d8311b822080441c)))) (.sum 13 4 0xa2350e209c830)) (.step 47 (.step 50 (.step 45 (.step 49 (.sum 21 21 0x6942c348215dd0618688c348320620a21d0e81e8e17743801e1b349010870a06441a1a615188168510bc780620c83212d1b0a48dd31400) (.sum 18 21 0x842c20108441e4106144460d0500c20091c26438410103c0e11068240c110a8345238168105e08188a46c1d1b8b400)) (.sum 17 21 0x742c38212d061a88c28320a1d051c32870e4041a070214098183c2a0a2c2016840bc546c42370704068a8141c)) (.sum 18 20 0x390b0e042b9061a446140c82470c90e00c1208139c40409030742a10178d864291b1146e09040745409070b400)) (.step 49 (.step 37 (.step 23 (.sum 23 21 0xb884a18885831010810a0f40c4182d888c2a00c83420a06242618805c28d0e80e2382bc4380a30a01bd0581b82f0870621188d81fd1b83122a01c41c) (.sum 20 22 0x2d84a2a42c2a0421641e8a4184e4460f0320ec261d02e2a43a06470964381604e1a404150501542a064581105e1e46c1346e124540641c)) (.sum 19 21 0x884a2a8585410a2a0c274460f064210505a1d0347096870a90102c2806416158542d16040310f46c1c8dc151501a0e37400)) (.sum 18 20 0x350b0d042b50619446140c85c14091c3043869010241a190586c2a03148285e08188a46c2b1b87454050702c00))))))) (.sum 12 4 0xc18c46c3886a))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨⟨c5,d6⟩,⟨h2,h0⟩⟩⟩,⟨⟨f0,⟨r,d3⟩⟩,⟨⟨a0,h⟩,⟨M,g6⟩⟩⟩⟩,⟨⟨⟨u,⟨F,a9⟩⟩,⟨⟨c0,b6⟩,⟨a4,b9⟩⟩⟩,⟨⟨j,⟨D,b1⟩⟩,⟨⟨e1,Q⟩,⟨x,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨c2,⟨b4,W⟩⟩,⟨⟨g8,a2⟩,⟨E,f2⟩⟩⟩,⟨⟨P,⟨e3,B⟩⟩,⟨⟨g2,d9⟩,⟨f7,old62⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug64⟩,⟨plusaug98,plusboost63⟩⟩⟩,⟨⟨⟨pluscut0,plusintO2⟩,⟨plusone62,plusqrr⟩⟩,⟨⟨plusred,plusv1⟩,⟨pluszs,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree72QaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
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
 (g6:0≤ s)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (e3:0≤ -i∨0≤ -1+i)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug64:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug93:0≤ -(l)+(1)∨0≤ (l)-(2))
 (plusaug98:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusqhero25:0≤ (4)-((R-T)-2*(g-yy-rA))∨0≤ ((R-T)-2*(g-yy-rA))-(6))
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA)
 (pluszs:0≤ 1-z):
 0≤8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w:=by
 by_contra! bad62
 rcases P with P|P
 ·exact tree72QaFlat_part14 vb65 I f c5 d6 h2 c6 h0 f0 r d3 a0 h M g6 q u F J a9 c0 b6 a4 b9 j D b1 a7 e1 Q x d1 h1 c2 b4 W g8 a2 E f2 P e3 f5 B g2 d9 f7 old62 score62 plusadv12 plusaug0 plusaug14 plusaug26 plusaug29 plusaug30 plusaug42 plusaug64 plusaug93 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqhero25 plusqhero28 plusqrr plusred plusv1 pluszs bad62
 ·exact tree72QaFlat_part15 vb65 I f c5 d6 h2 h0 f0 r d3 a0 h M g6 u F a9 c0 b6 a4 b9 j D b1 e1 Q x d1 c2 b4 W g8 a2 E f2 P e3 B g2 d9 f7 old62 score62 plusaug26 plusaug29 plusaug30 plusaug64 plusaug98 plusboost63 pluscut0 plusintO2 plusone62 plusqrr plusred plusv1 pluszs bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72QaFlat (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0):
 0≤8*k-7*l+2*s-2*a+3*d-3*(a%2)+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w:=by
 have old62:=row_c r pr
 simp only[grade] at old62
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
 refine tree72QaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

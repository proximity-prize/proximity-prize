import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree72pb_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (g5:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 16))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.var 0) (.mulL 2 (.var 7))))) (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2))))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))))) (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 28 (.leaf (.le (.num 0) (.sub (.var 18) (.var 19)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19)))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 21))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.num 2)) (.var 10)) (.var 12)) (.var 22))) (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.branch 37 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1)))))))) (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 40 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))))))) (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 4)) (.num 1))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0)))) (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.mulL 5 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.mulL 12 (.var 4))) (.mulL 13 (.var 5))) (.mulL 2 (.var 6))) (.mulL 22 (.var 7))) (.mulL 6 (.var 8))) (.mulL 1 (.var 9))) (.mulL 5 (.var 11))) (.mulL 13 (.var 12))) (.mulL 14 (.var 13))) (.num 0)))))))))
  (.step 44 (.step 37 (.sum 13 4 0x6085002094858) (.step 37 (.step 42 (.sum 14 5 0xc06305984a3132054) (.step 43 (.step 34 (.step 20 (.sum 16 15 0x840424300c00243e1c064418082820440c24142a4436242e544c6058440e) (.sum 16 15 0x840424301400243e24064418082820440c24142a4436242e744c7058540e)) (.sum 17 19 0x7010286044100a103b048e088744006050303018b82436060e050b868a570542c2b0c16028100c22)) (.step 43 (.sum 15 12 0x880850c120c0c2a486c50b860b084a3898215942c1c0e) (.step 34 (.step 20 (.sum 16 15 0x840424300c00243e1c064418082820440c24142a4436242e544c6058440e) (.sum 16 15 0x840424301400243e24064418082820440c24142a4436242e744c7058540e)) (.sum 16 19 0x340424300c102420a044a440140a140c145c4436141c242e84161446204a6452205420560858))))) (.sum 15 10 0x22021430185490d8a1714484094513142c1c0e))) (.step 34 (.step 45 (.sum 19 19 0x290c23a1f0a4200c80c510616e0947044108b831068a21b0841c1485d990f0162330452220b15a168820405c22) (.step 28 (.sum 21 19 0xb10c1a487c2c42014616085018b0830d20440b22e1610d82c8388043c082232a40e1088a4268581d02d0b10222080406422) (.step 40 (.sum 12 2 0xc4e850) (.step 40 (.sum 17 19 0x310c3087c8420120360110c818242a222e11070582d843c1e23600e140a0e452482d2102288040c22) (.step 42 (.sum 18 19 0x15430a90f864202901aa0442b0307c2a0d170341c0505aa43ca80e1044e0914a205419020f402310383422) (.step 20 (.sum 17 20 0x4218450f8884008288822110304854245c061309071e87900381a272514840a80858342d110214804340e) (.step 40 (.sum 19 21 0x2243003801610f862101440688830060a2c0220b42a0c8b807098320e3043c880701b13938281dc52180b04816862041e402) (.sum 17 21 0x94300600490f8884014061209020a240884c0c161509170184c241c921e480e0989c50503e29141688810a402)))))))) (.step 37 (.step 42 (.sum 14 6 0x3000c067050c16212a054) (.step 29 (.step 28 (.sum 18 22 0x170c0d40017080c41884110143285100445c15068b4360d070542e040e9b416050d0343c151181038341298452401508408) (.sum 18 22 0x170c0d40017080c41884110143285100445c15068a4360d070542e040e9b416050d0343c151181038341298452401508408)) (.sum 18 21 0x6c30150006c2029062504495100445c0d068a43605070542e0c0e9d4160d0d0343c11118504a6114920540c1608408))) (.step 37 (.sum 16 19 0x14301420c044c4400c0a0c0c145c241a2436141c142e9c160c46404a64522058240814020c22) (.step 42 (.step 33 (.step 40 (.sum 12 2 0xc4e850) (.step 15 (.sum 12 2 0x81e84a) (.step 28 (.step 20 (.sum 19 21 0x443008840290b03c141c4400481809171d60a084360f84c09070e0211dc1638070891306227520540e0b01102192010d40e) (.step 40 (.sum 15 18 0xa1814209089910062e2414486c3070c215416287880e1025305010b050216012422) (.step 40 (.step 29 (.sum 18 24 0x110c08400110809c2c200a0243271100245c75050843621098203a701095416090d1b03828128144c3113a0050a01513858110230402) (.sum 21 21 0xbb4301aa000c90803a80c3502851822579100898541945cae80f0d509aec074bb0423aa0b5d90d12c89da18502102a1f4160648107d402)) (.sum 19 22 0x62180cc0018840510b064142c4400c8b891050c21b0cc260c838b0109720b2843c80070601299e262444e640a0d015062046e402)))) (.step 20 (.sum 17 20 0x22181108050514044e2200903048b97c1416130907100858c16401c19138c8a56054382c110214804340e) (.step 40 (.sum 15 17 0x1430284121132200c5c48283070c215416287880e1025305010b050216012422) (.step 40 (.step 29 (.sum 18 23 0xa4302f00044202e0a1043271100342a09170241438078bc26400e9c042390590434500e2404a43130c44edc140a05811020a402) (.sum 21 21 0xbb4301aa000c90803a80c3502851822579100898541945cae80f0d509aec074bb0423aa0b5d90d12c89da18502102a1f4160648107d402)) (.sum 17 20 0x22180b00088402828a0227110048b8c41416130907100856416401c20128b898c44e5028101508810a402))))))) (.sum 16 15 0x3406684464400c5c241ab4140c1c08428416143c3452c054285814082c02)) (.step 28 (.sum 17 19 0xf0c07841204492200917028347436120e0b0b9f82c443c0e23080e0e094c452502a0a16088100c22) (.sum 17 19 0xf0c07841204492200917028345436120e0b0b9f82c443c0e23080e0e094c452502a0a16088100c22)))))))
  ⟨⟨⟨⟨⟨I,w⟩,⟨A,⟨P,r⟩⟩⟩,⟨⟨b0,⟨b3,x⟩⟩,⟨F,⟨V,c7⟩⟩⟩⟩,⟨⟨⟨h,⟨Q,c4⟩⟩,⟨f0,⟨d1,M⟩⟩⟩,⟨⟨y,⟨b7,e7⟩⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,⟨B,a8⟩⟩,⟨h9,⟨d6,p⟩⟩⟩,⟨⟨f2,⟨j,L⟩⟩,⟨a9,⟨g5,a2⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusaug14,plusaug2⟩⟩,⟨plusaug26,⟨plusaug29,plusboost63⟩⟩⟩,⟨⟨plusbs,⟨plusintD,plusparA⟩⟩,⟨plusparK,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (r:0≤ z)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (L:0≤ 1-rA)
 (a2:0≤ -2-a+o-R+rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 0) (.mulL 2 (.var 7))))) (.branch 9 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2)))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.var 18)))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 21)))))) (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.branch 29 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22)))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.add (.var 3) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 3) (.var 10)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.mulL 5 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.mulL 12 (.var 4))) (.mulL 13 (.var 5))) (.mulL 2 (.var 6))) (.mulL 22 (.var 7))) (.mulL 6 (.var 8))) (.mulL 1 (.var 9))) (.mulL 5 (.var 11))) (.mulL 13 (.var 12))) (.mulL 14 (.var 13))) (.num 0)))))))))
  (.step 37 (.step 17 (.step 35 (.sum 12 2 0xc40846) (.step 35 (.step 36 (.step 38 (.sum 14 7 0x2404503943030a1048612a04c) (.sum 14 8 0x3001c062088c1ed0f904a813140c)) (.step 39 (.sum 14 6 0x9010c0e50c0c28412904e) (.step 36 (.sum 14 10 0x9010c002088c1e50c0c2850f8848612940c) (.step 38 (.sum 17 18 0xb800f4382c113d0e8b83c3450620b0d061e86c343c9e1f48118c090c84a40261e139e804b40c) (.sum 14 8 0x3001c062088c1ed0f904a813140c))))) (.step 35 (.sum 14 10 0x9010c002088c1e50c0c2850f8846612940c) (.step 38 (.step 35 (.sum 14 7 0x2404503943030a1046612a04c) (.step 35 (.sum 12 2 0x84684a) (.step 36 (.sum 14 7 0x2404503943030a1048612a04c) (.step 39 (.sum 14 6 0x9010c0e50c0c28412904e) (.step 35 (.sum 13 3 0x303a87c846) (.sum 14 7 0x2404503943030a1046612904c)))))) (.sum 14 8 0x3001c062088c1ed0f904a813140c))))) (.step 38 (.sum 15 10 0x22021400104430792181428287cc129026240c) (.sum 15 8 0x280090184110c1ea87c8129026240c))) (.step 39 (.step 35 (.sum 12 2 0xc40846) (.step 17 (.sum 17 19 0x5001c870c4100811390e8283c2450420b050c048300c28e21b31110b095404e2204210084818241c) (.sum 17 19 0x5001c870c4100411390e8183c2450420b050c048300c28e21b31110b095504e2204210084818241c))) (.step 25 (.step 35 (.sum 12 2 0xc40846) (.step 26 (.sum 19 18 0x1261c124260b828930e82e1605c502c82c160d02e172943602878900c90a221084a2009c2d0231e010a41c) (.sum 20 18 0x5c2a3d43805c1a1cc263d43a0b450214160b0340b42e404360843c39032424441b84a1d04e16408a94020341c))) (.step 33 (.sum 12 2 0xc40842) (.step 33 (.sum 17 19 0x310ab0870841a1203610e8c8142424222811060582584361e1e600c94084e44448272102288040c1c) (.step 17 (.step 35 (.sum 12 2 0xc40846) (.step 33 (.sum 19 20 0x44855610e0620d12c06888280608ac21d0b4240c8a007080320c30436880641b10120211dc44180944813862041e402) (.sum 18 20 0x450aa44382106814060408a443a230284c24111401420110620436880c874401c109144404128c04e210214402))) (.step 35 (.sum 12 2 0xc40846) (.step 33 (.sum 19 21 0x2242a03801610e0620d14406888280608ac21d0b4240c8a007080320c30436880641b10138211dc44180944813862041e402) (.sum 17 21 0x942a0600490e08834140612080208a48744c0a16120914018402418921b480c8988050423e22141388810a402)))))))))
  ⟨⟨⟨⟨⟨I,w⟩,⟨A,⟨P,r⟩⟩⟩,⟨⟨b3,x⟩,⟨F,⟨V,h⟩⟩⟩⟩,⟨⟨⟨Q,c4⟩,⟨f0,⟨M,y⟩⟩⟩,⟨⟨b7,e7⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,B⟩,⟨a8,⟨h9,d6⟩⟩⟩,⟨⟨p,f2⟩,⟨j,⟨L,a2⟩⟩⟩⟩,⟨⟨⟨old62,plusaug26⟩,⟨plusaug29,⟨plusboost63,plusbs⟩⟩⟩,⟨⟨plusone62,⟨plusparA,plusparK⟩⟩,⟨pluspbc50,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (a9:0≤ -R-T+v+rA)
 (g5:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (a2:0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R))
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.branch 2 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL 2 (.var 7))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))) (.branch 28 (.leaf (.le (.num 0) (.var 18))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 21)))))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.num 2)) (.var 10)) (.var 12)) (.var 22))) (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.var 22))))))) (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22)))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 12))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1)))))) (.branch 38 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 4)) (.num 1))) (.le (.num 0) (.var 4)))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0)))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.add (.var 3) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 3) (.var 10)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.add (.add (.mulL 5 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.mulL 12 (.var 4))) (.mulL 13 (.var 5))) (.mulL 2 (.var 6))) (.mulL 22 (.var 7))) (.mulL 6 (.var 8))) (.mulL 1 (.var 9))) (.mulL 5 (.var 11))) (.mulL 13 (.var 12))) (.mulL 14 (.var 13))) (.num 0)))))))))
  (.step 29 (.step 42 (.step 15 (.sum 14 5 0xc0a3031414807a054) (.step 36 (.sum 14 6 0x3000c067050c162122054) (.step 36 (.sum 14 5 0xc063059848312a054) (.step 45 (.sum 15 12 0x48085019219201e286c30b901d24344091112942d2422) (.step 32 (.step 20 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 17 14 0x880c74423a1f031784834f414060e2705860a11054102d0502058040c22) (.step 40 (.sum 18 20 0x560a38432710f8245e210694c14d80795c26e00e9c0403f05b8434e0122444a31132b05088150a05a11020a402) (.sum 16 20 0x2828b4426432e43e145e441a7c14501e2c26603a3040ac1664346048644a644c5050605424085402)))) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 17 14 0x880c74423a1f031784834f414060e2705860a11054102d0502058040c22) (.step 40 (.sum 21 21 0x40c00162031020a1508645443e0322f0610694403c40c265401d1501003482ca84345402415f12848899020500a02a078168188101e402) (.step 28 (.sum 18 19 0x5c00310b05828510f8245e21069c41417098241c501012416210f180388b128c44c58142c05411023a402) (.sum 17 20 0x22180b00088402828a221710f848bcc41416130907100816416401c20120b894c44c5028101508810a402)))))) (.sum 17 16 0x2a033d109c87c145e220d51050286c141c061704102082c6452a02a1216848103402)))))) (.step 32 (.step 20 (.step 39 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 15 16 0x1831b1086196c3e18bc906920a083aa82c30d061e184e60a050216011422) (.step 40 (.sum 22 19 0xa64041890006d02898910a6243e1890902c45e2c1068c143602d0982c41c1830b98a4160190f07b84e3681410845241015058408) (.step 36 (.sum 17 18 0x188002028b221590f83848245e420d19050184c241c920b190f15090604e2028311488810a402) (.step 36 (.sum 17 19 0x70004051c442e21f0709048bc841a1a1b0309848381c2eaa0b241215898484e20280714888104402) (.step 15 (.sum 12 2 0x81e848) (.sum 15 20 0x20517109e195c3e18bc906980f1436284c30b9c1d4416786870f1c24344c40a08150a040c02))))))) (.step 46 (.step 45 (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.sum 18 22 0xd0003028dd108a432e10f82c0c0d090a45ea1068a436150b8a03a041027416290d154448d128384ef0159205a51021e402) (.step 43 (.sum 14 10 0x9010c0020a0c2450d8c2e21388564168c0e) (.step 43 (.sum 14 7 0x2404504143630b9056616a05c) (.step 43 (.sum 12 2 0x85685a) (.step 43 (.sum 13 3 0x3042894856) (.sum 14 7 0x2404504140650d8c2e815985a))))))) (.step 36 (.sum 21 19 0x531000d0050504426321f157090208bc4041a1421b04b098208381442e3b02018105834878f684868027181148408103c422) (.step 36 (.sum 19 19 0x3d000a01455442c487c3d0903a2f1c41a2286c150983a0e08c2e1a0810d058c8242804e548a46a168720401402) (.step 15 (.sum 12 2 0x81e848) (.sum 16 21 0x3c0450282c42f432743e0c5e241ae81e343654261c2ef03a48403416f434f0483c4a344ca04e105a1408))))) (.sum 14 7 0xc007018828309144a413a05c))) (.step 39 (.step 36 (.sum 15 18 0x1a000c18d88430cb61f0c5e4834905041d5416186830f1824184e68a450216011422) (.step 36 (.sum 17 19 0x50001051c442e21f0309048bc841a0a1b09070185d541648242d130b09c1452220421008481c2422) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 15 16 0x1831b1086196c3e18bc906920a083aa82c30d061e184e60a050216011422) (.step 40 (.sum 17 21 0x7c002814591084865c43e16120917908342c26101d18102082c24341024131298898a04ea028201508810a402) (.step 15 (.sum 12 2 0x81e848) (.sum 18 22 0x130004828c9108e432c90f8445e41068a01e110d84c26090b8e03a89058e434190f0e0484f131205013149405421020c402))))))) (.sum 20 19 0x63c0094412378282c4427043e2c4240845e2041a144360bc260841c0a42e4404024c4a3044cde04ec8054104081e422))) (.step 45 (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.sum 18 18 0x2f0402418811082432710f8245e210685414150d82c2e080e8404055058243420150c056101684408) (.step 43 (.step 20 (.sum 14 10 0x9010c0020a0c2450d8c2e5128856616940e) (.sum 14 10 0x901140020a0c2450d8c2ed129056a16a40e)) (.step 43 (.sum 19 19 0x41041ca092044204864710f8060500c0c048bc210682a1b02c2e0407410100121a0c452b40a854158442d04408) (.step 43 (.sum 12 2 0x85685a) (.step 43 (.sum 13 3 0x3042894856) (.sum 14 7 0x2404504140650d8c2e815985a))))))) (.step 20 (.step 36 (.sum 20 22 0x3e4001041807828b544210432a443e07c241045e4041a02c14284361442e1003a1104073c16104340f444368486045240054204080f40e) (.step 36 (.sum 18 20 0xbd1082432b10f80c0a03030445e41068443609070242e080e830408905824340d110d04861148905a21020c402) (.sum 21 22 0x168000b028f92210990cb7887c0b4241322f261068508285f43617e170980e86c081424161321a0591104c090e44524c02a0da168988101640e))) (.sum 21 22 0x2880020418050146b3108408657b43e052120811790083450436142170800e8630810b4161021a02d0f01d888c04525982a092168808102840e))))) (.step 39 (.step 32 (.step 36 (.sum 16 18 0xc3054000c20d442d43e145e341a4414103aa4161434143c5048404e6452240854021422) (.step 36 (.sum 17 18 0x28601420e221710f848bc641a0a1b030b840755416121a241214898784e12291102108042422) (.step 42 (.step 20 (.sum 18 19 0x2430090801828d910b843e11178c41a630501c26100e82040af058443461131104e28150840851008340e) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 16 17 0xc300c20dc42e43e145e341a5414103a0840ac161434384e60501054240854021c22) (.step 40 (.sum 20 21 0x343067c00034202c4063f0285443e28c240645e1241a16c260603a540401a4160643466c4a2444c1e04efc050140540c4081e402) (.sum 18 21 0x2430070002420060a36442e10f8445e31069441407098403a08102a416110d16c4c381386050071484054210214402))))) (.step 15 (.sum 12 2 0x81e848) (.sum 15 18 0xa181420e885d0f862f181e286c30b901d4c1648685130c27245260a850206010c22))))) (.sum 16 18 0xc300c20c442b43e145e341a3414103a104094161434343c1446344c504e345224085402)) (.step 20 (.step 46 (.step 45 (.step 42 (.sum 15 9 0x24041820d050a1b0c2e282d015082d205c) (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.sum 18 22 0xd0c01410150003420140a3c442f10f8542419179241a350d86c2e180ea8416190d0644450152405616168c40811008a40e) (.step 43 (.sum 14 10 0x9010c0020a0c2450d8c2e21388564168c0e) (.step 43 (.sum 14 7 0x2404504143630b9056616a05c) (.step 43 (.sum 12 2 0x85685a) (.step 43 (.sum 13 3 0x3042894856) (.sum 14 7 0x2404504140650d8c2e815985a)))))))) (.step 42 (.sum 18 16 0x21018082871109c43e09178841a970500c2609071ec1604138c45298150a05a11020a402) (.step 32 (.sum 22 22 0x750c0ab400075080e102881910aa443e2ad0903a45e2b9068914360d909848c2e0e80e89e0406a10583a4342210f1c204e5711489805436616874408) (.step 44 (.sum 20 19 0xb4300b420e6442e443e1645e4241a0d43606c2e1603a020409841616434144448445250054130582b85a2c40854402) (.step 44 (.step 36 (.sum 18 22 0xd0c164000d0806028f110bc43e19090645e49068f4361f0b8603aa105864341911100483013a445250150105812168c408) (.step 36 (.sum 22 22 0x4d0c01740004d08017028849109f443e05d0902645e1c90685f4360bf0b82603a078101864160990d0084442a8120e44520981604885a1310202e40e) (.step 15 (.sum 12 2 0x81e848) (.sum 19 20 0x1c860310820a214043e0285419178b00f0f4360f85c700e808202a41638868151101827244522c0a8141603c2d0c408)))) (.sum 20 22 0xa430124000a42012028e3c42dd43e124241445e3c41a324361942e1403a0684095416144340543c0dc442404e7845255054280582285a)))))) (.sum 14 7 0xc007018828309144a413a05c)) (.step 46 (.step 45 (.sum 15 10 0x220214001050309121b142e109ca16902e1c0e) (.step 42 (.sum 18 17 0xc0023018082871109c43e09178841a970500c2609071ec1608138c45298150a05a11020a402) (.sum 20 22 0x64300d40006420068288a4428a43e06c240c45e2441a1343609c2e0c03a5ac160c43407c441a04e48452340541785a184081640204c22))) (.sum 14 7 0x14009018828309144a813a05c)))))
  ⟨⟨⟨⟨⟨I,⟨w,A⟩⟩,⟨P,⟨r,b0⟩⟩⟩,⟨⟨b3,⟨x,F⟩⟩,⟨V,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨c4,f0⟩⟩,⟨d1,⟨M,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨b9,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨a8,h9⟩⟩,⟨d6,⟨p,f2⟩⟩⟩,⟨⟨j,⟨a9,g5⟩⟩,⟨a2,⟨old62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug26,plusaug29⟩⟩,⟨plusaug37,⟨plusboost63,plusbs⟩⟩⟩,⟨⟨plusintD,⟨plusone62,plusparA⟩⟩,⟨plusparK,⟨pluspbc50,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (g5:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 rcases a2 with a2|a2
 ·exact tree72pb_part1 I w A P r b3 x F V h Q c4 f0 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a2 old62 plusaug26 plusaug29 plusboost63 plusbs plusone62 plusparA plusparK pluspbc50 pluspbc8 bad62
 ·exact tree72pb_part2 I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j a9 g5 a2 old62 plusaug14 plusaug2 plusaug26 plusaug29 plusaug37 plusboost63 plusbs plusintD plusone62 plusparA plusparK pluspbc50 bad62

set_option maxHeartbeats 140000000 in
private theorem tree72pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (g5:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 by_contra! bad62
 rcases d6 with d6|d6
 ·exact tree72pb_part0 I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 plusaug14 plusaug2 plusaug26 plusaug29 plusboost63 plusbs plusintD plusparA plusparK pluspbc8 bad62
 ·exact tree72pb_part3 I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 plusaug14 plusaug2 plusaug26 plusaug29 plusaug37 plusboost63 plusbs plusintD plusone62 plusparA plusparK pluspbc50 pluspbc8 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤5*k+4*s+3*a-12*d+13*o+2*(a%2)+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 have old62:=row_b r pr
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree72pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - old62;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r3;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

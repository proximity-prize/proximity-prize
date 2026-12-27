import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionPb72
set_option linter.all false
set_option Elab.async false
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
end ProofsCompanionPb72

section ProofsCompanionPbTriple72
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz)
 (c0:0≤ yr-uu)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ -2-a+o-R+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluspar7217:0≤ 0-(zz)∨0≤ zz-(2)∨0≤ 1-(xr))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))) (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.branch 32 (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.var 19) (.var 20)))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 18) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 8)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 57 (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 21))) (.alt (.le (.num 0) (.sub (.var 21) (.num 2))) (.le (.num 0) (.sub (.num 1) (.var 18)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6))))))) (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 2))) (.le (.num 0) (.sub (.neg (.num 3)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 4))))))) (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.var 10))))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 2))) (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 3))) (.mulL 70 (.var 4))) (.mulL 56 (.var 5))) (.mulL 42 (.var 6))) (.mulL 142 (.var 7))) (.mulL 2 (.var 8))) (.mulL 14 (.var 9))) (.mulL 35 (.var 11))) (.mulL 56 (.var 12))) (.mulL 56 (.var 13))) (.num 0)))))))))
  (.step 52 (.step 59 (.sum 19 18 0x152240e41c8c82ca91301e23514001c8688d040123c0e41e1c87c390e3122100c54a10d0fc1d9de0323414) (.step 59 (.sum 18 18 0x55120e41c8d059544c0f11a1c00390d07410051e0e43e0f030e438a910a3068621d81c02630187414) (.step 30 (.sum 20 18 0x544481542e2a41c5444c0ac46944002a434044780e41e2a43e0740c2a4382a4422a03c968684607602c02c0c06) (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.sum 18 17 0x84160911a8400210d06c2c03048147821100741a390e1c442200f28068381a8a076750186414) (.sum 20 18 0x7e4481542e5441c7e44c0ac46944002a434044782a4403841e0740c2a4422a03c968682a06a4607602c02c0c06)))))) (.step 51 (.step 39 (.step 30 (.sum 16 12 0x204e44480c2e444c0c2c4418240c103c8066206824060c14) (.step 43 (.step 48 (.sum 17 14 0xa865904ea224150814839444c5a0c031111818a03c3c306419920d01402) (.step 37 (.sum 18 15 0xe448a8128e44cc9000ac2c2b0480c781d060741e55039c44204158e060c41991c06) (.sum 17 13 0x1c04a0a00390d018f0e4403a0f1d06aa845c442701e0415a380ce424))) (.sum 12 2 0x84e856))) (.sum 18 13 0xf04e71121c44c390b00c781d078740c39039c44205152306647018e414)) (.step 57 (.step 30 (.step 47 (.step 20 (.sum 19 21 0x5404088900d0b8720e05028088980f11952000e4340a84c051e0721f26c0e1c870a9108301e4605e680e40700926030a414) (.sum 21 21 0x23404072240710b8a8838118280722605511a028005443408e130191e0a887ce740e2a21c3f110870079a405ea103902500a0680c46414)) (.step 46 (.step 54 (.sum 19 18 0x5a170e41c7082c0f118721a1242c028f0390f936070e43854884580f2c02e2a05e660d80700a260312414) (.step 54 (.step 20 (.step 44 (.step 43 (.sum 18 18 0x1d120742e1d07154161d13164001d0d00c781d0f9540e1d0e1c442380f0105638160705eb70187424) (.sum 18 18 0x1d120642e1d07154161d13014461d0d00c781d0f9440e1d0e18442300f140562c160705e9b0183424)) (.step 29 (.sum 22 20 0x8d0c94241c985058700285810007e4341c1028704260470a8084781f9100c403a1c107862430541039c044204115114858a481787e424) (.sum 23 20 0x1648392d10596881402cc46164868b4502968a13015c7853c0741ed078a7a180b243e6b581c2c90e2012215a20585700b8e1c17850836001c02))) (.step 44 (.step 43 (.sum 18 18 0x1d120742e1d07154161d13164001d0d00c781d0f9540e1d0e1c442380f0105638160705eb70187424) (.sum 17 16 0x3a020f0bb882c38281e13031e0e83d540ee2211c0f028a9d0561c2c5417bf80ce414)) (.sum 19 19 0xe9010720e384163a0500f118721a1d426028f0390f936070e43854885b4162c02e2a05e0e0d807008c60307414))) (.sum 12 2 0x86886c))) (.sum 18 17 0xe41ce10583c46e9000e4341d0401478390f8740c7f038e438a9109c05ca81781c02630187414))) (.step 43 (.step 49 (.sum 17 15 0x71072382dd400721a031e1c880741ee20771109c07810563831621ca380ce424) (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.step 47 (.sum 17 19 0x1d0c9c83964001e1a0f0a818f03c401e0d55038e871c4428c1e0415b80bc706aa8394701958283c24) (.step 50 (.sum 18 15 0x1c41ca9059d400390d00c7839100741e71039c442380f01056c4178706447018e424) (.step 56 (.sum 17 15 0x71072a82d6400721a031e1c880741e3a0d5503b8884e03c082b541c2380ce424) (.sum 17 19 0x1d0c9c838f4001e1a0f0a818f03c40560d39038e871c4428c1e04158e0c8706a70384701958283c24)))) (.sum 20 18 0x9344818c2ebd41c57c169344c47c005ec3402c785ec402341e42c0e8c4425e83c05056268623106ab9c065ec24)))) (.sum 17 15 0x71071582ce434063c39100e83c741aaa0771109c0781454b02b2a1ca380ce424))) (.step 30 (.step 46 (.step 59 (.sum 12 6 0xc48c4cc5285c872876) (.step 59 (.sum 18 18 0xcd120e41c8d05b344c0f118e4341d0401478390fa6c0e390e2a44294171e072e81d81c02630187414) (.step 54 (.sum 19 18 0x7e170841c1082c09118421a07c2c028f019078421f2840e108707c0f3202e2a066780d8601dada0307c14) (.step 54 (.sum 20 19 0xb044820c2e1c41cb044c074461c43404c2c024781c43e4d40e1c4384103c1c0664a06c940722a07603402b340604c14) (.sum 12 2 0x86886c))))) (.step 29 (.step 40 (.step 44 (.sum 17 12 0x1e171d059e8000c783a0f5508b8884703c0a2a46161c0b9fc06) (.sum 18 17 0xe43271072685005000742a031e1c03a1d078e4301d032a42271108145454161c05c1c199c068)) (.sum 19 15 0xe9120ae1711c16cf0a0e91311e0800c780e83c59030e2212b03c028a8041a17c3923c14)) (.step 40 (.sum 19 13 0x74164d0a0c9000063c1c03a0e83c390c11a06154223888405152a02e23068) (.sum 19 15 0xe9120ae1711c16cf0a0e91311e0800c780e83c59030e2212b03c028a8041a17c3923c14)))) (.step 45 (.sum 21 18 0x36c8904942e8e20e2bd05b6c89823c464721a0151e11c8804641e4aa06067039148848e03c4902d2fc1c83380568c06) (.step 40 (.step 46 (.step 43 (.step 44 (.step 39 (.step 54 (.step 48 (.sum 17 13 0x5432c82715081483894160622280f280b878607833021a170d81402) (.step 58 (.sum 18 12 0x6305b9400031e0741e1d030e42271108105638180a872701d11c06) (.sum 22 17 0x8c4321301388c42039d0584642c11904807c780391106941e4b5089a44424600f23e0665941b1a407403500906c06))) (.step 54 (.step 48 (.sum 13 11 0x613a89141ca2630d188083c43021b10e4c24) (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.step 37 (.step 55 (.sum 18 14 0x1c1287416c90000c7855088743871108105638180706a381b2306e1c1c91c06) (.step 49 (.sum 14 8 0x413a04a30b0c12503906281b9072) (.sum 13 6 0x109cc1a43141990d1872))) (.sum 17 13 0x1c04a0a00390d018f0e4403a0f1d06aa845c442701e0415a380ce424)) (.sum 14 8 0x9120c2e913086041a906c81ca406)))) (.sum 12 2 0x86886c))) (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.sum 17 18 0xe865604e3a241d072a82c744c1e160f0a818f1540e3a1c71109c078105638331c1aa380ce414) (.sum 19 18 0x160271c4482385c390711a0b1c44c0e868051e03a200e41e5481ce1108381e020564d0b08c1ab4a0307424)))) (.sum 20 18 0x47432484488e41c374164d0504844c23c2a014780e41e1c4302a40e384428e03c020566a8583805a2c05c28066)) (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.sum 17 19 0x1d120683934163a2605118a868742c063c15102881c7438c221140f280ac306638353b018e8281424) (.sum 19 18 0x152240742eac8395505952260344656868071e15a201541e7881d21109581e3c056820cc381aa3e031f424)))) (.sum 19 13 0x74164d0a0c9000063c0741e1c8608d030aa111c442028a87016aa02e23068)) (.step 43 (.step 48 (.sum 18 17 0xd40839122a41c39059e850391315434031e154401d079542271109503c041587060381995424) (.step 49 (.step 53 (.sum 12 6 0xc48c1cc4cc1ec3686a) (.step 53 (.sum 24 18 0x32f43232f4202b241c21e4166d605003c42c03c412032478051c44b594222bc438af044265e03c0b18602528621240682bc06a03f402) (.sum 18 14 0x39120ac2e1d05bb850391332400031e0741e55089c442041598860541a8e072))) (.sum 13 7 0x30210a0c1a43141990d1872))) (.sum 12 3 0xc08850856))))))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨⟨h8,b0⟩,⟨b3,x⟩⟩,⟨⟨V,c7⟩,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨f0,⟨M,h6⟩⟩,⟨⟨y,b7⟩,⟨rowX63,b9⟩⟩⟩,⟨⟨⟨b1,N⟩,⟨f1,B⟩⟩,⟨⟨a8,h7⟩,⟨h9,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨p,⟨f2,c0⟩⟩,⟨⟨j,e4⟩,⟨a4,L⟩⟩⟩,⟨⟨⟨U,a2⟩,⟨G,a0⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug37⟩⟩⟩⟩,⟨⟨⟨⟨plusaug43,plusaug55⟩,⟨plusaug75,plusaug87⟩⟩,⟨⟨plusaug90,pluscut1⟩,⟨plusintD2,plusintz⟩⟩⟩,⟨⟨⟨pluspar7217,plusparA2⟩,⟨pluspbc110,pluspbc127⟩⟩,⟨⟨pluspbc129,pluspbc58⟩,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -yr+zz)
 (c0:0≤ yr-uu)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ -2-a+o-R+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluspar7217:0≤ 0-(zz)∨0≤ zz-(2)∨0≤ 1-(xr))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))) (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.branch 32 (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.var 19) (.var 20)))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))))))) (.branch 52 (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 8)))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1)))))))) (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 21))) (.alt (.le (.num 0) (.sub (.var 21) (.num 2))) (.le (.num 0) (.sub (.num 1) (.var 18)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 2))) (.le (.num 0) (.sub (.neg (.num 3)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 4))))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.var 10))))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 2))) (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 3))) (.mulL 70 (.var 4))) (.mulL 56 (.var 5))) (.mulL 42 (.var 6))) (.mulL 142 (.var 7))) (.mulL 2 (.var 8))) (.mulL 14 (.var 9))) (.mulL 35 (.var 11))) (.mulL 56 (.var 12))) (.mulL 56 (.var 13))) (.num 0)))))))))
  (.step 44 (.step 45 (.step 30 (.step 43 (.sum 19 19 0x551208e170741c4682c55131620007434028ec1d1003a0f0743e5481c1d0e1c2212303c040ac9a1634a0307424) (.sum 20 19 0x2a4481fc2e0e41c464162a44c03c460e434024760e4400e41e0e43e50c0e0e438624423f03c00c545105642858b9c06)) (.step 47 (.step 39 (.step 53 (.sum 24 19 0x1c743296c04e3104481c742041a41c0bd41631044c011c46046434001c7604644002dc4401541e00e4423d403c48a05a2e985e15a86a069c02) (.step 53 (.sum 19 17 0x2884e5a891150708e0b2d44c0288c8b0d0063b22c400e83c51038c2212283c2d0bc3e1a876031ec24) (.sum 23 19 0x2bd0cbd9827432c4815e8416f9070ec60b432c4c11888c8c10d00623b2304400238882a10783822138e03c4f30b4bfa178ad435097402))) (.step 37 (.step 50 (.sum 20 18 0x6704e464488c04a4644c03c460e4342a42c2a41202c760e4402341e65c0e7e4420e03c01c5431058af0644d406) (.step 52 (.sum 12 6 0xc48c1cc4cc1ec36868) (.step 52 (.sum 17 19 0x50138e890341c9a0b1d130288c54343a16031d8a881440e3a1c61108a078306438343b018e8281424) (.sum 18 18 0x50138e4481f0b8841c49058e44c051184434031d844401d079440e61108403c3e16010643c1a2cc06)))) (.sum 17 15 0xc13b009424160a23310d018ecc4403a0f1d06a2844340ec221300f1d80c8424))) (.step 57 (.sum 21 16 0x2a190150801483895416a520000b1d8018882341e0be06145039188840a03c0222a0fa178f00e457c06) (.step 43 (.step 37 (.step 50 (.sum 18 15 0xe448a8128e44cc9000ac2c2b0480c761d060741e55039c44204158e05ec41911c06) (.step 52 (.sum 12 6 0xc48c1cc4cc1ec36868) (.step 52 (.step 39 (.step 53 (.sum 23 17 0x8c43226609c2310821402515042c2a082401f1d80722206941e25a81c6911088c01e36b0646f20d57301c806a01106c06) (.step 53 (.step 54 (.sum 18 13 0x704ac90000c76550887438711081056381787068381ab106c381c91c06) (.step 48 (.sum 23 17 0x11843200a09c461081c70252614162df8585bf04807a3b01c4441a483dbad039a422123003c9220c1b581b00d20120d406) (.step 51 (.sum 19 18 0xe20e4d4161c88d85001c21a0ac2c158240d1d9c2201c41a54871c1109c01e07060d20cca81a042013f406) (.step 46 (.step 56 (.sum 17 18 0x1c8396400561a0f0b018ecac401e0d55038e871c442541e0415b80b87068a838470187828ac24) (.sum 13 6 0x109cc1a43041910cd870)) (.step 49 (.sum 18 15 0x1c41ca9059d400390d00c7639100741e71039c442380f01056c4170706247018e424) (.step 55 (.sum 17 15 0x71072a82d6400721a031d9c880741e3a0d5503b8884e03c082b541ba380ce424) (.sum 17 19 0x1d0c9c838f4001e1a0f0a818ec3c40560d39038e871c4428c1e04158e0c4706870374701958283c24))))))) (.sum 20 17 0x8c41615446ce4005443418c2c18c1205476544402341a46438c44425403c0e05e46068bd06a0b40270406))) (.sum 17 17 0x1d04e720b0f0d0e8580c761e200f06aa81c7438e2210e0f020ac385e383447018e8283c24)) (.sum 19 18 0x18a2411c2e54838c5130420015434018ec551003a0f1540e38884540f0082b0a85e460d08c1cabe0315424)))) (.sum 17 13 0x1c04a0a00390d018ece4403a0f1d06aa845c442701e0415a380ce424)) (.sum 19 17 0xe41c2a82c1d0d05616014760e88039078720d2a40e708841c0f0122a41056150bc8d018560a07424))))) (.sum 18 13 0x744839058744c910000c761d078e40c1d089c44205150e0588c1691c06)) (.step 50 (.sum 20 19 0x584480e41c5844c03c460e4341d42c014760e440204180e43e2540c01c0e0e4382a442160588606401c0218c0607414) (.step 51 (.step 58 (.sum 19 19 0xa9120720e46416548980f11a8a000e43446820091d872200e41e1c87c390e3122100c54a10ccfc1d1de0323414) (.step 58 (.sum 18 19 0xe44839072a416391303c4695000e4341d040147639100e43e390e2a442381926866541d01c02630187414) (.sum 18 20 0x110c8e44819070e44c0711a9400190d0342c090a8147619100e43e390e0c4420315090581819288664c1d1ec06))) (.step 56 (.step 29 (.step 20 (.sum 23 22 0x2ba19040448674838d210589801404044c06088cf01000a321a13040a26084c0af0a80c23b1464403e80745410787d2183c040e900884b8a161aa838086424) (.sum 22 21 0x464325410714cc161b20a018c46475000624343650286cc2608d0a809c76189100ee03a2150787743015103122c0e6c910a1b0585be1c005c02)) (.step 45 (.step 53 (.sum 19 18 0x720e234160788c390d0ea16014761c880390f936070e4385488458162c02d3306a2a0e007008c60307414) (.step 53 (.step 20 (.step 46 (.sum 21 21 0x4641c428140471195c8004643442a052150980d8ec464404d01d0550789a8604643e7fe071190e24c8850a058e382e1341aad80e004c02) (.sum 23 21 0xb241c96882cb440a0166230b24345a2814b450980ae3b0b244053c0741ed078a7a180b243e6b581c2c90e2012215a20585700b4e1c17050835001c02)) (.sum 14 6 0x50108283099452816205a)) (.sum 12 2 0x86686a))) (.sum 21 19 0xe10711882c0e4468ca000e10d007820044761c2200c40e8318603843e26a0613503870870a84426902d1501c00c80403c14))) (.step 29 (.step 40 (.step 30 (.sum 19 18 0x18a191c448c48388505a68281c44c31854051db101d0e41e38860b1089c2212a03c048a926161403202066) (.sum 19 18 0x18a191c448c48388505a68281c44c31854051d9c01d0e41e38860b1089c2212a03c048a926161403202066)) (.step 30 (.sum 18 17 0x36448250baa41c4705b2850d91301446550d00c7655101503a1d079440c6110a703c5a1c11424) (.sum 18 18 0x1d0c9c448f9071341674141c44c0911984340f0a8147661100e41ea108b0442980f0a858201910424))) (.step 45 (.step 20 (.step 39 (.sum 13 9 0x104e6023121050c4c61341630b4870) (.step 58 (.sum 18 14 0x9b023c84e391211c16391300c76700e8741e390c1540e7110814540e1c31074) (.step 58 (.sum 18 14 0x9b023c84e391211c16391300c76700e8741e390c1540e7110814540e1c31074) (.sum 19 17 0x5004e1c8083912070140e44c1c84c071d8701d1541e0e860fd038722103454380b08c191183a18c06)))) (.sum 14 6 0x50108283099452816205a)) (.step 43 (.step 40 (.sum 19 13 0x74164d0a0c9000063b1c03a0e83c390c11a0615422388840415aa02d23066) (.step 30 (.sum 19 15 0xe9120ae1711c16cf0a0e91311e0800c760e83c59030e2212b03c020ac041997c3823c14) (.sum 17 17 0x7448e20e1905a30a0744c721a031d9c880741eea1171109c0781056382d1819100cce424))) (.sum 19 13 0x26c083882c031d8e01d0741e1c8608d030e22101454db0ad50168a8320e066))))))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨⟨h8,b0⟩,⟨b3,x⟩⟩,⟨⟨V,c7⟩,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨f0,⟨M,h6⟩⟩,⟨⟨y,b7⟩,⟨rowX63,b9⟩⟩⟩,⟨⟨⟨b1,N⟩,⟨f1,B⟩⟩,⟨⟨a8,h7⟩,⟨h9,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨p,⟨f2,c0⟩⟩,⟨⟨j,e4⟩,⟨a4,L⟩⟩⟩,⟨⟨⟨U,a2⟩,⟨G,a0⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug37⟩⟩⟩⟩,⟨⟨⟨plusaug55,⟨plusaug75,plusaug87⟩⟩,⟨⟨plusaug90,pluscut1⟩,⟨plusintD2,plusintz⟩⟩⟩,⟨⟨⟨pluspar7217,plusparA2⟩,⟨pluspbc110,pluspbc127⟩⟩,⟨⟨pluspbc129,pluspbc58⟩,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ -2-a+o-R+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluspar7217:0≤ 0-(zz)∨0≤ zz-(2)∨0≤ 1-(xr))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 rcases f2 with f2|f2
 ·exact tree72pbFlat_part0 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 plusaug26 plusaug29 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz pluspar7217 plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact tree72pbFlat_part1 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 plusaug26 plusaug29 plusaug30 plusaug37 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz pluspar7217 plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part3 {k a d o z i b yy R H T v g e m π₀ xr yr zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (Q:0≤ g)
 (f0:0≤ yy)
 (h6:0≤ -d+o-z+i)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (h7:0≤ a-o-yy+R-g+zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (c0:0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (L:0≤ 1-rA)
 (a2:0≤ -2-a+o-R+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusintD2:0≤ -d∨0≤ d-1)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf a)) (.branch 3 (.leaf d) (.branch 4 (.leaf o) (.leaf z)))) (.branch 7 (.branch 6 (.leaf i) (.leaf b)) (.branch 8 (.leaf yy) (.branch 9 (.leaf R) (.leaf H))))) (.branch 15 (.branch 12 (.branch 11 (.leaf T) (.leaf v)) (.branch 13 (.leaf g) (.branch 14 (.leaf e) (.leaf m)))) (.branch 17 (.branch 16 (.leaf π₀) (.leaf xr)) (.branch 18 (.leaf yr) (.branch 19 (.leaf zz) (.leaf rA))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.var 13))))) (.branch 3 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.var 13)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.var 1) (.var 4)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 4))))) (.branch 7 (.leaf (.le (.num 0) (.var 14))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 5))) (.var 14)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 2)) (.var 3)))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 2))) (.var 3)))) (.leaf (.le (.num 0) (.var 12)))) (.branch 12 (.leaf (.le (.num 0) (.var 7))) (.branch 13 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 8))) (.var 13)) (.var 15))))))) (.branch 16 (.branch 15 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 1) (.mulL 3 (.var 5))) (.mulL 2 (.var 14))) (.var 15))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 5)) (.var 13)) (.mulL 4 (.var 14))) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 1)) (.mulL 2 (.var 5))) (.mulL 4 (.var 8))) (.var 14))))) (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 1))) (.mulL 4 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 16))))) (.branch 18 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 1))) (.mulL 4 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 1) (.var 3)) (.var 7)) (.var 8)) (.var 12)) (.var 18))))))))) (.branch 28 (.branch 23 (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.sub (.var 16) (.var 17))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.neg (.var 17)))))) (.branch 22 (.leaf (.le (.num 0) (.sub (.var 17) (.var 18)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 8)) (.var 10)) (.var 11)))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.sub (.num 1) (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 1)) (.var 3)) (.var 8)) (.var 19))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))))))) (.branch 33 (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 5) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 5))) (.num 2))) (.le (.num 0) (.neg (.var 14)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 8)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 8) (.num 0))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 2)) (.num 1))) (.le (.num 0) (.sub (.var 2) (.num 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1)))))))) (.branch 35 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.var 8) (.num 2))) (.le (.num 0) (.sub (.neg (.num 3)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 3)))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.add (.var 2) (.var 8)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 2) (.var 8)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 1) (.mulL 2 (.var 8))) (.var 5)) (.num 2))) (.alt (.le (.num 0) (.sub (.add (.add (.var 1) (.mulL 2 (.var 8))) (.var 5)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 1)) (.mulL 3 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 2))))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 1))) (.mulL 70 (.var 2))) (.mulL 56 (.var 3))) (.mulL 42 (.var 4))) (.mulL 142 (.var 5))) (.mulL 2 (.var 6))) (.mulL 14 (.var 7))) (.mulL 35 (.var 9))) (.mulL 56 (.var 10))) (.mulL 56 (.var 11))) (.num 0)))))))))
  (.step 25 (.step 28 (.step 20 (.step 32 (.sum 19 15 0xe10b81e1038430028004707806251c4120e82c55020e21607028020716c100fe0211c0e) (.step 30 (.step 14 (.step 29 (.step 35 (.sum 18 14 0x1d0b87420550407430750000c4a1d059540a710b0e028040e1503a1c11adc04) (.sum 20 17 0x5032154023842e18c201501c384301541a0144a0e4162a40a3842c31028020380a83a46046854042a40e)) (.step 19 (.sum 12 8 0xc2ec14c30c2a826c16c24828) (.sum 19 17 0x3a8320e8042b0b88e082d81c158609b0196e0d00c4a3804c1d05872111540a38858040e2d81d5783c))) (.step 29 (.step 33 (.sum 19 14 0xaa1711c2046820550c19a000144a1c82ca9029c2162302804070b60e8382169404) (.sum 21 17 0x5b4022a217119081188202d81c2a2181c50005b8340444a1c20b2a1029c08588c0280401c26810b48808b640e)) (.sum 14 6 0x40c94022070c1a80ea03c))) (.step 34 (.step 31 (.sum 18 13 0x2b400390300c4a1d058740839029c42c040e1c03c8c0f9c04447010e40e) (.sum 18 13 0x1c410ad000e40c0312874161d020e40a710b01038700f1503e47010e40e)) (.step 26 (.step 19 (.sum 12 8 0xc2ec14c30c2a826c16c24828) (.step 36 (.sum 18 14 0x390b874109a0d0e430050000c4a700987416390895418710b01038381131048) (.step 36 (.sum 18 12 0x1d04268343d0000c4a700987416390895418710b01038380f23048) (.sum 20 13 0x384103b834ab40001c4a38026154161c4223f4083842c03038a803c3f0400e048)))) (.sum 19 15 0xe10b8aa1011c10cb068e10c00a002340c018941d058aa041c42c54050040e16c222340e))))) (.sum 12 7 0xc2ec14c30c2ac16c24828)) (.sum 12 2 0x832838)) (.step 32 (.sum 18 13 0xf032710b9c430390780c4a1d058740839029c42c050da304047010e40e) (.step 34 (.step 14 (.sum 17 13 0x1d0323a0147040e038741a06251d05aa815c42c0a1b2a1123808e40e) (.step 20 (.sum 20 16 0x910322a4020e42057c101501c1541a02c4a23416074086240a8c42c1c02805436348448fc045440e) (.sum 12 7 0xc2ec14c30c2ac16c24828))) (.step 36 (.sum 17 14 0x2c064e42e8e08390c1c8180c4a3a0b5502b885814361c22541223808e40e) (.step 36 (.sum 17 14 0x2c064e42e8e08390c1c8180c4a3a0b5502b885814361c22541223808e40e) (.step 20 (.sum 18 15 0x2c032710b83c20710c03c1e05128e416a90287028090daa04070111c048c50103c0e) (.sum 12 7 0xc2ec14c30c2ac16c24828)))))))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,b5⟩⟩,⟨⟨h4,h8⟩,⟨b0,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,Q⟩,⟨f0,⟨h6,b7⟩⟩⟩,⟨⟨rowX63,b1⟩,⟨N,⟨f1,h7⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,p⟩,⟨c0,j⟩⟩,⟨⟨L,a2⟩,⟨G,⟨a0,plusaug29⟩⟩⟩⟩,⟨⟨⟨plusaug30,plusaug37⟩,⟨plusaug55,⟨plusaug75,plusintD2⟩⟩⟩,⟨⟨pluspbc110,pluspbc129⟩,⟨pluspbc58,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ -2-a+o-R+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluspar7217:0≤ 0-(zz)∨0≤ zz-(2)∨0≤ 1-(xr))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 rcases c0 with c0|c0
 ·exact tree72pbFlat_part2 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 plusaug26 plusaug29 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz pluspar7217 plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact tree72pbFlat_part3 a6 I w b5 h4 h8 b0 x V c7 Q f0 h6 b7 rowX63 b1 N f1 h7 d6 p c0 j L a2 G a0 plusaug29 plusaug30 plusaug37 plusaug55 plusaug75 plusintD2 pluspbc110 pluspbc129 pluspbc58 pluspbc9 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part5 {k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu)
 (j:0≤ 1-R-T+v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf a) (.branch 4 (.leaf d) (.leaf o)))) (.branch 8 (.branch 6 (.leaf z) (.branch 7 (.leaf i) (.leaf b))) (.branch 9 (.leaf yy) (.branch 10 (.leaf R) (.leaf H))))) (.branch 16 (.branch 13 (.branch 12 (.leaf T) (.leaf v)) (.branch 14 (.leaf g) (.branch 15 (.leaf e) (.leaf m)))) (.branch 19 (.branch 17 (.leaf π₀) (.branch 18 (.leaf xr) (.leaf yr))) (.branch 20 (.leaf uu) (.branch 21 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.var 14)))))) (.branch 4 (.leaf (.le (.num 0) (.var 10))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 6)) (.var 10)))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 14))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.var 2) (.var 5)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.var 15))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 4)) (.mulL 4 (.var 13))) (.var 15)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.var 15)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 3)) (.var 4)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 3))) (.var 4)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 2)) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.var 13))))) (.branch 16 (.leaf (.le (.num 0) (.var 8))) (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 3)) (.var 4)) (.var 5)) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 6))) (.var 11))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 9))) (.var 14)) (.var 16)))) (.branch 20 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 2) (.mulL 3 (.var 6))) (.mulL 2 (.var 15))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 6)) (.var 14)) (.mulL 4 (.var 15))) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 6))) (.mulL 3 (.var 15))))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 2)) (.mulL 2 (.var 6))) (.mulL 4 (.var 9))) (.var 15)))) (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 17)))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 2))) (.var 4)) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))) (.mulL 2 (.var 18))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 2) (.var 4)) (.mulL 2 (.var 9))) (.var 11)) (.mulL 2 (.var 13))) (.var 19)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 2)) (.var 4)) (.var 8)) (.var 9)) (.var 13)) (.var 20)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 20))))) (.leaf (.le (.num 0) (.sub (.var 18) (.var 19))))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 9)) (.var 11)) (.var 12)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 2))) (.var 5)) (.mulL 20 (.var 6))) (.var 7)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)) (.var 21)))))) (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 2) (.var 4)) (.var 9)) (.var 21)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 38 (.leaf (.le (.num 0) (.neg (.var 7)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.num 2))) (.le (.num 0) (.neg (.var 15))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 17) (.num 0))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 9) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.num 1))) (.le (.num 0) (.sub (.var 3) (.num 2)))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 2) (.var 5))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 2) (.var 5)) (.num 4))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.sub (.var 3) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.sub (.var 5) (.num 1))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 2))) (.alt (.le (.num 0) (.sub (.var 2) (.num 3))) (.le (.num 0) (.neg (.var 5)))))) (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 4)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.add (.var 3) (.var 9)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 3) (.var 9)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 2))) (.mulL 70 (.var 3))) (.mulL 56 (.var 4))) (.mulL 42 (.var 5))) (.mulL 142 (.var 6))) (.mulL 2 (.var 7))) (.mulL 14 (.var 8))) (.mulL 35 (.var 10))) (.mulL 56 (.var 11))) (.mulL 56 (.var 12))) (.num 0)))))))))
  (.step 44 (.step 27 (.sum 21 18 0x134839dc44211a1f67900118865dc4401de0807f048168c08c43a03a0c2300d93483c4642ec420d6ac1601a8041c414) (.step 28 (.sum 19 18 0xe20e544420e87cb9000e219544400785409180a81b0ac2e38070e1068e2101c434620b00d0083a0303c14) (.sum 19 19 0x71072a2210743e5c800710caa22003c2a048c0710e8a81b0ac2e38070e1068e2101c434620b00d0083a0303c14))) (.step 45 (.step 40 (.step 28 (.sum 19 18 0x1b22100c3e1c864d9100861503c12028c0380e10a0d044204b81c390d00e2550050520b4870186a0a0c422) (.sum 19 20 0xc860d9108061f024326c880430a8060903428028c0090e8701c2141a0884097038721a01c4aa00a0a41690e0319414)) (.step 27 (.step 47 (.step 34 (.sum 20 19 0x30444641c1c442234321c44003c10024602343a230361c41e11c2eaf4205443c0444a310505b0582305e03c1423422) (.sum 20 18 0x23430a20444641c77416464424644018c1011c2804460460363841e2342e0e41aa84209a43c0844a9a05e4d414)) (.sum 23 18 0x8e1f04643206282008d04802e3004643a70a8301180d826a0f02342e3268346f50307721e6530501cf0b15941780360100e414)) (.sum 20 15 0x3dc423dc4026c100246021c18230361c41e11c2e01c0ccf42032c3c0444a788507c85826c14))) (.step 45 (.step 27 (.step 47 (.step 34 (.step 40 (.step 42 (.sum 21 19 0x15c1108c8387044211a191c1100078200246011a1d08c0d83883c11c2e81a10011128ee0a0540542d82c1dc1780782823422) (.step 28 (.sum 22 18 0x499071c3c169d30009a4320211808c43a2300d86241e1190b80e0380b7068b2c0e0390d1c043c0411289d8546c81789a422) (.sum 22 18 0x499071c3c169d30009a4320211809a43a2300d86241e1190b80e0380b7068b2c0e0390d1c043c0411289d8546c81789a422))) (.sum 20 19 0x30444641c1c442234321c44003c10024602343a230361c41e11c2eaf4205443c0444a310505b0582305e03c1423422)) (.sum 20 18 0x23430a20444641c77416464424644018c1011c2804460460363841e2342e0e41aa84209a43c0844a9a05e4d414)) (.step 40 (.step 38 (.step 42 (.sum 19 12 0xa88840d002a22001c6038830550791a0d5b42006894a8130e02a34c06) (.step 43 (.sum 19 12 0x38884711000630494180e83cad0680a250e04c2c0a97c158082c11c06) (.step 46 (.step 28 (.step 39 (.sum 18 18 0x1d0b0e41c21000ac32031803c3a0e0d870382b069540e1d0d1c43c05128a84c46138e05eb7018ac22) (.sum 18 17 0xe41ce110ac400390cb8440051803c2e380e2341aa9038e43409128a84c1c138705c55018e422)) (.step 39 (.sum 18 18 0x1d0b0e41c21000ac3203180ac3a0e0d870382b069540e1d0d1c43c05128a84c46138e05eb7018ac22) (.sum 18 18 0x390738442b1000e432e11001460390e83c2e380e2341aa9038e43409128a84c1c138705c55018e422))) (.sum 19 12 0x388847110006300741e5683405128702616054660ac04162482e11c06)))) (.step 19 (.step 34 (.step 39 (.step 28 (.sum 19 22 0xe218530447e8382a0983a190ac0a15848390a0063050c187006c1d0b8381c2dc1a2a81c1d0d0e21e0144a7e098a813b482f07422) (.step 35 (.sum 19 18 0x15218370449a8389a118aa1400c607e831340d872170703854834550383a1a1c43c02894fc13188274d05e) (.sum 17 21 0x741c1c1354119588414003a192b10078143c2406301d0e8e070741a8e100f038e8691c3c0a250e178e8287422))) (.sum 19 16 0x830889a099360526c24018c01d078721703c1a238400f038e21e0144a9a09870139dc280a85e)) (.step 28 (.sum 22 19 0x20a0446910725a4420ef0f8ee432969100104602d90e8b60362a10785b42e0e00e23041a993038384340e10f03f05a06f00811c06) (.step 35 (.step 39 (.sum 20 19 0x7743053044c441ce704646442464403bc2803460c40365442e2a0386941a7e40e2a4346243c0644ab284c1c04e3105a) (.sum 21 20 0x18a182fc09ab808d3a4429d2202fd0297e84818c2803a303110b8c4070a741a4e210229038c48684e43c0722571e1331009c9805a)) (.sum 17 21 0x741c1c1354119588414003a192b10078143c2406301d0e8e070741a8e100f038e8691c3c0a250e178e8287422)))) (.sum 14 6 0x501082630914488132050))) (.sum 23 18 0x8e1f04643206282008d04802e3004643a70a8301180d826a0f02342e3268346f50307721e6530501cf0b15941780360100e414))) (.step 40 (.step 38 (.step 42 (.sum 19 12 0xa88840d002a22001c6038830550791a0d5b42006894a8130e02a34c06) (.step 43 (.sum 19 12 0x38884711000630494180e83cad0680a250e04c2c0a97c158082c11c06) (.step 46 (.step 28 (.sum 18 17 0xe41ce110ac400390cb84400518070360f0b8e0388d06aa40e390d0244a2a130705c55018e422) (.sum 18 18 0x390738442b1000e432e11001460390e870360f0b8e0388d06aa40e390d0244a2a130705c55018e422)) (.sum 19 12 0x388847110006300741e5683405128702616054660ac04162482e11c06)))) (.step 19 (.step 35 (.sum 20 17 0x710269c84688442884407140a7142403c60c40363141e6242e5741a474204c40e3c43c0744ae204c5305a) (.step 42 (.sum 14 9 0x1c08209a0463028c24303904c8140854) (.step 28 (.sum 18 20 0x390718c1662098384641000e432630298c2405181c036390b8e0382b068e40e390d3843c0912b104c70150e422) (.sum 22 21 0x8c41c4370591f0262970008c43247d0291f42402d1808c43a5400d80e41e2a10b88c0381cf0688fc0e2310d26843c05912a3e04c4fa1508c422)))) (.sum 14 6 0x501082630914488132050))) (.sum 20 15 0x3dc423dc4026c100246021c18230361c41e11c2e01c0ccf42032c3c0444a788507c85826c14))) (.sum 12 2 0x85885a))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨h8,b0⟩⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨f0,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨rowX63,b9⟩⟩,⟨b1,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨a8,h9⟩⟩,⟨d6,⟨f2,c0⟩⟩⟩,⟨⟨j,⟨a4,a9⟩⟩,⟨a2,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug30,plusaug37⟩⟩,⟨plusaug43,⟨plusaug55,plusaug75⟩⟩⟩,⟨⟨plusaug90,⟨plusintD2,plusintz⟩⟩,⟨⟨plusparA2,pluspbc129⟩,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12))))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 30 (.leaf (.le (.num 0) (.sub (.var 18) (.var 19)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 21))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.sub (.var 19) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))) (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13)))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22)))))) (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11)))))) (.branch 41 (.leaf (.le (.num 0) (.neg (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 18) (.num 0))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.num 6) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1)))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 2))) (.le (.num 0) (.sub (.neg (.num 3)) (.var 10))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 4))))) (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.var 10)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 3))) (.mulL 70 (.var 4))) (.mulL 56 (.var 5))) (.mulL 42 (.var 6))) (.mulL 142 (.var 7))) (.mulL 2 (.var 8))) (.mulL 14 (.var 9))) (.mulL 35 (.var 11))) (.mulL 56 (.var 12))) (.mulL 56 (.var 13))) (.num 0)))))))))
  (.step 49 (.step 39 (.step 30 (.sum 18 18 0x39070384ea91283c4495000e434a91183c100f048146e390f8e43a390787430380f2341a9a1881c02) (.step 54 (.sum 24 20 0x4643204642023e41c8c044a8fb4008c04462b8c1001fc1202846e23043e2bc43a00744246041e15e4306a541a23043604245068906223006c299414) (.sum 17 18 0xe864741ce2253d003888c3c2a06371d060e8743c30381e55068e8701450a8311c1b0780cac14))) (.sum 18 17 0x743239070704ee112ac400e1118ac100f0a8146e1d060e43a390787430a90682450a81895414)) (.step 43 (.step 38 (.step 42 (.step 48 (.sum 17 13 0x14325026070b848380c2a720c090e8a8345054502b48180c80c1c14) (.step 46 (.sum 12 11 0x84cc1cc3ec3ac1ec22c3685485685c860) (.step 53 (.step 41 (.step 44 (.sum 18 13 0x742e590000c6e1d078741a55039c4400514150523815150581c1aadc06) (.step 47 (.sum 21 17 0x4641c9320b1c11299e80070446012371190f88c8746241e08e181190d99681c044501342908c153800b07705e) (.step 20 (.step 52 (.sum 17 13 0x7404e20b1c0a3a800742606371d07aa81dc4400a28541a2380ce414) (.step 39 (.step 45 (.step 22 (.sum 21 17 0x5cc322e6102e50728909c00c6e5ca1d2e40b00e83c55c3023a0d071100028a00e0543582c11e168800bc2b062) (.step 22 (.sum 16 16 0x3432c84c3420641c1828c04e643a182c641e3430241a4058605a085e08623414) (.sum 20 18 0x5b4328084c5b420b641c0446eb643a2d82c3841e2343096c1a49c0ee044008450700546905a5e85e46068b6424))) (.sum 20 13 0x1542eb940001c6e1541e1c41a3840e54440034502a0543f05a0705e3106888c06)) (.sum 20 13 0x1542e8884e3b40001c6e1541e1c41a3840e54440034503f0522a0540705e31068))) (.sum 21 16 0x2a2020710b8f582c2a02876e000a90980a8dc4641e1a60d23f03a308800a4501c02a10a17a3e80ca8414)))) (.step 39 (.sum 18 17 0x15432a9070ac169a13964002b0a80c6ea90e8741e390c0741a55039c44005141f85238151186a) (.step 20 (.sum 17 13 0x11c1638146213ac800740a3a13031b8e83d540ee2200514150d4e414) (.sum 14 6 0x413140420a0c26814a056)))) (.sum 13 6 0x1098c1a42e41810c586a)))) (.step 20 (.step 41 (.step 46 (.sum 19 12 0xa88940d002a22301c6e38830550791a0d5b422068a0a8148e02e34c06) (.step 54 (.sum 22 14 0x6c90586244a9b5000624460191b85441e0d30c0a140e3b91000c4501ce1486905416c171c006c) (.step 48 (.sum 14 6 0x2131c18306885c8180862) (.step 53 (.step 51 (.sum 21 14 0x7e894cf4001fa230091b83883c11c302a2070c5100088a0268521182a40c1995e0d48c06c) (.step 30 (.sum 17 16 0x3a0e6312a58007434c623031b8e0791c1aaa071d0e07880145038290e19a380c7424) (.step 22 (.sum 20 22 0x50c3250c206241c26828b644ad4400b644626c0a26c2604c6e6243aa102c314303f03c9dc1abd40e3f4384644009450930663b86a4d414) (.step 22 (.step 45 (.sum 20 20 0x464321f04c46420230286244a624460246e2302c1c41e11c308c03c4641a5440e8c4380e44004450230541f85a3806646414) (.sum 20 20 0xe4320e420070286244aa5400624460246e0702c1c41e03c301c03c4641a5440e1c4380e44004450070542685a384060e414)) (.sum 20 20 0x23432234201c41ca4c4a5dc00a4c460346e1c43a1182c0e4302a03c7ac1a7e40e2a43803c4006450268660a86a3140646424))))) (.sum 13 6 0x1098c1a42e41810c586a))))) (.step 46 (.sum 20 17 0x9b84c4d02811c4a11c464d40a4d4260146e0e41e1c43003c1a3f42226c40024509a052380549d8561505c) (.sum 19 16 0x4681063059501428c0054814a90980a370e41e388602b0681e0738440048a150149c02a2685c))) (.step 41 (.step 46 (.sum 19 12 0xa88940d002a22301c6e38830550791a0d5b422068a0a8148e02e34c06) (.step 54 (.sum 22 14 0x6c90586244a9b5000624460191b85441e0d30c0a140e3b91000c4501ce1486905416c171c006c) (.step 48 (.sum 14 6 0x2131c18306885c8180862) (.step 53 (.step 51 (.sum 21 14 0x7e894cf4001fa230091b83883c11c302a2070c5100088a0268521182a40c1995e0d48c06c) (.sum 17 15 0xe0a31894bc00c6231d028784c0c6e3a0f4706aa81c3c400a282a19b180ce414)) (.sum 13 6 0x1098c1a42e41810c586a))))) (.sum 14 6 0x413140420a0c26814a056)))) (.step 46 (.step 41 (.sum 19 12 0xa88940d002a22301c6e38830550791a0d5b422068a0a8148e02e34c06) (.step 36 (.step 50 (.sum 20 17 0x23432cc04c38048e044ae0446384101fc1211c2a0446e4643a3841e234308c41aa840e084501c0644d414) (.step 50 (.sum 19 17 0x4d40838865ba131c20e3844a7088c390a80a3711c187087439078e21834c1a5481c0914150290a864) (.sum 12 2 0x862864))) (.sum 19 17 0x4d40838865ba131c0243844a7088c390a80a3711c187087439078e21834c1a158187f03812282a052))) (.sum 21 17 0x314081c21940a130e08391844a8c2230710a80a8dc2dc183821d11907870860dcc1a63e07029140150b854414))) (.sum 21 18 0x808383844a1c22313b040038240446e2321f10d0608c8747e41e11a186790888c86ca8440042283b8159ec0c44d414)))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨h8,⟨b0,b3⟩⟩,⟨⟨x,V⟩,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨f0,M⟩⟩,⟨⟨h6,y⟩,⟨b7,rowX63⟩⟩⟩,⟨⟨b9,⟨e1,N⟩⟩,⟨⟨f1,B⟩,⟨a8,h7⟩⟩⟩⟩⟩,⟨⟨⟨⟨h9,⟨d6,f2⟩⟩,⟨⟨c0,j⟩,⟨e4,a4⟩⟩⟩,⟨⟨a9,⟨U,a2⟩⟩,⟨⟨G,a0⟩,⟨plusaug30,plusaug37⟩⟩⟩⟩,⟨⟨⟨plusaug43,⟨plusaug55,plusaug75⟩⟩,⟨⟨plusaug87,plusaug90⟩,⟨pluscut1,plusintD2⟩⟩⟩,⟨⟨plusintz,⟨plusparA2,pluspbc110⟩⟩,⟨⟨pluspbc127,pluspbc129⟩,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.sub (.mulL (-4) (.var 2)) (.mulL 4 (.var 9))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.mulL (-4) (.var 2)) (.mulL 2 (.var 4))) (.var 5)) (.mulL 4 (.var 12)))))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 29 (.leaf (.le (.num 0) (.var 18))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 21)))))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))))) (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.neg (.var 8)))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1)))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 2))) (.le (.num 0) (.sub (.neg (.num 3)) (.var 10))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.var 5) (.num 3))) (.le (.num 0) (.sub (.num 2) (.var 5))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.var 10)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 3))) (.mulL 70 (.var 4))) (.mulL 56 (.var 5))) (.mulL 42 (.var 6))) (.mulL 142 (.var 7))) (.mulL 2 (.var 8))) (.mulL 14 (.var 9))) (.mulL 35 (.var 11))) (.mulL 56 (.var 12))) (.mulL 56 (.var 13))) (.num 0)))))))))
  (.step 42 (.step 29 (.sum 19 18 0xe20e544420e87cb9000e21a544400785809178aa1c0ac3038074e1068e2111c436620a80d0083a0303c14) (.sum 19 16 0x1c865c110ac200704400e8202b0b03a150245e46870470c0e01d4641a3886c11122a02a26c14)) (.step 43 (.step 38 (.step 29 (.sum 19 18 0x1b22100c3e1c868d9100861603c12028bc380e90a0d044224b81c390d80e245004c520ac870186a0a0c424) (.sum 20 17 0x15432a8442a844034c2c0ac2a0345e024182a03a6741a084227640e2a43606448fc04c800566940654414)) (.sum 20 15 0x3dc423dc4026c100245e21c18234381c41e11c3001c0ccf42232c3c044487884c7c85426c14)) (.step 43 (.step 38 (.step 37 (.step 40 (.sum 19 12 0xa88840d002a22001c5e38830550791a0d5b42206890a8128e02834c06) (.step 41 (.sum 19 12 0x3888471100062f494180e83cad0680a240e04a2c0a17c148082a11c06) (.step 45 (.step 29 (.sum 18 17 0xe41ce110ac400390d384400517874380f0c0e03a8d06aa40e390d824482a128705a55018e424) (.step 46 (.sum 22 14 0x6c9058624429b5000624400191786943815107834c30285038ee43c0311207384a16c141c005c) (.step 44 (.sum 21 14 0x7e884cf4001fa20009178468701c41e08e1815103862878044481342540c1615e0b48c05c) (.step 23 (.sum 17 16 0x1e190f08318859c00c62003178e05c703a8e0d55038e86c3c3c0a243812870b11c06) (.step 23 (.step 20 (.step 39 (.sum 21 20 0x6b219359080d605157442aba2001d178d68706b02e3120f0d70c358074f541a932076b10d8628780e44823c272941603e80cd6414) (.sum 20 20 0xe4320e4200702862442a5400624400245e074380702e1c41e03c301c03a4641a5440e1c4360e43c044482684e384060e414)) (.sum 20 21 0x2343211c042342011828a844287c00a84400345e1c4381182e2a41e0e4304603a6241a7e40e46436064482a05a0e05c3140646414)) (.sum 19 18 0x72190e420e08852900382200245e0e8701c0b81e181c03a9a83551038e21b044483109438161c2031c424)))))) (.sum 19 12 0x3888471100062f0741e5683405120702516050660a404152482d11c06)))) (.step 20 (.step 40 (.step 35 (.sum 20 17 0x710289c84688442884407140a7142603c5ec44383141e624305741a474224c40e3c43c07448e204a53056) (.sum 14 9 0x1c0820a20463028c26303904a8130850)) (.sum 19 16 0x4681063059501428c0054814a90980a2f384381c83c710c0560d03c0e7087809122a02526850)) (.sum 22 16 0x269021a14040c5058d08283430980245e1c10e01c41e0e10c01541a1510387043c0111234204a7c8130a1056))) (.sum 20 15 0x3dc423dc4026c100245e21c18234381c41e11c3001c0ccf42232c3c044487884c7c85426c14)) (.sum 12 2 0x854856))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨h8,b0⟩⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨f0,⟨M,h6⟩⟩⟩,⟨⟨y,⟨b7,rowX63⟩⟩,⟨b9,⟨b1,e1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,⟨B,a8⟩⟩,⟨h9,⟨d6,f2⟩⟩⟩,⟨⟨j,⟨a4,a9⟩⟩,⟨a2,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨plusaug30,⟨plusaug37,plusaug55⟩⟩,⟨plusaug87,⟨plusaug90,plusintD2⟩⟩⟩,⟨⟨plusintz,⟨plusparA2,pluspbc110⟩⟩,⟨pluspbc129,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 rcases d6 with d6|d6
 ·exact tree72pbFlat_part6 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 ·exact tree72pbFlat_part7 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 f1 B a8 h9 d6 f2 j a4 a9 a2 G a0 plusaug30 plusaug37 plusaug55 plusaug87 plusaug90 plusintD2 plusintz plusparA2 pluspbc110 pluspbc129 pluspbc58 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug30:0≤ -b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 rcases c0 with c0|c0
 ·exact tree72pbFlat_part5 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 h6 y b7 rowX63 b9 b1 N f1 B a8 h9 d6 f2 c0 j a4 a9 a2 G a0 plusaug26 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug90 plusintD2 plusintz plusparA2 pluspbc129 pluspbc58 bad62
 ·exact tree72pbFlat_part8 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part10 {k l a d o z i b yy R H T v g m xr yr uu zz rA:ℤ}
 (u:0≤ b)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (a2:0≤ a-o+R-rA)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf a) (.branch 4 (.leaf d) (.leaf o)))) (.branch 7 (.branch 6 (.leaf z) (.leaf i)) (.branch 8 (.leaf b) (.branch 9 (.leaf yy) (.leaf R))))) (.branch 15 (.branch 12 (.branch 11 (.leaf H) (.leaf T)) (.branch 13 (.leaf v) (.branch 14 (.leaf g) (.leaf m)))) (.branch 17 (.branch 16 (.leaf xr) (.leaf yr)) (.branch 18 (.leaf uu) (.branch 19 (.leaf zz) (.leaf rA))))))
  (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 10)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 6)) (.var 10)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 5)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 4)) (.mulL 4 (.var 13))) (.var 14))))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.var 14)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 3)) (.var 4))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 2)) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.var 13)))) (.branch 11 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 3)) (.var 4)) (.var 5)) (.var 6)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 6))) (.var 11)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 6))) (.mulL 3 (.var 14)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 2)) (.mulL 2 (.var 6))) (.mulL 4 (.var 9))) (.var 14)))) (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15)))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 2))) (.var 4)) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))) (.mulL 2 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 2) (.var 4)) (.mulL 2 (.var 9))) (.var 11)) (.mulL 2 (.var 13))) (.var 17))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 2)) (.var 4)) (.var 8)) (.var 9)) (.var 13)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.var 15) (.var 16))) (.le (.num 0) (.var 15)))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 17)) (.var 18))) (.le (.num 0) (.add (.neg (.var 16)) (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 9)) (.var 11)) (.var 12))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 2))) (.var 5)) (.mulL 20 (.var 6))) (.var 7)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)) (.var 19))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 2) (.var 4)) (.var 9)) (.var 19)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.num 2))) (.le (.num 0) (.neg (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 15)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 15) (.num 0)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 9) (.num 0))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 2))) (.alt (.le (.num 0) (.sub (.var 2) (.num 3))) (.le (.num 0) (.neg (.var 5)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 28 (.var 0)) (.mulL 14 (.var 2))) (.mulL 70 (.var 3))) (.mulL 56 (.var 4))) (.mulL 42 (.var 5))) (.mulL 142 (.var 6))) (.mulL 2 (.var 7))) (.mulL 14 (.var 8))) (.mulL 35 (.var 10))) (.mulL 56 (.var 11))) (.mulL 56 (.var 12))) (.num 0)))))))))
  (.step 31 (.step 21 (.step 20 (.step 32 (.sum 20 21 0x1d422c04320842e20424c04300e40816c0a0ec1a044423a028184141d4202002a78410284167840620426784382003e200402340c) (.step 32 (.sum 19 21 0xe42254825510c81e170e424a88601d06812211c0281c82839080701546410a180c39098721600c36948701c1001e011540c) (.sum 20 21 0x1c42270412f1c320e42e38424f1c300e41a05c4238028154141c4203802ac0c10384260ac2ca8c382d83ed90400340026c022a40c))) (.sum 19 19 0x4104b02190442e38849810c00a0407c1c0681409108e8140ec2038054f9040820b404063884d010e02e060c418)) (.step 30 (.step 32 (.sum 14 8 0x3078c0850d103c80f90409008c0c) (.step 32 (.step 20 (.step 29 (.sum 18 19 0x74221d04b1432c50c03c1a0510870281d0503c201c0aa3410a901874261d0b02436b10e0e03a55008ac0c) (.sum 21 19 0x39d010ee844c4412232191190c077834034426201415108054054694103f2030a9098c4858064369d21c2ca0e83807831040)) (.sum 12 2 0x82883c)) (.sum 18 16 0x1d088740ea90caa430470203c1a05108e02a71040e426390b02436b10e2a0408d009c40c))) (.sum 19 16 0x1c845c10cb821807408158381d068122111c203805519042a2031c4260886d610e1181e26c0c))) (.sum 17 13 0xe432721839020188474143a0855059c85814367a1c380fa3804e40c))
  ⟨⟨⟨⟨⟨u,w⟩,⟨A,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩,⟨⟨⟨h,Q⟩,⟨f0,h6⟩⟩,⟨⟨y,b9⟩,⟨b1,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,a8⟩,⟨h9,d6⟩⟩,⟨⟨f2,j⟩,⟨a4,a9⟩⟩⟩,⟨⟨⟨a2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug37,plusaug43⟩,⟨plusaug55,⟨plusparA2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72pbFlat_part11 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree72pbFlat_part9 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 plusaug26 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 ·exact tree72pbFlat_part10 u w A h8 b0 b3 x V h Q f0 h6 y b9 b1 N f1 B a8 h9 d6 f2 j a4 a9 a2 plusaug26 plusaug29 plusaug30 plusaug37 plusaug43 plusaug55 plusparA2 bad62

set_option maxHeartbeats 140000000 in
private theorem tree72pbFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (U:0≤ -g∨0≤ -1+g)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut1:0≤ (6)-(a-z)∨0≤ (a-z)-(8))
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluspar7217:0≤ 0-(zz)∨0≤ zz-(2)∨0≤ 1-(xr))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc110:0≤ (R)+2∨0≤ -3-(R))
 (pluspbc127:0≤ (d)-3∨0≤ 2-(d))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc58:0≤ (d+R)+0∨0≤ -1-(d+R))
 (pluspbc9:0≤ a+2*R+i-2∨0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v:=by
 by_contra! bad62
 rcases a2 with a2|a2
 ·exact tree72pbFlat_part4 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 plusaug26 plusaug29 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz pluspar7217 plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact tree72pbFlat_part11 a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 plusaug26 plusaug29 plusaug30 plusaug37 plusaug43 plusaug55 plusaug75 plusaug87 plusaug90 pluscut1 plusintD2 plusintz plusparA2 pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pbFlat (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤28*k+14*a-70*d+56*o-42*(a%2)+142*i-2*b+14*yy+35*H-56*T+56*v:=by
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
 obtain ⟨na,par72⟩:=he
 subst zd
 refine tree72pbFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - par72;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·have prev:=r64pb r pr;clear * - prev;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionPbTriple72

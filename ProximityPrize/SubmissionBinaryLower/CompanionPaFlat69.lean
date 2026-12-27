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
set_option maxHeartbeats 140000000 in
private theorem tree69PaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (d1:0≤ s)
 (I:0≤ yy)
 (J:0≤ -g∨0≤ -yy)
 (c1:0≤ -l+2*s-o)
 (n:0≤ k+3*i+T)
 (V:0≤ 1+4*T+π₀)
 (g8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (f5:0≤ -2*l+4*i+3*m)
 (g0:0≤ 2*a+2*i+4*R+m)
 (C:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (b9:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (A:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (g9:0≤ 9*k-4*s+3*a+d-z+30*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (f7:0≤ rC)
 (d4:0≤ -1-o∨0≤ o)
 (G:0≤ -i∨0≤ -1+i)
 (a1:0≤ -H∨0≤ -1+H)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (e2:0≤ -o∨0≤ -1+o)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (k7:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (l1:0≤ -4-R-T+rA∨0≤ 2+R+T-rA)
 (k3:0≤ -2-k-R-T-rA∨0≤ k+R+T+rA)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (pluscut0:0≤ (2)-(g-yy-rG)∨0≤ (g-yy-rG)-(4))
 (pluscut4:0≤ (0)-(g-yy-rG)∨0≤ (g-yy-rG)-(2))
 (plusflat:0≤ -rG)
 (plusflatx:0≤ -rC)
 (plusrG:0≤ rG∧0≤ 1-rG):
 0≤11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rC) (.leaf rD)) (.branch 28 (.leaf rE) (.leaf rG))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 17))) (.var 18))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 16)) (.mulL 4 (.var 17))) (.var 18)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 17)))))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 3))) (.alt (.le (.num 0) (.add (.num 1) (.var 0))) (.le (.num 0) (.var 10))))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11)))) (.le (.num 0) (.sub (.add (.sub (.add (.var 0) (.var 1)) (.var 5)) (.mulL 4 (.var 11))) (.mulL 2 (.var 15))))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19)))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.neg (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.var 4)) (.var 6)) (.mulL 30 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13))))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 23))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 23)))) (.branch 35 (.leaf (.le (.num 0) (.var 25))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 5))) (.le (.num 0) (.var 5)))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 25)))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 25)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 25)))) (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 25)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 19)) (.var 25))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 19)) (.var 25))))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.var 10)) (.var 12)) (.var 23))) (.le (.num 0) (.sub (.add (.add (.num 2) (.var 10)) (.var 12)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 2)) (.var 0)) (.var 10)) (.var 12)) (.var 23))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 10)) (.var 12)) (.var 23)))))) (.branch 46 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.sub (.var 15) (.var 9)) (.var 28)))) (.le (.num 0) (.sub (.sub (.sub (.var 15) (.var 9)) (.var 28)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.var 15) (.var 9)) (.var 28)))) (.le (.num 0) (.sub (.sub (.sub (.var 15) (.var 9)) (.var 28)) (.num 2))))))) (.branch 52 (.branch 51 (.leaf (.le (.num 0) (.neg (.var 28)))) (.leaf (.le (.num 0) (.neg (.var 25))))) (.branch 53 (.leaf (.both (.le (.num 0) (.var 28)) (.le (.num 0) (.sub (.num 1) (.var 28))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.add (.mulL 11 (.var 0)) (.mulL 3 (.var 2))) (.mulL 6 (.var 3))) (.mulL 1 (.var 5))) (.mulL 46 (.var 7))) (.mulL 13 (.var 8))) (.mulL 20 (.var 11))) (.mulL 10 (.var 13))) (.num 0)))))))))
  (.step 47 (.step 28 (.step 35 (.sum 19 14 0x401c174060787c0d1a8a20a0941a4a08c0f028821d10422470bc51058221941c04) (.step 36 (.step 38 (.sum 16 11 0x404814062c3e146a341a1046ac0a404ca85e8466cc04) (.step 43 (.sum 19 16 0x1a0703500012350540c02828190682a2206440288741815814261a422340bc05058361942404) (.sum 18 13 0x6c08b7000146a3f0300c140d068a44259110a0562c130d05e030594404))) (.sum 19 13 0x8038280900d0181e1f0346a128340c1181e051043a208448e178221941c04))) (.step 35 (.sum 18 17 0x603861018143e091a8342059052704605028142a070400c0e410e90422641796416950103436) (.step 36 (.step 38 (.sum 16 11 0x404814062c3e146a341a1046ac0a404ca85e8466cc04) (.step 43 (.step 19 (.sum 21 20 0x1b01c06f090548249e4000c21f0491a83684016c140c2220030a8348800dc100dc131510e8340ac0c04c6902f05b05a408081b436) (.step 42 (.step 15 (.step 40 (.step 44 (.sum 20 21 0x330385501e064240640219c3e1146a19c202244219c0a144440a4340a42a22410060262243a22058140544e422c385edfc0419c36) (.step 37 (.sum 20 20 0x590381f4084501e7404a0b46a2cc2005050da4445443427c2a3644027c100e43c3643a36058a80541904c7305e074162cc36) (.sum 17 18 0x60701408280f0309220940c026600050f828d41c20122209040104c643a08261108980bc1c36))) (.sum 20 20 0x33038114085501e04424044022243e1146a19c203305046444234341242a22410040262243a4605412422bb05e6240419c36)) (.step 49 (.step 40 (.step 44 (.sum 20 23 0x330385501e064240640219c3e1146a19c202244219c0a144440a4340a42a22410060262243a22058140544e422c385e5506255464dfc0419c36) (.step 37 (.sum 20 22 0x590381f4084501e7404a0b46a2cc2005050da4445443427c2a3644027c100e43c3643a36058a80541904c7305e4506245464074162cc36) (.sum 17 20 0x181c05020a03c0c248825030099800143e0a3507080488824100413190e820984422602f14188a8c81c36))) (.sum 20 22 0x33038114085501e04424044022243e1146a19c203305046444234341242a22410040262243a4605412422bb05e55062554646240419c36)) (.step 44 (.step 39 (.step 48 (.sum 17 19 0xc0e36090701e0a09051a83840441452212413878542c10502c51089a0bc70603a321105a88081c36) (.sum 16 18 0x3038341c14064412146a1c20404664443434442aa43a6054a422d05e3060346884041c36)) (.sum 17 20 0x301c090709824246a1a1011108c09c5444161a170a82821043a202c141530845a05e1031091a3c8083436)) (.sum 17 20 0x581c2d070a80c6412a200051a838408046121429110a8688440521d2016140a82422682f2c18968d05c36)))) (.step 49 (.step 15 (.step 40 (.sum 17 20 0x181c05020a03c0c2406015300028d41c2018280911048200826521d0815040988422682f050cb08081c36) (.step 39 (.sum 16 12 0x3848a01e0c240c021414704e0c2a24402c10082620561416) (.sum 22 21 0x7803807102007c2401f00a7bc000a11a83c4200701406404e0611001e41001e0999043a1701501805662908a0805e1711982e432f610103c436))) (.step 39 (.sum 16 14 0x3848a01e0c240c021414704e0c2a24402c1008262056a062a4641416) (.step 40 (.sum 17 22 0x60701408280f0309018054c000a350708060a0244412080209948742054102621089a0bc50622a32050cb08081c36) (.sum 22 21 0x7803807102007c2401f00a7bc000a11a83c4200701406404e0611001e41001e0999043a1701501805662908a0805e1711982e432f610103c436)))) (.sum 17 17 0x30381a0e0501a0800146a0e10101194874205452113417860c424661a34050cb08081c36)))) (.sum 18 13 0x6c08b7000146a3f0300c140d068a44259110a0562c130d05e030594404))) (.sum 18 16 0x180e1604809018143e091a8342014118140a050a81c1003039043a41089905e950103436)))) (.step 41 (.sum 13 6 0x182540a607214a8b5466) (.step 43 (.step 28 (.step 38 (.step 40 (.step 22 (.sum 19 16 0x1a070680b01235014140c834141402a2206440288740a148302b1a4221a0bc05058361942404) (.step 19 (.step 22 (.sum 17 17 0x503818160709028d40c141a0d4c14268881826521d261488844d45ce82f030585865e404) (.sum 17 17 0x503818160709028d40c141a0d34141a8881826521d1a1488844d45cb82f030585865e404)) (.step 22 (.step 39 (.sum 20 19 0x340386802c1a4241a40202c6a2541407c1a6b0504784e6b4444f4401a0261943a358524f05620c5c254161a4329a404) (.sum 17 18 0x6070602c0e120700818d41c1a702802139c88814400c13150e8e0a41056362e4a17838650404)) (.sum 19 19 0x340e0d01606c240d804091a80a0a0641a0a0a015110322006826288740a148302b1a45c270bc05058361942404)))) (.step 39 (.sum 15 13 0x10382828c141027244040ac6131211745a68cc50586192404) (.sum 16 15 0x10382c3e146a341ad850104e24402056584c2422a45aac5cb4660c32ec04))) (.sum 17 15 0x140e03810146a2e060305068347444521d0e1314844d45c7c2f030585865e404)) (.step 19 (.step 38 (.step 40 (.step 22 (.sum 21 20 0x1b01c3480b0378482a4120c21f0491a83684016c140c2220030a8348800dc100dc131510e8180a41a0564f02f05b05a408081b436) (.step 22 (.sum 18 19 0x3038160b02c24051a81c20070516050050616444050a80c100a098a43a2c148d45c8c1781c16510101c36) (.sum 17 19 0xc0e0b0582c240a35070803828b0500a0c2d11028540c101413290e8b0a4d45cc02f0705a88081c36))) (.sum 17 17 0x3038161f051a838402414b4280d060c880605650261908b08b4ac5ca2330905998081c36)) (.sum 18 19 0x6038130909412030f8246a0d0813c0c0b0514444070a81c1012099243a281319c5cb41782c169b0103436)) (.step 22 (.sum 19 19 0x300e188160940601848030081a1f0446a0c840150501a050142a0682002098e21d1a4224b0bc1505a3a0206436) (.step 22 (.sum 20 21 0x430389b02c21c2421c021643e0d46a13c20214144341807428164445c440218262a43a0b0525c05603c5a9345c21416c240421c36) (.step 38 (.sum 19 21 0xc0387f0583b09076010446a0c840150513a0508c2a248800d04074132843a240ac4e130462d3445c4e8cc1505a820206436) (.sum 18 20 0x180e1482c0d0201c06150905402091a834200b0503444090a81c1014099443a06131a45c761782c16a10103436)))))) (.step 23 (.sum 20 13 0x28c080fc3e7f82e0b46a05c142141a30442384441c05230056be85e05c16adc04) (.step 23 (.sum 18 13 0x164083e0b8146a03050341a2910964442c148a05635172d85e030594404) (.step 23 (.sum 17 12 0x5a091a0b828d40c141a0d29109681ca0566a2e5e178182d4404) (.step 23 (.sum 19 13 0xd4081f05c091a80a0a0641a2888435110342914056348b96c1780a0b28404) (.step 24 (.sum 20 14 0x394080f8303e02e0446a024140c41a28442394441c852280563445cb605e0241612404) (.step 35 (.sum 16 13 0xb4080c6a84141c1af8465442b444585250566c5cf05e8416a404) (.sum 21 15 0x141020420601a43e0b2350850806e08c74442352220430402181c350523a02b411173d80bce6404))))))))))
  ⟨⟨⟨⟨⟨a4,⟨a2,t⟩⟩,⟨S,⟨E,f2⟩⟩⟩,⟨⟨c2,⟨h0,g7⟩⟩,⟨⟨W,c3⟩,⟨q,f1⟩⟩⟩⟩,⟨⟨⟨d1,⟨I,J⟩⟩,⟨⟨c1,n⟩,⟨V,g8⟩⟩⟩,⟨⟨f5,⟨g0,C⟩⟩,⟨⟨b9,P⟩,⟨r,f9⟩⟩⟩⟩⟩,⟨⟨⟨⟨y,⟨A,j⟩⟩,⟨g9,⟨a8,g3⟩⟩⟩,⟨⟨e1,⟨f7,d4⟩⟩,⟨⟨G,a1⟩,⟨m6,e2⟩⟩⟩⟩,⟨⟨⟨d7,⟨k8,k7⟩⟩,⟨⟨l1,k3⟩,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨plusaug30,⟨pluscut0,pluscut4⟩⟩,⟨⟨plusflat,plusflatx⟩,⟨plusrG,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69PaFlat (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pa k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .pa false (k+4*H) o l a g yy R T v fee):
 0≤11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v:=by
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
 have flat69:=det
 refine tree69PaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) (rG:=((g-yy)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - flat69;omega
 ·clear * - flat69;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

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
namespace _IS216_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v16))) (l (L z0 v11)))) (b 4 (l (L z0 v3)) (b 5 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 9 (b 7 (l (L z0 (d z1 v6))) (b 8 (l (L z0 v17)) (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))))) (b 11 (b 10 (l (L z0 (d (a v0 (m 2 v7)) v17))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 12 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v15)))))) (b 20 (b 16 (b 14 (l (L z0 v2)) (b 15 (l (L z0 v9)) (l (A (L z0 (g v15)) (L z0 (g v9)))))) (b 18 (b 17 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 19 (l (L z0 (a (a z1 (m 4 v12)) v18))) (l (A (L z0 (d (a (a v3 (m 3 v7)) (m 2 v17)) v18)) (L z0 (d (a (d (m 4 v7) v16) (m 4 v17)) v18))))))) (b 23 (b 21 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17)))) (b 22 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v17))) (l (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v17))))))) (b 25 (b 24 (l (A (L z0 (g v8)) (A (L z0 (g v3)) (A (L z0 (a (g (n 2)) v3)) (A (L z0 (a z1 v0)) (L z0 v10)))))) (l (A (L z0 (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11))) (L z0 (d (a (d (a v0 v1) v5) (m 4 v11)) (m 2 v15)))))) (b 26 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19))))))))) (b 40 (b 33 (b 30 (b 28 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20)))) (b 29 (l (A (L z0 (g v19)) (L z0 (g v20)))) (l (L z0 (a (d (d z1 v10) v12) v13))))) (b 31 (l (L z0 (a (d (a (d (a (a (d (m 9 v0) (m 4 v2)) (m 3 v3)) v4) v6) (m 30 v7)) (m 2 v8)) (m 4 v13)))) (b 32 (l (L z0 (a (a (d (a (d (a (m 6 v0) (m 2 v3)) v6) (m 20 v7)) v8) (m 3 v11)) (m 4 v13)))) (l (L z0 (d z1 v23)))))) (b 36 (b 34 (l (L z0 (a (a (d (g v10) v12) v13) v23))) (b 35 (l (L z0 v25)) (l (A (L z0 (d (g z1) v5)) (L z0 v5))))) (b 38 (b 37 (l (A (L z0 (g v7)) (L z0 (a (g z1) v7)))) (l (A (L z0 (g v11)) (L z0 (a (g z1) v11))))) (b 39 (l (A (L z0 (a (d (g v0) (m 2 v6)) (m 2 v25))) (L z0 (d (a (a (g (n 4)) v0) (m 2 v6)) (m 2 v25))))) (l (A (L z0 (g v5)) (L z0 (a (g z1) v5)))))))) (b 47 (b 43 (b 41 (l (A (L z0 (g v6)) (L z0 (a (g z1) v6)))) (b 42 (l (A (L z0 (a (d (d (g (n 4)) v0) (m 2 v6)) (m 2 v25))) (L z0 (d (a v0 (m 2 v6)) (m 2 v25))))) (l (A (L z0 (d (a (g v0) v19) v25)) (L z0 (a (d (a (g (n 2)) v0) v19) v25)))))) (b 45 (b 44 (l (A (L z0 (a (d (d (g (n 4)) v10) v12) v23)) (L z0 (d (a (a (n 2) v10) v12) v23)))) (l (A (L z0 (d (d (d (d (g (n 2)) v0) v10) v12) v23)) (L z0 (a (a (a v0 v10) v12) v23))))) (b 46 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))))) (b 50 (b 48 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (b 49 (l (A (L z0 (d (n 2) (d (d v15 v9) v28))) (L z0 (d (d (d v15 v9) v28) (n 4))))) (l (A (L z0 (d z0 (d (d v15 v9) v28))) (L z0 (d (d (d v15 v9) v28) (n 2))))))) (b 52 (b 51 (l (L z0 (g v28))) (l (L z0 (g v25)))) (b 53 (l (B (L z0 v28) (L z0 (d z1 v28)))) (l (T (a (a (d (a (a (a (a (m 11 v0) (m 3 v2)) (m 6 v3)) (m 1 v5)) (m 46 v7)) (m 13 v8)) (m 20 v11)) (m 10 v13)) z0))))))))
def c:=u 22 21 0x7803807102007c2401f00a7bc000a11a83c4200701406404e0611001e41001e0999043a1701501805662908a0805e1711982e432f610103c436
def e:=u 18 13 0x6c08b7000146a3f0300c140d068a44259110a0562c130d05e030594404
def f:=u 16 11 0x404814062c3e146a341a1046ac0a404ca85e8466cc04
def _p:IntSum67.Proof:=(s 47 (s 28 (s 35 (u 19 14 0x401c174060787c0d1a8a20a0941a4a08c0f028821d10422470bc51058221941c04) (s 36 (s 38 f (s 43 (u 19 16 0x1a0703500012350540c02828190682a2206440288741815814261a422340bc05058361942404) e)) (u 19 13 0x8038280900d0181e1f0346a128340c1181e051043a208448e178221941c04))) (s 35 (u 18 17 0x603861018143e091a8342059052704605028142a070400c0e410e90422641796416950103436) (s 36 (s 38 f (s 43 (s 19 (u 21 20 0x1b01c06f090548249e4000c21f0491a83684016c140c2220030a8348800dc100dc131510e8340ac0c04c6902f05b05a408081b436) (s 42 (s 15 (s 40 (s 44 (u 20 21 0x330385501e064240640219c3e1146a19c202244219c0a144440a4340a42a22410060262243a22058140544e422c385edfc0419c36) (s 37 (u 20 20 0x590381f4084501e7404a0b46a2cc2005050da4445443427c2a3644027c100e43c3643a36058a80541904c7305e074162cc36) (u 17 18 0x60701408280f0309220940c026600050f828d41c20122209040104c643a08261108980bc1c36))) (u 20 20 0x33038114085501e04424044022243e1146a19c203305046444234341242a22410040262243a4605412422bb05e6240419c36)) (s 49 (s 40 (s 44 (u 20 23 0x330385501e064240640219c3e1146a19c202244219c0a144440a4340a42a22410060262243a22058140544e422c385e5506255464dfc0419c36) (s 37 (u 20 22 0x590381f4084501e7404a0b46a2cc2005050da4445443427c2a3644027c100e43c3643a36058a80541904c7305e4506245464074162cc36) (u 17 20 0x181c05020a03c0c248825030099800143e0a3507080488824100413190e820984422602f14188a8c81c36))) (u 20 22 0x33038114085501e04424044022243e1146a19c203305046444234341242a22410040262243a4605412422bb05e55062554646240419c36)) (s 44 (s 39 (s 48 (u 17 19 0xc0e36090701e0a09051a83840441452212413878542c10502c51089a0bc70603a321105a88081c36) (u 16 18 0x3038341c14064412146a1c20404664443434442aa43a6054a422d05e3060346884041c36)) (u 17 20 0x301c090709824246a1a1011108c09c5444161a170a82821043a202c141530845a05e1031091a3c8083436)) (u 17 20 0x581c2d070a80c6412a200051a838408046121429110a8688440521d2016140a82422682f2c18968d05c36)))) (s 49 (s 15 (s 40 (u 17 20 0x181c05020a03c0c2406015300028d41c2018280911048200826521d0815040988422682f050cb08081c36) (s 39 (u 16 12 0x3848a01e0c240c021414704e0c2a24402c10082620561416) c)) (s 39 (u 16 14 0x3848a01e0c240c021414704e0c2a24402c1008262056a062a4641416) (s 40 (u 17 22 0x60701408280f0309018054c000a350708060a0244412080209948742054102621089a0bc50622a32050cb08081c36) c))) (u 17 17 0x30381a0e0501a0800146a0e10101194874205452113417860c424661a34050cb08081c36)))) e)) (u 18 16 0x180e1604809018143e091a8342014118140a050a81c1003039043a41089905e950103436)))) (s 41 (u 13 6 0x182540a607214a8b5466) (s 43 (s 28 (s 38 (s 40 (s 22 (u 19 16 0x1a070680b01235014140c834141402a2206440288740a148302b1a4221a0bc05058361942404) (s 19 (s 22 (u 17 17 0x503818160709028d40c141a0d4c14268881826521d261488844d45ce82f030585865e404) (u 17 17 0x503818160709028d40c141a0d34141a8881826521d1a1488844d45cb82f030585865e404)) (s 22 (s 39 (u 20 19 0x340386802c1a4241a40202c6a2541407c1a6b0504784e6b4444f4401a0261943a358524f05620c5c254161a4329a404) (u 17 18 0x6070602c0e120700818d41c1a702802139c88814400c13150e8e0a41056362e4a17838650404)) (u 19 19 0x340e0d01606c240d804091a80a0a0641a0a0a015110322006826288740a148302b1a45c270bc05058361942404)))) (s 39 (u 15 13 0x10382828c141027244040ac6131211745a68cc50586192404) (u 16 15 0x10382c3e146a341ad850104e24402056584c2422a45aac5cb4660c32ec04))) (u 17 15 0x140e03810146a2e060305068347444521d0e1314844d45c7c2f030585865e404)) (s 19 (s 38 (s 40 (s 22 (u 21 20 0x1b01c3480b0378482a4120c21f0491a83684016c140c2220030a8348800dc100dc131510e8180a41a0564f02f05b05a408081b436) (s 22 (u 18 19 0x3038160b02c24051a81c20070516050050616444050a80c100a098a43a2c148d45c8c1781c16510101c36) (u 17 19 0xc0e0b0582c240a35070803828b0500a0c2d11028540c101413290e8b0a4d45cc02f0705a88081c36))) (u 17 17 0x3038161f051a838402414b4280d060c880605650261908b08b4ac5ca2330905998081c36)) (u 18 19 0x6038130909412030f8246a0d0813c0c0b0514444070a81c1012099243a281319c5cb41782c169b0103436)) (s 22 (u 19 19 0x300e188160940601848030081a1f0446a0c840150501a050142a0682002098e21d1a4224b0bc1505a3a0206436) (s 22 (u 20 21 0x430389b02c21c2421c021643e0d46a13c20214144341807428164445c440218262a43a0b0525c05603c5a9345c21416c240421c36) (s 38 (u 19 21 0xc0387f0583b09076010446a0c840150513a0508c2a248800d04074132843a240ac4e130462d3445c4e8cc1505a820206436) (u 18 20 0x180e1482c0d0201c06150905402091a834200b0503444090a81c1014099443a06131a45c761782c16a10103436)))))) (s 23 (u 20 13 0x28c080fc3e7f82e0b46a05c142141a30442384441c05230056be85e05c16adc04) (s 23 (u 18 13 0x164083e0b8146a03050341a2910964442c148a05635172d85e030594404) (s 23 (u 17 12 0x5a091a0b828d40c141a0d29109681ca0566a2e5e178182d4404) (s 23 (u 19 13 0xd4081f05c091a80a0a0641a2888435110342914056348b96c1780a0b28404) (s 24 (u 20 14 0x394080f8303e02e0446a024140c41a28442394441c852280563445cb605e0241612404) (s 35 (u 16 13 0xb4080c6a84141c1af8465442b444585250566c5cf05e8416a404) (u 21 15 0x141020420601a43e0b2350850806e08c74442352220430402181c350523a02b411173d80bce6404))))))))))
end _IS216_0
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
  _IS216_0._t
  _IS216_0._p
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

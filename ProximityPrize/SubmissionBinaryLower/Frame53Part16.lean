import ProximityPrize.SubmissionBinaryLower.LinearFacts68
import Mathlib.Tactic
set_option Elab.async false

set_option linter.all false

section UnitFrame53Part5
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_5 {k l s a d o Z i b R H T v g e m C:ℤ}
  (y:0 ≤ i)
  (B:0≤b)
  (t:0 ≤ i-b)
  (w:0 ≤ -i+e)
  (a3:0≤1-e)
  (c:0≤H)
  (a0:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (a9:0≤1+2*d-o)
  (a4:0≤g)
  (W:0 ≤ -a-2*d+3*o+i)
  (a1:0≤Z)
  (h:0≤1-Z)
  (a2:0≤a-Z)
  (a5:0 ≤ m)
  (p:0≤k+2*i-m)
  (u:0≤k+3*i+T)
  (G:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (a6:0 ≤ -l+2*s-o)
  (z:0≤2*a+2*i+4*R+m)
  (a7:0≤k+2*i)
  (b0:0 ≤ -d+o-Z+i)
  (b1:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (x:0≤6*k+3*a-Z+20*i-2*b+4*v)
  (b2:0≤12*k-l-6*s+4*a-o-Z+40*i-3*b+4*v)
  (b3:0≤6*k+4*a+2*d-4*Z+22*i-2*b+4*v)
  (b4:0≤9*k-4*s+3*a+d-Z+30*i-2*b+4*v)
  (q:0≤1-R-T+v)
  (D:0≤k+l-o+4*H-2*g∨0≤k-2*a-4*R+4*H)
  (r:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (J:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (L:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (I:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (O:0 ≤ -1-d∨0≤d)
  (n:0 ≤ -2+2*R-v∨0 ≤ -2*R+v)
  (Q:0 ≤ -d+R∨0 ≤ -1+d-R)
  (E:0≤2-k∨0 ≤ -4+k)
  (A:0 ≤ -k∨0 ≤ -2+k)
  (S:0 ≤ -k+a-Z∨0 ≤ -2+k-a+Z)
  (U:0 ≤ -k-2*R∨0 ≤ -2+k+2*R)
  (j:0 ≤ -3-R-T∨0≤1+R+T∨0 ≤ -R-T+v)
  (f:0 ≤ -i∨0 ≤ -1+i)
  (V:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (M:0 ≤ -7-R-T∨0≤5+R+T∨0 ≤ -R-T+v)
  (F:0 ≤ -H∨0 ≤ -1+H) :
  0≤6*k+2*a-Z+20*i-b+3*H+4*v:=by
 by_contra! hneg
 have hc:6*k+2*a-Z+20*i-b+3*H+4*v ≤ -1:=by clear * - hneg; omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf Z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf R)) (.branch 11 (.leaf H) (.leaf T))) (.branch 14 (.branch 13 (.leaf v) (.leaf g)) (.branch 15 (.leaf e) (.branch 16 (.leaf m) (.leaf C))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_69)) (.branch 4 row68_133 (.branch 5 row68_140 row68_380))) (.branch 9 (.branch 7 row68_381 (.branch 8 row68_2 row68_3)) (.branch 10 row68_166 (.branch 11 row68_33 row68_18)))) (.branch 18 (.branch 15 (.branch 13 row68_5 (.branch 14 row68_4 row68_65)) (.branch 16 row68_141 (.branch 17 row68_382 row68_517))) (.branch 21 (.branch 19 row68_305 (.branch 20 row68_35 row68_383)) (.branch 23 (.branch 22 row68_94 row68_80) (.branch 24 row68_60 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 3 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12)))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 12))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.mulL 6 (.var 0)) (.mulL 4 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 22 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.var 4)) (.var 6)) (.mulL 30 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12))))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 9)) (.var 11)) (.var 12)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.add (.var 0) (.var 1)) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 13)))) (.le (.num 0) (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10)))))) row68_441))) (.branch 34 (.branch 32 row68_188 (.branch 33 row68_279 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 7)) (.var 14)) (.var 15))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 7)) (.var 14)) (.var 15))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 12))) (.le (.num 0) (.var 12)))) (.branch 36 row68_142 row68_45)))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 2)) (.mulL 2 (.var 9))) (.var 12))) (.le (.num 0) (.add (.mulL (-2) (.var 9)) (.var 12))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.var 9))) (.le (.num 0) (.sub (.add (.neg (.num 1)) (.var 4)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 0))) (.le (.num 0) (.add (.neg (.num 4)) (.var 0))))))) (.branch 41 row68_177 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 3)) (.var 6))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 9)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 9))))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 3)) (.var 9)) (.var 11))) (.alt (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.var 11))) (.le (.num 0) (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)))))) (.branch 45 row68_63 row68_122)) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 7)) (.var 9)) (.var 11))) (.alt (.le (.num 0) (.add (.add (.num 5) (.var 9)) (.var 11))) (.le (.num 0) (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)))))) row68_442) (.branch 49 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))) (.num 0))) (.leaf (.le (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))) (.neg (.num 1))))))))))
  (.step 34 (.step 36 (.sum 14 9 0xc623008c063021c0a7040c1430c2048) (.step 38 (.sum 16 11 0x446224001402c40a942024300c34943830448048904c) (.step 37 (.step 39 (.step 43 (.step 33 (.step 30 (.sum 15 11 0x3188602440a58183061a101424b87040f1c251856) (.step 30 (.step 35 (.step 44 (.sum 17 9 0x14020a0c110801860184610251c13880ad6058) (.step 45 (.sum 15 9 0x14066814d03120f2420184420f102b405a) (.sum 14 12 0x518105a6161046210a43830c0c289081c18d028c08))) (.step 44 (.sum 15 10 0x6310c043814305a2104438208c81288272858) (.step 32 (.sum 16 11 0x1c624c0a0c18141e84201428843818401046204a2058) (.step 32 (.sum 14 9 0xc067029c0c309143820f20404129056) (.sum 16 13 0x1c621c0424064c0a0c18242414288438203c90401046204a2858))))) (.sum 16 13 0x1c620c044c0a1c141418341e34201c240c308c38183c484a0856))) (.step 44 (.sum 13 9 0xc62601301b814c1e618210909d058) (.sum 14 11 0x1462301b40a306141e9080c2830c24382109058))) (.step 43 (.step 29 (.sum 20 15 0x304626d400134023540e48412184201b4261342c144300943296c382403a4a84a7d04c7e856) (.sum 16 10 0x7462a4006402940a0c1a6c308438303a604a8056)) (.sum 15 10 0x1231640a2830307b2100c28286081284276056))) (.step 41 (.sum 17 11 0x111888808c40a0a0c0b07ac8402c28b21c18128509c3052) (.step 42 (.step 46 (.sum 17 11 0xf18858003c04560513060883d04202214390e020a4205c) (.step 46 (.sum 15 11 0x318be000c043814306060f0c284870e13882a205c) (.sum 14 10 0x3189c003011c0a3060c1e9080c28213a05c))) (.sum 15 8 0x28c51001a050c1a484030c121c1054)))) (.step 40 (.step 31 (.step 44 (.step 43 (.sum 16 13 0xc620c0414061c0a0c18241e442014222438103e305020568858) (.step 43 (.step 29 (.step 47 (.sum 21 13 0xe402222090550500e82c22426016170130d844074120440b4241c0142320b08805e) (.sum 15 9 0x1c628800300860c342a286090e102b485e)) (.step 47 (.sum 17 12 0xa0107018182c341e0e11030c03074183e10221e14260b0605e) (.sum 15 9 0x1c628800300860c342a286090e102b485e))) (.sum 16 13 0xc620c0414061c0a0c18241e44201422103e2044305040568858))) (.sum 14 11 0xc6230114067028c18507341e508903e8129858)) (.sum 15 12 0x28c45011a03340a2831d078e111428307c41128251050)) (.step 30 (.sum 15 10 0x6317c0018085018e050c18284440f10253050) (.step 30 (.sum 14 12 0x318ac0030114067028c18b078c2230a083c8128850) (.sum 14 12 0x318bc0030114067029414306241e508903c8129050))))))) (.sum 15 7 0x51810220c3068543069a054400))
  ⟨⟨⟨⟨⟨y,⟨B,t⟩⟩,⟨w,⟨a3,c⟩⟩⟩,⟨⟨a0,⟨a8,a9⟩⟩,⟨a4,⟨W,a1⟩⟩⟩⟩,⟨⟨⟨h,⟨a2,a5⟩⟩,⟨p,⟨u,G⟩⟩⟩,⟨⟨P,⟨a6,z⟩⟩,⟨⟨a7,b0⟩,⟨b1,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨b2,⟨b3,b4⟩⟩,⟨q,⟨D,r⟩⟩⟩,⟨⟨J,⟨L,N⟩⟩,⟨I,⟨K,O⟩⟩⟩⟩,⟨⟨⟨n,⟨Q,E⟩⟩,⟨A,⟨S,U⟩⟩⟩,⟨⟨j,⟨f,V⟩⟩,⟨⟨M,F⟩,⟨hneg,hc⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part5

section UnitFrame53Part16
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_16 {k l s a d o Z i b t R H T v g e m C V:ℤ}
  (a9:0 ≤ i)
  (c:0 ≤ i-b)
  (A:0 ≤ -i+e)
  (a5:0≤1-e)
  (b0:0≤H)
  (b1:0≤1-i-H)
  (b2:0 ≤ -2*d+o)
  (L:0≤1+2*d-o)
  (I:0≤g)
  (B:0 ≤ -a-2*d+3*o+i)
  (E:0≤Z)
  (S:0≤2*o+4*g-m)
  (n:0≤k+2*i-m)
  (x:0≤t)
  (u:0≤k+3*i+T)
  (a0:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (f:0 ≤ -l+2*s-o)
  (M:0≤2*a+2*i+4*R+m)
  (O:0≤k+2*i)
  (b3:0≤1+2*d+i)
  (a7:0≤a+i+2*R+m)
  (N:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (a8:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (y:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (z:0≤1+t+v-g)
  (p:0≤2-R-T+2*V)
  (h:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (Q:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (r:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (F:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (q:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (J:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (j:0 ≤ -2+T-V∨0 ≤ -T+V)
  (w:0 ≤ -i∨0 ≤ -1+i)
  (K:0 ≤ -1-d∨0≤d)
  (a1:0 ≤ -1-o∨0≤o)
  (a6:0 ≤ -v∨0 ≤ -2+v)
  (a2:0 ≤ -o∨0 ≤ -1+o)
  (U:0 ≤ -1-i-R∨0 ≤ i+R)
  (a3:0≤d-o∨0 ≤ -1-d+o)
  (G:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (W:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*V)
  (a4:0≤1-s∨0 ≤ -2+s) :
  0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V:=by
 by_contra! hneg
 have hc:5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V ≤ -1:=by clear * - hneg; omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf Z) (.branch 8 (.leaf i) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf t) (.leaf R)) (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v)))) (.branch 16 (.branch 15 (.leaf g) (.leaf e)) (.branch 17 (.leaf m) (.branch 18 (.leaf C) (.leaf V))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_69) (.branch 3 row68_11 (.branch 4 row68_25 row68_7))) (.branch 8 (.branch 6 row68_9 (.branch 7 row68_2 row68_3)) (.branch 9 row68_26 (.branch 10 row68_33 row68_18)))) (.branch 17 (.branch 14 (.branch 12 row68_13 (.branch 13 row68_10 row68_0)) (.branch 15 row68_1 (.branch 16 row68_36 row68_20))) (.branch 20 (.branch 18 row68_35 (.branch 19 row68_19 row68_94)) (.branch 21 row68_178 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.var 3) (.var 7)) (.mulL 2 (.var 10))) (.var 16)))) row68_60))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 row68_384 (.branch 25 row68_518 row68_58)) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 18))))) (.branch 28 row68_205 row68_108))) (.branch 32 (.branch 30 row68_123 (.branch 31 row68_258 row68_47)) (.branch 33 row68_95 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 12)) (.var 18))) (.le (.num 0) (.add (.neg (.var 12)) (.var 18))))))))) (.branch 41 (.branch 38 (.branch 36 row68_63 (.branch 37 row68_45 row68_443)) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 2)) (.var 13))))) (.branch 40 row68_385 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 1)) (.var 7)) (.var 10))) (.le (.num 0) (.add (.var 7) (.var 10)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.var 5))) (.le (.num 0) (.add (.sub (.neg (.num 1)) (.var 4)) (.var 5))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 1)) (.var 9)) (.var 14))) (.alt (.le (.num 0) (.add (.sub (.neg (.num 1)) (.var 9)) (.var 14))) (.le (.num 0) (.sub (.add (.var 9) (.var 13)) (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.num 2) (.var 10)) (.var 12))) (.alt (.le (.num 0) (.sub (.add (.neg (.num 6)) (.var 10)) (.var 12))) (.le (.num 0) (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 18))))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 2))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))) (.branch 46 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 18 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 9))) (.var 13)) (.var 18)) (.num 0))) (.leaf (.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 18 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 9))) (.var 13)) (.var 18)) (.neg (.num 1))))))))))
  (.step 34 (.step 27 (.step 42 (.sum 19 18 0xf22d160543c0881e0d8f21a16432088601d0b08a134a4220f83c1d05036092c4100f81c1f011120100c00) (.step 42 (.sum 19 18 0xf22d160543c0881e0d8f21a16432088601d0b08a134a4220f83cb10683a0a06c120f81c1f011120100c00) (.sum 19 18 0xf22d160543c0881e0d8f21a044300e8584509a521107c1e2c8341d0503609164100f81c1f011120100c00))) (.step 27 (.step 42 (.sum 20 19 0x3245a2e0543204404836324342e432024300e42c084248e42204c1e1a4180e4140c4125c4101040e054060e40442402) (.step 42 (.sum 20 19 0x3245a2e0543204404836324342e432024300e42c084248e42204c1e5c41a1a4180e4140c4121040e054060e40442402) (.sum 20 19 0x3245a2e054320440483632434024300e42c084248e42204c1e2e41a1a4180e4140c4122e4101040e054060e40442402))) (.step 42 (.sum 19 19 0x79168b02a1e0440f06c790d0b219044300e8580909a521107c1e1e8301d05072092c4100f81c1f011120100c00) (.step 42 (.sum 19 19 0x79168b02a1e0440f06c790d0b219044300e8580909a521107c1e588343d0603a0a0e4120f81c1f011120100c00) (.sum 19 19 0x79168b02a1e0440f06c790d022180742c0484d290883e0f1641a1e8301d0507209164100f81c1f011120100c00))))) (.step 27 (.sum 17 17 0xcc5a6422040d878644c300e164f08828408c1c1e0d0705048243c100a070701838088c02) (.step 32 (.sum 19 15 0x1ed16b58222104010868f70c026160442804849ed08b9a0e024180982847049a60118c00) (.step 27 (.step 32 (.sum 16 18 0x945a9044e0401836143244302424b4221c1e941cf41a841834121410440e340464023400) (.step 31 (.step 28 (.sum 17 13 0x1145a882204100107c30384618030b1c845241c060a0704828207402) (.step 42 (.step 29 (.sum 17 14 0x2e8b57044041f0c0e8d070bc3006164308ae8384418060a070482820a402) (.step 33 (.sum 14 11 0xc5a2150844210883b60e0c3230724183059402) (.sum 18 17 0x12c5a3e150a84404108283e0c0e044343f0c81c30130b2ec223b0705416130509410090115402))) (.step 38 (.step 29 (.sum 17 14 0x2e8b57044041f0c0e8d070bc3006164308ae8384418060a070482820a402) (.step 42 (.step 43 (.sum 16 17 0x345a2856a054104ca040183e1c340c301c2e14247422941c841a14181c141c12240e) (.step 43 (.step 33 (.sum 15 12 0x28b4215882610422076c0e061a243228391060a0b2402) (.sum 19 17 0x4545a170ac18108041d98838458688b0c00a162cc225c838ab0600a0a0ec12018183101106010b400)) (.sum 17 18 0x108b44056202a20100307c08364219090b02849842206102907188343416120a090381808ac02))) (.step 33 (.sum 14 11 0xc5a415084c211084220ed83830724183059402) (.sum 18 17 0x12c5a58150684c2a11010420a0f83038110d01c30130b2ec223b070941a150584c14090115402)))) (.sum 17 18 0x108b4404c4020060f8106c44342219090b02849842206102907188343416120a090381808ac02)))) (.step 31 (.sum 17 16 0xb22d581104080603e0c1b2d0c0285964220e10490702828341212080701128040c00) (.step 33 (.sum 15 17 0x245a1085c10341f2036286850c8618442248405068e0b1410181c90116012400) (.sum 16 15 0x645a204408426040903e28362434343064222c200c1614123c0434023c00))))) (.step 42 (.sum 15 18 0x162d1854508820d8e190c30185970886100c1c28303050a093410181c30186022c02) (.step 42 (.sum 15 18 0x162d1854508820d8e190c30185970886100c1c6834506060a1412181c30186022c02) (.sum 15 18 0x162d1854508820d86180c2cb844308060e1c1a28303050a091c10181c30186022c02)))))))
  ⟨⟨⟨⟨⟨a9,c⟩,⟨A,⟨a5,b0⟩⟩⟩,⟨⟨b1,⟨b2,L⟩⟩,⟨I,⟨B,E⟩⟩⟩⟩,⟨⟨⟨S,⟨n,x⟩⟩,⟨u,⟨a0,P⟩⟩⟩,⟨⟨f,⟨M,O⟩⟩,⟨b3,⟨a7,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨a8,⟨y,z⟩⟩,⟨p,⟨h,D⟩⟩⟩,⟨⟨Q,⟨r,F⟩⟩,⟨q,⟨J,j⟩⟩⟩⟩,⟨⟨⟨w,⟨K,a1⟩⟩,⟨a6,⟨a2,U⟩⟩⟩,⟨⟨a3,⟨G,W⟩⟩,⟨a4,⟨hneg,hc⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part16

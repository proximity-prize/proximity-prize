import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.SubmissionBinaryLower.E8TierPrices77
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:EdgePlus x z 0 0 cash):wdA x z:=by
 rcases edgeRows pay with ⟨book,r0,r1,r2⟩|⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCda base gate (cash:=cash) r0 r1 r2 book
 ·exact uCdb base gate (cash:=cash) f1057 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCdi base gate (cash:=cash) f1095 r13 r14 r15 r16 r17 r18 r19
 ·exact uCdj base gate (cash:=cash) eE1089 r20 r21 r22 r23 r24
 ·exact uCdk base gate (cash:=cash) r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCdl base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCdm base gate (cash:=cash) r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCdn base gate (cash:=cash) r53 r54 r55 r56 r57 r58
 ·exact uCdo base gate (cash:=cash) r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCdp base gate (cash:=cash) f105 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCdc base gate (cash:=cash) r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCdd base gate (cash:=cash) f183 r88 r89 r90 r91 r92 r93
 ·exact uCde base gate (cash:=cash) r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCdf base gate (cash:=cash) r103 r104 r105 r106 r107 r108
 ·exact uCdg base gate (cash:=cash) eE773 r109 eE773 r110 r111 r112 r113 r114
 ·exact uCdh base gate (cash:=cash) r115 r116 r117 r118 r119 r120
private theorem priceHead77 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32<=yDegree x)
 (r2:6*db+5*(2*dt+du)<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have n1:=mv.core.row.n1
  have p14:=mv.core.row.p14
  have p15:=mv.core.row.p15
  unfold terminalSmall.uhV at n1
  unfold terminalSmall.uhY at p14
  unfold terminalSmall.uhi at p15
  obtain ⟨en,tail⟩:=mv.tail
  simp only [qDegree,uDegree,yDegree] at r0 r1 r2
  refine ⟨Or.inl ?_,?_,?_,?_⟩
  ·by_contra! large
   have impossible:(632259615846743650:ℚ)<=0:=by
    linear_combination 17266989612480*n1+46119496442250*p15+67835654640*mv.core.tight42+2788227917400*fit.den+44819781439940*mv.tn+116574386751900*mv.un+53052664330350*mv.sn+6933167888100*mv.ht+53052664330350*mv.ha+193378202518854*mv.roof.low+46119496442250*mv.roof.lbs+12167696933700*mv.roof.lk+392506352700*r0+1853595910500*en+55671900*tail+4415696467875*r1+16485266813400*r2+939398537462*large
   norm_num at impossible
  ·by_contra! large
   have impossible:(23744169234594:ℚ)<=0:=by
    linear_combination 147841192*n1+520620410*p15+1674424*fit.range+3054795368*mv.tn+2906612672*mv.un+626343670*mv.sn+105723260*mv.ht+626343670*mv.ha+4233391360*mv.roof.low+520620410*mv.roof.lbs+137355172*mv.roof.lk+1590661508*bound+4430812*r0+47278900*en+1420*tail+49846635*r1+186094104*r2+1863895572*large
   norm_num at impossible
  ·intro db0 dt0 du0 ix0
   left
   by_contra! large
   unfold wgu at large
   have u0:=le_max_left (0:ℚ) (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))
   have u1:=le_max_right (0:ℚ) (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))
   have impossible:(14621237016760674636250:ℚ)<=0:=by
    linear_combination 3850292023155138750*p15+99685656455997500*fit.size+3955322979437788250*mv.sn+105030956282649500*mv.ht+3955322979437788250*mv.ha+190165177833048000*mv.floor71+3850292023155138750*mv.roof.lbs+1015821725257951500*mv.roof.lk+32768442750256500*r0+2390390685780000*en+71794284000*tail+368644980940385625*r1+1376274595510773000*r2-11763870947342083500*db0-21596065419280391000*dt0-9922392674659228500*du0-28600984590351188000*ix0+2134807038306*u0+6321546513500*u1+8456353551806*large
   norm_num at impossible
  ·intro j l g jn jt jm ln lnn gn gb bad _w77
   unfold whn at bad
   have low1:=le_max_right (0:ℚ) (-3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)
   exfalso
   have impossible:(27466356123997615:ℚ)<=0:=by
    linear_combination 3268843996500*p14+25061137306500*p15+58458301*gate.crossPlus73+558538187459*fit.range+53769095964990*mv.un+30308880528969*mv.sn+5247743222469*mv.ht+30308880528969*mv.ha+228437032302*mv.floor71+131798118609036*mv.roof.low+25061137306500*mv.roof.lbs+6973533859200*mv.roof.lk+435845866200*r0+5230150394400*r2+17100630658281*jn+64402063770426*jt+4222381002621*jm+18682380485925*ln+93771251585925*lnn+111242772000000*gn+9270231*low1+9270231*bad
   norm_num at impossible
theorem uB9J {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (pay:EdgePlus77 x z db (2*dt+du) cash) (cover:cash<=back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨_,r0,r1,r2⟩|early|⟨tail,edge77⟩
 ·exact priceHead77 gate fit mv bound r0 r1 r2
 ·rcases early with ⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩
  ·exact uCd5 gate fit mv bound cover eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  ·exact uCeC gate fit mv bound cover eE1188 r13 r14 r15 r16 r17 r18 r19
 rcases tail with ⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCd5 gate fit mv bound cover eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover eE1089 r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover eE651 f676 r53 r54 r55 r56 r57 r58 edge77
 ·exact uCeI gate fit mv bound cover eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 edge77
 ·exact uCeJ gate fit mv bound cover eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77 edge77
 ·exact uCd6 gate fit mv bound cover eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87 edge77
 ·exact uCd7 gate fit mv bound cover f348 r88 r89 r90 r91 r92 r93 edge77
 ·exact uCd8 gate fit mv bound cover eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102 edge77
 ·exact uCd9 gate fit mv bound cover eE887 r103 r104 r105 r106 r107 r108 edge77
 ·exact uCeA gate fit mv bound cover eE924 f954 r109 r110 r111 r112 r113 r114 eE773
 ·exact uCeB gate fit mv bound cover eE961 r115 r116 r117 r118 r119 r120 edge77
abbrev MovePlus77:=MovePlus
theorem MovePlus77.forget {x:ℕ->ℚ} {z db dp dt cash:ℚ}
 (p:MovePlus77 x z db dp dt cash):MovePlus x z db dp dt cash:=
 id p
theorem MovePlus77.fit {x:ℕ->ℚ} {z cash:ℚ}
 (base:weY x z) (gate:StableGuard63 x z) (pay:MovePlus77 x z 0 0 0 cash) :
 wdA x z:=by
 rcases pay.forget with p|p|p
 ·exact uBSD base gate p
 ·exact uBSb base gate p
 ·exact uB8z base gate p
theorem MovePlus77.price {x:ℕ->ℚ} {z ee db dt du ix sl back cash:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 (pay:MovePlus77 x z db (2*dt+du) dt cash) (cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with p|p|p
 ·exact uBSH gate fit mv bound p cover
 ·exact uBSc gate fit mv bound p
 ·exact uB9J gate fit mv bound p cover
section
open Polynomial ubl ubY ucB ubQ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem nativeMovePrice77 (route:LongRoute77 A B r\/EdgeRoute77 A B r)
 (cut pole T₀ : K[X]) (tn:T₀ ≠ 0) (cn:cut ≠ 0) (pn:pole ≠ 0)
 (moved : ∀ data:A.TerminalData B r,um0 data cut pole T₀)
 {ee du ix sl back:ℚ}
 (split:(pole.natDegree:ℚ)=2*T₀.natDegree+du) (bound:du<=cut.natDegree)
 (cover:(ujD D cut pole:ℚ)<=back) :
 let x:=terminalCoordinates A B r
 let z:=((uby.denominator (D.gj 2)).natDegree:ℚ)
 StableGuard63 x z->wdA x z->wfa x z ee cut.natDegree T₀.natDegree du ix sl back->
  Price72 (x 1) (x 4) (x 5) (x 6) cut.natDegree T₀.natDegree du ix back:=by
 intro x z gate fit mv
 apply MovePlus77.price gate fit mv bound _ cover
 rw [<- split]
 rcases route with long|edge
 ·exact .inl (long cut pole T₀ tn cn pn moved)
 ·exact .inr (.inr (edge cut pole T₀ tn cn pn moved))
end
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
/-- The arithmetic alternatives still possible on a terminal miss.
The unpriced alternatives retain their original rows for the native producer. -/
inductive NativeResidual77 (x : ℕ → ℚ) (z : ℚ) : Prop where
 | uAE4 (cc:x 11-x 13-x 1+7/2-x 12/2<=0) (j:ℚ)
  (cap74:(0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2)) (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x) (axis:F2Axis76 x j) (step:301*yDegree x<=20971520+236*((x 18-x 19)/2)) (rows:F2ShortSurface76 x z j)
  (sites:Bill77.FourthSites77 x z j):NativeResidual77 x z
 | uACp
  (row:0<=5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(uDegree x)-700403130*(yDegree x)-1517298430*(qDegree x-x 14)-1272229840*(qDegree x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+yDegree x/4))
  (sites:Bill77.RisingSites77 x z):NativeResidual77 x z
 | uAQK
  (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0)))
  (row:0<=10009*(x 4+x 5)+564*x 5+(-9998)*x 6+3283*(x 10/2)+4991*uDegree x+(-2092)*yDegree x+(-1724)*(qDegree x-x 14)+(-3277)*qDegree x+101*((x 18-x 19)/2+yDegree x/4))
  (sites:Bill77.TaxSites77 x z):NativeResidual77 x z
 | hPayYes73
  (row:0<=300*(x 4+x 5)-375*(x 6)+160*(x 10/2)+123*(uDegree x)-58*(yDegree x)-13*(qDegree x-x 14)-154*(qDegree x)-7*(x 9))
  (sites:Bill77.MiddleSites77 x z):NativeResidual77 x z
 | uAQG
  (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))
  (row:0<=2177315864*(x 10/2)+640701636*uDegree x-545243405*yDegree x-768307114*(qDegree x-x 14)-961052454*qDegree x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+yDegree x/4)+814183704*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))
  (sites:Bill77.SquareSites77 x z):NativeResidual77 x z
 | uAQF (cap74:8*65351<=8*yDegree x+(x 18-x 19)/2/\x 10+6<=2*x 1)
  (row:0<=307*(x 10/2)+78*uDegree x-255*yDegree x-143*(qDegree x-x 14)-60*qDegree x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+yDegree x/4)+4*x 20)
  (sites:Bill77.FlatSites77 x z):NativeResidual77 x z
 | u3lo63 (j8:ℚ)
  (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0))\/(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)))) (fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8<=yDegree x) (cover:yDegree x<=28672\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728)
  (row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8))
  (sites:Bill77.ThirdSites77 x z j8):NativeResidual77 x z
 | e8lo63
  (cap74:yDegree x<=59920/\((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))
  (row0:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4))
  (row1:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22)
  (row2:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25)
  (row3:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25)
  (row4:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
  (sites:E8Alt77 x z):NativeResidual77 x z
private theorem uCB0 {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
 (hz:z<=x 8)
 (short39:1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (tight42:1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (cc:x 11-x 13-x 1+7/2-x 12/2<=0)
 (direct:directObjective x z < (298401063142/1000000)) (lead:leadingObjective x z < (300917457693/1000000)) (even:uhL x z < (292852799391/1000000))
 (extra65:StableGuard63 x z)
 (e8gate:uqt x z)
 (log:NativeBill77 x z):NativeResidual77 x z:=by
 simp only [directObjective,leadingObjective,uhL] at direct lead even
 have degree:=row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold uqt at e8gate
 have q23:1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<296926288313:=
  lt_of_lt_of_le e8gate.2.1 (by norm_num)
 have qtop:¬(x 20+x 5<=51000)\/¬(7296*(x 20+x 5)+320*x 1<=450000000)\/¬(0<=-88207966-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<318185022631:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qnew:¬(x 20+x 5<=51000)\/¬(7296*(x 20+x 5)+600*x 1<=450000000)\/¬(0<=-88207966-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201552*x 6+257821*x 20+181824*x 22+332584*x 24+106288*x 25<319076874621:=by
  have g:=e8gate.2.2.1.2
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qsharp:¬(x 20+x 5<=80000)\/¬(0<=801731674-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290470351386:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  apply not_lt_of_ge hh.2.2
  refine lt_of_lt_of_le (g hh.1 ?_) (by norm_num)
  refine le_trans hh.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qsharp76:¬(x 20+x 5<=80000)\/¬(2702*x 20+600*x 1<=270000000)\/
  ¬(0<=801731674-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/
  1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291428676827:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 push Not at qtop qnew qsharp qsharp76
 cases log with
  | sm0 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(133568782354270:ℚ)<=0:=by
    linear_combination 5329840910*n0+425242135*n1+906946591*n3+484803116*p9+1043723284*p10+652618400*p11+1305236800*p13+250791928*p14+204642484*p15-1305236800*p16+676392356*odd+652618400*s+157095448*hz+4139000000*direct+1305236800*cc+2796936*r0
   norm_num at impossible
  | sm1 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(150820305459:ℚ)<=0:=by
    linear_combination 83978250*n0+4879629*n1+7219665*n3+20943792*p9+13385302*p10+11540804*p11+23081608*p13+2075772*p14+13385302*p15-23081608*p16+56410*p17+5886039*odd+3948480*s+81000000*direct+23081608*cc+101532*r0
   norm_num at impossible
  | sp r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(47100500413:ℚ)<=0:=by
    linear_combination 10165596*n0+1271632*n1+532552*n3+802193*p9+643036*p10+778412*p11+1556824*p13+87814*p14+643036*p15-1556824*p16+382347*p17+500801*odd+852508*s+8000000*direct+1556824*cc+67688*r0
   norm_num at impossible
  | uAE6 cut74 r1 r2 r3 =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1 r2 r3
   rcases cut74 with a0|a0|a0
   ·have impossible:(5902581972:ℚ)<=0:=by
     linear_combination 76152164*n0+6542712*n1+8983557*p9+8434212*p10+2811404*p14+8434212*p15+8731359*p17+1188588*s+3657896*hz+96*extra65.crossFour68+3108551*r2+5622808*a0
    norm_num at impossible
   ·have impossible:(29964307102:ℚ)<=0:=by
     linear_combination 10571004*n0+180132*n1+64054*n3+1719700*p9+2101180*p10+138720*p11+277440*p13+1685020*p15-277440*p16+1069360*p17+277440*cc+14*extra65.cross13+119950*r1+1324365*r2+208080*r3+479800*a0
    norm_num at impossible
   ·have impossible:(393056838:ℚ)<=0:=by
     linear_combination 28724796*n0+1923588*n1+3771636*n3+6293235*p9+7829690*p10+1842280*p11+3684560*p13+5066270*p15-3684560*p16+1611995*p17+75540*hz+3684560*cc+36*extra65.cross13+3454275*r2+2763420*a0
    norm_num at impossible
  | uAE5 more r0 r1 r2 =>
   simp only [qDegree,uDegree,yDegree] at more r0 r1 r2
   rcases more with more|more|more
   ·have impossible:(13969008270335031:ℚ)<=0:=by
     linear_combination 9574415299288*n0+946818619059*n1+2626835935750*p8+1010321513750*p9+202064302750*p10+3637157449500*p11+2020643027500*p13+202064302750*p15-2020643027500*p16+2328142743*extra65.short63+8011529*extra65.crossFour73+167672*extra65.crossPlus73+2020643027500*cc+707225059625*r1+404128605500*r2+404128605500*more
    norm_num at impossible
   ·have impossible:(1568539743100:ℚ)<=0:=by
     linear_combination 486682000*n0+35730562*n3+116098100*p9+118870500*p10+41205950*p14+118870500*p15+50320600*p17+11089600*s+87854*short39+600000000*even+32490025*r0+47548200*more
    norm_num at impossible
   ·have impossible:(307150020750:ℚ)<=0:=by
     linear_combination 722790696*n0+47098348*n1+66114890*n3+132926750*p8+145011000*p9+120842500*p10+217516500*p11+169179500*p13+72505500*p15-169179500*p16+120066*extra65.short41b+750*extra65.crossFour68+169179500*cc+6042125*r0+24168500*r2+48337000*more
    norm_num at impossible
  | uAE4 j cap short76 ht low j48 axis step pay site =>
   rcases pay with ⟨r0,r1⟩
   simp only [F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1
   rcases cap with cap|cap|cap <;> rcases axis with axis|axis <;> rcases step with step|step
   ·exact .uAE4 cc j (.inl cap) short76 ht low j48 (.inl axis) step ⟨r0,r1⟩ site
   ·have impossible:(105677673308181392560507:ℚ)<=0:=by
     linear_combination 138738303373094068448*n0+2751968186628607377*n1+33829376128000286216*p8+24301749690025985424*p9+11866494194338990544*p10+41217400033914197616*p11+14776047811827822800*p13+11866494194338990544*p15-14776047811827822800*p16+7780599766536194*short39+125598491997485*extra65.crossFour73+14776047811827822800*cc+181255329425055067*short76+10018257406715600744*r0+80361222096*r1+1371585781428408296*cap+9239866939172725*step
    norm_num at impossible
   ·exact .uAE4 cc j (.inl cap) short76 ht low j48 (.inr axis) step ⟨r0,r1⟩ site
   ·have impossible:(9681062089239552002864306484652:ℚ)<=0:=by
     linear_combination 22861385513459510676577915368*n0+5515822143634427746025392516*p8+3913252759114453835116871624*p9+1959757849316429787483551744*p10+6728132885526929896670090416*p11+2424621483785004301289395800*p13+1959757849316429787483551744*p15-2424621483785004301289395800*p16+3031145347495512901710000000*lead+11578840002788515606434*extra65.crossFour68+7143912512985719209086*extra65.crossPlus73+2424621483785004301289395800*cc+29229766583893619154913667*short76+1216861850094673564271746944*r0+32301072453198192896*r1+316431153750853713823905096*cap+1518668084333172765728475*step
    norm_num at impossible
   ·have impossible:(1103911451079:ℚ)<=0:=by
     linear_combination 220683060*n0+5672938*n3+54457840*p9+54807700*p10+17142030*p14+54807700*p15+22272940*p17+14051785*odd+1399440*s+31722*extra65.short41b+278*extra65.cross13+21923080*cap
    norm_num at impossible
   ·have impossible:(2724595563450:ℚ)<=0:=by
     linear_combination 451278084*n0+11126310*n3+128147500*p9+128147500*p10+38444250*p14+128147500*p15+51259000*p17+46648*tight42+20978*extra65.short41b+650*extra65.cross13+32036875*ht+51259000*cap
    norm_num at impossible
   ·have impossible:(94916789738411244:ℚ)<=0:=by
     linear_combination 19975553595822*n0+1024105531704*n3+5369901512500*p9+5369901512500*p10+1610970453750*p14+5369901512500*p15+2147960605000*p17+1146140470*tight42+19696494000000*even+9228814000000*lead+1342475378125*ht+2147960605000*cap
    norm_num at impossible
   ·have impossible:(17938289623943612:ℚ)<=0:=by
     linear_combination 4574133692552*n0+224313497204*n3+1143219792500*p9+1143219792500*p10+342965937750*p14+1143219792500*p15+457287917000*p17+3408016000000*lead+181846838*extra65.highPeak72+2812168*extra65.cross15+285804948125*ht+457287917000*cap
    norm_num at impossible
   ·exact .uAE4 cc j (.inr cap) short76 ht low j48 (.inl axis) step ⟨r0,r1⟩ site
   ·have impossible:(152417506938113931524950417:ℚ)<=0:=by
     linear_combination 221857297358496629990400*n0+50682195266905257040000*p8+42595910049184066337600*p9+22321061060934230398400*p10+60306837045016654336000*p11+19249283556222794592000*p13+22321059605896715499200*p15-19249283556222794592000*p16+1256441873307952335441*odd+204779848333843200*extra65.crossFour73+80422531200*extra65.crossPlus73+19249283556222794592000*cc+350141957324888913464*short76+17610341471107000195200*r0+204821656313600*r1+1455037514899200*cap+17359743847439400285*step
    norm_num at impossible
   ·exact .uAE4 cc j (.inr cap) short76 ht low j48 (.inr axis) step ⟨r0,r1⟩ site
   ·have impossible:(552482503642140682024:ℚ)<=0:=by
     linear_combination 804141218331578880*n0+64338024960*n1+79045985442307840*p8+154392596811392000*p9+115789984541546240*p10+79045985442307840*p11+115789982539232000*p15+34885360933605120*p17+742242800640*extra65.crossFour73+1269120088546424*short76+4554080717169381*ht+63830254615918080*r0+742392320*r1+2002314240*cap+62921905000545*step
    norm_num at impossible
  | uAE3 wide cut74 r1 r2 r3 =>
   exact (closeFSW77 degree extra65 wide cut74 r1 r2 r3).elim
  | f3log73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(248561500:ℚ)<=0:=by
    linear_combination 56500*cc+1273*extra65.short41b+1658788*n0+31894*n1+397500*p10+28250*p11+56500*p13+207500*p14+361500*p15-56500*p16+50125*p17+311375*p9+10*r0
   norm_num at impossible
  | f3flat73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(10998897786:ℚ)<=0:=by
    linear_combination 9216984*n0+153384*n1+90636*n3+2031000*p9+1885571*p10+284791*p11+7149*p12+569582*p13+970731*p14+2240741*p15-583880*p16+209741*p17+7149*odd+6972*short39+583880*cc+6*r0
   norm_num at impossible
  | f3zero73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(23088786500:ℚ)<=0:=by
    linear_combination 1401800*n0+240900*n1+11609*n3+116000*p8+288000*p9+296500*p10+116000*p11+266125*p14+296500*p15+8500*p17+893*short39+10*r0
   norm_num at impossible
  | uACq r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(339122016:ℚ)<=0:=by
    linear_combination 346944*n0+34944*n1+3120*n3+86286*p9+90848*p10+5452*p11+10904*p13+53157*p14+90848*p15-10904*p16+4562*p17+240*short39+10904*cc+6*r0
   norm_num at impossible
  | uACp r0 site =>
   exact .uACp r0 site
  | uAQI r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(496893500:ℚ)<=0:=by
    linear_combination 626800*n0+37900*n1+5889*n3+80500*p8+91000*p9+102000*p10+80500*p11+116000*p14+102000*p15+11000*p17+453*short39+10*r0
   norm_num at impossible
  | uAQJ r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(64779644021217477258:ℚ)<=0:=by
    linear_combination 42773479166848254*n0+22186640857272075*n1+859472841537819*n3+11769808051119894*p9+10619668644606124*p10+758317064352872*p11+1516634128705744*p13+5803386362865612*p14+10619668644606124*p15-1516634128705744*p16+1460244810429166*p17+1933712397624000*hz+38564948247000000*direct+1516634128705744*cc+2796936*r0
   norm_num at impossible
  | uAQK cut74 r1 site =>
   exact .uAQK cut74 r1 site
  | hPayNon73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(3598470442720277897571:ℚ)<=0:=by
    linear_combination 219414519261905248*hz+2307299489025938361*n0+423636473364733092*p8+584679036123003920*p9+600991267234679864*p10+511754139209945600*p11+176235331690425016*p13+483127892047889268*p14+365264516861098672*p15-176235331690425016*p16+6077080403118104*s+141001952487*extra65.cross3+1353995500193*extra65.cross15+890416460788*extra65.crossFour73+176235331690425016*cc+319846337006216*r0
   norm_num at impossible
  | hPayNo73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(243186000:ℚ)<=0:=by
    linear_combination 23200*n0+7600*n1+156*n3+2000*p8+4000*p9+4000*p10+2000*p11+3875*p14+4000*p15+12*short39+10*r0
   norm_num at impossible
  | hPayYes73 r0 site =>
   exact .hPayYes73 r0 site
  | z5PayYes73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   rcases r0 with r0|r0
   ·have impossible:(6762887498055151:ℚ)<=0:=by
     linear_combination 78563718990*hz+1480996510528*n0+499334050147*n1+120525577046*p8+354050752238*p9+258269093670*p10+120525577046*p11+241051154092*p14+275487033248*p15+211869*extra65.crossFour73+641502*extra65.crossPlus73+17217939578*r0
    norm_num at impossible
   ·have impossible:(8060500:ℚ)<=0:=by
     linear_combination 56220*n0+21110*n1+2500*p8+11000*p9+8000*p10+3500*p11+2000*p13+6500*p14+11000*p15-2000*p16+13*extra65.highPeak72+15*extra65.short63+2000*cc+1000*r0
    norm_num at impossible
  | uAQG cut74 r1 site =>
   exact .uAQG cut74 r1 site
  | uAQF cut74 r1 site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1
   rcases cut74 with ⟨a0,a2|a2⟩
   ·exact .uAQF ⟨a0,a2⟩ r1 site
   ·have impossible:(1:ℚ)<=0:=by
     linear_combination p8+p11+a2
    norm_num at impossible
  | u3lo63 j8 cut74 r2 r3 r4 r5 site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r2 r3 r4 r5
   rcases cut74 with ⟨a0,a1,a75⟩ | a0 <;> rcases r4 with g0|g0|g0|g0
   ·exact .u3lo63 j8 (.inl ⟨a0,a1,a75⟩) r2 r3 (.inl g0) r5 site
   ·exact .u3lo63 j8 (.inl ⟨a0,a1,a75⟩) r2 r3 (.inr (.inl g0)) r5 site
   ·exact .u3lo63 j8 (.inl ⟨a0,a1,a75⟩) r2 r3 (.inr (.inr g0)) r5 site
   ·have impossible:(65926406:ℚ)<=0:=by
     linear_combination 63696*n0+14250*p8+11250*p9+11250*p10+19500*p11+10500*p13+6750*p14+11250*p15-10500*p16+72*extra65.short63+10500*cc+39947*r3+12*r5+9089*g0
    norm_num at impossible
   ·have impossible:(19438285942000:ℚ)<=0:=by
     linear_combination 1201572888*n1+773632600*n3+5354958000*p9+6719510000*p10+1465324000*p11+2930648000*p13+433959750*p14+6719510000*p15-2930648000*p16+1364552000*p17+22299728*tight42+7917004*extra65.short41b+2930648000*cc+4956000*a0+15225916125*g0
    norm_num at impossible
   ·exact .u3lo63 j8 (.inr a0) r2 r3 (.inr (.inl g0)) r5 site
   ·exact .u3lo63 j8 (.inr a0) r2 r3 (.inr (.inr g0)) r5 site
   ·have impossible:(65926406:ℚ)<=0:=by
     linear_combination 63696*n0+14250*p8+11250*p9+11250*p10+19500*p11+10500*p13+6750*p14+11250*p15-10500*p16+72*extra65.short63+10500*cc+39947*r3+12*r5+9089*g0
    norm_num at impossible
  | u3hi63 r0 h75 r1 =>
   simp only [qDegree,uDegree,yDegree] at r0 h75 r1
   have impossible:(15846400:ℚ)<=0:=by
    linear_combination 486336*n0+16728*p8+97852*p9+129336*p10+16728*p11+37250*p14+129336*p15+31484*p17+544*extra65.highPeak72+12927*h75+136*r1
   norm_num at impossible
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1 r2 r3 r4 r5
   rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|rest⟩
   ·have impossible:(4499891234500:ℚ)<=0:=by
     linear_combination 1401545052*n0+251798526*n1+140263354*n3+44884500*p9+89769000*p10+89769000*p11+179538000*p13+44884500*p14+89769000*p15-179538000*p16+134653500*p17+134653500*odd+179538000*cc+705611*extra65.short63+1000*extra65.crossPlus73+89769000*a0
    norm_num at impossible
   ·have impossible:(3182087514000:ℚ)<=0:=by
     linear_combination 14033833800*n0+839065900*n1+313333300*n3+1273458375*p9+1474242000*p10+87402750*p11+174805500*p13+237557500*p14+1474242000*p15-174805500*p16+857631625*p17+174805500*cc+2815996*extra65.wr72+8000*e8gate.1+90866500*r1+5060839500*a0+293382000*a1
    norm_num at impossible
   ·have impossible:(15312873237675302:ℚ)<=0:=by
     linear_combination 5908988562712*n0+18618060596*n3+1540561836075*p9+192989420760*p10+401167018582*p11+802334037164*p13+1251748410936*p15-802334037164*p16+192765852093*p17+72147464118*odd+802334037164*cc+2359744*extra65.cross3+2713368*extra65.cross22+32164903460*r1+1219136370142*a0+352919663392*a1
    norm_num at impossible
   ·have pending:NativeResidual77 x z:=.e8lo63 ⟨a0,rest⟩ r1 r2 r3 r4 r5 r6 r7 marked site
    have m0:min (x 22) ((x 8-z)/4)<=(x 8-z)/4:=min_le_right _ _
    have m1:min (x 22) ((x 8-z)/4)<=x 22:=min_le_left _ _
    obtain ⟨⟨a1,a2,p189,jOR,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩:=rest
    obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=shared
    simp only [e8JointBudget,e8GlobalPrice,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 price
    rcases qtop with g0|g0|g0|g0
    ·rcases qsharp with qs|qs|qs
     ·have impossible:(6410069394762314407:ℚ)<=0:=by
       linear_combination 601840517812500*cc+6524493706*q23+12776164128428940*n0+338390250175989*n3+1354141165078125*p9+1203681035625000*p10+300920258906250*p11+601840517812500*p13+200613505937500*p14+1203681035625000*p15-601840517812500*p16+651993894296875*p17+200613505937500*r1+1394193245*extra65.crossEven73+1710761334*extra65.crossPlus73+1170572464780872*qs
      norm_num at impossible
     ·have impossible:(113224369681363311596:ℚ)<=0:=by
       linear_combination 8669266072904706*hz+156887958040328494*n0+61529898081076816*n3+22341720111801727*p8+29282486074870661*p9+7079737029690689*p10+34758744079593170*p11+24834047935582886*p13+5031546004822337*p15-24834047935582886*p16+590238539373392*odd+130718552874*e8gate.1+24834047935582886*cc+2699216642418296*m0+857983675276*jOR+19457814736249344*mn+1024095512434176*cm+245356216520688*jf+6656620830822144*ld+1024095512434176*pr1+31103648683989406*g0+4793674669424*qs
      norm_num at impossible
     ·have impossible:(296851652649136:ℚ)<=0:=by
       linear_combination 5672736293868*n0+612119110365*p9+550053961380*p10+159259942800*p11+318519885600*p13+38912260928*p14+527322657960*p15-318519885600*p16+299019461895*p17+318519885600*cc+57740189220*r1+115594326540*mn+84143655036*cm+46689920424*cmj+185961100296*jy+2317623598*jf+52372509840*ld+19114867800*bd+6586934760*pr1+9557433900*pr2+616805911764*g0+4490388*qs
      norm_num at impossible
    ·rcases qsharp with qs|qs|qs
     ·have impossible:(831720620250:ℚ)<=0:=by
       linear_combination 831330800*n0+30533018*n3+131083575*p8+79464475*p9+30200875*p10+193251950*p11+124336750*p13+19651600*p14+30200875*p15-124336750*p16+3667850*odd+14671400*s+20506*short39+600*e8gate.1+124336750*cc+12315900*r1+88014600*qs
      norm_num at impossible
     ·have impossible:(3640932431687913408:ℚ)<=0:=by
       linear_combination 146174541021248*hz+11952247036085888*n0+3738224001413632*n3+1783091372463072*p8+1841212018547872*p9+594363790821024*p10+2773697690498112*p11+1981212636070080*p13+418256000948128*p15-1981212636070080*p16+31757142436096*odd+10054189824*e8gate.1+1981212636070080*cc+1673024003792512*mn+88053894936448*cmj+588950641542144*jy+15878571218048*jf+572350317086912*ld+88053894936448*pr1+280606678219*g0+211860534720*qs
      norm_num at impossible
     ·exact pending
    ·exact pending
    ·rcases qsharp with g1|g1|g1
     ·have impossible:(683038615428144:ℚ)<=0:=by
       linear_combination 397941284916*n0+2192676304*n3+43324735455*p9+37187965752*p10+9296991438*p11+18593982876*p13+6197994292*p14+37187965752*p15-18593982876*p16+20143481449*p17+1488273984*hz+18593982876*cc+41500*extra65.crossEven73+257492*e8gate.1+6197994292*r1+37771758972*g1
      norm_num at impossible
     ·exact pending
     ·rcases qnew with gnew|gnew|gnew|gnew
      ·have impossible:(4473887433673989151670896852:ℚ)<=0:=by
        linear_combination 13572472843693959023307222*n0+238123885654678623261086*n3+2081899105302532486926750*p8+1054804054416960675991250*p9+653746072408251264520250*p10+3237329167942498798835500*p11+2310860125279932623817500*p13+79594324089794429284500*p14+653746072408251264520250*p15-2310860125279932623817500*p16+2049228051731713558*extra65.nqFour76+2408246967186771497*e8gate.1+2310860125279932623817500*cc+45914597472546618538000*r2+328892840875445037165000*r3+668529733606307940000*r5+1174751369582213255000*a3+64653745600753156848000*m0+20551095232280088000*jOR+6036593569071657107*g0+1338037244968769797940927*gnew
       norm_num at impossible
      ·exact pending
      ·exact pending
      ·rcases qsharp76 with gs|gs|gs|gs
       ·have impossible:(91747069942671240038:ℚ)<=0:=by
         linear_combination 633057404699682*hz+100155129573032620*n0+16465939766577661*p8+9461464521104587*p9+3073339703006871*p10+24128176073260966*p11+15324472613366610*p13+1370754427780872*p14+3073339703006871*p15-15324472613366610*p16+3293610989984512*s+9443038964*q23+15324472613366610*cc+1406182735907560*r1+480420074855864*m0+152708224684*jOR+66672590020*g1+12101785808731168*gs
        norm_num at impossible
       ·exact pending
       ·exact pending
       ·exact pending
  | d8 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   unfold terminalSmall.FirstPlaneUpper terminalSmall.uAoe terminalSmall.uAof at firstPlane
   rcases firstPlane with plane|plane
   ·have impossible:(19556783886820:ℚ)<=0:=by
     linear_combination 968607510*cc+6640*extra65.crossPlus73+2036528*extra65.highPeak72+12129499840*n0+318364400*n1+153212625*odd+1527419535*p10+484303755*p12+82900440*p14+1527419535*p15-968607510*p16+264975030*p17+1858510665*p9+1937215020*plane+596066160*r0+165800880*s
    norm_num at impossible
   ·have impossible:(19556783886820:ℚ)<=0:=by
     linear_combination 968607510*cc+6640*extra65.crossPlus73+2036528*extra65.highPeak72+12129499840*n0+318364400*n1+153212625*odd+2496027045*p10+82900440*p14+1527419535*p15-968607510*p16+264975030*p17+1858510665*p9+1937215020*plane+596066160*r0+165800880*s
    norm_num at impossible
private theorem uCB1 {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
 (hz:z<=x 8)
 (short39:1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (tight42:1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (c:terminalSmall.umR x) (p:terminalSmall.utU x)
 (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
 (direct:directObjective x z < (298401063142/1000000)) (lead:leadingObjective x z < (300917457693/1000000)) (even:uhL x z < (292852799391/1000000))
 (extra65:StableGuard63 x z)
 (e8gate:uqt x z)
 (log:NativeBill77 x z):NativeResidual77 x z:=by
 simp only [directObjective,leadingObjective,uhL] at direct lead even
 have degree:=row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold terminalSmall.umR at c;unfold terminalSmall.utU at p
 unfold uqt at e8gate
 have q23:1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<296926288313:=
  lt_of_lt_of_le e8gate.2.1 (by norm_num)
 have qtop:¬(x 20+x 5<=51000)\/¬(7296*(x 20+x 5)+320*x 1<=450000000)\/¬(0<=-88207966-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<318185022631:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qnew:¬(x 20+x 5<=51000)\/¬(7296*(x 20+x 5)+600*x 1<=450000000)\/¬(0<=-88207966-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201552*x 6+257821*x 20+181824*x 22+332584*x 24+106288*x 25<319076874621:=by
  have g:=e8gate.2.2.1.2
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qsharp:¬(x 20+x 5<=80000)\/¬(0<=801731674-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290470351386:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  apply not_lt_of_ge hh.2.2
  refine lt_of_lt_of_le (g hh.1 ?_) (by norm_num)
  refine le_trans hh.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 have qsharp76:¬(x 20+x 5<=80000)\/¬(2702*x 20+600*x 1<=270000000)\/
  ¬(0<=801731674-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/
  1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291428676827:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  apply not_lt_of_ge hh.2.2.2
  refine lt_of_lt_of_le (g hh.1 hh.2.1 ?_) (by norm_num)
  refine le_trans hh.2.2.1 ?_
  repeat' first | exact le_rfl | apply add_le_add | apply sub_le_sub | norm_num
 push Not at qtop qnew qsharp qsharp76
 cases log with
  | sm0 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(63890264900478:ℚ)<=0:=by
    linear_combination 1404309746*n0+39215697*n1+23526441*n3+932312*p8+56523236*p9+279693600*p10+40555572*p12-164086912*p13-81111144*p16+12586212*p17+61066436*odd+50344848*s+28087720*hz+1021000000*direct+81111144*c+122599028*bb+932312*r0
   norm_num at impossible
  | sm1 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(50273435153:ℚ)<=0:=by
    linear_combination 27992750*n0+1626543*n1+2406555*n3+172986*p8+5019251*p9+2480951*p10+3922148*p11+1903725*p12-116576*p13+691924*p14+2480951*p15-3807450*p16+1316160*s+27000000*direct+3807450*c+1962013*bb+33844*r0
   norm_num at impossible
  | sp r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(47100500413:ℚ)<=0:=by
    linear_combination 10165596*n0+1271632*n1+532552*n3+588615*p8+301392*p9+1347352*p11+419846*p12-161910*p13+87814*p14-839692*p16+240112*p17+852508*s+8000000*direct+839692*c+500801*bb+67688*r0
   norm_num at impossible
  | uAE6 cut74 r1 r2 r3 =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1 r2 r3
   rcases cut74 with a0|a0|a0
   ·have impossible:(82633917250:ℚ)<=0:=by
     linear_combination 120013850*n0+13463425*n1+3961553*n3+12691500*p9+33844000*p11+8461000*p12+25383000*p13-25383000*p16+4230500*p17+10376*short39+125000000*direct+21152500*c+4230500*p+2115250*r1+6345750*r2+8461000*a0
    norm_num at impossible
   ·have impossible:(29967078822:ℚ)<=0:=by
     linear_combination 10571004*n0+180132*n1+64054*n3+2115660*p9+635860*p10+4416160*p11+1208080*p12+3208080*p13+219700*p15-3208080*p16+2812120*c+395960*p+14*extra65.cross13+515910*r1+1324365*r2+208080*r3+479800*a0
    norm_num at impossible
   ·have impossible:(257006818500:ℚ)<=0:=by
     linear_combination 802173600*n0+44383300*n1+124726433*n3+39623500*p8+178305750*p9+79247000*p10+237741000*p11+49529375*p12+99058750*p13-198117500*p16+30211*short39+1000000000*even+148588125*c+49529375*p+49529375*bb+99058750*r2+79247000*a0
    norm_num at impossible
  | uAE5 more r0 r1 r2 =>
   simp only [qDegree,uDegree,yDegree] at more r0 r1 r2
   rcases more with more|more|more
   ·have impossible:(143649088275:ℚ)<=0:=by
     linear_combination 231854700*n0+21644100*n1+1748021*n3+748075*p8+18701875*p9+25434550*p10-1496150*p13+7480750*p14+25434550*p15+24686475*p17+69307*short39+200*extra65.crossPlus73+748075*bb+2992300*r2+14961500*more
    norm_num at impossible
   ·have impossible:(1554694822018:ℚ)<=0:=by
     linear_combination 2798880*hz+276484140*n0+4051006*n3+71901580*p9+69102700*p10+20730810*p14+69102700*p15+27641080*p17+3774*extra65.short41b+386*extra65.cross13+17275675*r0+27641080*more
    norm_num at impossible
   ·have impossible:(22716631313:ℚ)<=0:=by
     linear_combination 960528*hz+53888880*n0+3448592*n1+4835170*n3+4064967*p8+11348777*p9+3613304*p10+7226608*p11-903326*p13-7226608*p16+2258315*p17+66*extra65.crossFour68+3613304*c+3613304*p+4064967*bb+1806652*r2+3613304*more
    norm_num at impossible
  | uAE4 j cap short76 ht low j48 axis step pay site =>
   rcases pay with ⟨r0,r1⟩
   simp only [F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1
   rcases cap with cap|cap|cap <;> rcases axis with axis|axis <;> rcases step with step|step
   ·have impossible:(399625374423981029268200:ℚ)<=0:=by
     linear_combination 872253005880807614976*n0+225283906453620715888*p9+248924604845312934032*p11+35906215550747811016*p12+206257871913640674512*p13-219778906675489571520*p16+510995584337568*extra65.crossFour68+310992032431872*extra65.crossPlus73+145795668888492596776*c+73983237786996974744*p+6760517380924448504*bb+57874483783248047169*ht+3344004005662039610*j48+57905277948199659648*r0+993015587872*r1+6494097555125227872*cap+731616642989081655*step
    norm_num at impossible
   ·have impossible:(887969729225546972353077096:ℚ)<=0:=by
     linear_combination 1291382748440075029248000*n0+352238159109010990185600*p9+235810811472853674617600*p11+208593405460454976921600*p13-263028217485252372313600*p16+28805520295682185532800*p17+8730225089395200*s+1191978688175654400*extra65.crossFour73+400589798400*extra65.crossPlus73+131514108742626186156800*c+131514108742626186156800*p+27217406012398697696000*bb+2038099814213877100536*short76+111610178460811273846509*ht+102505945334908126348800*r0+1192222148006400*r1+101047273015200512265*step
    norm_num at impossible
   ·have impossible:(1839819511836:ℚ)<=0:=by
     linear_combination 37980240*hz+1422559500*n0+98606052*n1+13583700*n3+246293106*p9+167482504*p11+132633660*p13-202331348*p16+107927390*p17+1692*extra65.crossPlus73+101165674*c+101165674*p+34848844*bb+26136633*ht+1170297*j48+28087128*r0+85821780*cap
    norm_num at impossible
   ·have impossible:(134624686401265149193540552:ℚ)<=0:=by
     linear_combination 118044151782251696230672*n0+5509910021158581893296*n1+16795407399885975459000*p9+37266292600039028048000*p11+8789156826098569898000*p12+28477135773940458150000*p13-28477135773940458150000*p16+3082046316213163777000*p17+33162504335178781344*extra65.short63+28496076796317424*extra65.cross13+74986141966583440*extra65.crossPlus73+23027724713068798973000*c+5449411060871659177000*p+2181459389048186992625*ht+102932873808000*r1+7639586588281822562000*cap+36200242853015601375*axis
    norm_num at impossible
   ·have impossible:(97160804650530475:ℚ)<=0:=by
     linear_combination 27857081006700*n0+1284193629575*n3+6962197382500*p9+6962197382500*p10+2088659214750*p14+6962197382500*p15+2784878953000*p17+24833575000000*lead+2008705342*extra65.wr72+12146025*extra65.nqFour76+1740549345625*ht+2784878953000*cap
    norm_num at impossible
   ·have impossible:(2724595563450:ℚ)<=0:=by
     linear_combination 451278084*n0+11126310*n3+128147500*p9+128147500*p10+38444250*p14+128147500*p15+51259000*p17+46648*tight42+20978*extra65.short41b+650*extra65.cross13+32036875*ht+51259000*cap
    norm_num at impossible
   ·have impossible:(2724595563450:ℚ)<=0:=by
     linear_combination 451278084*n0+11126310*n3+128147500*p9+128147500*p10+38444250*p14+128147500*p15+51259000*p17+46648*tight42+20978*extra65.short41b+650*extra65.cross13+32036875*ht+51259000*cap
    norm_num at impossible
   ·have impossible:(4132534032571978921:ℚ)<=0:=by
     linear_combination 1120625917291169*n0+69247854639045*n3+280063712500000*p9+280063712500000*p10+84019113750000*p14+280063712500000*p15+112025485000000*p17+672291354000000*lead+299163101000000*direct+596902335*extra65.cross22+70015928125000*ht+112025485000000*cap
    norm_num at impossible
   ·have impossible:(63131776343333516701155619032:ℚ)<=0:=by
     linear_combination 775647801903992622151456800*n0+211758377010034983166400736*p9+141750076292624245336809424*p11+125381483521882994454444000*p13-158118669063365496219174848*p16+17401918983848710898502080*p17+434026294778459967408*extra65.crossFour68+107152609659566259888*extra65.crossEven73+176171267094860648160*extra65.crossPlus73+79059334531682748109587424*c+79059334531682748109587424*p+16368592770741250882365424*bb+55801863790428341036325213*ht+3236778186683039709176202*j48+61946789335483995350736768*r0+699123454572053280*r1+729817485304816379314035*step
    norm_num at impossible
   ·have impossible:(152426302031227087191298504:ℚ)<=0:=by
     linear_combination 221857297358496629990400*n0+21808269932571065152000*p8+42595910049184066337600*p9+31945702839045627694400*p10+21808269932571065152000*p11+31945701384008112795200*p15+9624641778111397296000*p17+204779848333843200*extra65.crossFour73+80422531200*extra65.crossPlus73+350141957324888913464*short76+1256441873307952335441*ht+17610341471107000195200*r0+204821656313600*r1+1455037514899200*cap+17359743847439400285*step
    norm_num at impossible
   ·have impossible:(101872139864368749441495650509:ℚ)<=0:=by
     linear_combination 313481338581457457254980576*n0+62932494907488508720651200*p8+64527819563451687006240160*p9+85212740231081361687820240*p11+8680758856730758874639200*p13-35879731790454947059698880*p16+1570738913540165938204205*odd+289350863185639978272*extra65.crossFour73+92662915422528*extra65.crossEven73+290044507385952*extra65.crossPlus73+17939865895227473529849440*c+17939865895227473529849440*p+13599486466862094092529840*bb+1308217759139952294848170*j48+24883175689725260844689280*r0+289410153211968800*r1+294915478966558027685475*step
    norm_num at impossible
   ·have impossible:(90052351548352897722271448:ℚ)<=0:=by
     linear_combination 172678894519483580620800*n0+14553234376874250252800*p8+33374927689372889579200*p9+26523491592976482961600*p10+14553234376874250252800*p11+25699569039746586558400*p15+8025929543037658550400*p17+8751345146544000*extra65.cross3+152486908776892800*extra65.crossFour68+255220797810940086568*short76+721722940765726823667*ht+12577254370455403824000*r0+176810384953600*r1+823922553229896403200*cap+12935083335964905495*step
    norm_num at impossible
  | uAE3 wide cut74 r1 r2 r3 =>
   exact (closeFSW77 degree extra65 wide cut74 r1 r2 r3).elim
  | f3log73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(248561500:ℚ)<=0:=by
    linear_combination 1658788*n0+31894*n1+150375*p8+311375*p9+190625*p10+228750*p11+207500*p14+154625*p15-156750*p16+1273*extra65.short41b+78375*c+78375*p+78375*bb+10*r0
   norm_num at impossible
  | f3flat73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(3666299262:ℚ)<=0:=by
    linear_combination 3072328*n0+51128*n1+30212*n3+219273*p8+674617*p9+221773*p10+374585*p11-14298*p13+323577*p14+340163*p15-329688*p16+2324*short39+162461*c+167227*p+169610*bb+2*r0
   norm_num at impossible
  | f3zero73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(23088786500:ℚ)<=0:=by
    linear_combination 1401800*n0+240900*n1+11609*n3+124500*p8+288000*p9+288000*p10+150000*p11+8500*p12+17000*p13+266125*p14+288000*p15-17000*p16+893*short39+17000*c+10*r0
   norm_num at impossible
  | uACq r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(113040672:ℚ)<=0:=by
    linear_combination 115648*n0+11648*n1+1040*n3+28762*p9+26648*p10+7900*p11+2281*p12+4562*p13+17719*p14+26648*p15-6676*p16+80*short39+5619*c+1057*p+1057*bb+2*r0
   norm_num at impossible
  | uACp r0 site =>
   exact .uACp r0 site
  | uAQI r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(496893500:ℚ)<=0:=by
    linear_combination 626800*n0+37900*n1+5889*n3+91500*p8+91000*p9+91000*p10+124500*p11+11000*p12+22000*p13+116000*p14+91000*p15-22000*p16+453*short39+22000*c+10*r0
   norm_num at impossible
  | uAQJ r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(12883915580311942760:ℚ)<=0:=by
    linear_combination 14425247746995766*n0+7441654430110771*n1+411859628825635*n3+3915390229543564*p9+3034344838633460*p10+2274951193058616*p11+758317064352872*p12+1516634128705744*p13+1972054999806256*p14+3034344838633460*p15-1516634128705744*p16+18796439425526*odd+75185757702104*s+655488117803792*hz+13016271583000000*direct+1516634128705744*c+932312*r0
   norm_num at impossible
  | uAQK cut74 r1 site =>
   exact .uAQK cut74 r1 site
  | hPayNon73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(184812146156025138599:ℚ)<=0:=by
    linear_combination 9436846174902952*hz+102908166143932456*n0+29399338748998171*p9+27253110943892846*p10+7122565862009256*p11+7122565862009256*p13+21467813973646372*p14+16712285561762682*p15-7122565862009256*p16+3872358849676719*p17+3493346810834861*odd+13678694072*extra65.cross15+48568706124*extra65.crossFour68+43501410868*extra65.cross22+3561282931004628*c+3561282931004628*p+14302341088372*r0
   norm_num at impossible
  | hPayNo73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(243186000:ℚ)<=0:=by
    linear_combination 23200*n0+7600*n1+156*n3+2000*p8+4000*p9+4000*p10+2000*p11+3875*p14+4000*p15+12*short39+10*r0
   norm_num at impossible
  | hPayYes73 r0 site =>
   exact .hPayYes73 r0 site
  | z5PayYes73 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   rcases r0 with r0|r0
   ·have impossible:(76414000:ℚ)<=0:=by
     linear_combination 17188*n0+5794*n1+126*n3+3900*p9+2300*p10+1400*p11+1400*p13+2800*p14+2500*p15-1400*p16+700*odd+9*extra65.short63+700*c+700*p+200*r0
    norm_num at impossible
   ·have impossible:(8060500:ℚ)<=0:=by
     linear_combination 56220*n0+21110*n1+2500*p8+11000*p9+6000*p10+3500*p11+6500*p14+9000*p15-2000*p16+13*extra65.highPeak72+15*extra65.short63+1000*c+1000*p+1000*bb+1000*r0
    norm_num at impossible
  | uAQG cut74 r1 site =>
   exact .uAQG cut74 r1 site
  | uAQF cut74 r1 site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1
   rcases cut74 with ⟨a0,a2|a2⟩
   ·exact .uAQF ⟨a0,a2⟩ r1 site
   ·have impossible:(1:ℚ)<=0:=by
     linear_combination p8+p11+a2
    norm_num at impossible
  | u3lo63 j8 cut74 r2 r3 r4 r5 site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r2 r3 r4 r5
   rcases cut74 with ⟨a0,a1,a75⟩ | a0 <;> rcases r4 with g0|g0|g0|g0
   ·have impossible:(20782134:ℚ)<=0:=by
     linear_combination 42464*n0+3250*p8+9750*p9+13000*p11+875*p12+6250*p13-11500*p16+48*extra65.short63+6625*c+4875*p+2625*bb+56928*r3+8*r5+15928*g0
    norm_num at impossible
   ·have impossible:(3717350896473000:ℚ)<=0:=by
     linear_combination 447274987860000*n0+91567132861500*p9+75700750497000*p10+32089442009000*p11+21730334526000*p13+75700750497000*p15-42448549492000*p16+27232446647500*p17+267406521696*extra65.wr72+242648695440*extra65.highPeak72+7920000*extra65.cross22+21224274746000*c+21224274746000*p+10359107483000*bb+5581325413875*r2+75296127000*r5+130055904000*a1+198895579476375*g0
    norm_num at impossible
   ·exact .u3lo63 j8 (.inl ⟨a0,a1,a75⟩) r2 r3 (.inr (.inr g0)) r5 site
   ·have impossible:(56983531:ℚ)<=0:=by
     linear_combination 63696*n0+375*p8+10875*p9+15750*p10-750*p13+7500*p14+15750*p15+4875*p17+72*extra65.short63+375*bb+39322*r3+12*r5+9214*g0
    norm_num at impossible
   ·have impossible:(31173201:ℚ)<=0:=by
     linear_combination 63696*n0+4875*p8+14625*p9+16000*p11+6750*p13-15500*p16+875*p17+72*extra65.short63+7750*c+7750*p+4375*bb+85392*r3+12*r5+23892*g0
    norm_num at impossible
   ·have impossible:(113071320:ℚ)<=0:=by
     linear_combination 382176*n0+97500*p9+83000*p11+60000*p13-106000*p16+8500*p17+20424*odd+432*extra65.short63+53000*c+53000*p+23000*bb+5337*r2+72*r5+182205*g0
    norm_num at impossible
   ·exact .u3lo63 j8 (.inr a0) r2 r3 (.inr (.inr g0)) r5 site
   ·have impossible:(43336006064814375:ℚ)<=0:=by
     linear_combination 7788766294720*n0+425741075136*n1+3251401638875*p9+1389966534125*p10+1735367731500*p11+989568323250*p13+1389966534125*p15-2481167139750*p16+619732035000*p17+5974621456*tight42+10698268128*extra65.short41b+1240583569875*c+1240583569875*p+745799408250*bb+1574787500*r5+1184872000*a0+2241237570000*g0
    norm_num at impossible
  | u3hi63 r0 h75 r1 =>
   simp only [qDegree,uDegree,yDegree] at r0 h75 r1
   have impossible:(15846400:ℚ)<=0:=by
    linear_combination 486336*n0+16728*p8+97852*p9+129336*p10+16728*p11+37250*p14+129336*p15+31484*p17+544*extra65.highPeak72+12927*h75+136*r1
   norm_num at impossible
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked site =>
   simp only [qDegree,uDegree,yDegree] at cut74 r1 r2 r3 r4 r5
   rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|rest⟩
   ·have impossible:(31198217007:ℚ)<=0:=by
     linear_combination 9916104*n0+1908516*n1+779322*n3+518183*p9+2235398*p11+812872*p12+1219308*p13+304827*p14-1625744*p16+508045*p17+711263*odd+416574*hz+1625744*c+203218*bb+12*extra65.cross15+609654*a0
    norm_num at impossible
   ·have impossible:(4497865453738096:ℚ)<=0:=by
     linear_combination 1591194019452*n0+49237589392*n1+105442039018*n3+129139925319*p8+167824433311*p9+71744402955*p10+430466417730*p11+100442164137*p12+200884328274*p13+28697761182*p14+71744402955*p15-200884328274*p16+38684507992*hz+200884328274*c+119256*e8gate.1+1182130*q23+990072760779*a0+57395522364*a1
    norm_num at impossible
   ·have impossible:(12167530574240:ℚ)<=0:=by
     linear_combination 27312118364*n0+24606522*n1+1374704280*p8+5653704375*p9-2749408560*p13+2100242650*p14+4811464980*p15+1372561945*p17+67803120*s+1374704280*bb+595579*extra65.short41b+22910*extra65.crossFour68+152744920*r1+6570173895*a0+1603821660*a1
    norm_num at impossible
   ·have pending:NativeResidual77 x z:=.e8lo63 ⟨a0,rest⟩ r1 r2 r3 r4 r5 r6 r7 marked site
    have m0:min (x 22) ((x 8-z)/4)<=(x 8-z)/4:=min_le_right _ _
    have m1:min (x 22) ((x 8-z)/4)<=x 22:=min_le_left _ _
    obtain ⟨⟨a1,a2,p189,jOR,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩:=rest
    obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=shared
    simp only [e8JointBudget,e8GlobalPrice,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 price
    rcases qtop with g0|g0|g0|g0
    ·rcases qsharp with qs|qs|qs
     ·have impossible:(82173022043810264152:ℚ)<=0:=by
       linear_combination 30219386132035427*n0+42011104701994*n1+239194664444987*n3+702810310000000*p8+3370579797000000*p9+6784919678000000*p11+1702925337500000*p12+3855716019000000*p13-4902652042000000*p16+750506791*extra65.crossEven73+21689635083*e8gate.1+4154251358500000*c+748400683500000*p+523468011500000*bb+459543456000000*r1+131238536000000*m0+41716000000*jOR+3181674259960353*qs
      norm_num at impossible
     ·have impossible:(679346218088179869576:ℚ)<=0:=by
       linear_combination 52015596437428236*hz+941327748241970964*n0+369179388486460896*n3+180773352811306322*p9+12289146149210112*p10+208552464477559020*p11+61946723973322825*p12+134050320670810362*p13-159161160337662028*p16+8619867598322708*odd+784311317244*e8gate.1+141527304142153839*c+17633856195508189*p+12555419833425833*bb+16195299854509776*m0+5147902051656*jOR+116746888417496064*mn+6144573074605056*cm+1472137299124128*jf+39939724984932864*ld+6144573074605056*pr1+186621892103936436*g0+28762048016544*qs
      norm_num at impossible
     ·have impossible:(1870132952070368:ℚ)<=0:=by
       linear_combination 10985298854792*n0+287611443056*p8+1224285776238*p9+44019349480*p10+2624622387720*p11+685862359239*p12+1449549240334*p13-1852747930516*p16+1612236324497*c+240511606019*p+201599345091*bb+111814334680*r1+223849330760*mn+162944855784*cm+90415401456*cmj+419410020400*jy+3870441556*jf+101419780960*ld+37016093200*bd+12755651440*pr1+18508046600*pr2+1194449543416*g0+8695672*qs
      norm_num at impossible
    ·rcases qsharp with ge|ge|ge
     ·have impossible:(42986784807428890411:ℚ)<=0:=by
       linear_combination 19427241069449775*n0+142686945560176*n3+2023235433984375*p9+899215748437500*p10+449607874218750*p11+299738582812500*p14+899215748437500*p15-899215748437500*p16+974150394140625*p17+152211010000000*direct+1159963642*extra65.nqFour76+13075277323*e8gate.1+449607874218750*c+449607874218750*p+449607874218750*bb+299738582812500*r1+1918025505788193*ge
      norm_num at impossible
     ·have impossible:(219831508172321459126368:ℚ)<=0:=by
       linear_combination 37659062209490781088*hz+551313572148706608192*n0+219449302950339759488*n3+14455281412730142432*p8+104815043078610991792*p9+6869520282947567616*p10+116578919917831563360*p11+32218438477179657528*p12+60477621622436867184*p13-79332778433406659616*p16+451984903970432*e8gate.1+71884827693882987336*c+7447950739523672280*p+9427578405484896216*bb+9053024472829104768*m0+2877630156652608*jOR+65260442688001892352*mn+3434760141473783808*cm+822911283894760704*jf+22325940919579594752*ld+3434760141473783808*pr1+15551824341994703*g0+18726407473108992*ge
      norm_num at impossible
     ·exact pending
    ·exact pending
    ·rcases qsharp with g1|g1|g1
     ·have impossible:(3357997617366152:ℚ)<=0:=by
       linear_combination 2097953694904*n0+49749836924*n3+204414204475*p9+108894636420*p10+353150154134*p11+119263336234*p12+229246963332*p13+40938066708*p14+108894636420*p15-238526672468*p16+31113862233*p17+18559418272*s+82024000000*direct+238526672468*c+4639854568*bb+1474696*e8gate.1+31658357572*r1+216324630936*g1
      norm_num at impossible
     ·exact pending
     ·rcases qnew with gnew|gnew|gnew|gnew
      ·have impossible:(663860989119224433002:ℚ)<=0:=by
        linear_combination 37934685392958680964*n0+33456643669478121*n3+439881845103750000*p8+2731115796870625000*p9+1574660093353125000*p10+9031461138675000000*p11+2955684490771875000*p12+5360420624055000000*p13+774542783737500000*p14+1574660093353125000*p15-5911368981543750000*p16+4133071985288*extra65.cross3+3927853311173*extra65.crossFour68+5911368981543750000*c+275474178744375000*bb+152960021442500000*r2+964524975975000000*r3+9742676525000000*a3+17536817745000*g0+3784220822634*g1+3487214601295667400*gnew
       norm_num at impossible
      ·exact pending
      ·exact pending
      ·rcases qsharp76 with gs|gs|gs|gs
       ·have impossible:(6772822000787377052752622:ℚ)<=0:=by
         linear_combination 2235261426232744830843*n0+104675319165460428873*n3+53273836116170141250*p8+107124193261862126250*p9+187038026334179539500*p10-106547672232340282500*p13+123903953904131519500*p14+187038026334179539500*p15+131520271312062863250*p17+333852868432125*extra65.cross18+53273836116170141250*bb+47785066562059536000*r3+35123353074710268000*r6+15912571318009944000*r7+12136267432147716000*m1+3857681955546000*jOR+3562906986664332000*price.2+1061627298001158*g0+295459839436005*g1+242167983762644419500*gs
        norm_num at impossible
       ·exact pending
       ·exact pending
       ·exact pending
  | d8 r0 =>
   simp only [qDegree,uDegree,yDegree] at r0
   have impossible:(19556783886820:ℚ)<=0:=by
    linear_combination 815394885*bb+484303755*c+6640*extra65.crossPlus73+2036528*extra65.highPeak72+12129499840*n0+318364400*n1+177878505*p+1018449900*p10+153212625*p12-968607510*p13+82900440*p14+1018449900*p15-662182260*p16+264975030*p17+1705298040*p9+596066160*r0+165800880*s
   norm_num at impossible
theorem uCBz {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
 (hz:z<=x 8)
 (short39:1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (tight42:1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (extra65:StableGuard63 x z)
 (e8gate:uqt x z)
 (log:NativeBill77 x z) :
 terminalPrices x z\/(¬terminalPrices x z/\NativeResidual77 x z):=by
 by_cases fail:terminalPrices x z
 ·exact .inl fail
 refine .inr ⟨fail,?_⟩
 unfold terminalPrices at fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases uAAX row with cc | ⟨c,p,bb⟩
 ·exact uCB0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact uCB1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
open Polynomial in
private theorem familyGate77 (b:P6NewSharp77.Inputs):b.counts.D<=b.counts.t:=by
 let a:=uiU.cf b.f.F 1 4
 have ne:a≠0:=by
  unfold a uiU.cf
  rw [<- b.f.quartic,coeff_natDegree]
  refine leadingCoeff_ne_zero.mpr (fun z => ?_)
  have:=b.f.quartic
  rw [z,natDegree_zero] at this
  contradiction
 have h:b.hE.natDegree<=a.natDegree:=natDegree_le_of_dvd (b.gate.all 4) ne
 have w:a.natDegree+4*1048575+1048574<=b.f.WF:=
  (ubi.ug4 _ _ _).mp b.f.fw.le 1 4 a.natDegree
   (by change a.coeff _≠0;rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
 dsimp only [P6NewSharp77.Inputs.counts]
 omega
/-- The gate degree is bounded by the actual weight, in addition to
the uniform upper bound needed for the tier split. -/
theorem Bill77.EighthUnpaid.ofFamily (b:P6NewSharp77.Inputs) (unpaid : ¬ b.Paid)
 (hi:b.f.WF<=5669630) (n3:(udj.three b.f).card<=95320)
 (plane:(b.f.WF:ℤ)-5242874+2*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=529398)
 (ec:(ucu.exceptionalCount b.f:ℤ)+3*(ucg.count b.f.k 3:ℤ)<=285962)
 (tight42:1000*((b.f.WF:ℤ)-5242874)+1317*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=
  322017000+1145*(ucg.count b.f.k 3:ℤ))
 (ht:(b.d.natDegree:ℤ)<=(b.f.WF:ℤ)-5242874)
 {x:Scalar77.Point} (eq:b.counts=P6NewSharp77.scalarCounts x)
 (one:((une.ones b.f).card:ℤ)=x.x22) (tail:((une.uo7 b.f).card:ℤ)=x.x24)
 (thin:0<=x.x20/\x.x20<=286500)
 (gate:0<=x.degreeGate/\x.degreeGate<=427000):Bill77.EighthUnpaid x:=by
  have g:=familyGate77 b
  rw [eq] at g
  exact ⟨E8TierPrices77.e8Prices77 b unpaid hi n3 plane ec tight42 ht eq one tail,
   E8TierPrices77.e8Extra77 b unpaid hi n3 plane ec tight42 ht eq one tail,thin,gate,g⟩
/-- The guarded seven-tier certificate applies uniformly to both degree
splits and to each of the three eighth subcases. -/
theorem Bill77.EighthUnpaid.close {x:Scalar77.Point}
 (h:Bill77.EighthUnpaid x) (rows:Scalar77.E8Base x):False:=
 Scalar77.e8lo63 x rows h.prices h.thin h.gate
/-- The non-joint alternatives are ruled out using only the first
eighth row, in both splits of the native degree calculation. -/
theorem nativeJoint77 {x:ℕ->ℚ} {z:ℚ}
 (row:DegreeRows x) (hz:z<=x 8)
 (extra65:StableGuard63 x z) (e8gate:uqt x z)
 (cut74:E8Alt77 x z)
 (r1:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)):E8Integral77 x z:=by
 have split:=uAAX row
 unfold E8Alt77 at cut74
 simp only [qDegree,uDegree,yDegree] at cut74 r1
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold uqt at e8gate
 have q23:1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<296926288313:=
  lt_of_lt_of_le e8gate.2.1 (by norm_num)
 rcases split with cc | ⟨c,p,bb⟩
 ·
  rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|rest⟩
  ·have impossible:(4499891234500:ℚ)<=0:=by
    linear_combination 1401545052*n0+251798526*n1+140263354*n3+44884500*p9+89769000*p10+89769000*p11+179538000*p13+44884500*p14+89769000*p15-179538000*p16+134653500*p17+134653500*odd+179538000*cc+705611*extra65.short63+1000*extra65.crossPlus73+89769000*a0
   norm_num at impossible
  ·have impossible:(3182087514000:ℚ)<=0:=by
    linear_combination 14033833800*n0+839065900*n1+313333300*n3+1273458375*p9+1474242000*p10+87402750*p11+174805500*p13+237557500*p14+1474242000*p15-174805500*p16+857631625*p17+174805500*cc+2815996*extra65.wr72+8000*e8gate.1+90866500*r1+5060839500*a0+293382000*a1
   norm_num at impossible
  ·have impossible:(15312873237675302:ℚ)<=0:=by
    linear_combination 5908988562712*n0+18618060596*n3+1540561836075*p9+192989420760*p10+401167018582*p11+802334037164*p13+1251748410936*p15-802334037164*p16+192765852093*p17+72147464118*odd+802334037164*cc+2359744*extra65.cross3+2713368*extra65.cross22+32164903460*r1+1219136370142*a0+352919663392*a1
   norm_num at impossible
  ·exact rest.1.2.2.2.2.2.2.2.2
 ·
  unfold terminalSmall.umR at c
  rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|rest⟩
  ·have impossible:(31198217007:ℚ)<=0:=by
    linear_combination 9916104*n0+1908516*n1+779322*n3+518183*p9+2235398*p11+812872*p12+1219308*p13+304827*p14-1625744*p16+508045*p17+711263*odd+416574*hz+1625744*c+203218*bb+12*extra65.cross15+609654*a0
   norm_num at impossible
  ·have impossible:(4497865453738096:ℚ)<=0:=by
    linear_combination 1591194019452*n0+49237589392*n1+105442039018*n3+129139925319*p8+167824433311*p9+71744402955*p10+430466417730*p11+100442164137*p12+200884328274*p13+28697761182*p14+71744402955*p15-200884328274*p16+38684507992*hz+200884328274*c+119256*e8gate.1+1182130*q23+990072760779*a0+57395522364*a1
   norm_num at impossible
  ·have impossible:(12167530574240:ℚ)<=0:=by
    linear_combination 27312118364*n0+24606522*n1+1374704280*p8+5653704375*p9-2749408560*p13+2100242650*p14+4811464980*p15+1372561945*p17+67803120*s+1374704280*bb+595579*extra65.short41b+22910*extra65.crossFour68+152744920*r1+6570173895*a0+1603821660*a1
   norm_num at impossible
  ·exact rest.1.2.2.2.2.2.2.2.2
namespace Bill77
open Scalar77
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000
theorem Coordinates.closeEighth77 {x:Point} {q:ℕ->ℚ} {z:ℚ}
 (c:Coordinates x q z) (bare:weY q z) (u:Unpaid x)
 (tail:x.x24<=x.x20) (thin:x.x20<=x.x7) (spots:x.x25<=x.degreeGate)
 (roots:2*(x.x6+x.x7+x.x22+x.x25)<=x.z+x.x8)
 (atPoint:E8At77 q z x.cr x.mk x.pu x.ou x.j8)
 (cap74:yDegree q<=59920/\((0<=31262*(q 10/2)+16234*uDegree q-15905*yDegree q-23567*(qDegree q-q 14)-6077*qDegree q+67175*(q 4+q 5)-4356*q 5-62481*q 6+2735*q 8-2735*z+6077*0+7118*(((q 18-q 19)/2)+yDegree q/4)+2*((q 18-q 19)/2)+11640*yDegree q+8791*q 20+3687*q 22+6722*q 24+1201*q 25+1636*q 9/\0<=31262*(q 10/2)+16234*uDegree q-15905*yDegree q-23567*(qDegree q-q 14)-6077*qDegree q+67175*(q 4+q 5)-4356*q 5-62481*q 6+2735*q 8-2735*z+6077*0+7118*(((q 18-q 19)/2)+yDegree q/4)+2*((q 18-q 19)/2)+11640*((2097152+33*yDegree q+8*((q 18-q 19)/2))/96)+8791*q 20+3687*q 22+6722*q 24+1201*q 25+1636*q 9/\0<=(1000009)*(q 4+q 5)+(-387640)*(q 5)+(-360789)*(q 6)+(370936)*(q 10/2)+(121473)*(uDegree q)+(-43360)*(yDegree q)+(-312004)*(qDegree q-q 14)+(-101)*(qDegree q)+(44984)*(q 8-z)+(103)*(0)+(121310)*((q 18-q 19)/2+yDegree q/4)+(396578)*(q 20)+(316209)*(q 22)+(13869)*(q 25)+(10455)*(q 9)/\0<=(10009)*(q 4+q 5)+(-6585)*(q 5)+(-9998)*(q 6)+(5827)*(q 10/2)+(2478)*(uDegree q)+(4881)*(yDegree q)+(-4177)*(qDegree q-q 14)+(-801)*(qDegree q)+(67)*(q 8-z)+(803)*(0)+(1265)*((q 18-q 19)/2+yDegree q/4)+(3146)*(min (q 22) ((q 8-z)/4))/\0<=(10009)*(q 4+q 5)+(2)*(q 5)+(9640)*(q 6)+(1879)*(q 10/2)+(1883)*(uDegree q)+(-2499)*(yDegree q)+(-1875)*(qDegree q-q 14)+(-623)*(qDegree q)+(625)*(0)+(938)*((q 18-q 19)/2+yDegree q/4)+(3750)*(q 20)+(10000)*(q 24)+(3750)*(q 25)/\0<=(100009)*(q 4+q 5)+(-367)*(q 5)+(-93929)*(q 6)+(49647)*(q 10/2)+(24851)*(uDegree q)+(-7194)*(yDegree q)+(-38486)*(qDegree q-q 14)+(-8028)*(qDegree q)+(6822)*(q 8-z)+(8030)*(0)+(12798)*((q 18-q 19)/2+yDegree q/4)+(23780)*(q 20)+(175)*(q 24)+(7546)*(q 25)+(1734)*(q 9)/\e8Joint q z/\e8GlobalPrice q z/\e8SharedPrice q z)/\(0<=14*(q 10/2)+6*uDegree q-11*yDegree q-13*(qDegree q-q 14)+30*(q 4+q 5)-8*q 5-17*q 6+4*q 8-4*z+6*(((q 18-q 19)/2)+yDegree q/4)+18*yDegree q+11*q 20+4*q 22+9*q 25/\0<=14*(q 10/2)+6*uDegree q-11*yDegree q-13*(qDegree q-q 14)+30*(q 4+q 5)-8*q 5-17*q 6+4*q 8-4*z+6*(((q 18-q 19)/2)+yDegree q/4)+18*((2097152+33*yDegree q+8*((q 18-q 19)/2))/96)+11*q 20+4*q 22+9*q 25)))
 (row0:0<=29*(q 10/2)+15*uDegree q-4*yDegree q-19*(qDegree q-q 14)-7*qDegree q+48*(q 4+q 5)+2*q 5-53*q 6+4*(q 8-z)+5*(((q 18-q 19)/2)+yDegree q/4))
 (row1:0<=10*(q 10/2)+3*uDegree q-1*yDegree q-8*(qDegree q-q 14)+26*(q 4+q 5)-10*q 5-10*q 6+1*(q 8-z)+3*(((q 18-q 19)/2)+yDegree q/4)+10*q 20+8*q 22)
 (row2:0<=17*(q 10/2)+10*uDegree q-3*yDegree q-12*(qDegree q-q 14)-4*qDegree q+31*(q 4+q 5)-34*q 6+1*(q 8-z)+3*(((q 18-q 19)/2)+yDegree q/4)+2*q 22+6*q 24+1*q 25)
 (row3:0<=9*(q 10/2)+4*uDegree q-2*yDegree q-8*(qDegree q-q 14)+17*(q 4+q 5)-1*q 5-2*q 6+5*(q 8-z)+3*(((q 18-q 19)/2)+yDegree q/4)+9*q 20+2*q 22+1*q 25)
 (row4:0<=431*(q 10/2)+200*uDegree q-52*yDegree q-309*(qDegree q-q 14)-71*qDegree q+911*(q 4+q 5)-103*q 5-764*q 6+6*(q 8-z)+94*(((q 18-q 19)/2)+yDegree q/4)+155*q 20+103*q 22+28*q 24+34*q 25) (nn24:0<=q 24) (nn25:0<=q 25) (marked:q 22<=q 5):False:=by
 have g:=c.degreeRows77 bare.row bare.hz
 obtain ⟨_,⟨a1,_,p189,p191,p192,p193,_,price,_⟩,a3,a4⟩:=cap74
 obtain ⟨mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=atPoint
 simp only [e8JointBudget,e8GlobalPrice,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 price
 simp only [qDegree,uDegree,yDegree] at a1 p189 p191 p192 p193 a3 a4 row0 row2 row4
 have left:=min_le_left (q 22) ((q 8-z)/4)
 have right:=min_le_right (q 22) ((q 8-z)/4)
 have h_a0:(-1)*x.x20<=0:=by
  have h:=u.eighth.thin.1
  clear * - h
  omega
 have h_a1:(-1)*x.degreeGate<=0:=by
  have h:=u.eighth.gate.1
  clear * - h
  omega
 have h_a2:(-1)*x.x4<=0:=g.r0
 have h_a3:(-1)*x.x5<=0:=g.r1
 have h_a4:(-1)*x.x6<=0:=g.r2
 have h_a5:(-1)*x.x1+(x.x8)<=0:=g.r17
 have h_a6:(-1)*x.x1+(x.x9)<=-2:=g.r3
 have h_a7:(-2)*x.x1+(x.x10+(x.x12))<=-5:=g.r4
 have h_a8:x.x13+((-1)*x.x15+((-2)*x.x16))<=0:=g.r5
 have h_a9:(-1)*x.x18+(x.x19)<=0:=g.r6
 have h_a10:(-1)*x.x8+((-1)*x.x9+(x.x15+(2*x.x17)))<=-1:=g.r18
 have h_a11:(-1)*x.x11+(2*x.x14+(2*x.x15+(2*x.x16+(x.x17+((-1)*x.x18)))))<=0:=g.r7
 have h_a12:(-9)*x.x1+(x.x8+(4*x.x10+(4*x.x14+(x.x15+((-2)*x.x18)))))<=-24:=g.r19
 have h_a13:(-1)*x.x15+(2*x.x18)<=-1:=g.r8
 have h_a14:(-1)*x.x24<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c24]
  linear_combination nn24
 have h_a15:(-1)*x.x20+(x.x24)<=0:=by
  have h:=tail
  clear * - h
  omega
 have h_a16:(-1)*x.x7+(x.x20)<=0:=by
  have h:=thin
  clear * - h
  omega
 have h_a17:(-1)*x.x22<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c22]
  linear_combination price.1
 have h_a18:(-1)*x.x5+(x.x22)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c5,c.c22]
  linear_combination marked
 have h_a19:2*x.x6+((-1)*x.z+(2*x.x7+(2*x.x22+((-1)*x.x8+(2*x.x25)))))<=0:=by
  have h:=roots
  clear * - h
  omega
 have h_a20:(-1)*x.mk<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  linear_combination mn
 have h_a21:(-17)*x.x1+((-7)*x.x8+(8*x.x11+((-4)*x.x12+((-16)*x.x16+(16*x.x17)))))<=-52:=g.r10
 have h_a22:(-39)*x.x1+(2*x.x8+(8*x.x10+(14*x.x11+((-14)*x.x13+(4*x.x14+(7*x.x17+(7*x.x18)))))))<=-108:=g.r11
 have h_a23:(-1)*x.x1+(x.z)<=0:=g.r54
 have h_a24:1000*x.x1+(1317*x.x4+(1317*x.x5+((-1145)*x.x6)))<=323000000:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c1,c.c4,c.c5,c.c6]
  linear_combination bare.tight42
 have h_a25:(-192)*x.x4+((-200)*x.x5+(212*x.x6+(16*x.z+((-16)*x.x8+((-58)*x.x10+((-76)*x.x14+((-49)*x.x15+((-60)*x.x17+(42*x.x18+((-4)*x.x19))))))))))<=-54525952:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 4*row0
 have h_a26:(-124)*x.x4+((-124)*x.x5+(136*x.x6+(4*x.z+((-8)*x.x22+((-24)*x.x24+((-4)*x.x8+((-34)*x.x10+((-48)*x.x14+((-31)*x.x15+((-40)*x.x17+(26*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-33554432:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c22,c.c24,c.c25,c.den]
  linear_combination 4*row2
 have h_a27:(-1822)*x.x4+((-1616)*x.x5+(1528*x.x6+(12*x.z+((-310)*x.x20+((-206)*x.x22+((-56)*x.x24+((-12)*x.x8+((-431)*x.x10+((-618)*x.x14+((-343)*x.x15+((-400)*x.x17+(286*x.x18+((-68)*x.x25)))))))))))))<=-398458880:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c20,c.c22,c.c24,c.c25,c.den]
  linear_combination 2*row4
 have h_a28:(-134350)*x.x4+((-125638)*x.x5+(124962*x.x6+(5470*x.z+((-17582)*x.x20+((-7374)*x.x22+((-13444)*x.x24+((-5470)*x.x8+((-3272)*x.x9+((-31262)*x.x10+((-47134)*x.x14+((-27497)*x.x15+((-32468)*x.x17+(22524*x.x18+(2*x.x19+((-2402)*x.x25)))))))))))))))<=-31083986944:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c22,c.c24,c.c25,c.den]
  linear_combination 2*a1
 have h_a29:(-2000018)*x.x4+((-1224738)*x.x5+(721578*x.x6+(89968*x.z+((-793156)*x.x20+((-632418)*x.x22+((-89968)*x.x8+((-20910)*x.x9+((-370936)*x.x10+((-624008)*x.x14+((-216881)*x.x15+((-242946)*x.x17+(190795*x.x18+(21*x.x19+((-27738)*x.x25))))))))))))))<=-327265812480:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c22,c.c25,c.den]
  linear_combination 2*p189
 have h_a30:(-20018)*x.x4+((-20022)*x.x5+((-19280)*x.x6+((-7500)*x.x20+((-20000)*x.x24+((-1879)*x.x10+((-3750)*x.x14+(763*x.x15+((-3766)*x.x17+(1560*x.x18+((-6852)*x.x19+((-7500)*x.x25)))))))))))<=-2619342848:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c24,c.c25]
  linear_combination 2*p192
 have h_a31:(-200018)*x.x4+((-199284)*x.x5+(187858*x.x6+(13644*x.z+((-47560)*x.x20+((-350)*x.x24+((-13644)*x.x8+((-3468)*x.x9+((-49647)*x.x10+((-76972)*x.x14+((-41713)*x.x15+((-49702)*x.x17+(33716*x.x18+(8*x.x19+((-15092)*x.x25))))))))))))))<=-48773464064:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c24,c.c25,c.den]
  linear_combination 2*p193
 have h_a32:(-6096)*x.x4+((-4944)*x.x5+(5856*x.x6+(48*x.z+((-1056)*x.x20+((-1152)*x.x22+((-384)*x.x24+((-48)*x.x8+((-1464)*x.x10+((-2016)*x.x14+((-339)*x.x15+((-1344)*x.x17+(932*x.x18+((-1598)*x.x19)))))))))))))<=-1319108608:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c22,c.c24,c.den]
  linear_combination 48*price.2
 have h_a33:(-1)*x.x20+(x.cr)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c20]
  linear_combination cm
 have h_a34:(-1)*x.j8+(x.cr)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  linear_combination cmj
 have h_a35:(-1)*x.x15+(2*x.x19+(x.j8))<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c19]
  linear_combination jy
 have h_a36:(-33)*x.x15+((-4)*x.x18+(70*x.x19+(96*x.j8)))<=2097152:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c18,c.c19]
  linear_combination jf
 have h_a37:x.z+((-1)*x.x8+(2*x.pu+(4*x.mk)))<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c8,c.den]
  linear_combination ld
 have h_a38:(-6)*x.x4+((-4)*x.x5+(8*x.x6+((-2)*x.x10+((-2)*x.x14+(x.x18+((-1)*x.x19+(4*x.pu+(6*x.ou+(2*x.mk)))))))))<=-1048576:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c18,c.c19]
  linear_combination 2*bd
 have h_a39:(-1)*x.x22+(x.mk)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c22]
  linear_combination mc
 have h_a40:(-1)*x.x24+(x.pu)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c24]
  linear_combination pc
 have h_a41:(-1)*x.x25+(x.ou)<=0:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c25]
  linear_combination oc
 have h_a42:(-508)*x.x4+((-420)*x.x5+(568*x.x6+(32*x.z+((-32)*x.x8+((-8)*x.x9+((-126)*x.x10+((-180)*x.x14+((-57)*x.x15+((-128)*x.x17+(90*x.x18+((-104)*x.x19+((-92)*x.j8+((-52)*x.pu+((-4)*x.cr+((-28)*x.mk)))))))))))))))<=-121634816:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 4*pr1
 have h_a43:(-254)*x.x4+((-218)*x.x5+(264*x.x6+(10*x.z+((-10)*x.x8+((-2)*x.x9+((-61)*x.x10+((-88)*x.x14+((-17)*x.x15+((-62)*x.x17+(42*x.x18+((-70)*x.x19+((-44)*x.j8+((-12)*x.pu+((-12)*x.ou+((-26)*x.cr+((-14)*x.mk))))))))))))))))<=-58720256:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 2*pr2
 have h_a44:(-4811856250)*x.x4+((-4505485218)*x.x5+(4398267888*x.x6+(170960000*x.z+((-170960000)*x.x8+((-58018962)*x.x9+((-1130744506)*x.x10+((-1687994862)*x.x14+((-997157915)*x.x15+((-1192889346)*x.x17+(801426483*x.x18+(x.x19+((-399525548)*x.pu+((-375201440)*x.ou+((-746747868)*x.cr+((-306371032)*x.mk)))))))))))))))<=-1117306928234496:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 2*pr3
 have h_a45:(-60)*x.x4+((-44)*x.x5+(34*x.x6+(8*x.z+((-22)*x.x20+((-8)*x.x22+((-8)*x.x8+((-14)*x.x10+((-26)*x.x14+((-29)*x.x15+((-12)*x.x17+(7*x.x18+(39*x.x19+((-18)*x.x25)))))))))))))<=-13631488:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c22,c.c25,c.den]
  linear_combination 2*a3
 have h_a46:(-480)*x.x4+((-352)*x.x5+(272*x.x6+(64*x.z+((-176)*x.x20+((-64)*x.x22+((-64)*x.x8+((-112)*x.x10+((-208)*x.x14+((-43)*x.x15+((-96)*x.x17+(44*x.x18+((-54)*x.x19+((-144)*x.x25)))))))))))))<=-102760448:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.c22,c.c25,c.den]
  linear_combination 16*a4
 have h_a47:(-1)*x.degreeGate+(x.x25)<=0:=by
  have h:=spots
  clear * - h
  omega
 have h_a48:(-1)*x.x1+(x.degreeGate)<=0:=by
  have h:=u.eighth.weight
  clear * - h
  omega
 have h_a49:(-40036)*x.x4+((-13696)*x.x5+(39992*x.x6+(268*x.z+((-12584)*x.x22+((-268)*x.x8+((-11654)*x.x10+((-16708)*x.x14+((-30701)*x.x15+((-9912)*x.x17+(7426*x.x18+(44064*x.x19)))))))))))<=-10439622656:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c22,c.den]
  linear_combination 4*p191+12584*left
 have h_a50:(-40036)*x.x4+((-13696)*x.x5+(39992*x.x6+(3414*x.z+((-3414)*x.x8+((-11654)*x.x10+((-16708)*x.x14+((-30701)*x.x15+((-9912)*x.x17+(7426*x.x18+(44064*x.x19))))))))))<=-10439622656:=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 4*p191+12584*right
 have h_a54:100000000*x.x1+(242896080*x.x4+(121434182*x.x5+((-112799194)*x.x6+((-7680523)*x.z+(2856851*x.x7)))))<=29436733990864:=u.eighth.extra.price54
 have h_a55:100000000*x.x1+(245860325*x.x4+(122916697*x.x5+((-108641381)*x.x6+((-6319769)*x.z+(5052038*x.x7)))))<=30110893330526:=u.eighth.extra.price55
 have h_a58:100000000*x.x1+(232465859*x.x4+(116219189*x.x5+((-110420642)*x.x6+((-9098323)*x.z+(1942065*x.x7)))))<=28853892605047:=u.eighth.extra.price58
 have h_a60:100000000*x.x1+(242572415*x.x4+(121273190*x.x5+((-111635380)*x.x6+((-7474686)*x.z+(3193600*x.x7)))))<=29499678631017:=u.eighth.extra.price60
 exact u.eighth.close ⟨⟨⟨⟨⟨h_a0,⟨h_a1,h_a2⟩⟩,⟨⟨h_a3,h_a4⟩,⟨h_a5,h_a6⟩⟩⟩,⟨⟨⟨h_a7,h_a8⟩,⟨h_a9,h_a10⟩⟩,⟨⟨h_a11,h_a12⟩,⟨h_a13,h_a14⟩⟩⟩⟩,⟨⟨⟨⟨h_a15,h_a16⟩,⟨h_a17,h_a18⟩⟩,⟨⟨h_a19,h_a20⟩,⟨h_a21,h_a22⟩⟩⟩,⟨⟨⟨h_a23,h_a24⟩,⟨h_a25,h_a26⟩⟩,⟨⟨h_a27,h_a28⟩,⟨h_a29,h_a30⟩⟩⟩⟩⟩,⟨⟨⟨⟨h_a31,⟨h_a32,h_a33⟩⟩,⟨⟨h_a34,h_a35⟩,⟨h_a36,h_a37⟩⟩⟩,⟨⟨⟨h_a38,h_a39⟩,⟨h_a40,h_a41⟩⟩,⟨⟨h_a42,h_a43⟩,⟨h_a44,h_a45⟩⟩⟩⟩,⟨⟨⟨⟨h_a46,h_a47⟩,⟨h_a48,h_a49⟩⟩,⟨⟨h_a50,u.pay_CrossFour68⟩,⟨u.pay_CrossPlan432,u.pay_CrossPlan435⟩⟩⟩,⟨⟨⟨h_a54,h_a55⟩,⟨u.pay_NewTail711_3,u.pay_P6Cross74x2⟩⟩,⟨⟨h_a58,u.pay_TailFinish65⟩,⟨h_a60,u.pay_TwinPayment64⟩⟩⟩⟩⟩⟩
end Bill77
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseCut65
end ProofsFirstCharge69

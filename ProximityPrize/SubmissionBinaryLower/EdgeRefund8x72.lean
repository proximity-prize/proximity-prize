import ProximityPrize.SubmissionBinaryLower.BinPack24
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq536_0:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cq536_1:_F:=(_p (_s (_n 1) _v4))
private abbrev _cq536_2:_F:=(_p (_a (_s (_s (_m 2 _v2) _v1) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _cq536_3:_F:=(_p (_s (_s _v0 _v4) (_m 2 _v11)))
private abbrev _cq536_4:_F:=(_p (_s (_a (_m 2 _v11) _v4) _v0))
private abbrev _cq536_5:_F:=(_le (_s (_s (_s (_m 8 _v2) (_m 4 _v1)) (_n 34)) (_m 31 _v6)) _v12)
private abbrev _cq536_6:_F:=(_p (_a _v8 _v3))
private abbrev _cq536_7:_F:=(_p (_s _v3 (_n 32)))
private abbrev _cq536_8:_F:=(_p (_s (_n 32) _v3))
private abbrev _cq536_9:_F:=(_p (_s _v5 (_m 4 _v3)))
private abbrev _cq536_10:_F:=(_p (_a (_s _v9 _v5) (_m 4 _v3)))
private abbrev _cq536_11:_F:=(_p (_s _v4 _v7))
private abbrev _cq536_12:_F:=(_p (_s (_a _v0 _v6) _v1))
private abbrev _cq536_13:_F:=(_al (_p _v1) (_p (_a _v2 _v1)))
private abbrev _cq536_14:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v1))))
private abbrev _cq536_15:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) (_m 3 _v3))) (_p (_s _v10 (_m 4 _v3))))))
private abbrev _cq536_16:_F:=(_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) _v3)) (_bo (_p (_a (_s _v2 _v0) _v1)) (_p (_s (_s _v0 _v1) _v2)))))
private abbrev _cq536_17:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v2 _v0) _v1) _v3))))
private abbrev _cq536_18:_F:=(_al (_p (_s _v5 (_m 12 _v3))) (_al (_p (_s (_m 4 _v3) _v5)) (_p (_s _v9 _v5))))
private abbrev _cq536_19:_F:=(_p (_a (_s _v2 _v0) _v1))
private abbrev _cq536_20:_F:=(_p (_s (_s _v0 _v1) _v2))
private abbrev _cq536_21:_F:=(_p (_a (_a (_s _v8 _v5) _v0) _v6))
private abbrev _cq536_22:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p (_s _v8 (_m 6 _v3))) (_al (_p (_a (_a (_s (_s (_m 3 _v3) _v13) (_m 2 _v5)) _v1) _v0)) (_p (_a (_a (_s (_m 6 _v3) (_m 2 _v5)) _v0) _v6)))))
private abbrev _cq536_23:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v3) _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 9 _v3))))))
private abbrev _cq536_24:_F:=(_p (_a (_s (_s _v1 (_m 2 _v5)) _v13) _v0))
private abbrev _cq536_25:_F:=(_p (_s (_s (_a (_m 2 _v5) _v13) _v0) _v1))
private abbrev _cq536_26:_F:=(_p (_s (_s (_a (_m 2 _v0) _v6) (_m 4 _v7)) _v1))
private abbrev _cq536_27:_F:=(_p (_s _v3 (_n 64)))
private abbrev _cq536_28:_F:=(_p (_s (_n 64) _v3))
private abbrev _cq536_29:_F:=(_al (_p (_g _v7)) (_p (_s _v0 (_n 2))))
private abbrev _cq536_30:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v0)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v1)))
private abbrev _cq536_31:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))
private abbrev _cq536_32:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v0) (_m 25 _v4)) (_m 15 _v5)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v8)) (_m 21 _v4)) (_m 8 _v9)) (_m 2 _v10)) (_m 1 _v12))))
private abbrev _cq536_33:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 125 _v0) (_m 125 _v4)) (_m 74 _v5)) (_m 114 _v6)) (_m 152 _v7)) (_m 50 _v8)) (_m 37 _v9)) (_m 8 _v10)) (_m 3 _v12))))
private abbrev _cq536_34:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 66 _v0)) (_m 75 _v4)) (_m 44 _v5)) (_m 96 _v6)) (_m 150 _v7)) (_m 30 _v8)) (_m 22 _v9)) (_m 5 _v10))))
private abbrev _cq536_35:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 _v0) (_m 62 _v4)) (_m 37 _v5)) (_m 57 _v6)) (_m 76 _v7)) (_m 25 _v8)) (_m 19 _v9)) (_m 4 _v10)) (_m 2 _v12))))
private abbrev _cq536_36:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 752 _v2) (_m 4991 _v0)) (_m 5743 _v4)) (_m 3384 _v5)) (_m 5239 _v6)) (_m 7000 _v7)) (_m 2256 _v8)) (_m 1692 _v9)) (_m 376 _v10))))
private abbrev _cq536_37:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v0) (_m 25 _v4)) (_m 15 _v5)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v8)) (_m 21 (_n 0))) (_m 8 _v9)) (_m 2 _v10)) (_m 1 _v12))))
private abbrev _cq536_38:_F:=(_al (_p (_s _v0 (_n 2))) (_al (_p (_g _v0)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1)))))
private abbrev _cq536_39:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_p (_s (_m 4 _v3) _v5)))
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB99 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_37) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cq536_6) (_L _cq536_3)))) (_B 10 (_B 8 (_L _cq536_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cq536_12) (_L _cq536_13)) (_B 13 (_L _cq536_14) (_L _cq536_0))))) (_B 21 (_B 17 (_B 15 (_L _cq536_15) (_B 16 (_L _cq536_16) (_L _cq536_17))) (_B 19 (_B 18 (_L _cq536_7) (_L _cq536_8)) (_B 20 (_L _cq536_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cq536_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x28171c1645157d134b117d0f260d990b4b0932050a0405020500) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 14 0x81704130611080f020e1e0d0c0a0f0915060a050a032a1801010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x1d80a5f5058170c29303750a44170c28f039a0a34170c28b03750a2409382857604060235013b00) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 14 0x81704130611080f020e1e0d0c0a0f0915060a050a032a1801010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uCAB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 18 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_32) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cq536_3)))) (_B 9 (_B 7 (_L _cq536_4) (_B 8 (_L _cq536_9) (_L _cq536_10))) (_B 10 (_L _cq536_18) (_B 11 (_L _cq536_0) (_L _cq536_19))))) (_B 18 (_B 15 (_B 13 (_L _cq536_20) (_B 14 (_L _cq536_21) (_L _cq536_29))) (_B 16 (_L _cq536_22) (_B 17 (_L _cq536_7) (_L _cq536_8)))) (_B 21 (_B 19 (_L _cq536_1) (_B 20 (_L (_p _v0)) (_L _cq536_2))) (_B 22 (_L (_p _v13)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201060217) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_V 3 0x410010f0109) (_V 12 0x2b0500dd4293ec1205880a42c43c093828d043a0a280760289760410022b013b00))) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_J 14 (_V 11 0x15130a0f1e0e07090808040502041703010208170100) (_V 10 0x4120a0f190e1e0a070908080204350301020100)) (_V 12 0x2e0501098293ec1204260a42c43c067428d040a0a28076028976040d022e013b00))) (_J 15 (_V 14 0x76029602130a540424294ec1205c30a40084c28f024e0a34058828c02c60a280bfc2877604250216013b00) (_V 12 0x1d80a59c053b048093829003750a3c093828d052a0a28170c28776041f021c013b00))))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t16⟩⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_32) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v7)) (_L (_p _v10))))) (_B 9 (_B 7 (_L _cq536_6) (_B 8 (_L _cq536_9) (_L _cq536_10))) (_B 10 (_L _cq536_23) (_B 11 (_L _cq536_0) (_L _cq536_24))))) (_B 18 (_B 15 (_B 13 (_L _cq536_25) (_B 14 (_L _cq536_26) (_L _cq536_30))) (_B 16 (_L _cq536_31) (_B 17 (_L _cq536_7) (_L _cq536_8)))) (_B 21 (_B 19 (_L (_p _v4)) (_B 20 (_L _cq536_1) (_L _cq536_2))) (_B 23 (_B 22 (_L (_p _v13)) (_L (_p _v9))) (_B 24 (_L _0) (_L _0)))))) (_J 9 (_V 14 0x7cc029503f80a5021a829371740a4008dc28e141d0a347cc028b1f0a0a2466c0288201c0a1819b028502380a0bf8040cd8280) (_J 9 (_V 14 0x66c02961f300a540fe0294086a0a4c55a029002370a38507428d1f300a2c8070289055a0a1c19b028502380a0bf8040cd8280) (_J 9 (_C 0 89 (_V 14 0x1816451517140c137010450b2e095d071e0606050204030228170300) (_J 15 (_V 14 0x54541c50604c0508291980f150b0e0930083c060c057503060273170600) (_V 13 0x816051404130f0f0f0b0a0a0a090f070a060205120301020100))) (_V 14 0x101e0a541af82921d100a40177c28e5b0d101e0a2c905028a09100a2428002880c800a180a002851e0201220a040500280)))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t1,t10⟩⟩⟩,⟨⟨t11,⟨t13,t16⟩⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨t27,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t3,⟨t4,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB98 (height:h=32) : uyY.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB99 base cur height pos floor
 ·exact uCAA base cur height pos floor
 ·exact uCAB base cur height pos floor
 ·exact uCAC base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72

section ProofsEdgeRefund10x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyR : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9a (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_37) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cq536_6) (_L _cq536_3)))) (_B 10 (_B 8 (_L _cq536_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cq536_12) (_L _cq536_13)) (_B 13 (_L _cq536_14) (_L _cq536_0))))) (_B 21 (_B 17 (_B 15 (_L _cq536_15) (_B 16 (_L _cq536_16) (_L _cq536_17))) (_B 19 (_B 18 (_L _cq536_27) (_L _cq536_28)) (_B 20 (_L _cq536_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cq536_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x28171c1645157d134b117d0f260d990b4b0932050a0405020500) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x1d80a5f5058170c29303750a44170c28f039a0a34170c28b03750a2409382857604060235013b00) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9b (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB9c (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_32) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cq536_3)))) (_B 9 (_B 7 (_L _cq536_4) (_B 8 (_L _cq536_9) (_L _cq536_10))) (_B 10 (_L _cq536_18) (_B 11 (_L _cq536_0) (_L _cq536_19))))) (_B 18 (_B 15 (_B 13 (_L _cq536_20) (_B 14 (_L _cq536_21) (_L _cq536_29))) (_B 16 (_L _cq536_22) (_B 17 (_L _cq536_27) (_L _cq536_28)))) (_B 21 (_B 19 (_L _cq536_1) (_B 20 (_L (_p _v0)) (_L _cq536_2))) (_B 22 (_L (_p _v13)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201060217) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_V 3 0x410010f0109) (_V 12 0x2b0500dd4293ec1205880a42c43c093828d043a0a280760289760410022b013b00))) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_J 14 (_V 11 0x15130a0f1e0e07090808040502041703010208170100) (_V 10 0x4120a0f190e1e0a070908080204350301020100)) (_V 12 0x2e0501098293ec1204260a42c43c067428d040a0a28076028976040d022e013b00))) (_J 15 (_V 14 0x76029602130a540424294ec1205c30a40084c28f024e0a34058828c02c60a280bfc2877604250216013b00) (_V 12 0x1d80a59c053b048093829003750a3c093828d052a0a28170c28776041f021c013b00))))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t16⟩⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9d (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq536_32) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v7)) (_L (_p _v10))))) (_B 9 (_B 7 (_L _cq536_6) (_B 8 (_L _cq536_3) (_L _cq536_4))) (_B 11 (_B 10 (_L _cq536_9) (_L _cq536_11)) (_B 12 (_L _cq536_10) (_L _cq536_23))))) (_B 20 (_B 16 (_B 14 (_L _cq536_0) (_B 15 (_L _cq536_24) (_L _cq536_25))) (_B 18 (_B 17 (_L _cq536_26) (_L _cq536_30)) (_B 19 (_L _cq536_27) (_L _cq536_28)))) (_B 23 (_B 21 (_L (_p _v4)) (_B 22 (_L _cq536_1) (_L _cq536_2))) (_B 25 (_B 24 (_L (_p _v13)) (_L (_p _v9))) (_B 26 (_L _0) (_L _0)))))) (_J 12 (_V 14 0x7cc029703f80a5821a829571740a4808dc291141d0a407cc028e1f0a0a3066c028b201c0a1819b028502380a0bf8040cd8280) (_J 12 (_V 14 0x66c02981f300a5c0fe0296086a0a5455a029202370a4450742901f300a38807028c055a0a2419b028502380a0bf8040cd8280) (_J 12 (_C 11 89 (_C 6 0 (_V 11 0x317011605150e12030e020c060905080404031a0a19) (_V 13 0x8180f17051604150f0e0a0d0a0c0f090a0602050102121a0100)) (_V 15 0x545c1c580508293150e3d0d0e0c300b5b0a73073c060c05b2030602e6190600)) (_V 14 0x101e0a5c1af82941d100a48177c2915b10101e0a38905028d09100a30280028b0c800a180a002851e0201220a040500280)))) 25 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t1,t10⟩⟩⟩,⟨⟨t11,⟨t12.1,t12.2⟩⟩,⟨⟨t13,t14⟩,⟨t16,t18⟩⟩⟩⟩,⟨⟨⟨t2,⟨t24.1,t24.2⟩⟩,⟨⟨t25,t26⟩,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t3,⟨t4,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9Z (height:h=64) : uyR.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9a base cur height pos floor
 ·exact uB9b base cur height pos floor
 ·exact uB9c base cur height pos floor
 ·exact uB9d base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72

section ProofsEdgeRefund9x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyZ : EdgeRate70 :=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uCAE (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_33) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cq536_6) (_L _cq536_3)))) (_B 10 (_B 8 (_L _cq536_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cq536_12) (_L _cq536_13)) (_B 13 (_L _cq536_14) (_L _cq536_0))))) (_B 21 (_B 17 (_B 15 (_L _cq536_15) (_B 16 (_L _cq536_16) (_L _cq536_17))) (_B 19 (_B 18 (_L _cq536_7) (_L _cq536_8)) (_B 20 (_L _cq536_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cq536_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0xb9178d1601570a5409c429301770a4409c428fc40d02fe0a2c05c8289fa0528040f020500) (_J 15 (_J 14 (_V 14 0x25170c131811180f320e980d240a4a09710608048903e21803010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 14 0x25170c131611180e980d240a4a097106320508048903e21803010100) (_J 12 (_V 14 0x25170c130611180f080e0f0d890c240a4a0971063205e21803010100) (_V 13 0x25177d130611180f080e980d2419950c4a093205ad0303010100))))) (_J 16 (_J 12 (_V 10 0x25173210980c4a097d06080472030302fa180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x945cc84260352825f418201004282830302fa1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x25170c167d134b117d0f680d7d0b4a0932050804590303010100) (_J 15 (_J 14 (_V 14 0x25170c131811180f320e980d240a4a09710608048903e21803010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 14 0x25170c131611180e980d240a4a097106320508048903e21803010100) (_J 12 (_V 14 0x25170c130611180f080e0f0d890c240a4a0971063205e21803010100) (_V 13 0x25177d130611180f080e980d2419950c4a093205ad0303010100))))) (_J 16 (_J 12 (_V 10 0x25173210980c4a097d06080472030302fa180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x945cc84260352825f418201004282830302fa1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem uCAG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 21 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_33) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cq536_3)))) (_B 9 (_B 7 (_L _cq536_4) (_B 8 (_L _cq536_9) (_L _cq536_11))) (_B 10 (_L _cq536_10) (_B 11 (_L _cq536_18) (_L _cq536_0))))) (_B 18 (_B 15 (_B 13 (_L _cq536_19) (_B 14 (_L _cq536_20) (_L _cq536_21))) (_B 16 (_L _cq536_29) (_B 17 (_L _cq536_22) (_L _cq536_7)))) (_B 21 (_B 19 (_L _cq536_8) (_B 20 (_L _cq536_1) (_L (_p _v0)))) (_B 23 (_B 22 (_L _cq536_2) (_L (_p _v13))) (_B 24 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301060218) (_J 16 (_J 10 (_V 12 0xca130811320e0d0a250998084b0508044003030296180100) (_J 10 (_V 3 0x4110110010a) (_V 12 0xc154b14a41368110d10320e410b250a2708080403010100))) (_J 16 (_J 15 (_J 10 (_V 12 0x32130811980f320e0d0a25094b0508044003030296180100) (_J 10 (_V 11 0x4113210980f250a25097d05080472030302fa180100) (_V 12 0x4d02950ec80a5053fc2930d1a0a4408bc29014b80a3c18dc28e06370a28056028434024d012b00))) (_J 10 (_V 11 0x45429308114b0f320e0d0a250998080804400303020100) (_J 10 (_V 11 0x454293041132107d0f250a250998080804720303020100) (_V 12 0xc15b1134e110d10580f250e340b250a3408080403010100)))) (_J 16 (_V 14 0x221c2970a5f0a5814c42951ccf0a4c76ec2910a5f0a402e1828e06ea0a34391028b0f360a1c076028442026f013b00) (_V 12 0x221c29702340a54733c2930c720a4445242900b860a3868e028b1d0a0a1c076028424028d013b00))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨t16,⟨t17,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t27,⟨t30,t31.1⟩⟩⟩,⟨⟨t31.2,⟨t4,t5⟩⟩,⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cq536_33) (_L _cq536_5)) (_B 3 (_L (_p _v12)) (_B 4 (_L (_p _v6)) (_L (_p _v10))))) (_B 8 (_B 6 (_L _cq536_6) (_B 7 (_L _cq536_9) (_L _cq536_11))) (_B 9 (_L _cq536_10) (_B 10 (_L _cq536_23) (_L _cq536_0))))) (_B 17 (_B 14 (_B 12 (_L _cq536_24) (_B 13 (_L _cq536_25) (_L _cq536_26))) (_B 15 (_L _cq536_30) (_B 16 (_L _cq536_31) (_L _cq536_7)))) (_B 20 (_B 18 (_L _cq536_8) (_B 19 (_L _cq536_1) (_L _cq536_2))) (_B 21 (_L (_p _v13)) (_B 22 (_L (_p _v9)) (_L _0)))))) (_J 9 (_V 14 0x4d5f0a502750293be350a480454d8390053d0a38ccb828d4d5f0a2d298c2893b670a2141182850cd80a10097028202750a04066c280) (_J 9 (_V 14 0x3b670a55357c29409d40a4ef8d42923bf00a4014f428e332e0a35357c28b50460a243bf02860cd80a10097028202750a04066c280) (_J 9 (_J 15 (_V 14 0x25154b1419137d120410340f4b0b32094c0632050804270303020100) (_V 14 0x25151913b11204104b0f4b0b320934074c0632050804270303020100)) (_V 14 0x35c540c5c29405bd0a4811a8290cb0e013c0a340c5c28b03f80a2805a028901540a200bb828578042d010f00)))) 22 ⟨⟨⟨⟨bad,floor⟩,⟨pos,⟨t0,t10⟩⟩⟩,⟨⟨t11,⟨t13,t14⟩⟩,⟨t16,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t26,⟨t27,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t4,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCAD (height:h=32) : uyZ.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uCAE base cur height pos floor
 ·exact uCAF base cur height pos floor
 ·exact uCAG base cur height pos floor
 ·exact uCAH base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72

section ProofsMoreEdge72row9_72316
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvJ : EdgeRate70 :=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem uDPZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_34) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cq536_6) (_L _cq536_3)) (_B 6 (_L _cq536_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cq536_12) (_L _cq536_13))) (_B 12 (_B 11 (_L _cq536_14) (_L _cq536_38)) (_B 13 (_L _cq536_0) (_L _cq536_15))))) (_B 21 (_B 17 (_B 15 (_L _cq536_16) (_B 16 (_L _cq536_17) (_L _cq536_7))) (_B 19 (_B 18 (_L _cq536_8) (_L _cq536_1)) (_B 20 (_L (_p _v0)) (_L (_p (_a _v2 _v6)))))) (_B 24 (_B 22 (_L _cq536_2) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x1616221508144b122410420e0e0c64092c071e0305020100) (_V 12 0x42160a15e1126c10c60e019a0a334026101d680c3c080a702810300)) (_J 14 (_J 13 (_V 13 0x161609120a100a0e1e0d960c0a082c0742040502ec0184170100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 96 (_J 10 (_J 11 (_V 11 0x16164b120a0d420b960a0a082c071e03050256010100) (_J 11 (_V 12 0x16160a0d090b960a0a082c074b041e030502560196170100) (_J 11 (_V 11 0x16164b120a0d420b960a4c082c071e03050214010100) (_V 12 0x16160a0d090b960a01082c074b041e0305025f0196170100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x161609121e11960a2c0742041e03050260010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x16160a0d960c0a19010a2c074b041e030502f601961a0100)))) (_C 2 32 (_J 10 (_J 11 (_V 11 0x16164b120a0e050d420b960a0a082c071e0356010100) (_J 11 (_V 12 0x16160a0e050d090b960a0a082c074b041e03560196170100) (_J 11 (_V 11 0x16164b120a0e050d420b960a4c082c071e0314010100) (_V 12 0x16160a0e050d090b960a01082c074b041e035f0196170100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x161609120a11050d960a2c0742041e0360010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x16160a0e050d960c0a19010a2c074b041e03f601961a0100))))))) (_J 15 (_C 1 0 (_J 10 (_V 12 0x2c1601153c0f120e01280a29601e5810280af404446404b02970200) (_C 11 0 (_V 4 0x112010a0105021b) (_V 12 0xb0580454f03c483804a028c580796040a0201e50a0404b029b11190200))) (_V 12 0x9a16f61501e50a4b483c0698298420c01340a1ca0108c080a7029950170700)) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPa (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDPb (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 17 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_34) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cq536_3) (_B 5 (_L _cq536_4) (_L _cq536_9)))) (_B 9 (_B 7 (_L _cq536_11) (_B 8 (_L _cq536_10) (_L _cq536_18))) (_B 10 (_L _cq536_0) (_B 11 (_L _cq536_19) (_L _cq536_20))))) (_B 18 (_B 15 (_B 13 (_L _cq536_21) (_B 14 (_L (_al (_p (_s _v8 _v5)) (_p (_s (_a _v0 _v6) _v3)))) (_L _cq536_29))) (_B 16 (_L _cq536_22) (_B 17 (_L _cq536_7) (_L _cq536_8)))) (_B 21 (_B 19 (_L _cq536_1) (_B 20 (_L (_p _v0)) (_L _cq536_2))) (_B 22 (_L (_p _v13)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201040217) (_J 13 (_J 15 (_J 8 (_V 13 0xa1401ab0a486041683428286021081c0668286d0030f0201020a0406802970300) (_J 8 (_V 3 0x410010f0108) (_V 12 0xa147613027b0a4b0040603d68302829082006682860f02a8010300))) (_J 15 (_J 14 (_J 8 (_V 13 0x2851ac486040066828e5a0c0a0a1808420776030f02a801ec170300) (_J 8 (_V 13 0x285044483041683c066828e0a0a42084207d0030f0201020a0406802970300) (_V 12 0x2852384f844a4040603c066828e420c0a0a42080f02c0010300))) (_J 8 (_V 12 0xa14e1121810d00e5a0d0a0a019a0a246021081c3c080a702810300) (_J 8 (_V 12 0xa14e1120c105a0fd00e0a0a019a0a250821081c3c080a702810300) (_V 12 0xa14e1129010180f8e0e420c0a0a019a0a2508203c0809682810300)))) (_J 15 (_V 13 0x1b85b4055585005dc29202f80a43403e5835e82c0658289015a0a14640809d02810500) (_V 12 0x108582853844be043403d68342828066828901760a143c0807302810300)))) (_J 15 (_V 12 0xa14027b0a48b840603dd83568302829081c06682860f0232010300) (_J 15 (_V 12 0xa14027b0a485840603e383508302829081c06682860f0232010300) (_J 15 (_V 13 0x6e167615381401770a4804d8290760f960c3e0b020e0a26981464080ac02810500) (_V 12 0x42160a14e1124410760f5a0c0a0a019a0a2708143c0807302810300)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPc (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq536_34) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_B 4 (_L _cq536_6) (_L _cq536_9)))) (_B 7 (_B 6 (_L _cq536_11) (_L _cq536_10)) (_B 8 (_L _cq536_23) (_B 9 (_L _cq536_0) (_L _cq536_24))))) (_B 15 (_B 12 (_B 11 (_L _cq536_25) (_L _cq536_26)) (_B 13 (_L _cq536_31) (_B 14 (_L _cq536_7) (_L _cq536_8)))) (_B 17 (_B 16 (_L _cq536_1) (_L _cq536_2)) (_B 18 (_L (_p _v13)) (_B 19 (_L (_p _v9)) (_L _0)))))) (_J 7 (_V 13 0x4c110f10e10f014e0a34f42d30264821581d0819680c3c0805202810300) (_J 7 (_V 13 0x1084930443c4005cc28f500d3d0b4c095a07920514040f02b6010300) (_J 7 (_J 12 (_V 13 0x6e12d011561001770a3c6034065828cd0097a07c40496031902de010500) (_V 13 0x1b849584005dc28f180dd00cd00901960a21e81f1012580c640809d02810500)) (_V 13 0xb848e047843d9035582ce025a820781c5019680c3c0804d02810300)))) 19 ⟨⟨⟨⟨bad,t0⟩,⟨t10,⟨t11,t13⟩⟩⟩,⟨⟨t14,t16⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,t25⟩,⟨t27,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t4,t7⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uApd (height:h=32) : uvJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPZ base cur height
 ·exact uDPa base cur height
 ·exact uDPb base cur height
 ·exact uDPc base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316

section ProofsEdgeRefund11x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyS : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9f (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_35) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cq536_6) (_L _cq536_3)))) (_B 10 (_B 8 (_L _cq536_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cq536_12) (_L _cq536_13)) (_B 13 (_L _cq536_14) (_L _cq536_0))))) (_B 21 (_B 17 (_B 15 (_L _cq536_15) (_B 16 (_L _cq536_16) (_L _cq536_17))) (_B 19 (_B 18 (_L _cq536_27) (_L _cq536_28)) (_B 20 (_L _cq536_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cq536_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x17c5d1c5aa05404d8293b91101360a3d803405f428bb9097d0514040a020500) (_J 15 (_J 14 (_V 13 0x131736143e131011100f190e4c0d180a250904042f0302010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x131736143e131711100e4c0d180a2509190504042f0302010100) (_V 14 0x131708130711100f040e4c0d180a2509360619052f036c1802010100)))) (_J 16 (_J 12 (_V 10 0x131719104c0c25093e060404390302027c180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x131719104c0d25093e060404850302027c1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x131708163e1325113e0f2c0d3e0b2509190504040f0302010100) (_J 15 (_J 14 (_V 13 0x131736143e131011100f190e4c0d180a250904042f0302010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x131736143e131711100e4c0d180a2509190504042f0302010100) (_V 14 0x131708130711100f040e4c0d180a2509360619052f036c1802010100)))) (_J 16 (_J 12 (_V 10 0x131719104c0c25093e060404390302027c180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x131719104c0d25093e060404850302027c1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9g (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem uB9h (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq536_35) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cq536_3)))) (_B 9 (_B 7 (_L _cq536_4) (_B 8 (_L _cq536_9) (_L _cq536_11))) (_B 10 (_L _cq536_10) (_B 11 (_L _cq536_18) (_L _cq536_0))))) (_B 18 (_B 15 (_B 13 (_L _cq536_19) (_B 14 (_L _cq536_20) (_L _cq536_21))) (_B 16 (_L _cq536_22) (_B 17 (_L _cq536_27) (_L _cq536_28)))) (_B 21 (_B 19 (_L _cq536_1) (_B 20 (_L (_p _v0)) (_L _cq536_2))) (_B 22 (_L (_p _v13)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201060217) (_J 15 (_J 10 (_V 12 0x1b00a50221c2930e4a0a48076029005c30a382b1028b019d0a281184289ec040a026c013b00) (_J 10 (_V 3 0x410010f010a) (_V 12 0x1b00a50221c2930e4a0a4833a0290019d0a3c170c28e0ac40a2c118428aec040a026c013b00))) (_J 15 (_J 10 (_V 12 0x1b00a50221c2930e4a0a48076029005c30a382b1028b019d0a281184289ec040a026c013b00) (_J 10 (_V 12 0x4c120210190f120a13094c083e050404390302027c170100) (_V 12 0x1cc0a5028902930e4a0a4826b8290019d0a3c109828e0a540a2c118428aec04030273013b00))) (_J 15 (_V 14 0x15e50a5866542950ceb0a511dc829248990a40665428f1ccf0a38443828d23e80a2c9558287049c0a1004d428201190a04049c280) (_V 12 0x4610a5804702940e4a0a4817f829008870a3c170c28e0d140a2c3928287ec042f0247013b00))))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨t16,⟨t17,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9i (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 25 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq536_35) (_B 2 (_L _cq536_5) (_L (_p _v12)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v7))) (_B 6 (_L (_p _v10)) (_L _cq536_6)))) (_B 11 (_B 9 (_B 8 (_L _cq536_3) (_L _cq536_4)) (_B 10 (_L _cq536_9) (_L _cq536_11))) (_B 13 (_B 12 (_L _cq536_39) (_L _cq536_10)) (_B 14 (_L _cq536_23) (_L _cq536_0))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s _v3 _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 5 _v3))))))) (_L _cq536_24)) (_B 18 (_L _cq536_25) (_L _cq536_26))) (_B 21 (_B 20 (_L _cq536_30) (_L _cq536_31)) (_B 22 (_L _cq536_27) (_L _cq536_28)))) (_B 27 (_B 25 (_B 24 (_L _cq536_1) (_L _cq536_2)) (_B 26 (_L (_p _v13)) (_L (_p _v9)))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 13 (_V 14 0x26440a6413d02985e740a5e2624295028b0a4c663429226440a4095d828d1e810a30a08c286066c0a1407e4282013d0a04066c280) (_J 13 (_V 14 0x1e810a68991029904f40a6179d02971bd40a540a2c293198d0a48991029028230a341bd4289066c0a1407e4282013d0a04066c280) (_J 13 (_C 2 166 (_C 9 0 (_J 20 (_J 15 (_V 4 0x415010f010c011c) (_J 15 (_V 14 0x2860a680f8029901310a6020f029702de0a54055429203e00a400d4828f01b20a340b5828988052e0216012200) (_J 15 (_V 14 0x579429a2ade0a64479829847720a5dcc042952ade0a40725028f0ffc0a38ac642891ccf0a18127028501670a0b9c04049c280) (_C 6 0 (_V 9 0x11902180d150110010f02090804061d051b) (_C 1 333 (_V 13 0x4c68f864f85c050c2954c143e1057091906040502023e1e391d0100) (_V 13 0x7c60f85c078c296240e3e0d250c19060405540402025d1e121c0100)))))) (_V 13 0x261a26187c175715511451102b0d5809320608050402211b0200)) (_V 13 0x511926187c17571551102b0d5809320608050402261c211b0200)) (_C 0 179 (_V 7 0x11903150110010d0209021c011b) (_J 11 (_V 14 0xab7829911e60a611dc82970104a90e54ab782900ffc0a38725028d15e50a3103f828b1ccf0a18127028501670a0b9c04049c280) (_C 11 89 (_V 4 0x1170108021d011c) (_V 12 0x4c17ad16130c120b4c0a3e0719060405390302027c1d0100))))) (_V 14 0x506804a829901a60a5c07f829563132b12012a0a40093028ea00daa0cfa06280514010a00)))) 27 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t1⟩,⟨t10,t11⟩⟩⟩,⟨⟨⟨t12.1,t12.2⟩,⟨t13,t14⟩⟩,⟨⟨t15,t16⟩,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨⟨t23,t24.1⟩,⟨t24.2,t25⟩⟩,⟨⟨t26,t27⟩,⟨t28.1,t28.2⟩⟩⟩,⟨⟨⟨t4,t7⟩,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9e (height:h=64) : uyS.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9f base cur height pos floor
 ·exact uB9g base cur height pos floor
 ·exact uB9h base cur height pos floor
 ·exact uB9i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72

section ProofsMoreEdge72row9_72378
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvK : EdgeRate70 :=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem uDPd (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_36) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cq536_6) (_L _cq536_3)) (_B 6 (_L _cq536_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cq536_12) (_L _cq536_13))) (_B 12 (_B 11 (_L _cq536_14) (_L _cq536_38)) (_B 13 (_L _cq536_0) (_L _cq536_15))))) (_B 21 (_B 17 (_B 15 (_L _cq536_16) (_B 16 (_L _cq536_17) (_L _cq536_7))) (_B 19 (_B 18 (_L _cq536_8) (_L _cq536_1)) (_B 20 (_L (_p _v0)) (_L (_p (_a _v2 _v6)))))) (_B 24 (_B 22 (_L _cq536_2) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x843029619600a54f5ac294702b0a48d5ac290617b0a388ce028c7adb0a2508602872c100a0c1d602820500) (_V 12 0x4f5029602f00a550d34292200d0a40e9f428e46480a30f5b428927a80a1c69c028304680a09eb742810300)) (_J 14 (_J 13 (_V 13 0x69c0a580bc029202f00a400bc028e08d00a346d6028c02f00a2034e0287137f0a1005e02822cdf0a049bf82970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 96 (_J 10 (_J 11 (_V 11 0x69c0a5859bc29202f00a344dfc28b1b580a280bc02880d380a1c234028301780a08461c2810100) (_J 11 (_V 12 0x1a7029602f00a340bc028b1b580a280bc02880d380a1c59bc28408d00a0c05e028211870a04b3782970100) (_J 11 (_V 12 0x1a7029614770a480bc028d11870a2c6d6028a14770a2034e028701f80a10234028301780a080fc02970100) (_V 11 0x69c0a580bc028d02f00a2c6d6028a0d380a1c59bc28408d00a0c05e028214770a04b3782970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x1a7029602f00a4823402911b580a2834e0287137f0a10234028301780a0851dc28102f00a609bf82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x69c0a580bc028d1b580a300bc02990d380a1c59bc28408d00a0c05e02822fcf0a04b37829a0100)))) (_C 2 32 (_J 10 (_J 11 (_V 11 0x69c0a5859bc29202f00a3805e028d137f0a2c6d6028a02f00a2034e028708d00a0c461c2810100) (_J 11 (_V 12 0x1a7029602f00a3805e028d02f00a2c6d6028a02f00a2034e0287166f0a10234028311870a04b3782970100) (_J 11 (_V 12 0x1a7029614770a480bc028e01780a34461c28b1b580a2851dc2880d380a1c07e028408d00a0c0fc02970100) (_V 11 0x69c0a580bc028e01780a340bc028b1b580a2834e0287166f0a10234028314770a04b3782970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x1a7029602f00a480bc029101780a346d6028a0d380a1c4dfc28408d00a0c51dc28102f00a609bf82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x69c0a580bc028e01780a346d6028c02f00a6434e0287166f0a1023402832fcf0a04b37829a0100))))))) (_J 15 (_C 1 0 (_J 10 (_V 11 0x69c0a58234028f02f00a386d6028a0d380a1c59bc28401780a0851dc28102f00a64b3782970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x69c0a58234028f02f00a386d6028c0d380a1c59bc28401780a08bf3c2812cde0a6c0bc02990100))) (_V 12 0x2e440a58bf3c2955f9e0a48f6c028f4b0e0a60b03172202873d6b0a1029202827add0a65eb582970700)) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPe (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDPf (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq536_36) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cq536_3) (_L _cq536_4)) (_B 6 (_L _cq536_9) (_L _cq536_11)))) (_B 10 (_B 8 (_L _cq536_39) (_B 9 (_L _cq536_10) (_L _cq536_18))) (_B 12 (_B 11 (_L _cq536_0) (_L _cq536_19)) (_B 13 (_L _cq536_20) (_L _cq536_21))))) (_B 21 (_B 17 (_B 15 (_L (_al (_p (_s _v8 _v5)) (_p (_s (_a _v0 _v6) _v3)))) (_B 16 (_L _cq536_29) (_L _cq536_22))) (_B 19 (_B 18 (_L _cq536_7) (_L _cq536_8)) (_B 20 (_L _cq536_1) (_L (_p _v0))))) (_B 25 (_B 23 (_B 22 (_L _cq536_2) (_L (_p _v13))) (_B 24 (_L (_p _v9)) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301040218) (_C 0 52 (_J 16 (_J 9 (_J 14 (_C 4 0 (_V 11 0x2f00a548bf42941a700a340bc028b069c0a244f5028846480a1811a02821a250a06265429a0300) (_C 2 0 (_V 12 0x2fcf0a54f6c028e2fcf0a2cb0283db02892e440a22e1202830a480a09eb7429b1b3f0a6805c2403980700) (_J 15 (_V 11 0x2f00a4c6d6028f08d00a3808d0289069c0a204dfc28301780a0851dc28102f00a6c9bf82980100) (_C 11 0 (_V 4 0x113010f0104021c) (_V 12 0xbc029505e00a4c69c028e02f00a2d192028a069c0a244f502883d6d0a0c11a02827add0a05eb6829c0300))))) (_V 12 0xbc0295434d0a4c8bf429122fd0a3869c028d02f00a2d192028a069c0a244f5028804680a08f5c02810300)) (_J 9 (_V 3 0x41101100109) (_V 12 0xbc029522fd0a510d3429334e00a441a702901a700a340bc028b46480a284f5028904680a0981b42810300))) (_J 16 (_J 15 (_J 7 (_J 14 (_J 9 (_C 1 0 (_V 11 0x1b580a3c234028e02f00a2c08d0289069c0a2059bc28301780a0851dc28102f00a68b3782980100) (_V 12 0x14770a54a3b82932c0f1a700a38807828c069c0a244f502881a5f0a0c11a028234950a68d2f82980300)) (_J 9 (_V 3 0x41101090107) (_V 12 0xbc029522fd0a510d3429334e00a45192028f1a700a340bc028b13d40a241a7028704680a0868942810300))) (_V 12 0xbc0295434d0a4c22342913d700a3c8bf428e1a700a340bc028b08d80a284f50288069c0a1c11a02820300)) (_C 2 0 (_V 12 0x14770a542e9c2941a700a40b03c51dc28b13d40a204f50287434d0a0c11a028234950a6a1a682980300) (_V 11 0x2f00a4c23402901b580a3c1a70288069c0a1c4dfc28301780a0851dc28102f00a689bf82980100))) (_C 11 0 (_V 4 0x113010f0104021a) (_J 7 (_J 14 (_J 9 (_V 12 0xbc029505e00a4c69c028e02f00a2d192028a069c0a244f502883d6d0a0c11a02827add0a05eb6829a0300) (_J 9 (_V 3 0x41101090107) (_V 12 0xbc0295434d0a4cd38029122fd0a3c69c028d02f00a2d192028a13d40a241a7028704680a0981b42810300))) (_V 12 0xbc029580bd0a4c223429122fd0a3869c028d02f00a2c236028a13d40a201a702873d700a1811a02820300)) (_V 12 0xbc029505e00a4c69c029002f00a2d192028a13d40a204f502873d6d0a0c11a02827add0a05eb6829a0300)))) (_J 16 (_V 13 0x2e440a5d81b429626ff0a5674242930166c10e4581b42903db00a34e5b828c236c0a2a88082850a480a093c482990700) (_V 12 0x4f5029702f00a550d342938bfa0a4581b42901a700a340bc028b46480a2ace8828504680a08f5c02990300)))) (_V 12 0x1a7029702f00a56265429334e00a4869c028d02f00a2c34e028846480a1811a02821a250a048bf42990300))) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t12.1,t12.2⟩,⟨t13,t14⟩⟩⟩,⟨⟨t15,⟨t16,t17⟩⟩,⟨⟨t2,t24.1⟩,⟨t24.2,t25⟩⟩⟩⟩,⟨⟨⟨t26,⟨t27,t30⟩⟩,⟨⟨t31.1,t31.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPg (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq536_36) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_B 4 (_L _cq536_6) (_L _cq536_9)))) (_B 7 (_B 6 (_L _cq536_10) (_L _cq536_23)) (_B 8 (_L _cq536_0) (_B 9 (_L _cq536_24) (_L _cq536_25))))) (_B 15 (_B 12 (_B 11 (_L _cq536_26) (_L _cq536_30)) (_B 13 (_L _cq536_31) (_B 14 (_L _cq536_7) (_L _cq536_8)))) (_B 17 (_B 16 (_L _cq536_1) (_L _cq536_2)) (_B 18 (_L (_p _v13)) (_B 19 (_L (_p _v9)) (_L _0)))))) (_J 6 (_V 13 0x47270a4434e0290c60d0a3c046ec038d01ed0a2cc13828a47270a212c782863b7c0a153d402830d380a095a602810900) (_J 6 (_V 13 0x3b7c0a491c9c2910d380a43183428f3e880a3407b428b304e0a291c9c2884f500a183e882840d380a095a602810900) (_J 6 (_J 12 (_C 0 89 (_V 13 0x4f5029234950a4451dc290434d0a3d2c0828d2c0c34950a20807828641820a1069c028304680a0868d82930300) (_V 13 0x9ea0a4418f8290434d0a3df07028e39100a3027a828803ac0a184f502851a700a0c11a02822aab0a04b39c2930300)) (_V 13 0x1a7029205130a4059bc28f8a0d0c490a303124288070c0a1c1cd82860b5a0a10234028301780a0831282810100)) (_V 13 0xd4a0a484f34291400f0a3c6ae028d019f0a2c520828a13cd0a202340286068a0a1469c028304680a0883202810300)))) 19 ⟨⟨⟨⟨bad,t0⟩,⟨t10,⟨t11,t13⟩⟩⟩,⟨⟨t16,t18⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,t26⟩,⟨t27,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t4,t7⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uApe (height:h=32) : uvK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPd base cur height
 ·exact uDPe base cur height
 ·exact uDPf base cur height
 ·exact uDPg base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378

import ProximityPrize.SubmissionBinaryLower.BinPack24
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BinPack26
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqbbd_0:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cqbbd_1:_F:=(_p (_s (_n 1) _v4))
private abbrev _cqbbd_2:_F:=(_p (_a (_s (_s (_m 2 _v2) _v1) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _cqbbd_3:_F:=(_p (_s (_s _v0 _v4) (_m 2 _v11)))
private abbrev _cqbbd_4:_F:=(_p (_s (_a (_m 2 _v11) _v4) _v0))
private abbrev _cqbbd_5:_F:=(_p (_a _v8 _v3))
private abbrev _cqbbd_6:_F:=(_p (_s _v5 (_m 4 _v3)))
private abbrev _cqbbd_7:_F:=(_p (_a (_s _v9 _v5) (_m 4 _v3)))
private abbrev _cqbbd_8:_F:=(_le (_s (_s (_s (_m 8 _v2) (_m 4 _v1)) (_n 34)) (_m 31 _v6)) _v13)
private abbrev _cqbbd_9:_F:=(_p (_s _v3 (_n 128)))
private abbrev _cqbbd_10:_F:=(_p (_s (_n 128) _v3))
private abbrev _cqbbd_11:_F:=(_p (_s _v3 (_n 256)))
private abbrev _cqbbd_12:_F:=(_p (_s (_a _v0 _v6) _v1))
private abbrev _cqbbd_13:_F:=(_al (_p _v1) (_p (_a _v2 _v1)))
private abbrev _cqbbd_14:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v1))))
private abbrev _cqbbd_15:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) (_m 3 _v3))) (_p (_s _v10 (_m 4 _v3))))))
private abbrev _cqbbd_16:_F:=(_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) _v3)) (_bo (_p (_a (_s _v2 _v0) _v1)) (_p (_s (_s _v0 _v1) _v2)))))
private abbrev _cqbbd_17:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v2 _v0) _v1) _v3))))
private abbrev _cqbbd_18:_F:=(_p (_a (_s _v2 _v0) _v1))
private abbrev _cqbbd_19:_F:=(_p (_s (_s _v0 _v1) _v2))
private abbrev _cqbbd_20:_F:=(_p (_a (_a (_s _v8 _v5) _v0) _v6))
private abbrev _cqbbd_21:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p (_s _v8 (_m 6 _v3))) (_al (_p (_a (_a (_s (_s (_m 3 _v3) _v12) (_m 2 _v5)) _v1) _v0)) (_p (_a (_a (_s (_m 6 _v3) (_m 2 _v5)) _v0) _v6)))))
private abbrev _cqbbd_22:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v3) _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 9 _v3))))))
private abbrev _cqbbd_23:_F:=(_p (_a (_s (_s _v1 (_m 2 _v5)) _v12) _v0))
private abbrev _cqbbd_24:_F:=(_p (_s (_s (_a (_m 2 _v5) _v12) _v0) _v1))
private abbrev _cqbbd_25:_F:=(_p (_s (_s (_a (_m 2 _v0) _v6) (_m 4 _v7)) _v1))
private abbrev _cqbbd_26:_F:=(_al (_p (_s _v5 (_m 12 _v3))) (_al (_p (_s (_m 4 _v3) _v5)) (_p (_s _v9 _v5))))
private abbrev _cqbbd_27:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v0)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v1)))
private abbrev _cqbbd_28:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _cqbbd_29:_F:=(_al (_p (_g _v7)) (_p (_s _v0 (_n 2))))
private abbrev _cqbbd_30:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v0) (_m 25 _v4)) (_m 15 _v5)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v8)) (_m 21 _v4)) (_m 8 _v9)) (_m 2 _v10)) (_m 1 _v13))))
private abbrev _cqbbd_31:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 _v0) (_m 62 _v4)) (_m 37 _v5)) (_m 57 _v6)) (_m 76 _v7)) (_m 25 _v8)) (_m 19 _v9)) (_m 4 _v10)) (_m 2 _v13))))
private abbrev _cqbbd_32:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 66 _v0)) (_m 76 _v4)) (_m 45 _v5)) (_m 91 _v6)) (_m 100 _v7)) (_m 30 _v8)) (_m 31 _v9)) (_m 5 _v10))))
private abbrev _cqbbd_33:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 6 _v2) (_m 35 _v0)) (_m 40 _v4)) (_m 24 _v5)) (_m 52 _v6)) (_m 80 _v7)) (_m 16 _v8)) (_m 12 _v9)) (_m 3 _v10))))
private abbrev _cqbbd_34:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_p (_s (_m 4 _v3) _v5)))
private abbrev _cqbbd_35:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v0) (_m 25 _v4)) (_m 15 _v5)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v8)) (_m 21 (_n 0))) (_m 8 _v9)) (_m 2 _v10)) (_m 1 _v13))))
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm : EdgeRate70 :=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem uDOr (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·omega
 ·obtain t15|t15:=t15
  ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
  ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,t0,t10,t13,t14,t2,t20,t22,t23,t4,t5,t9]
  ·linarith only[t20,t22,t23]
  ·omega
  ·omega
private theorem uDOs (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOt (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·omega
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
 ·obtain t15|t15:=t15
  ·omega
  ·omega
 ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDOu (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·have hr:6*g-10*h≤5*r+3*i:=by clear * - t7 t18 t24 t8 t1;omega
   have hk:2*g-r≤2*k+3*i:=by clear * - t7 t24 t8 t1;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·linarith only[lo,hr,hk,bad,t10,t11,t13,t27,t28,t4,t9]
   rcases le_or_gt e (0:ℤ) with low|low
   ·linarith only[low,hr,hk,bad,t0,t10,t11,t13,t27,t28,t9]
   have rplus:6*g-10*h+1≤5*r:=by clear * - hr lo low t4 t12;omega
   have kplus:2*g-r+1≤2*k:=by clear * - hk lo low t4 t12;omega
   linarith only[rplus,kplus,bad,t0,t10,t11,t13,t27,t28,t4,t9]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uBUQ (height:256≤h) : uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOr base cur height
 ·exact uDOs base cur height
 ·exact uDOt base cur height
 ·exact uDOu base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275

section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9p (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 17 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbbd_31) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cqbbd_5) (_L _cqbbd_3)))) (_B 10 (_B 8 (_L _cqbbd_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cqbbd_12) (_L _cqbbd_13)) (_B 13 (_L _cqbbd_14) (_L _cqbbd_0))))) (_B 21 (_B 17 (_B 15 (_L _cqbbd_15) (_B 16 (_L _cqbbd_16) (_L _cqbbd_17))) (_B 19 (_B 18 (_L _cqbbd_9) (_L _cqbbd_10)) (_B 20 (_L _cqbbd_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cqbbd_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x17c5d1c5aa05404d8293b91101360a3d803405f428bb9097d0514040a020500) (_J 15 (_J 14 (_V 13 0x131736143e131011100f190e4c0d180a250904042f0302010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x131736143e131711100e4c0d180a2509190504042f0302010100) (_V 13 0x131736143e130711100f040e4c0d180a250919052f0302010100)))) (_J 16 (_J 12 (_V 10 0x131719104c0c25093e060404390302027c180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x131719104c0d25093e060404850302027c1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x131708163e1325113e0f2c0d3e0b2509190504040f0302010100) (_J 15 (_J 14 (_V 13 0x131736143e131011100f190e4c0d180a250904042f0302010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x131736143e131711100e4c0d180a2509190504042f0302010100) (_V 13 0x131736143e130711100f040e4c0d180a250919052f0302010100)))) (_J 16 (_J 12 (_V 10 0x131719104c0c25093e060404390302027c180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x131719104c0d25093e060404850302027c1b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9q (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem uB9r (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqbbd_31) (_L _cqbbd_8)) (_B 3 (_L (_p _v13)) (_B 4 (_L (_p _v10)) (_L _cqbbd_3)))) (_B 8 (_B 6 (_L _cqbbd_4) (_B 7 (_L _cqbbd_6) (_L (_p (_s _v4 _v7))))) (_B 9 (_L _cqbbd_7) (_B 10 (_L _cqbbd_26) (_L _cqbbd_0))))) (_B 17 (_B 14 (_B 12 (_L _cqbbd_18) (_B 13 (_L _cqbbd_19) (_L _cqbbd_20))) (_B 15 (_L _cqbbd_21) (_B 16 (_L _cqbbd_9) (_L _cqbbd_10)))) (_B 20 (_B 18 (_L _cqbbd_1) (_B 19 (_L (_p _v0)) (_L _cqbbd_2))) (_B 21 (_L (_p _v12)) (_B 22 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x112011101050216) (_J 14 (_J 9 (_V 12 0x1b00a4c221c2920e4a0a44076028f05c30a342b1028a019d0a241184288ec030a026c013b00) (_J 9 (_V 3 0x40f010e0109) (_V 12 0x1b00a4c221c2920e4a0a4433a028f019d0a38170c28d0ac40a281184289ec030a026c013b00))) (_J 14 (_J 9 (_V 12 0x1b00a4c221c2920e4a0a44076028f05c30a342b1028a019d0a241184288ec030a026c013b00) (_J 9 (_V 13 0x8130f11020f190e1d0a120913080f073e0404037c1602010100) (_V 12 0x1cc0a4c28902920e4a0a4426b828f019d0a38109828d0a540a281184289ec03030273013b00))) (_J 14 (_V 14 0x15e50a5466542940ceb0a4d1dc829148990a3c665428e1ccf0a34443828c23e80a289558286049c0a0c04d428201190a04049c280) (_V 12 0x4610a5404702930e4a0a4417f828f08870a38170c28d0d140a283928286ec032f0247013b00))))) 22 ⟨⟨⟨⟨bad,floor⟩,⟨pos,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨t16,⟨t17,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9s (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 25 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L a) (_L fund))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqbbd_31) (_L _cqbbd_8)) (_B 3 (_L (_p _v13)) (_B 4 (_L (_p _v6)) (_L (_p _v10))))) (_B 8 (_B 6 (_L _cqbbd_5) (_B 7 (_L _cqbbd_6) (_L (_p (_s _v4 _v7))))) (_B 9 (_L _cqbbd_7) (_B 10 (_L _cqbbd_22) (_L _cqbbd_0))))) (_B 17 (_B 14 (_B 12 (_L _cqbbd_23) (_B 13 (_L _cqbbd_24) (_L _cqbbd_25))) (_B 15 (_L _cqbbd_27) (_B 16 (_L _cqbbd_28) (_L _cqbbd_9)))) (_B 20 (_B 18 (_L _cqbbd_10) (_B 19 (_L _cqbbd_1) (_L _cqbbd_2))) (_B 21 (_L (_p _v12)) (_B 22 (_L (_p _v9)) (_L _0)))))) (_J 9 (_V 14 0x26440a5013d02935e740a4a2624290028b0a38663428d26440a2c95d82891e810a20a08c285066c0a1007e4282013d0a04066c280) (_J 9 (_V 14 0x1e810a54991029404f40a4d79d02921bd40a400a2c28e198d0a34991028b28230a241bd4286066c0a1007e4282013d0a04066c280) (_J 9 (_J 15 (_V 14 0x17c56e850f84c04d82920310840fba0b7c09bb067d05140463030a020500) (_V 14 0x17c54f84c06e82920310ba0fba0b7c098407bb067d05140463030a020500)) (_V 14 0x505404a829401a60a4807f8290630e2b0d012a0a2c093028aa009aa08fa05280414010a00)))) 22 ⟨⟨⟨⟨bad,floor⟩,⟨pos,⟨t0,t10⟩⟩⟩,⟨⟨t11,⟨t13,t14⟩⟩,⟨t16,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t26,⟨t27,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t4,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9o (height:h=128) : uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9p base cur height pos floor
 ·exact uB9q base cur height pos floor
 ·exact uB9r base cur height pos floor
 ·exact uB9s base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72

section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMg (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbbd_32) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqbbd_5) (_L _cqbbd_3)) (_B 6 (_L _cqbbd_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqbbd_12) (_L _cqbbd_13))) (_B 12 (_B 11 (_L _cqbbd_14) (_L (_al (_p (_s _v0 (_n 2))) (_al (_p (_g _v0)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1))))))) (_B 13 (_L _cqbbd_0) (_L _cqbbd_15))))) (_B 21 (_B 17 (_B 15 (_L _cqbbd_16) (_B 16 (_L _cqbbd_17) (_L _cqbbd_9))) (_B 19 (_B 18 (_L _cqbbd_10) (_L _cqbbd_1)) (_B 20 (_L (_p _v0)) (_L (_p (_a _v2 _v6)))))) (_B 24 (_B 22 (_L _cqbbd_2) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x1f1617151e144c122410420e080c59092d071e0305020100) (_V 12 0x5d160a15e4126c10c60e01040a3340261c1d680c3c0807dc2810300)) (_J 14 (_J 13 (_V 12 0x1f1642134c120a100a0e1e0d640c0a082d070502b5010100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 384 (_J 10 (_J 11 (_V 11 0x1f164c120a0d420b640a0a082d071e03050251010100) (_J 11 (_V 12 0x1f160a0d0a0b640a0a082d074c041e030502510198170100) (_J 11 (_V 11 0x1f164c120a0d420b640a4c082d071e0305020f010100) (_V 11 0x1f160a0d0a0b640a2d074c041e0305025b0198170100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x1f160a121e11640a2d0742041e0305025b010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x1f160a0d640c0a192d074c041e030502bf01981a0100)))) (_C 2 128 (_J 10 (_J 11 (_V 11 0x1f164c120a0e050d420b640a0a082d071e0351010100) (_J 11 (_V 12 0x1f160a0e050d0a0b640a0a082d074c041e03510198170100) (_J 11 (_V 11 0x1f164c120a0e050d420b640a4c082d071e030f010100) (_V 11 0x1f160a0e050d0a0b640a2d074c041e035b0198170100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x1f160a120a11050d640a2d0742041e035b010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x1f160a0e050d640c0a192d074c041e03bf01981a0100))))))) (_J 15 (_C 2 0 (_V 12 0x1f1619150f131e0f190e2d074c0405021001411998170100) (_J 10 (_V 11 0x1f160a121e0f640a2d07420405025b010a1984170100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x1f161e0f0a0e640c0a1a2d074c040502bf01981b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqbbd_32) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqbbd_3) (_B 5 (_L _cqbbd_4) (_L _cqbbd_6)))) (_B 9 (_B 7 (_L (_p (_s _v4 _v7))) (_B 8 (_L _cqbbd_34) (_L _cqbbd_7))) (_B 10 (_L _cqbbd_0) (_B 11 (_L _cqbbd_18) (_L _cqbbd_19))))) (_B 18 (_B 15 (_B 13 (_L _cqbbd_20) (_B 14 (_L _cqbbd_29) (_L _cqbbd_21))) (_B 16 (_L _cqbbd_9) (_B 17 (_L _cqbbd_10) (_L _cqbbd_1)))) (_B 21 (_B 19 (_L (_p _v0)) (_B 20 (_L _cqbbd_2) (_L (_p _v12)))) (_B 23 (_B 22 (_L (_p _v9)) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 14 (_V 12 0xa13761201e80a44303cc03968302829742004102860f0299010300) (_J 14 (_C 11 (-1) (_V 4 0x112011101040216) (_C 2 0 (_J 7 (_V 12 0x17133b124c11040f1e0c170a08091f08100705023b170100) (_V 12 0x19130f121e0e190a1f080e074c0305021001411798160100)) (_J 13 (_J 7 (_V 12 0x284dd84b9044303c041028d5a0c0a0a5d0830070f0299010300) (_V 11 0xa111e0e640d1f080e07420305025b010a1784160100)) (_C 11 0 (_V 4 0x111010d01040218) (_J 7 (_V 13 0xa136e110c0f5a0c0a0a01040a257420c01dd80c3c080674281ec180300) (_V 12 0x284c50456838282804102895d082a07d0030f0201f70a0406802980300)))))) (_J 14 (_V 13 0x26c55d850e04c0a4029101220a3dd83a5830f82c0450286a105190289010500) (_V 12 0x5d150a1301e80a44e03dd839683028280410286bf050f0223010300)))) 22 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t27,t30⟩⟩,⟨t31.1,⟨t31.2,t4⟩⟩⟩,⟨⟨t5,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _go 20 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqbbd_32) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_B 4 (_L _cqbbd_5) (_L _cqbbd_6)))) (_B 7 (_B 6 (_L _cqbbd_7) (_L _cqbbd_22)) (_B 8 (_L _cqbbd_0) (_B 9 (_L _cqbbd_23) (_L _cqbbd_24))))) (_B 15 (_B 12 (_B 11 (_L _cqbbd_25) (_L _cqbbd_27)) (_B 13 (_L _cqbbd_28) (_B 14 (_L _cqbbd_9) (_L _cqbbd_10)))) (_B 17 (_B 16 (_L _cqbbd_1) (_L _cqbbd_2)) (_B 18 (_L (_p _v12)) (_B 19 (_L (_p _v9)) (_L _0)))))) (_J 6 (_V 13 0xe6112d1002aa0a3c139828d010bb40ae608014a0a18045c285010e0a0cb40807cc2810900) (_J 6 (_V 13 0x1170a4b9844b4400aa828fcc0d010bb40ae608010e0a18cc10b40807cc2810900) (_J 6 (_J 12 (_V 13 0x26c4b4045584005f028f040d9c0cd0087a06bf0496031902c5010500) (_V 13 0x9b125610017c0a3c103740334022701de81afc12580c640805842810500)) (_V 13 0xd212be1102960a3c042028d0b0be10abe085a064505010e0a0cb408086c2810900)))) 19 ⟨⟨⟨⟨bad,t0⟩,⟨t10,⟨t11,t13⟩⟩⟩,⟨⟨t16,t18⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,t26⟩,⟨t27,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t4,t7⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9O (height:h=128) : uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMg base cur height
 ·exact uDMh base cur height
 ·exact uDMi base cur height
 ·exact uDMj base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70

section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9k (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbbd_35) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cqbbd_5) (_L _cqbbd_3)))) (_B 10 (_B 8 (_L _cqbbd_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cqbbd_12) (_L _cqbbd_13)) (_B 13 (_L _cqbbd_14) (_L _cqbbd_0))))) (_B 21 (_B 17 (_B 15 (_L _cqbbd_15) (_B 16 (_L _cqbbd_16) (_L _cqbbd_17))) (_B 19 (_B 18 (_L _cqbbd_9) (_L _cqbbd_10)) (_B 20 (_L _cqbbd_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cqbbd_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x28171c1645157d134b117d0f260d990b4b0932050a0405020500) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x1d80a5f5058170c29303750a44170c28f039a0a34170c28b03750a2409382857604060235013b00) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9l (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB9m (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqbbd_30) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cqbbd_3)))) (_B 9 (_B 7 (_L _cqbbd_4) (_B 8 (_L _cqbbd_6) (_L _cqbbd_7))) (_B 10 (_L _cqbbd_26) (_B 11 (_L _cqbbd_0) (_L _cqbbd_18))))) (_B 18 (_B 15 (_B 13 (_L _cqbbd_19) (_B 14 (_L _cqbbd_20) (_L _cqbbd_29))) (_B 16 (_L _cqbbd_21) (_B 17 (_L _cqbbd_9) (_L _cqbbd_10)))) (_B 21 (_B 19 (_L _cqbbd_1) (_B 20 (_L (_p _v0)) (_L _cqbbd_2))) (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201060217) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_V 3 0x410010f0109) (_V 12 0x2b0500dd4293ec1205880a42c43c093828d043a0a280760289760410022b013b00))) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_J 14 (_V 11 0x15130a0f1e0e07090808040502041703010208170100) (_V 10 0x4120a0f190e1e0a070908080204350301020100)) (_V 12 0x2e0501098293ec1204260a42c43c067428d040a0a28076028976040d022e013b00))) (_J 15 (_V 14 0x76029602130a540424294ec1205c30a40084c28f024e0a34058828c02c60a280bfc2877604250216013b00) (_V 12 0x1d80a59c053b048093829003750a3c093828d052a0a28170c28776041f021c013b00))))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t16⟩⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9n (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L (0:ℤ))) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqbbd_30) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v7)) (_L (_p _v10))))) (_B 9 (_B 7 (_L _cqbbd_5) (_B 8 (_L _cqbbd_6) (_L _cqbbd_7))) (_B 10 (_L _cqbbd_22) (_B 11 (_L _cqbbd_0) (_L _cqbbd_23))))) (_B 18 (_B 15 (_B 13 (_L _cqbbd_24) (_B 14 (_L _cqbbd_25) (_L _cqbbd_27))) (_B 16 (_L _cqbbd_28) (_B 17 (_L _cqbbd_9) (_L _cqbbd_10)))) (_B 21 (_B 19 (_L (_p _v4)) (_B 20 (_L _cqbbd_1) (_L _cqbbd_2))) (_B 23 (_B 22 (_L (_p _v12)) (_L (_p _v9))) (_B 24 (_L _0) (_L _0)))))) (_J 9 (_V 14 0x7cc029503f80a5021a829371740a4008dc28e141d0a347cc028b1f0a0a2466c0288201c0a1819b028502380a0bf8040cd8280) (_J 9 (_V 14 0x66c02961f300a540fe0294086a0a4c55a029002370a38507428d1f300a2c8070289055a0a1c19b028502380a0bf8040cd8280) (_J 9 (_C 0 358 (_V 14 0x1816451517140c137010450b2e095d071e0606050204030228170300) (_J 15 (_V 14 0x54541c50604c0508291980f150b0e0930083c060c057503060273170600) (_V 13 0x816051404130f0f0f0b0a0a0a090f070a060205120301020100))) (_V 14 0x101e0a541af82921d100a40177c28e5b0d101e0a2c905028a09100a2428002880c800a180a002851e0201220a040500280)))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t1,t10⟩⟩⟩,⟨⟨t11,⟨t13,t16⟩⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨t27,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t3,⟨t4,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9j (height:h=128) : uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9k base cur height pos floor
 ·exact uB9l base cur height pos floor
 ·exact uB9m base cur height pos floor
 ·exact uB9n base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72

section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9u (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbbd_35) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v10))) (_B 6 (_L _cqbbd_5) (_L _cqbbd_3)))) (_B 10 (_B 8 (_L _cqbbd_4) (_B 9 (_L (_p _v5)) (_L (_p (_g _v5))))) (_B 12 (_B 11 (_L _cqbbd_12) (_L _cqbbd_13)) (_B 13 (_L _cqbbd_14) (_L _cqbbd_0))))) (_B 21 (_B 17 (_B 15 (_L _cqbbd_15) (_B 16 (_L _cqbbd_16) (_L _cqbbd_17))) (_B 19 (_B 18 (_L _cqbbd_11) (_L (_p (_s (_n 256) _v3)))) (_B 20 (_L _cqbbd_1) (_L (_p _v0))))) (_B 24 (_B 22 (_L (_p (_a _v2 _v6))) (_B 23 (_L _cqbbd_2) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301070218) (_J 11 (_J 15 (_V 13 0x28171c1645157d134b117d0f260d990b4b0932050a0405020500) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))) (_J 15 (_V 13 0x1d80a5f5058170c29303750a44170c28f039a0a34170c28b03750a2409382857604060235013b00) (_J 15 (_J 14 (_V 13 0x817151419130811080f0a0e1e0d0c0a0f0902040a0301010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x817151419130e11080e1e0d0c0a0f090a0502040a0301010100) (_V 13 0x817151419130611080f020e1e0d0c0a0f090a050a0301010100)))) (_J 16 (_J 12 (_V 10 0x8170a101e0c0f09190602041703010232180100) (_C 11 0 (_V 4 0x113010c0107021b) (_V 10 0x8170a101e0d0f091906020435030102321b0100))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119))))))) 24 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t10⟩,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13.1,t13.2⟩⟩,⟨⟨t14,t15⟩,⟨t16,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t6,⟨t7,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9v (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB9w (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 21 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqbbd_30) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 4 (_L (_p _v6)) (_B 5 (_L (_p _v10)) (_L _cqbbd_3)))) (_B 9 (_B 7 (_L _cqbbd_4) (_B 8 (_L _cqbbd_6) (_L _cqbbd_7))) (_B 10 (_L _cqbbd_26) (_B 11 (_L _cqbbd_0) (_L _cqbbd_18))))) (_B 18 (_B 15 (_B 13 (_L _cqbbd_19) (_B 14 (_L _cqbbd_20) (_L _cqbbd_29))) (_B 16 (_L _cqbbd_21) (_B 17 (_L _cqbbd_11) (_L (_p (_s (_n 256) _v3)))))) (_B 21 (_B 19 (_L _cqbbd_1) (_B 20 (_L (_p _v0)) (_L _cqbbd_2))) (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201060217) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_V 3 0x410010f0109) (_V 12 0x2b0500dd4293ec1205880a42c43c093828d043a0a280760289760410022b013b00))) (_J 15 (_J 9 (_V 12 0xac1403750a4fb04bb040093828d043a0a2ac4240760288760410022b013b00) (_J 9 (_J 14 (_V 11 0x15130a0f1e0e07090808040502041703010208170100) (_V 10 0x4120a0f190e1e0a070908080204350301020100)) (_V 12 0x2e0501098293ec1204260a42c43c067428d040a0a28076028976040d022e013b00))) (_J 15 (_V 14 0x76029602130a540424294ec1205c30a40084c28f024e0a34058828c02c60a280bfc2877604250216013b00) (_V 12 0x1d80a59c053b048093829003750a3c093828d052a0a28170c28776041f021c013b00))))) 23 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨t0,⟨t10,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t16⟩⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9x (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 25 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 5 (_B 4 (_L h) (_L e)) (_B 6 (_L g) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L x) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbbd_30) (_B 2 (_L _cqbbd_8) (_L (_p _v13)))) (_B 5 (_B 4 (_L (_p _v6)) (_L (_p _v7))) (_B 6 (_L (_p _v10)) (_L _cqbbd_5)))) (_B 10 (_B 8 (_L _cqbbd_3) (_B 9 (_L _cqbbd_4) (_L _cqbbd_6))) (_B 12 (_B 11 (_L (_p (_s _v4 _v7))) (_L _cqbbd_7)) (_B 13 (_L _cqbbd_22) (_L _cqbbd_0))))) (_B 21 (_B 17 (_B 15 (_L _cqbbd_23) (_B 16 (_L _cqbbd_24) (_L _cqbbd_25))) (_B 19 (_B 18 (_L _cqbbd_27) (_L _cqbbd_28)) (_B 20 (_L _cqbbd_11) (_L (_p (_s (_n 256) _v3)))))) (_B 25 (_B 23 (_B 22 (_L (_p _v4)) (_L _cqbbd_1)) (_B 24 (_L _cqbbd_2) (_L (_p _v12)))) (_B 27 (_B 26 (_L (_p _v9)) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 12 (_V 14 0x7cc029803f80a5c21a829671740a4c08dc291141d0a407cc028e1f0a0a3066c028b201c0a1819b028502380a0bf8040cd8280) (_J 12 (_V 14 0x66c02991f300a600fe0297086a0a5855a029302370a4450742901f300a38807028c055a0a2419b028502380a0bf8040cd8280) (_J 12 (_C 4 0 (_V 13 0x8190f1805170f0e0a0c0a0a0f090a060205080301020e1a0100) (_C 11 357 (_V 11 0x318011705160e13030e030d020c0609050807040a1b) (_J 18 (_V 15 0x54601c5c05082949812150e0e0c300b73073c060c0575030602e61b5b1a0600) (_V 13 0x819051704160f120f0e0a0d0a0c0f090a060205120301020100)))) (_V 14 0x101e0a601af82951d100a4c177c2915b10101e0a38905028d09100a30280028b0c800a180a002851e0201220a040500280)))) 26 ⟨⟨⟨⟨bad,⟨floor,pos⟩⟩,⟨⟨t0,t1⟩,⟨t10,t11⟩⟩⟩,⟨⟨t12.1,⟨t12.2,t13⟩⟩,⟨⟨t14,t16⟩,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨⟨t26,t27⟩,⟨t28.1,t28.2⟩⟩⟩,⟨⟨⟨t3,t4⟩,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9t (height:h=256) : uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9u base cur height pos floor
 ·exact uB9v base cur height pos floor
 ·exact uB9w base cur height pos floor
 ·exact uB9x base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72

section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn : EdgeRate70 :=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem uDOv (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqbbd_33) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqbbd_5) (_B 5 (_L _cqbbd_3) (_L _cqbbd_4)))) (_B 9 (_B 7 (_L (_p _v5)) (_B 8 (_L (_p (_g _v5))) (_L _cqbbd_12))) (_B 11 (_B 10 (_L _cqbbd_13) (_L _cqbbd_14)) (_B 12 (_L _cqbbd_0) (_L _cqbbd_15))))) (_B 20 (_B 16 (_B 14 (_L _cqbbd_16) (_B 15 (_L _cqbbd_17) (_L _cqbbd_11))) (_B 18 (_B 17 (_L _cqbbd_1) (_L (_p _v0))) (_B 19 (_L (_p (_a _v2 _v6))) (_L _cqbbd_2)))) (_B 23 (_B 21 (_L (_p _v9)) (_B 22 (_L _0) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 8 (-1) (_J 14 (_Z 21 14) (_J 14 (_J 9 (_V 12 0xf0516c4c5c4b20417c3ebc38902c0428289780750030f020500) (_V 12 0xc1402132810130f230e480b250918071003030276010100)) (_J 12 (_V 12 0xc1423112810060f060e100c500b0608180703027e010100) (_J 12 (_V 3 0x20f010e010c) (_J 12 (_V 12 0xc1423112810020f060c500b06081807100303027e010100) (_V 12 0xc1423112810020f060e030c500b0608180710037e010100)))))) (_C 11 (-1) (_V 4 0x111011001050216) (_J 13 (_J 9 (_V 12 0xf0516c4c5c4b2042bc3ebc34902c042828978070f0250150500) (_V 12 0xc1402132810230f230d480b250918070302760110150100)) (_J 13 (_V 12 0xc1423112810060f060d500b0608180703027e0110150100) (_C 1 0 (_J 10 (_V 12 0x181401130a0d9c0a30075004060265010918a01620150200) (_C 11 0 (_V 4 0x110010a0105021a) (_V 12 0x6050044c2836702cc01d401018080404281a01a091820150200))) (_V 12 0x5414841301010a43785c802ea01c5c10540805882982e1670150700)))))) 21 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t11,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23⟩⟩,⟨⟨t4,t5⟩,⟨t6,t7⟩⟩⟩,⟨⟨t9,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOx (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqbbd_33) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqbbd_3) (_B 5 (_L _cqbbd_4) (_L _cqbbd_6)))) (_B 9 (_B 7 (_L (_p (_s _v4 _v7))) (_B 8 (_L _cqbbd_34) (_L _cqbbd_7))) (_B 11 (_B 10 (_L _cqbbd_26) (_L _cqbbd_0)) (_B 12 (_L _cqbbd_18) (_L _cqbbd_19))))) (_B 20 (_B 16 (_B 14 (_L _cqbbd_20) (_B 15 (_L (_al (_p (_s _v8 _v5)) (_p (_s (_a _v0 _v6) _v3)))) (_L _cqbbd_29))) (_B 18 (_B 17 (_L _cqbbd_21) (_L _cqbbd_11)) (_B 19 (_L _cqbbd_1) (_L (_p _v0))))) (_B 23 (_B 21 (_L _cqbbd_2) (_B 22 (_L (_p _v12)) (_L (_p _v9)))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201040217) (_J 14 (_J 16 (_J 9 (_C 2 0 (_V 12 0xd050144cc038d02c30249020801a600c240a286004c02970300) (_J 15 (_V 11 0x512500f100e04090c08230303023401061846170100) (_C 11 0 (_V 4 0x112010f01040219) (_C 2 2 (_V 12 0x1114100e110b04090c080c063403030201012d1a68190100) (_V 11 0x512100e500a04090c08230303028401061a46190100))))) (_J 9 (_V 3 0x41101100109) (_V 12 0x2141513281220110410100d020b480a0c09030266010100))) (_J 16 (_J 7 (_J 9 (_C 4 0 (_V 11 0x2141513100d020b04090c08480603021e0170180100) (_C 1 0 (_J 15 (_V 12 0x500f100e060b04090c082903030234010619011852170100) (_C 11 0 (_V 4 0x112010f0104021a) (_V 12 0x100e060b4f0a04090c080106290303028301521a06190100))) (_V 12 0x841401010a49c03b78308028702550205c0c540805882992e170700))) (_J 9 (_V 3 0x41101090107) (_V 12 0x214151370122011100d020b0c090407480603021e010100))) (_C 2 0 (_V 12 0xd050144cc040d02c9020901c801a600c240a286004c02970300) (_J 15 (_V 11 0x5121010500f0c080c07230303023401061846170100) (_C 11 0 (_V 4 0x112010f01040219) (_C 2 2 (_V 12 0x11141010110b0c080c070c063403030201012d1a68190100) (_V 11 0x5121010500a0c080c07230303028401061a46190100)))))) (_J 16 (_V 13 0x3c166f152f14019c0a48062c2916f10500e400cd406b6050f0277010500) (_V 12 0xc16021470122a112510100e020b48064205030209010100)))) (_J 16 (_V 12 0x214701205110410150e100d020b0c084806030209010100) (_J 16 (_V 12 0x214701201110410190e0c0d020b0c084806030209010100) (_J 16 (_V 13 0x3c163f151f1401dc0a4a6c44fc4140348030045028656050f0257010500) (_V 12 0xc16021428120a111510100d020b480a2205030251010100)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨⟨t30,t31⟩,⟨t4,t5⟩⟩⟩,⟨⟨t7,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOy (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqbbd_33) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqbbd_5))) (_B 6 (_B 5 (_L _cqbbd_6) (_L _cqbbd_7)) (_B 7 (_L _cqbbd_22) (_L _cqbbd_0)))) (_B 12 (_B 10 (_B 9 (_L _cqbbd_23) (_L _cqbbd_24)) (_B 11 (_L _cqbbd_25) (_L _cqbbd_11))) (_B 14 (_B 13 (_L _cqbbd_1) (_L _cqbbd_2)) (_B 15 (_L (_p _v12)) (_L (_p _v9)))))) (_J 6 (_V 13 0x290e090d780cb00b200a29084c072e06240530030902ad010300) (_J 6 (_V 13 0x240f290e090d780c280b200a29084c0730060a040902ad010300) (_J 6 (_V 13 0xf03dbc38bc372030202dbc23501d00199811400c3c08052c2810500) (_V 13 0x160f1d0e780c3a0b2f0a1d08340712060e0530030902a1010300)))) 16 ⟨⟨⟨⟨bad,t0⟩,⟨t10,t11⟩⟩,⟨⟨t13,t16⟩,⟨t18,t2⟩⟩⟩,⟨⟨⟨t24.1,t24.2⟩,⟨t25,t28⟩⟩,⟨⟨t4,t7⟩,⟨t8,t9⟩⟩⟩⟩ (by decide +kernel)
theorem uBUR (height:256≤h) : uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOv base cur height
 ·exact uDOw base cur height
 ·exact uDOx base cur height
 ·exact uDOy base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
end
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def u6w : EdgeRate70 := ⟨1,4,0,-3,4,-7,2,0,2,1⟩
theorem uB86 {h:ℤ} (hh:h=8): u6w.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 t10 t11 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t2 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t5 t7 t8 t9 t10 t13 t15 t16 t17 t24 t25 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t13 t14 t15 t16 t18 t24 t25 t27
  grind -ring
def u6x : EdgeRate70 := ⟨1,4,-1,-3,4,-8,2,0,2,1⟩
theorem uB87 {h:ℤ} (hh:h=8): u6x.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u6y : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem uB88 {h:ℤ} (hh:h=8): u6y.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t29 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u6z : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem uB89 {h:ℤ} (hh:h=8): u6z.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t26 t27
  grind -ring
def u60 : EdgeRate70 := ⟨1,4,-4,-3,4,-8,2,3,2,1⟩
theorem uB9A {h:ℤ} (hh:h=8): u60.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u61 : EdgeRate70 := ⟨0,30,-18,-18,12,-38,12,0,9,3⟩
theorem uB9B {h:ℤ} (hh:h=8): u61.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t30 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  grind -ring
def u62 : EdgeRate70 := ⟨1,4,0,-3,1,-9,2,2,2,1⟩
theorem uB9C {h:ℤ} (hh:h=16): u62.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 t10 t11 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t3 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u63 : EdgeRate70 := ⟨0,39,-38,-24,0,-44,16,75,12,2⟩
theorem uB9D {h:ℤ} (hh:h=16): u63.Good72 4 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t2 t3 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t13 t14 t15 t16 t17 t24 t25 t26 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u66 : EdgeRate70 := ⟨0,39,-36,-24,0,-47,16,73,12,4⟩
theorem uB9E {h:ℤ} (hh:h=16): u66.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t2 t3 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t26 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u67 : EdgeRate70 := ⟨0,50,-50,-30,17,-61,20,40,15,4⟩
theorem uB9F {h:ℤ} (hh:h=16): u67.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t21 t22 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t10 t11 t13 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u68 : EdgeRate70 := ⟨0,107,-107,-63,66,-129,42,0,32,8⟩
theorem uB9G {h:ℤ} (hh:h=16): u68.Good72 2 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t13 t15 t16 t18 t24 t25 t27 pos floor
  grind -ring
def u69 : EdgeRate70 := ⟨1,54,-51,-33,44,-67,22,47,17,4⟩
theorem uB9H {h:ℤ} (hh:h=32): u69.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t24 t25 t27 pos floor
  grind -ring
def u6q : EdgeRate70 := ⟨1,49,-43,-30,40,-61,20,26,15,3⟩
theorem uB80 {h:ℤ} (hh:h=64): u6q.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t16 t17 t24 t25 t26 t27 t30 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (by_cases hk74:k≤166 <;> omega) | grind -ring
def u6t : EdgeRate70 := ⟨0,45,-36,-27,18,-55,18,9,14,3⟩
theorem uB83 {h:ℤ} (hh:h=128): u6t.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6u : EdgeRate70 := ⟨0,50,-30,-30,20,-56,20,0,15,4⟩
theorem uB84 {h:ℤ} (hh:h=128): u6u.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t30 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6v : EdgeRate70 := ⟨0,35,-33,-21,0,-43,14,26,11,2⟩
theorem uB85 {h:ℤ} (hh:h=256): u6v.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 t10 t12 t13 t14 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t15 t16 t18 t24 t25 t26 t27 pos floor
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6r : EdgeRate70 := ⟨716,4708,-4708,-3222,716,-4708,2148,4708,1611,358⟩
theorem uB81 {h:ℤ} (hh:h=64): u6r.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t2 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t26 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
def u6s : EdgeRate70 := ⟨8188,54188,-62376,-36846,81699,-124752,24564,0,18423,4094⟩
theorem uB82 {h:ℤ} (hh:h=64): u6s.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t14 t15 t16 t17 t24 t25 t26 t27 t30
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t16 t18 t23 t24 t25 t27
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 ∨ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
theorem uCCV {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6w 0 (uB86 (by omega))
  simp only[EdgeRate70.due,u6w] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6x 0 (uB87 (by omega))
  simp only[EdgeRate70.due,u6x] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (8) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6y 0 (uB88 (by omega))
  simp only[EdgeRate70.due,u6y] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
theorem uCCb {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 30*db+30*dp≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 refine ⟨?_ ,?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6z 0 (uB89 (by omega))
  simp only[EdgeRate70.due,u6z] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u60 0 (uB9A (by omega))
  simp only[EdgeRate70.due,u60] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (4) * acct.ie - (3) * acct.ig + (4) * acct.ii - (8) * acct.iv + (2) * ds + (3) * fee + (3) * yd + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u61 1 (uB9B (by omega))
  simp only[EdgeRate70.due,u61] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cap ds
  linear_combination cap + (30) * acct.ir - (18) * acct.ie - (18) * acct.ig + (12) * acct.ii - (38) * acct.iv + (12) * ds + (9/4) * acct.ic + (3/8) * bcap + refund
theorem uCCc {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 39*db+39*dp≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u62 0 (uB9C (by omega))
  simp only[EdgeRate70.due,u62] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (3) * acct.ig + acct.ii - (9) * acct.iv + (2) * ds + (1/10) * fee + (11/10) * yd + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u63 4 (uB9D (by omega))
  simp only[EdgeRate70.due,u63] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap ds
  linear_combination cap + (39) * acct.ir - (38) * acct.ie - (24) * acct.ig - (44) * acct.iv + (16) * ds + (15/4) * fee + (165/4) * yd + (3) * acct.ic + (1/4) * bcap + (4) * refund
theorem uCCd {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)) :
 39*db+39*dp≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u66 1 (uB9E (by omega))
  simp only[EdgeRate70.due,u66] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap ds
  linear_combination cap + (39) * acct.ir - (36) * acct.ie - (24) * acct.ig - (47) * acct.iv + (16) * ds + (73/25) * fee + (949/25) * yd + (3) * acct.ic + (1/2) * bcap + refund
theorem uCCe {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)) :
 50*db+50*dp≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u67 1 (uB9F (by omega))
  simp only[EdgeRate70.due,u67] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap ds
  linear_combination cap + (50) * acct.ir - (50) * acct.ie - (30) * acct.ig + (17) * acct.ii - (61) * acct.iv + (20) * ds + (8/51) * fee + (1024/51) * yd + (15/4) * acct.ic + (1/2) * bcap + refund
theorem uCCf {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)) :
 107*db+107*dp≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u68 2 (uB9G (by omega))
  simp only[EdgeRate70.due,u68] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap ds
  linear_combination cap + (107) * acct.ir - (107) * acct.ie - (63) * acct.ig + (66) * acct.ii - (129) * acct.iv + (42) * ds + (8) * acct.ic + bcap + (2) * refund
theorem uCCg {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)) :
 56*db+55*dp≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u69 1 (uB9H (by omega))
  simp only[EdgeRate70.due,u69] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (54) * acct.ir - (51) * acct.ie - (33) * acct.ig + (44) * acct.ii - (67) * acct.iv + (22) * ds + (47/5) * fee + (94/5) * yd + (17/4) * acct.ic + (1/2) * bcap + refund
theorem uCCW {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)) :
 51*db+50*dp≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund ∧
 6140*db+5424*dp≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6q 1 (uB80 (by omega))
  simp only[EdgeRate70.due,u6q] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (49) * acct.ir - (43) * acct.ie - (30) * acct.ig + (40) * acct.ii - (61) * acct.iv + (20) * ds + (26/3) * fee + (26/3) * yd + (15/4) * acct.ic + (3/8) * bcap + refund
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6r 0 (uB81 (by omega))
  simp only[EdgeRate70.due,u6r] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap ds
  linear_combination cap + (358) * acct.ik + (4708) * acct.ir - (4708) * acct.ie - (3222) * acct.ig + (716) * acct.ii - (4708) * acct.iv + (2148) * ds + (4708/3) * fee + (4708/3) * yd + (1611/4) * acct.ic + (179/4) * bcap
theorem uCCY {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)) :
 45*db+45*dp≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6t 1 (uB83 (by omega))
  simp only[EdgeRate70.due,u6t] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap ds
  linear_combination cap + (45) * acct.ir - (36) * acct.ie - (27) * acct.ig + (18) * acct.ii - (55) * acct.iv + (18) * ds + (9/8) * fee + (9/8) * yd + (7/2) * acct.ic + (3/8) * bcap + refund
theorem uCCZ {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)) :
 50*db+50*dp≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6u 1 (uB84 (by omega))
  simp only[EdgeRate70.due,u6u] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap ds
  linear_combination cap + (50) * acct.ir - (30) * acct.ie - (30) * acct.ig + (20) * acct.ii - (56) * acct.iv + (20) * ds + (15/4) * acct.ic + (1/2) * bcap + refund
theorem uCCa {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)) :
 35*db+35*dp≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6v 1 (uB85 (by omega))
  simp only[EdgeRate70.due,u6v] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap ds
  linear_combination cap + (35) * acct.ir - (33) * acct.ie - (21) * acct.ig - (43) * acct.iv + (14) * ds + (26) * fee + (11/4) * acct.ic + (1/4) * bcap + refund
theorem uCCX {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)) :
 70564*db+62376*dp≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6s 0 (uB82 (by omega))
  simp only[EdgeRate70.due,u6s] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap ds
  linear_combination cap + (4094) * acct.ik + (54188) * acct.ir - (62376) * acct.ie - (36846) * acct.ig + (81699) * acct.ii - (124752) * acct.iv + (24564) * ds + (18423/4) * acct.ic + (2047/4) * bcap
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA : EdgeRate70 :=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain t22|t22|t22:=t22
  ·linarith only[hh0,t22]
  ·obtain t15|t15:=t15
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t22,t23,t4,t5,t9]
   ·linarith only[t20,t22,t23]
   ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
   ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t22,t23,t4,t5,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t16|t16:=t16
   ·linarith only[bad,hh0,hh2,pos,t0,t10,t12,t13,t16,t5,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh4,t12,t16,t4]
    ·linarith only[bad,hh0,hh4,pos,t0,t10,t12,t13,t16,t2,t9]
private theorem uB8P (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8Q (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,t0,t10,t12,t14,t16,t17,t25,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,t0,t10,t12,t14,t16,t17,t25,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·linarith only[bad,hh4,pos,t0,t10,t12,t14,t16,t17,t2,t30]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,t0,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8R (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB8N (height:256≤h) : uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8O base cur height pos floor
 ·exact uB8P base cur height pos floor
 ·exact uB8Q base cur height pos floor
 ·exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93

section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9 : EdgeRate70 :=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8K (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t24,t29,t7,t9]
private theorem uB8L (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 173
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,t0,t10,t14,t16,t17,t2,t25,t31,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t2,t25,t30,t31,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,floor,t0,t10,t14,t16,t17,t2,t25,t31,t5,t7]
    ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t30]
    ·linarith only[bad,floor,t0,t10,t14,t17,t2,t25,t30,t31,t5,t7]
  ·linarith only[bad,floor,hh0,pos,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,hh0,pos,t10,t13,t14,t2,t25,t30,t31,t9]
 ·linarith only[bad,hh0,pos,t0,t10,t14,t16,t2,t25,t31,t9]
private theorem uB8M (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t24,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t2,t24,t27,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem uB8I (height:h=128) : ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8J base cur height pos floor
 ·exact uB8K base cur height pos floor
 ·exact uB8L base cur height pos floor
 ·exact uB8M base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end

section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7 : EdgeRate70 :=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB75 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t17,t2,t21,t23,t4,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge k 9
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh3,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,t16,t2,t20,t21,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
    ·obtain t20|t20|t20|t20:=t20
     ·linarith only[bad,hh3,t0,t10,t13,t16,t2,t20,t4,t9]
     ·linarith only[t20,t21,t23]
     ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
     ·linarith only[bad,hh3,t0,t11,t13,t16,t2,t20,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uB76 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 ·linarith only[bad,t0,t10,t11,t13,t14,t24,t25,t29,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t13,t2,t25,t29,t4,t6,t9]
private theorem uB77 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t17,t24,t25,t27,t30,t31,t5,t7]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t26,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 2
   ·obtain t30|t30|t30|t30:=t30
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t26,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh2,t10,t12,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[hh2,t1,t12,t13,t2,t30,t31,t4]
   ·obtain hh4|hh4:=lt_or_ge w 6
    ·obtain t29|t29:=t29
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
      ·linarith only[t17,t29,t31]
      ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t29,t31,t7]
     ·obtain hh7|hh7:=lt_or_ge k 5
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain t30|t30|t30|t30:=t30
        ·linarith only[bad,hh2,hh8,t0,t10,t12,t16,t24,t25,t26,t30,t31,t7]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t25,t26,t31,t7]
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t26,t30,t31,t7]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh4,hh8,t0,t10,t13,t24,t25,t30,t31,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge c 8
        ·obtain hh10|hh10:=lt_or_ge ((r-e)/2) 4
         ·obtain t30|t30|t30|t30:=t30
          ·linarith only[hh9,t16,t30,t31]
          ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t16,t2,t24,t30,t31,t7]
          ·linarith only[bad,hh7,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
          ·linarith only[hh10,hh8,t12,t13,t2,t30,t31,t4]
         ·linarith only[hh10,hh7,hh8,t12,t14,t2,t24,t7]
        ·obtain t17|t17|t17:=t17
         ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t17,t2,t24,t25,t31,t7]
         ·linarith only[bad,hh2,t0,t10,t12,t13,t14,t17,t2,t24,t25,t31,t7]
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain t30|t30|t30|t30:=t30
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t30,t31,t4]
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t26,t30,t31]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh7,hh8,t0,t10,t13,t25,t30,t31,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 4
        ·obtain t30|t30|t30|t30:=t30
         ·obtain t17|t17|t17:=t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[t17,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·obtain t17|t17|t17:=t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t14,t16,t17,t2,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·linarith only[bad,hh9,t0,t10,t12,t13,t24,t29,t30,t31,t4,t7,t8,t9]
         ·linarith only[hh8,hh9,t12,t13,t2,t30,t31,t4]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh9,t0,t10,t12,t14,t15,t16,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh7,hh9,t0,t10,t12,t14,t15,t16,t2,t29,t31]
    ·linarith only[bad,hh4,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uB78 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 12
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·linarith only[hh1,hh2,t1,t13,t18,t24,t28,t7,t8]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,hh1,hh2,t10,t11,t16,t18,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t10,t13,t23,t24,t25,t26,t28,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t10,t11,t13,t23,t24,t28,t4,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge w 22
     ·linarith only[bad,hh2,hh4,t10,t11,t13,t2,t23,t24,t28,t4,t8,t9]
     ·linarith only[hh1,hh4,t1,t18,t2,t28,t7]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t13,t18,t23,t24,t25,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 6
     ·linarith only[hh1,hh4,t12,t4]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh1,hh4,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB74 (height:h=4) : ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB75 base cur height pos floor
 ·exact uB76 base cur height pos floor
 ·exact uB77 base cur height pos floor
 ·exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
end
section
section
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2 : EdgeRate70 :=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem uDPJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain t27|t27:=t27
    ·linarith only[bad,t10,t14,t16,t17,t24,t26,t27,t31,t5,t7]
    ·linarith only[bad,t10,t14,t16,t17,t24,t26,t27,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t26,t3,t31,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t10,t14,t17,t2,t24,t25,t3,t30,t31,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain t27|t27:=t27
     ·linarith only[bad,t10,t14,t16,t17,t24,t26,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t26,t3,t31,t7]
   ·linarith only[t15,t17,t31]
   ·linarith only[bad,t10,t14,t15,t17,t2,t24,t25,t3,t31,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,t10,t14,t15,t16,t24,t27,t30,t31,t5,t7]
   ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t27,t30,t31,t7]
 ·linarith only[bad,t1,t10,t13,t2,t24,t25,t3,t30,t31,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t3,t30,t31,t7,t9]
private theorem uDPM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t1,t10,t13,t18,t2,t24,t25,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge e 1
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 23
    ·linarith only[hh1,hh2,hh3,t12]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t1,t10,t11,t16,t18,t2,t23,t24,t28,t3,t7,t8]
     ·linarith only[bad,hh1,t10,t14,t18,t2,t23,t24,t28,t3,t7,t8,t9]
     ·linarith only[bad,hh1,t10,t11,t13,t2,t23,t24,t28,t3,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·linarith only[bad,t1,t10,t11,t15,t16,t18,t2,t24,t28,t3,t7,t8]
      ·linarith only[bad,hh3,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,hh2,t1,t10,t11,t16,t18,t2,t23,t24,t28,t7,t8]
    ·linarith only[bad,hh1,hh2,t10,t18,t2,t23,t24,t25,t28,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t10,t11,t13,t2,t23,t24,t28,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,hh2,t1,t10,t11,t15,t16,t18,t2,t24,t28,t7,t8]
     ·obtain hh5|hh5:=lt_or_ge k 42
      ·obtain hh6|hh6:=lt_or_ge i 1
       ·linarith only[bad,hh1,hh2,hh5,hh6,t1,t10,t11,t15,t16,t23,t7]
       ·obtain hh7|hh7:=lt_or_ge k 41
        ·linarith only[bad,hh1,hh2,hh7,t1,t10,t11,t15,t16,t2,t23,t7]
        ·linarith only[bad,hh1,hh2,hh6,hh7,t10,t11,t15,t16,t2,t28]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh1,hh2,hh5,t0,t10,t11,t18,t24,t27,t28,t8,t9]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 23
        ·linarith only[hh5,hh7,t12,t13,t18,t24,t27,t28,t4]
        ·linarith only[bad,hh2,hh7,t10,t11,t12,t14,t15,t16,t23,t28,t7]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem uAR6 (height:h=16) : ur2.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPJ base cur height
 ·exact uDPK base cur height
 ·exact uDPL base cur height
 ·exact uDPM base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345

section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM4 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 49
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDM5 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDM6 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 obtain t26|t26:=t26
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t31,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
 ·obtain t30|t30|t30|t30:=t30
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
private theorem uDM7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 45
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t3,t7,t8,t9]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t27,t28,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t27,t28,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t27,t28,t7,t8]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh2,hh6,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uB9U (height:h=16) : uyM.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM4 base cur height
 ·exact uDM5 base cur height
 ·exact uDM6 base cur height
 ·exact uDM7 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1 : EdgeRate70 :=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem uDPF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 49
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 17
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 18
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t27,t30,t7]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem uDPI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 23
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t3,t7,t8]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t18,t23,t24,t3,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t3,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge k 42
     ·linarith only[bad,hh1,hh2,hh4,t1,t10,t11,t12,t16,t23,t24,t28,t7,t8]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh1,hh2,hh4,t0,t10,t11,t12,t18,t24,t27,t28,t8,t9]
      ·linarith only[bad,hh2,hh4,t0,t10,t11,t12,t13,t18,t24,t27,t28,t7,t9]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t3,t7,t8]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t18,t23,t24,t3,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t3,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t28,t3,t7,t8]
     ·linarith only[bad,hh2,t0,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uAR5 (height:h=16) : ur1.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPF base cur height
 ·exact uDPG base cur height
 ·exact uDPH base cur height
 ·exact uDPI base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
end
section
section
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm : EdgeRate70 :=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8E (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8F (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8G (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t26,t27,t31]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t16,t17,t2,t26,t31]
    ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t26,t27,t31]
      ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t26,t31,t4,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,floor,t10,t15,t17,t2,t25,t27,t31,t4,t5,t7]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t15,t16,t27,t30]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh3,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t26,t31,t4]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,floor,t10,t14,t15,t17,t2,t25,t27,t31,t4,t7]
      ·linarith only[bad,floor,pos,t10,t15,t16,t2,t25,t26,t31,t4,t7]
     ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t15,t16,t30,t4]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8H (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge k 167
  ·obtain hh4|hh4:=lt_or_ge i 1
   ·linarith only[bad,hh2,hh4,pos,t1,t10,t11,t13,t24,t28,t4,t7,t8,t9]
   ·obtain hh5|hh5:=lt_or_ge w 334
    ·linarith only[bad,hh4,hh5,pos,t10,t11,t13,t2,t24,t28,t4,t8,t9]
    ·linarith only[bad,hh5,pos,t1,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
  ·obtain t15|t15:=t15
   ·linarith only[bad,floor,pos,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
   ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 90
    ·linarith only[hh2,hh5,t12,t13,t18,t24,t28,t4,t8]
    ·linarith only[bad,hh5,pos,t0,t10,t11,t12,t14,t15,t16,t28,t4]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem uAuD (height:h=64) : uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8E base cur height pos floor
 ·exact uB8F base cur height pos floor
 ·exact uB8G base cur height pos floor
 ·exact uB8H base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94

section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo : EdgeRate70 :=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8f (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,floor,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t15,t16,t21,t22,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,floor,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,t0,t11,t13,t16,t19,t2,t20,t21,t23,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,floor,t0,t11,t13,t16,t19,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t5,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t16,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8g (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8h (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t26,t27,t31]
     ·linarith only[bad,pos,t0,t10,t14,t16,t17,t26,t27,t31,t4]
    ·linarith only[bad,floor,t0,t10,t16,t17,t2,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t31,t5]
    ·linarith only[bad,floor,t0,t10,t17,t25,t27,t30,t31,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain t26|t26:=t26
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,pos,t0,t10,t16,t17,t2,t26,t27,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,floor,t0,t10,t15,t17,t2,t25,t27,t31,t4,t7]
     ·linarith only[bad,floor,t10,t14,t15,t16,t2,t25,t26,t31,t4,t7]
    ·linarith only[bad,pos,t0,t10,t15,t16,t2,t27,t30,t31,t4]
  ·linarith only[bad,floor,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,t10,t13,t14,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8i (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 90
  ·linarith only[bad,hh1,pos,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh1,pos,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
   ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uAuF (height:h=32) : uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8f base cur height pos floor
 ·exact uB8g base cur height pos floor
 ·exact uB8h base cur height pos floor
 ·exact uB8i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
end
section
section
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn : EdgeRate70 :=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8W (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8X (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem uB8Y (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t25,t31,t4]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t25,t31,t4]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·linarith only[bad,pos,t0,t10,t16,t17,t2,t27,t30,t4]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8Z (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge e 1
  ·linarith only[bad,hh1,pos,t0,t10,t11,t13,t14,t18,t24,t7,t8,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 22
   ·linarith only[hh2,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh1,hh2,pos,t0,t10,t11,t12,t16,t18,t24,t27,t28,t7,t8]
    ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem uAuE (height:h=16) : uvn.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8W base cur height pos floor
 ·exact uB8X base cur height pos floor
 ·exact uB8Y base cur height pos floor
 ·exact uB8Z base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94

section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb : EdgeRate70 :=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8S (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t9]
    ·linarith only[bad,hh0,hh3,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uB8T (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uB8U (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31,t7]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t24,t30,t31,t4,t7]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uB8V (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[bad,hh1,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh1,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 43
    ·linarith only[bad,hh3,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t27,t28,t4,t7]
     ·linarith only[bad,hh1,t0,t10,t2,t23,t24,t25,t27,t4,t7,t9]
     ·linarith only[bad,hh3,t0,t10,t11,t13,t2,t23,t24,t27,t28,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 23
      ·linarith only[hh3,hh5,t12,t13,t18,t24,t27,t28,t4]
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t27,t28,t4,t7]
       ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem uAdw (height:h=16) : utb.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8S base cur height pos floor
 ·exact uB8T base cur height pos floor
 ·exact uB8U base cur height pos floor
 ·exact uB8V base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
end
section
section
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8 : EdgeRate70 :=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8A (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t19,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t19,t2,t20,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uB8B (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uB8C (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
 ·obtain t17|t17|t17:=t17
  ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
  ·linarith only[bad,t0,t10,t14,t16,t17,t24,t30,t31,t4,t5,t7]
  ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uB8D (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t10,t11,t14,t16,t18,t2,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t10,t13,t14,t18,t2,t24,t25,t28,t3,t7,t8,t9]
 ·linarith only[bad,t10,t11,t13,t14,t18,t2,t24,t28,t3,t7,t8,t9]
 ·linarith only[bad,t10,t11,t14,t16,t18,t2,t24,t25,t28,t3,t8,t9]
theorem uB79 (height:h=64) : ux8.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8A base cur height pos floor
 ·exact uB8B base cur height pos floor
 ·exact uB8C base cur height pos floor
 ·exact uB8D base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51

section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB : EdgeRate70 :=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8b (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·linarith only[bad,pos,t0,t10,t13,t15,t16,t21,t22,t4,t7,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·linarith only[bad,pos,t0,t10,t13,t16,t2,t22,t4,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8c (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t7,t9]
private theorem uB8d (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t30]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t7,t9]
private theorem uB8e (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t24,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem uB8a (height:h=32) : uyB.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8b base cur height pos floor
 ·exact uB8c base cur height pos floor
 ·exact uB8d base cur height pos floor
 ·exact uB8e base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
end
section
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8j {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (uB9K (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (uB74 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8q {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):up6 x db dp fund:=by
 have ext74:=uCCV ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (uB9R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;left;refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (uBUT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (uBUS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8r {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)):up6 x db dp fund:=by
 have ext74:=uCCb ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (uB9S (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;left;refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8s {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ y≤2560)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (uB9T (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70

section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8m {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):up6 x db dp fund:=by
 have ext74:=uCCY ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (uB9N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (uB8I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (uBUN (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (uB9j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8n {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCZ ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (uB9O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (uB9o (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8o {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):up6 x db dp fund:=by
 have ext74:=uCCa ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (uB9P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (uBUO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (uB9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8p {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (uB9Q (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (uB8N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (uBUP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (uBUQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (uBUR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70

section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8t {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)):up6 x db dp fund:=by
 have ext74:=uCCc ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (uB9U (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8u {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)):up6 x db dp fund:=by
 have ext74:=uCCd ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (uB9V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8v {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)):up6 x db dp fund:=by
 have ext74:=uCCe ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (uB9W (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (uB9y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8w {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)):up6 x db dp fund:=by
 have ext74:=uCCf ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (uB93 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70

section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8x {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)):up6 x db dp fund:=by
 have ext74:=uCCg ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (uB9X (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (uB8a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (uBUU (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (uB98 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8y {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 8448≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (uB9Y (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (uBUV (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (uCAD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8k {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)):up6 x db dp fund:=by
 have ext74:=uCCW ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (uB9L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (uB79 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (uBUK (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (uBUL (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyR 1 (uB9Z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyR] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8l {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCX ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (uB9M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (uBUM (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (uB9e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
end
end
end
end
end
end
end

import ProximityPrize.SubmissionBinaryLower.BinPack24
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqe71_0:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cqe71_1:_F:=(_p (_a (_s (_s (_m 2 _v2) _v1) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _cqe71_2:_F:=(_p (_s (_n 1) _v4))
private abbrev _cqe71_3:_F:=(_p (_s (_s _v0 _v4) (_m 2 _v11)))
private abbrev _cqe71_4:_F:=(_p (_s (_a (_m 2 _v11) _v4) _v0))
private abbrev _cqe71_5:_F:=(_p (_a _v8 _v3))
private abbrev _cqe71_6:_F:=(_p (_s _v5 (_m 4 _v3)))
private abbrev _cqe71_7:_F:=(_p (_a (_s _v9 _v5) (_m 4 _v3)))
private abbrev _cqe71_8:_F:=(_p (_s _v4 _v7))
private abbrev _cqe71_9:_F:=(_p (_s _v3 (_n 32)))
private abbrev _cqe71_10:_F:=(_p (_s (_n 32) _v3))
private abbrev _cqe71_11:_F:=(_p (_s _v3 (_n 64)))
private abbrev _cqe71_12:_F:=(_p (_s (_n 64) _v3))
private abbrev _cqe71_13:_F:=(_p (_s (_a _v0 _v6) _v1))
private abbrev _cqe71_14:_F:=(_al (_p _v1) (_p (_a _v2 _v1)))
private abbrev _cqe71_15:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v1))))
private abbrev _cqe71_16:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) (_m 3 _v3))) (_p (_s _v10 (_m 4 _v3))))))
private abbrev _cqe71_17:_F:=(_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) _v3)) (_bo (_p (_a (_s _v2 _v0) _v1)) (_p (_s (_s _v0 _v1) _v2)))))
private abbrev _cqe71_18:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v2 _v0) _v1) _v3))))
private abbrev _cqe71_19:_F:=(_p (_a _v2 _v6))
private abbrev _cqe71_20:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_p (_s (_m 4 _v3) _v5)))
private abbrev _cqe71_21:_F:=(_p (_a (_s _v2 _v0) _v1))
private abbrev _cqe71_22:_F:=(_p (_s (_s _v0 _v1) _v2))
private abbrev _cqe71_23:_F:=(_p (_a (_a (_s _v8 _v5) _v0) _v6))
private abbrev _cqe71_24:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p (_s _v8 (_m 6 _v3))) (_al (_p (_a (_a (_s (_s (_m 3 _v3) _v12) (_m 2 _v5)) _v1) _v0)) (_p (_a (_a (_s (_m 6 _v3) (_m 2 _v5)) _v0) _v6)))))
private abbrev _cqe71_25:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v3) _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 9 _v3))))))
private abbrev _cqe71_26:_F:=(_p (_a (_s (_s _v1 (_m 2 _v5)) _v12) _v0))
private abbrev _cqe71_27:_F:=(_p (_s (_s (_a (_m 2 _v5) _v12) _v0) _v1))
private abbrev _cqe71_28:_F:=(_p (_s (_s (_a (_m 2 _v0) _v6) (_m 4 _v7)) _v1))
private abbrev _cqe71_29:_F:=(_al (_p (_s _v5 (_m 12 _v3))) (_al (_p (_s (_m 4 _v3) _v5)) (_p (_s _v9 _v5))))
private abbrev _cqe71_30:_F:=(_al (_p (_g _v7)) (_p (_s _v0 (_n 2))))
private abbrev _cqe71_31:_F:=(_al (_p (_s _v0 (_n 2))) (_al (_p (_g _v0)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1)))))
private abbrev _cqe71_32:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v0)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v1)))
private abbrev _cqe71_33:_F:=(_al (_p (_s _v8 _v5)) (_p (_s (_a _v0 _v6) _v3)))
private abbrev _cqe71_34:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _cqe71_35:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 7 _v2) (_m 44 _v0)) (_m 51 _v4)) (_m 30 _v5)) (_m 58 _v6)) (_m 64 _v7)) (_m 20 _v8)) (_m 15 _v9)) (_m 4 _v10))))
private abbrev _cqe71_36:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 82 _v2) (_m 541 _v0)) (_m 623 _v4)) (_m 367 _v5)) (_m 800 _v6)) (_m 754 _v7)) (_m 245 _v8)) (_m 183 _v9)) (_m 41 _v10))))
private abbrev _cqe71_37:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 66 _v0)) (_m 76 _v4)) (_m 45 _v5)) (_m 79 _v6)) (_m 104 _v7)) (_m 30 _v8)) (_m 23 _v9)) (_m 5 _v10))))
private abbrev _cqe71_38:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s _v3 _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 5 _v3))))))
private abbrev _cqe71_39:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 18 _v2) (_m 118 _v0)) (_m 136 _v4)) (_m 81 _v5)) (_m 155 _v6)) (_m 175 _v7)) (_m 54 _v8)) (_m 133 _v4)) (_m 68 _v9)) (_m 9 _v10))))
private abbrev _cqe71_40:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 65 _v0)) (_m 75 _v4)) (_m 44 _v5)) (_m 96 _v6)) (_m 150 _v7)) (_m 30 _v8)) (_m 140 _v4)) (_m 22 _v9)) (_m 5 _v10))))
private abbrev _cqe71_41:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 5162 _v2) (_m 33754 _v0)) (_m 38916 _v4)) (_m 23229 _v5)) (_m 50000 _v6)) (_m 47115 _v7)) (_m 15486 _v8)) (_m 41953 _v4)) (_m 11615 _v9)) (_m 2581 _v10))))
private abbrev _cqe71_42:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v2) (_m 126 _v0)) (_m 137 _v4)) (_m 87 _v5)) (_m 175 _v6)) (_m 184 _v7)) (_m 58 _v8)) (_m 147 _v4)) (_m 44 _v9)) (_m 24 _v10))))
private abbrev _cqe71_43:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 878 _v2) (_m 5734 _v0)) (_m 6612 _v4)) (_m 3949 _v5)) (_m 6101 _v6)) (_m 8000 _v7)) (_m 2633 _v8)) (_m 8000 _v4)) (_m 1975 _v9)) (_m 439 _v10))))
private abbrev _cqe71_44:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 19912 _v2) (_m 130089 _v0)) (_m 150000 _v4)) (_m 89602 _v5)) (_m 73500 _v6)) (_m 300000 _v7)) (_m 59735 _v8)) (_m 300000 _v4)) (_m 44801 _v9)) (_m 9956 _v10))))
section ProofsTEdgeCost9x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe71_35) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_5) (_B 5 (_L _cqe71_3) (_L _cqe71_4)))) (_B 9 (_B 7 (_L (_p _v5)) (_B 8 (_L (_p (_g _v5))) (_L _cqe71_13))) (_B 11 (_B 10 (_L _cqe71_14) (_L _cqe71_15)) (_B 12 (_L _cqe71_0) (_L _cqe71_16))))) (_B 20 (_B 16 (_B 14 (_L _cqe71_17) (_B 15 (_L _cqe71_18) (_L _cqe71_9))) (_B 18 (_B 17 (_L _cqe71_10) (_L _cqe71_2)) (_B 19 (_L (_p _v0)) (_L _cqe71_19)))) (_B 23 (_B 21 (_L _cqe71_1) (_B 22 (_L (_p _v9)) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x112011101050216) (_J 13 (_J 9 (_V 12 0x12c551c51c44ffc45e03f7034902c048c2899607640314020500) (_V 12 0xb4541c526445203e1036902e2c25681cf00c300804f42810300)) (_J 13 (_J 12 (_V 13 0xf150711070f070d140c400b07081e072c040402730158160100) (_J 12 (_V 3 0x20f010d010c) (_J 12 (_J 10 (_V 13 0xf150711010f070c400a07081e072c0414030402330158160100) (_V 12 0xf153311010f070c400b0717330a1e07140304027a010100)) (_V 13 0xf150711030f070d040c400b07081e072c041403730158160100)))) (_J 14 (_C 2 0 (_V 12 0xf1510140912140e100d1e07330404020a01291866160100) (_J 10 (_V 11 0xf150711140e400a1e072c0404023a01071858160100) (_C 11 0 (_V 4 0x111010a0105021a) (_V 11 0xf15140e070d400b07191e07330404027a01661a0100)))) (_J 14 (_V 3 0x10f010e010d) (_V 3 0x10f010e0117)))))) 22 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t11,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDNP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDNQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe71_35) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_L (_p _v10)))) (_B 6 (_B 5 (_L _cqe71_3) (_L _cqe71_4)) (_B 7 (_L _cqe71_6) (_L _cqe71_8)))) (_B 12 (_B 10 (_B 9 (_L _cqe71_20) (_L _cqe71_7)) (_B 11 (_L _cqe71_29) (_L _cqe71_0))) (_B 14 (_B 13 (_L _cqe71_21) (_L _cqe71_22)) (_B 15 (_L _cqe71_23) (_L _cqe71_33))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe71_30) (_L _cqe71_24)) (_B 19 (_L _cqe71_9) (_L _cqe71_10))) (_B 22 (_B 21 (_L _cqe71_2) (_L (_p _v0))) (_B 23 (_L _cqe71_1) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L (_p _v9)) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 4 0x115011401050219) (_C 8 75 (_V 12 0xb4601c5804f4294c4128b0e070ca40731060c030e014f1a0300) (_C 1 33 (_C 11 25 (_C 8 76 (_V 13 0x3c61e85005c02927a0e070c400b5c0647050403661d8e1c071b0100) (_J 17 (_J 15 (_J 10 (_C 4 0 (_V 11 0x1c593c54f0381c303c28b426901c300d740404f429e0300) (_C 2 0 (_V 12 0xe858f03ce8303c28b426f810300ca00a647c947805f02990300) (_J 16 (_V 11 0x7144010140f050a0f092c0404033a01071f58190100) (_C 11 0 (_V 4 0x114011001050220) (_V 12 0x7160e143c0f070ca40b0f0a2d098b040c03013d0a0404582a00300))))) (_J 10 (_V 3 0x4120111010a) (_V 12 0x1c593c566451e0483c44f0381c32902cb428300c04042810300))) (_V 12 0x716991413120f114f0f3c0e070ca40b2d090c03b2010300)) (_J 17 (_J 8 (_J 15 (_J 10 (_C 4 0 (_V 11 0x1c593c54f0381c303c28b426901c300d740404f429e0300) (_C 2 0 (_V 12 0xe858f03ce8303c28b426f810300ca008947a647c05f02990300) (_J 16 (_V 11 0x7144010140f050a0f092c0404033a01071f58190100) (_C 11 0 (_V 4 0x114011001050220) (_V 12 0x7160e143c0f070ca40b0f0a2d098b040c03013d0a0404582a00300))))) (_J 10 (_V 3 0x412010a0108) (_V 12 0x1c593c5404f429478123c0e070c2d0a0f08a4070c035d010300))) (_V 12 0x716991413124f0f3c0e070ca40b2d090f080c03b2010300)) (_C 2 0 (_V 12 0x101609151411100c0f090f08330404030a01291e66190100) (_J 16 (_V 11 0x714141140100f090f082c0404033a01071e58190100) (_C 11 0 (_V 4 0x11401100105021f) (_V 12 0x7160e143c11070ca40b2d092d088b040c03013d0a04045829f0300))))) (_J 17 (_V 13 0x12c622c5ce858055c2945f128b11510d5807800614037401641d0500) (_V 13 0x2d180716014b0a52d0441c306c2e241c043828629050c033c1d521c0300))))) (_V 13 0xf143c130f0e070c400b0f09240404036b01481c071b051a0100)) (_V 12 0xa181f1666145013280e300d110b140908030d024f1b0200)))) 25 ⟨⟨⟨⟨⟨bad,t0⟩,⟨t1,t10⟩⟩,⟨⟨t12.1,t12.2⟩,⟨t13,t14⟩⟩⟩,⟨⟨⟨t15,t16⟩,⟨t17,t2⟩⟩,⟨⟨t24.1,t24.2⟩,⟨t25,t26⟩⟩⟩⟩,⟨⟨⟨⟨t27,t30⟩,⟨t31.1,t31.2⟩⟩,⟨⟨t4,t5⟩,⟨t7,t8⟩⟩⟩,⟨⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDNR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqe71_35) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_B 4 (_L (_p _v10)) (_L _cqe71_5)))) (_B 7 (_B 6 (_L _cqe71_6) (_L _cqe71_7)) (_B 8 (_L _cqe71_25) (_B 9 (_L _cqe71_0) (_L _cqe71_26))))) (_B 15 (_B 12 (_B 11 (_L _cqe71_27) (_L _cqe71_28)) (_B 13 (_L _cqe71_32) (_B 14 (_L _cqe71_34) (_L _cqe71_9)))) (_B 18 (_B 16 (_L _cqe71_10) (_B 17 (_L _cqe71_2) (_L _cqe71_1))) (_B 19 (_L (_p _v12)) (_B 20 (_L (_p _v9)) (_L _0)))))) (_J 7 (_V 13 0x6a121511012e0a4006c028e020c4b0b6a0972075a0678041803c8010600) (_J 7 (_V 13 0x1684da848544404b8290600e020c4b0b6a09780718051803c8010600) (_J 7 (_J 13 (_C 0 89 (_V 13 0xb44e6448e8466440052428e99095f07d8053c040c03280274140300) (_V 13 0x2d121d1101320a4008c028f010c0a34b424401d6819e010600c0414281cb140600)) (_V 13 0x4b133a11ff10070e8b0d8b0958085107800564041403cc010500)) (_V 13 0x5713831201b70a430c382832402e0c24fc1cc01ad010900c05202810900)))) 20 ⟨⟨⟨⟨bad,t0⟩,⟨t1,⟨t10,t11⟩⟩⟩,⟨⟨t13,t16⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,t25⟩,⟨t26,⟨t27,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t4,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9Y (height:h=32) : uyQ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNO base cur height
 ·exact uDNP base cur height
 ·exact uDNQ base cur height
 ·exact uDNR base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxr : EdgeRate70 :=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem uDPh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqe71_36) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_9))) (_B 19 (_B 18 (_L _cqe71_10) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0xe4c29603a30a5413942940c2b0a4817202900a910a38b83038d0289072b0a1c1324283cd020500) (_V 12 0x8942965215074d0a480de029006570a381e3828c06a90a24113428702df0a0dec083fe02810300)) (_J 14 (_J 13 (_V 13 0x2dc5948494841483bd4340bc828c5208016f0a1c0874284290205c00a0410e82970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 96 (_J 10 (_J 11 (_V 12 0x2dc5809bc2920110520d021d0a2c0bc828a5208016f0a1fd40ca4080b382810100) (_J 11 (_V 13 0x2dc5804414835482c0bc828a5208016f0a1c09bc284f503290202ce0a0413782970100) (_J 11 (_V 12 0x2dc5809bc2920110520d021d0a2c0bc828a026f0a2005bc287f5032902b1010100) (_V 12 0x2dc5804414835482c0bc828a016f0a1c09bc284f503290203200a0413782970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x2dc59484bd4440bc828a016f0a1c0874284f503290203200a05486010e82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x2dc58044148340bc828c5219016f0a1c09bc284f503290206120a04137829a0100)))) (_C 2 32 (_J 10 (_J 11 (_V 12 0x2dc5809bc2920110520e290d021d0a2c0bc828a5208016f0a1fd40c0b382810100) (_J 11 (_V 13 0x2dc5804414838a435482c0bc828a5208016f0a1c09bc284f50302ce0a0413782970100) (_J 11 (_V 12 0x2dc5809bc2920110520e290d021d0a2c0bc828a026f0a2005bc287f503b1010100) (_V 12 0x2dc5804414838a435482c0bc828a016f0a1c09bc284f50303200a0413782970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x2dc5948494444a4340bc828a016f0a1c0874284f50303200a05486010e82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x2dc5804414838a4340bc828c5219016f0a1c09bc284f50306120a04137829a0100))))))) (_J 15 (_C 2 0 (_V 12 0x5b829601790a57544c07a828f01790a380b7828704de0a114808075428103c70a6426f02970200) (_J 10 (_V 11 0x2dc59484bd43c0bc828a016f0a1c0874284290203200a05486410e82970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x2dc5bd43d48380bc828c521a016f0a1c09bc284290206120a04137829b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDPj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqe71_36) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L _cqe71_6)))) (_B 10 (_B 8 (_L _cqe71_8) (_B 9 (_L _cqe71_20) (_L _cqe71_7))) (_B 12 (_B 11 (_L _cqe71_29) (_L _cqe71_0)) (_B 13 (_L _cqe71_21) (_L _cqe71_22))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_23) (_B 16 (_L _cqe71_33) (_L _cqe71_30))) (_B 19 (_B 18 (_L _cqe71_24) (_L _cqe71_9)) (_B 20 (_L _cqe71_10) (_L _cqe71_2)))) (_B 25 (_B 23 (_B 22 (_L (_p _v0)) (_L _cqe71_1)) (_B 24 (_L (_p _v12)) (_L (_p _v9)))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115011401050219) (_C 1 33 (_J 17 (_J 15 (_J 10 (_C 1 0 (_J 16 (_V 11 0x2f20a43d43d4830f42adc2409bc284290303200a05486c13782990100) (_C 11 0 (_V 4 0x11401100105021c) (_V 11 0xf50f520c02f20a2cf42adc2409bc284290306120a04137829c521b0100))) (_V 12 0xc8029606400a500b7c28f054a0a36dc280894289010d0a11ec0c0ea8282086a0a6c08682990300)) (_J 10 (_V 3 0x4120111010a) (_V 12 0x148580f28295074d0a5016e0292b71102df0a3948301e3828b02250a29ec0c34642810300))) (_V 12 0x5216074d0a53b84adc440f2828f02df0a3948301e3828b02250a25ec0c253c2810300)) (_J 17 (_J 16 (_J 8 (_J 15 (_J 10 (_C 1 0 (_V 11 0x2f20a43d43d4830f42adc2409bc284290303200a05486c13782990100) (_V 12 0xc8029606400a500b7c28f054a0a36dc280894289010d0a11ec0c0ea8282086a0a6c08682990300)) (_J 10 (_V 3 0x412010a0108) (_V 12 0x148580f28295074d0a5016e0292078e0a400b7c28e520c02250a2adc21ec0c162c2810300))) (_V 12 0x5216074d0a53b8481e3829003ca0a3c0b7c28e520c02250a26dc21ec0c07042810300)) (_V 13 0x1485a905018480b7c291078e0a414830089428902280a201aa42847b03086a0a0435482990300)) (_C 11 0 (_V 4 0x11401100105021b) (_J 8 (_J 15 (_J 10 (_V 12 0x5216a41402df0a3d48301e3828bb70a02250a241aa42847b030ff80a04354829b0300) (_J 10 (_V 3 0x412010a0108) (_V 12 0x148581d3429405b80a480f2829002df0a3948301e3828b02250a2adc21ec0c34642810300))) (_V 12 0x52160edb0a53b8480f2828f02df0a3948300894289b708078e0a1dec0c07042810300)) (_V 13 0x1485a905018480b7c291520c078e0a2c089428902280a201aa42847b030ff80a04354829b0300)))) (_J 17 (_V 13 0x2dc6004a02972916026f0a500f8029201280a47d438093828b01d60a18a40c0ff8281ff1a0100) (_V 12 0xb718026f0a500430292017a0a47d43948300bc828b027a0a18a40c0e8c281521a0100)))) (_V 12 0x3d18bd16026f0a5007a0293f50e01280a34302de824a40c3808079429a0100))) 25 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t12.1⟩,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨⟨t30,t31.1⟩,⟨t31.2,t4⟩⟩⟩,⟨⟨⟨t5,t7⟩,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqe71_36) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_B 4 (_L (_p _v10)) (_L _cqe71_5)))) (_B 7 (_B 6 (_L _cqe71_6) (_L _cqe71_7)) (_B 8 (_L _cqe71_25) (_B 9 (_L _cqe71_0) (_L _cqe71_26))))) (_B 15 (_B 12 (_B 11 (_L _cqe71_27) (_L _cqe71_28)) (_B 13 (_L _cqe71_32) (_B 14 (_L _cqe71_34) (_L _cqe71_9)))) (_B 18 (_B 16 (_L _cqe71_10) (_B 17 (_L _cqe71_2) (_L _cqe71_1))) (_B 19 (_L (_p _v12)) (_B 20 (_L (_p _v9)) (_L _0)))))) (_J 7 (_V 13 0x3e0029202e20a44aba02903d6e0a39cc30297c28b0f800a2441102870cde0a1844e828402e20a0c8bf02811200) (_J 7 (_V 13 0x33782930f800a480b882912ae80a40366028e730c0a5f0a2c3e00289113a0a1c0d9828502e20a0c8bf02811200) (_J 7 (_J 13 (_C 0 89 (_V 13 0x894293086a0a480c80291074d0a40532c28e086a0a2415282870c870a140b7c2847b0303aa0a081d742940300) (_V 13 0x17048e84409bc290047b0a3c082828d5c092207b706f504290302720a04067c2940100)) (_V 13 0x2dc4e344409bc2900f0e01550a340554289be08c807013b0a17d410a40c08dc2810100)) (_V 13 0x3d04c05c029204a00a4007c828e1f0c01790a2c05c0289a4077a0601ea0a11480c10b02810200)))) 20 ⟨⟨⟨⟨bad,t0⟩,⟨t1,⟨t10,t11⟩⟩⟩,⟨⟨t13,t16⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,t25⟩,⟨t26,⟨t27,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t4,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUV (height:h=32) : uxr.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPh base cur height
 ·exact uDPi base cur height
 ·exact uDPj base cur height
 ·exact uDPk base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70

section ProofsTEdgeCost11x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqe71_37) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x1cc59ac56985005f0292b410014a0a39703006d4289e107960319020500) (_V 12 0x45160a15e4126c10c60e01100a3340261c1d680c3c08077c2810300)) (_J 14 (_J 13 (_V 13 0x17160a120a100a0e1e0d680c0a082d0742040502ad0184170100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 192 (_J 10 (_J 11 (_V 11 0x17164c120a0d420b680a0a082d071e03050245010100) (_J 11 (_V 12 0x17160a0d0a0b680a0a082d074c041e030502450198170100) (_J 11 (_V 11 0x17164c120a0d420b680a4c082d071e03050203010100) (_V 11 0x17160a0d0a0b680a2d074c041e0305024f0198170100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x17160a121e11680a2d0742041e0305024f010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x17160a0d680c0a192d074c041e030502b701981a0100)))) (_C 2 64 (_J 10 (_J 11 (_V 11 0x17164c120a0e050d420b680a0a082d071e0345010100) (_J 11 (_V 12 0x17160a0e050d0a0b680a0a082d074c041e03450198170100) (_J 11 (_V 11 0x17164c120a0e050d420b680a4c082d071e0303010100) (_V 11 0x17160a0e050d0a0b680a2d074c041e034f0198170100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x17160a120a11050d680a2d0742041e034f010a1884170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x17160a0e050d680c0a192d074c041e03b701981a0100))))))) (_J 15 (_C 2 0 (_V 12 0x17161a1510131e0f1a0e2d074c0405020101441998170100) (_J 10 (_V 11 0x17160a121e0f680a2d07420405024f010a1984170100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x17161e0f0a0e680c0a1a2d074c040502b701981b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMa (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqe71_37) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L _cqe71_6)))) (_B 10 (_B 8 (_L _cqe71_8) (_B 9 (_L _cqe71_7) (_L _cqe71_29))) (_B 12 (_B 11 (_L _cqe71_0) (_L _cqe71_21)) (_B 13 (_L _cqe71_22) (_L _cqe71_23))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_30) (_B 16 (_L _cqe71_24) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_1)))) (_B 24 (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_C 1 66 (_C 8 154 (_V 12 0x1716b4127c104c0d0a0b68071f06050303012e190a180100) (_J 15 (_J 9 (_V 13 0xa146e120c105a0d0a0b01100a2860251421d8103c0c0614281ec170300) (_J 9 (_V 3 0x410010f0109) (_V 12 0xa14761301f40a4b0040603d6834282d142404402870f0375010300))) (_J 15 (_C 1 0 (_J 14 (_J 9 (_V 13 0x2851b8483040044028e5a0d0a0b1809450876040f037501ec170300) (_J 9 (_V 11 0x1e0f680e0a0b160917084c0405034f010a1a98170100) (_V 12 0x2852384f904a4040603c044028e420d0a0b45090f038d010300))) (_C 11 0 (_V 4 0x112010e0105021b) (_J 9 (_V 13 0xa146e120c105a0d0a0b01100a2860251421d8103c0c0614281ec1b0300) (_J 9 (_V 11 0x1e0f0a0b680a160917084c040503b701981b0a1a0100) (_V 12 0xa1401f40a4a4040603e38390834282d142404402870f038d010300))))) (_J 9 (_V 13 0x991402040a4870434837b031d028e026842040108c0c061429a20170700) (_J 9 (_V 12 0x4f149e125a0f800c4209450846040f030402cf1a8c170300) (_V 12 0x171408134c123010080f160d240c0c0a170905033b1a0100)))) (_J 15 (_V 13 0x7316d0155614017c0a4a3043403de832c02afc18640c04e428196190500) (_V 12 0x1716b4121c114c0f0a0b68076b06050303011e190a180100))))) (_V 12 0x81617144c123c111e0d240c140a0f08050308023b180100))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t12.1⟩,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨⟨t2,t24.1⟩,⟨t24.2,t25⟩⟩⟩⟩,⟨⟨⟨t27,⟨t30,t31.1⟩⟩,⟨⟨t31.2,t4⟩,⟨t5,t7⟩⟩⟩,⟨⟨t8,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMb (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqe71_37) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqe71_5)) (_B 6 (_L _cqe71_3) (_L _cqe71_4)))) (_B 10 (_B 8 (_L _cqe71_6) (_B 9 (_L _cqe71_8) (_L _cqe71_7))) (_B 12 (_B 11 (_L _cqe71_25) (_L _cqe71_0)) (_B 13 (_L _cqe71_26) (_L _cqe71_27))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_28) (_B 16 (_L _cqe71_32) (_L _cqe71_34))) (_B 19 (_B 18 (_L _cqe71_11) (_L _cqe71_12)) (_B 20 (_L _cqe71_2) (_L _cqe71_1)))) (_B 24 (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 10 (_V 13 0x130543c53904c05082913d0e4c0c080b560a45095a040f038b010300) (_J 10 (_V 13 0x45164c150f14ec1344113d0e4c0c5a0a080811070f0383010300) (_J 10 (_C 0 178 (_V 9 0x31501140e11030c030b020a060707020517) (_C 6 0 (_C 0 179 (_V 9 0x31501140e11030c020a0607040205190318) (_J 16 (_V 13 0xb1507144c138e124c100b0c040a17091e0405033a0133190100) (_C 11 89 (_V 4 0x1130106021b0119) (_V 14 0x71419138e120b100b0c4c0b040a170933051e0405038601661b0100)))) (_V 13 0xb1507144c138e120b0c4c0b040a17091e040503861833170100))) (_V 13 0x8a16b815029c0a4c0420291080fea0eb80c5a0a4509010e0a10b40c06d42810900)))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13,⟨t14,t16⟩⟩,⟨⟨t18,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨⟨t28.1,t28.2⟩,⟨t4,t7⟩⟩⟩,⟨⟨t8,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9M (height:h=64) : uyF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMY base cur height
 ·exact uDMZ base cur height
 ·exact uDMa base cur height
 ·exact uDMb base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxi : EdgeRate70 :=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem uDOT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 exact _go 30 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 102623 _v2) (_m 675697 _v0)) (_m 778316 _v4)) (_m 461795 _v5)) (_m 1000000 _v6)) (_m 942298 _v7)) (_m 307865 _v8)) (_m 230898 _v9)) (_m 51311 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x4676e839611c2ca0e545f6ff03943b617c0e487040e0390338d350e3b646828c454fff0e248cedbc387177cfd0e0c0fa8ac3820500) (_V 12 0x2a47583960190df0e548e839039210d6880e407bb94c38e24df120e3081fcc83891523a90e1c385f2c38302594d0e0937ccd43810300)) (_J 14 (_J 13 (_V 13 0x385f20e5806436c3920190df0e4006437c38e04b2990e3439836838c0190df0e201c2f8c3870a4f710e1321bc2821c123b0e04527b883970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 192 (_J 10 (_J 11 (_V 12 0x385f20e582f813039204100190df0e34293dc438b0e60da0e2806437c388070be30e1c12ca64383c86f0a0836c5843810100) (_J 11 (_V 13 0xe17c839604100190df0e3406436c38b0e60da0e2806437c388070be30e1c2f813038404b2990e0f21bc2820db1610e045f02603970100) (_J 11 (_V 12 0x385f20e582f813039204100190df0e34293dc438b0e60da0e282f8140388070be30e1c12ca64383c86f0a080d87c03810100) (_V 13 0x385f20e58104006437c38d0190db0e2c39836838a0408070be30e1c2f813038404b2990e0f21bc2820f423c0e045f02603970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0xe17c83960190db0e4812ca643910e60da0e281c2f8c3870a4f710e1012ca64383c86f0a083d09003810190df0e60527b883970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0x385f20e58104006437c38d0e60da0e3006437c399040a070be30e1c2f813038404b2990e0f21bc2821da31a0e045f026039a0100)))) (_C 2 64 (_J 10 (_J 11 (_V 12 0x385f20e582f813039202100190df0e3b21bc28d0a4f710e2c39836838a0190df0e201c2f8c38704b2990e0c36c5843810100) (_J 11 (_V 13 0xe17c839602100190df0e3b21bc28d0190db0e2c39836838a0190df0e201c2f8c3870be04c0e1012ca643830db1610e045f02603970100) (_J 11 (_V 12 0x385f20e582f813039202100190df0e3b21bc28d0a4f710e2c39836838a0be0500e201c2f8c38704b2990e0c0d87c03810100) (_V 13 0x385f20e58084006437c38ec86f0a3406436c38b0e60da0e2810201c2f8c3870be04c0e1012ca643830f423c0e045f02603970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0xe17c83960190db0e48064374391c86f0a3439836838a070be30e1c293dc438404b2990e0c3d09003810190df0e60527b883970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0x385f20e58084006437c38ec86f0a3439836838c0190df0e6410281c2f8c3870be04c0e1012ca643831da31a0e045f026039a0100))))))) (_J 15 (_C 2 0 (_V 12 0x1c2f9039607306d0e54103adc3930965320e3c1cc1b438e0e17c60e1c5f02603840190de0e0823cce4381126f890e64be04c03970200) (_J 10 (_V 11 0x385f20e5806436c39204b2990e3c39836838a070be30e1c293dc4384c86f0a083d09003810190df0e64527b883970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 12 0x385f20e58085412ca6438f0190db0e3839834838c0190d90e681c2f8c3870be04c0e1321bc2821da30c0e045f026039b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 67
  ·obtain t26|t26:=t26
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t30|t30|t30|t30:=t30
     ·obtain t17|t17|t17:=t17
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh3,hh7,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t27,t30,t31,t7]
       ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t30,t31]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
     ·clear * - hh3 t0 t10 t13 t2 t24 t26 t30 t31 t4 t8 t9 bad; omega
     ·linarith only[bad,hh3,t0,t10,t13,t2,t24,t26,t30,t31,t4,t9]
    ·obtain t30|t30|t30|t30:=t30
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,hh3,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t30,t31,t4,t7]
      ·linarith only[bad,hh3,t0,t10,t17,t24,t25,t30,t31,t4,t5,t7]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t24,t25,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDOW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh3|hh3:=lt_or_ge i 1
   ·obtain hh4|hh4:=lt_or_ge r 180
    ·linarith only[hh3,hh4,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·clear * - t0 t10 t11 t16 t18 t2 t23 t24 t28 t4 t7 t8 bad; omega
     ·linarith only[bad,hh4,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·clear * - t0 t10 t11 t15 t16 t18 t2 t24 t28 t4 t7 t8 bad; omega
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh4,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 90
        ·linarith only[hh4,hh8,t12,t4]
        ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
   ·linarith only[bad,hh1,hh3,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uBUM (height:h=64) : uxi.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOT base cur height
 ·exact uDOU base cur height
 ·exact uDOV base cur height
 ·exact uDOW base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70

section ProofsTEdgeCost10x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 18 _v2) (_m 118 _v0)) (_m 136 _v4)) (_m 81 _v5)) (_m 155 _v6)) (_m 175 _v7)) (_m 54 _v8)) (_m 133 (_n 0))) (_m 68 _v9)) (_m 9 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x1540a5b0854049029402a80a480500290024e0a398c300c4028901950a1c04382832d020500) (_V 12 0x11058185620490041d83a5c31f025441cd80c240804802810100)) (_J 14 (_J 13 (_V 13 0x11058484848404838d836bc304821441dd810240804e0281ec170100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 192 (_J 10 (_J 11 (_V 11 0x44168812120d760baf0a120851073603090289010100) (_J 11 (_V 12 0x110584834482ebc284821441e2010d80c240a240404402970100) (_J 11 (_V 11 0x44168812120d760baf0a880851073603090213010100) (_V 11 0x110584834482ebc29441e2010d80c240a6c0404402970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x441612123611af0a51077604360309029b011218ec170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x4416120daf0c12195107880436030902014a0a04044029a0100)))) (_C 2 64 (_J 10 (_J 11 (_V 11 0x44168812120e090d760baf0a12085107360389010100) (_J 11 (_V 12 0x1105848382434482ebc284821441e2010d80e240404402970100) (_J 11 (_V 11 0x44168812120e090d760baf0a88085107360313010100) (_V 11 0x1105848382434482ebc29441e2010d80e6c0404402970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x441612121211090daf0a5107760436039b011218ec170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x4416120e090daf0c1219510788043603014a0a04044029a0100))))))) (_J 15 (_C 2 0 (_V 12 0x440296af156713d80faf0e01440a1c088028424025f0101c50a6411002970400) (_J 10 (_V 11 0x44161212360faf0a5107760409029b011219ec170100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x4416360f120eaf0c121a510788040902014a0a04044029b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqe71_39) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_B 4 (_L _cqe71_3) (_L _cqe71_4)))) (_B 8 (_B 6 (_L _cqe71_6) (_B 7 (_L _cqe71_8) (_L _cqe71_20))) (_B 9 (_L _cqe71_7) (_B 10 (_L _cqe71_0) (_L _cqe71_21))))) (_B 17 (_B 14 (_B 12 (_L _cqe71_22) (_B 13 (_L _cqe71_23) (_L _cqe71_30))) (_B 15 (_L _cqe71_24) (_B 16 (_L _cqe71_11) (_L _cqe71_12)))) (_B 20 (_B 18 (_L _cqe71_2) (_B 19 (_L (_p _v0)) (_L _cqe71_1))) (_B 21 (_L (_p _v12)) (_B 22 (_L (_p _v9)) (_L _0)))))) (_J 14 (_V 12 0x61346129a11380f290e360c060a44089706090253010100) (_J 14 (_C 11 (-1) (_V 4 0x112011101040216) (_J 13 (_J 7 (_V 12 0x61346120311380f970d360c060a44082907090253010100) (_V 12 0x6137912360e970d060a44080d0703030902890106160100)) (_J 7 (_V 12 0x6130311380f460d360c060a9709440829070902ea010100) (_V 11 0x184c0c44d839f034182a5c251020341c240804802810100)))) (_J 14 (_V 13 0x44152a1414136211660f2a0e360c160b5f063905090229010100) (_V 12 0x441506139a11200f460e360c060a9706710509020d010100)))) 22 ⟨⟨⟨⟨bad,t0⟩,⟨t10,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13,⟨t14,t15⟩⟩,⟨t16,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe71_39) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqe71_5) (_L _cqe71_3)))) (_B 9 (_B 7 (_L _cqe71_4) (_B 8 (_L _cqe71_6) (_L _cqe71_8))) (_B 11 (_B 10 (_L _cqe71_7) (_L _cqe71_25)) (_B 12 (_L _cqe71_0) (_L _cqe71_26))))) (_B 19 (_B 16 (_B 14 (_L _cqe71_27) (_B 15 (_L _cqe71_28) (_L _cqe71_32))) (_B 17 (_L _cqe71_11) (_B 18 (_L _cqe71_12) (_L (_p _v4))))) (_B 22 (_B 20 (_L _cqe71_2) (_B 21 (_L _cqe71_1) (_L (_p _v12)))) (_B 24 (_B 23 (_L (_p _v9)) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_J 10 (_V 13 0x6860a540510294461329880a404c3c138c28e06860a302bb028a09900a241e6028401440a0c32f82812400) (_J 10 (_V 13 0x9900a581a1829501440a51184c15c0290130f04e30a381a1828c07980a28057028701440a0c32f82812400) (_J 10 (_C 0 178 (_V 9 0x31501140e10030c030b020a060707020517) (_C 6 0 (_C 11 89 (_V 11 0x315011405130e10030c020a0607050604020a190318) (_V 14 0x14582454245004c8291090c210b3f096a086d0536040903a101da190100)) (_V 13 0x51609150914031301320a4424322c2cfc24d810240c042c2986d170100))) (_V 13 0x78c0a5815982954a1207200a416c3c189c28e05660a300a2028a02040a241e6028401440a0c37782812400)))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨⟨t16,t18⟩,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨t28.1,⟨t28.2,t3⟩⟩⟩,⟨⟨t4,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9L (height:h=64) : uyE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMU base cur height
 ·exact uDMV base cur height
 ·exact uDMW base cur height
 ·exact uDMX base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxg : EdgeRate70 :=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem uDOL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 65 _v0)) (_m 75 _v4)) (_m 44 _v5)) (_m 96 _v6)) (_m 150 _v7)) (_m 30 _v8)) (_m 140 (_n 0))) (_m 22 _v9)) (_m 5 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x1b85aac54845005dc292af1001450a39083007c0289dc07960319020500) (_V 12 0x42160a15e1126910c30e019a0a333426101d680c3c080a702810300)) (_J 14 (_J 13 (_V 13 0x16160a120a100a0e1e0d960c0a082c0741040502ec0182170100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 192 (_J 10 (_J 11 (_V 11 0x16164b120a0d410b960a0a082c071e03050256010100) (_J 11 (_V 12 0x16160a0d0a0b960a0a082c074b041e030502560196170100) (_J 11 (_V 11 0x16164b120a0d410b960a4b082c071e03050215010100) (_V 11 0x16160a0d0a0b960a2c074b041e030502600196170100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x16160a121e11960a2c0741041e03050260010a1882170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x16160a0d960c0a192c074b041e030502f601961a0100)))) (_C 2 64 (_J 10 (_J 11 (_V 11 0x16164b120a0e050d410b960a0a082c071e0356010100) (_J 11 (_V 12 0x16160a0e050d0a0b960a0a082c074b041e03560196170100) (_J 11 (_V 11 0x16164b120a0e050d410b960a4b082c071e0315010100) (_V 11 0x16160a0e050d0a0b960a2c074b041e03600196170100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x16160a120a11050d960a2c0741041e0360010a1882170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x16160a0e050d960c0a192c074b041e03f601961a0100))))))) (_J 15 (_C 1 0 (_J 10 (_V 11 0x16161e0f0a0e960a2c074b04050260010a1996170100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x16161e0f0a0e960c2c074b040502f601961b0a190100))) (_V 12 0x9a16f61501ec0a4b483c0698298420c01340a1c84108c080a7029942170700)) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDON (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe71_40) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqe71_6))) (_B 6 (_B 5 (_L _cqe71_8) (_L _cqe71_7)) (_B 7 (_L _cqe71_29) (_B 8 (_L _cqe71_0) (_L _cqe71_21))))) (_B 14 (_B 11 (_B 10 (_L _cqe71_22) (_L _cqe71_23)) (_B 12 (_L _cqe71_24) (_B 13 (_L _cqe71_11) (_L _cqe71_12)))) (_B 16 (_B 15 (_L _cqe71_2) (_L (_p _v0))) (_B 17 (_L _cqe71_1) (_B 18 (_L (_p _v12)) (_L (_p _v9))))))) (_J 11 (_J 6 (_V 12 0x2841cc3c6031682828235c1c601908170c103c0805fc2810300) (_J 6 (_V 3 0x40c010b0106) (_V 12 0x2841cc3f0030602d682828235c1d081b0c103c0805fc2810300))) (_J 11 (_J 6 (_V 12 0x2841cc3f5c386031682828206019081406682840f02a8010300) (_J 6 (_V 12 0x2843343c3031682c28235c1d081908170c103c0807642810300) (_V 12 0x28422c3e4030602d082828235c1d081b0c103c08065c2810300))) (_J 11 (_V 13 0x161217110b103b0c170b1e0a0c0929074104200305024a010100) (_V 12 0x1084828435c38f831cc2d682828200668284bc030f0235010300)))) 19 ⟨⟨⟨⟨bad,t0⟩,⟨t10,t13⟩⟩,⟨⟨t14,t16⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,t25⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,t5⟩,⟨t7,⟨t8,t9⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe71_40) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqe71_5))) (_B 6 (_B 5 (_L _cqe71_6) (_L _cqe71_8)) (_B 7 (_L _cqe71_7) (_B 8 (_L _cqe71_25) (_L _cqe71_0))))) (_B 13 (_B 11 (_B 10 (_L _cqe71_26) (_L _cqe71_27)) (_B 12 (_L _cqe71_28) (_L _cqe71_11))) (_B 15 (_B 14 (_L _cqe71_12) (_L (_p _v4))) (_B 16 (_L _cqe71_1) (_B 17 (_L (_p _v12)) (_L (_p _v9))))))) (_J 7 (_V 13 0x1910050f0f0e6a0c140b19091c07160632051e0305023d010100) (_J 7 (_V 13 0x16111910050f0f0e180c140b19091e073205060405023d010100) (_J 7 (_V 13 0x16112910110f020c290911081807410526041e0305023e010100) (_V 13 0x2c113710550e5c0c550b37091e0716066e055a030f02cb010300)))) 18 ⟨⟨⟨⟨bad,t0⟩,⟨t10,t11⟩⟩,⟨⟨t13,t14⟩,⟨t16,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,t24.2⟩,⟨t25,t28.1⟩⟩,⟨⟨t28.2,t3⟩,⟨t7,⟨t8,t9⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUK (height:h=64) : uxg.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOL base cur height
 ·exact uDOM base cur height
 ·exact uDON base cur height
 ·exact uDOO base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxh : EdgeRate70 :=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem uDOP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear * - hn;omega
 exact _go 25 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 5162 _v2) (_m 33754 _v0)) (_m 38916 _v4)) (_m 23229 _v5)) (_m 50000 _v6)) (_m 47115 _v7)) (_m 15486 _v8)) (_m 41953 (_n 0))) (_m 11615 _v9)) (_m 2581 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_11))) (_B 19 (_B 18 (_L _cqe71_12) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x38b6c296e3570a5404c59839402f8140e480593303900293420e382b6c28c0376990e240716c4387012e760e0cc9a42820500) (_V 12 0x22074296142a0a54072030392d6140a40062e3838e01d7790e30067ee03890110370e1ed5e82831e3f0a080f93ac3810300)) (_J 14 (_J 13 (_V 13 0x2d5f0a5850a8292142a0a4050a828e3c7e0a36e02c28c142a0a216af428783da0a1028542820167310e04041ed03970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 192 (_J 10 (_J 11 (_V 11 0x2d5f0a5a6010292142a0a360f6828bb80b0a2850a82885abd0a1cf1f82830a150a0abc982810100) (_J 11 (_V 12 0xb57c296142a0a3450a828bb80b0a2850a82885abd0a1e60102843c7e0a0c2854282af260a0404c0203970100) (_J 11 (_V 11 0x2d5f0a5a6010292142a0a360f6828bb80b0a2a60102885abd0a1cf1f82830a150a08ad302810100) (_V 11 0x2d5f0a5850a828d142a0a2ee02c28a5abd0a1e60102843c7e0a0c2854282c3500a0404c0203970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0xb57c296142a0a48f1f8291b80b0a296af428783da0a10f1f82830a150a0b0d40281142a0a60041ed03970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x2d5f0a5850a828db80b0a3050a82995abd0a1e60102843c7e0a0c2854282017b5b0e0404c02039a0100)))) (_C 2 64 (_J 10 (_J 11 (_V 11 0x2d5f0a5a6010292142a0a38285428d83da0a2ee02c28a142a0a216af42873c7e0a0ebc982810100) (_J 11 (_V 12 0xb57c296142a0a38285428d142a0a2ee02c28a142a0a216af428798040a10f1f8283af260a0404c0203970100) (_J 11 (_V 11 0x2d5f0a5a6010292142a0a38285428d83da0a2ee02c28a98040a216af42873c7e0a0cad302810100) (_V 11 0x2d5f0a5850a828e0a150a3450a828bb80b0a296af428798040a10f1f8283c3500a0404c0203970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0xb57c296142a0a4850a82910a150a36e02c28a5abd0a1e0f682843c7e0a0f0d40281142a0a60041ed03970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x2d5f0a5850a828e0a150a36e02c28c142a0a656af428798040a10f1f8283017b5b0e0404c02039a0100))))))) (_J 15 (_C 2 0 (_V 12 0x2d5f0296b80b0a559d8c293f1f80a3ee02c28e016af40e1c09804038428540a0b947c28101d7790e641300803970400) (_J 10 (_V 11 0x2d5f0a5850a82923c7e0a3ee02c28a5abd0a1e0f682840a150a0b0d40281142a0a64041ed03970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x2d5f0a58f1f828f142a0a3ae02c28c142a0a696af428798040a102854282017b5b0e0404c02039b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqe71_41) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_6) (_B 5 (_L _cqe71_8) (_L _cqe71_20)))) (_B 9 (_B 7 (_L _cqe71_7) (_B 8 (_L _cqe71_29) (_L _cqe71_0))) (_B 10 (_L _cqe71_21) (_B 11 (_L _cqe71_22) (_L _cqe71_23))))) (_B 18 (_B 15 (_B 13 (_L _cqe71_33) (_B 14 (_L _cqe71_30) (_L (_p _v4)))) (_B 16 (_L _cqe71_24) (_B 17 (_L _cqe71_11) (_L _cqe71_12)))) (_B 21 (_B 19 (_L _cqe71_2) (_B 20 (_L (_p _v0)) (_L _cqe71_1))) (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_C 0 101 (_J 12 (_J 15 (_J 7 (_J 13 (_V 12 0x142a0a53a8f82930c1001b3e20e36d5e828b142a0a24b580287881d0a188e5c2841e3f0a08055fe03810300) (_V 12 0x142a0a503040067ee038db57a0a3050a828901b3e20e20b580287881d0a188e5c2841e3f0a080f05503810300)) (_J 7 (_V 3 0x410010f0107) (_V 12 0x50a8294ea3e0a4c05ac003902d600a3ed5e828b142a0a2406cf88388881d0a1c8e5c2841e3f0a080c2f683810300))) (_J 15 (_J 5 (_J 7 (_J 13 (_V 12 0x142a0a53a8f82930c1001b3e20e36d5e828b142a0a24b580287881d0a188e5c2841e3f0a08055fe03810300) (_V 12 0x142a0a503040067ee038db57a0a3050a828901b3e20e20b580287881d0a188e5c2841e3f0a080f05503810300)) (_J 7 (_V 3 0x41001070105) (_V 12 0x50a8294ea3e0a4c05ac00390b57a0a2c50a828901b3e20e2220742872d600a148e5c2841e3f0a080c2f683810300))) (_J 13 (_V 11 0x142a0a50067ee0393b57a0a3c06cf8838d142a0a262074286881a0a148e5c2841e3f0a080835c83810300) (_V 11 0x142a0a52d5e828f019fb80e3450a828901b3e20e222074286881a0a148e5c2841e3f0a080f05503810300))) (_J 15 (_V 13 0xe2db0a58067ee0395ac2e0a501706b0390019fb80e3c04b9d838cf38a0a2ab0b82883b510a100aa0d438332690a0809e0d03810500) (_V 12 0x22074296142a0a5006cf8839201d47c0e40067ee038fb57a0a3050a828901d7790e100b92cc3831e3f0a09b6e82810300)))) (_J 15 (_V 12 0x50a829434ca0a40b58028fea3e0a32d5e828b142a0a2406cf88388881d0a188e5c2841e3f0a080886703810300) (_J 15 (_V 12 0x50a8294076a0a40b58028f01179e0e32206828b142a0a2406cf88388881d0a188e5c2841e3f0a080886703810300) (_J 15 (_V 13 0x881d0a58055fe039586d20a501533903900157f80e3c5af828eb57a0a2f449828a0cd90a100954cc3831e3f0a08054c283970300) (_V 12 0x22074296142a0a5012b300390030bda0e3ed5e828b142a0a2406cf8838823970a1016f3dc3831e3f0a080886703970300))))) (_V 12 0xb580296142a0a5005abd0391b57a0a2c50a828901b3e20e216af428623970a1078fc282030bda0e07a8f82970300)) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t13,⟨t14,t15⟩⟩⟩,⟨⟨t16,⟨t17,t2⟩⟩,⟨t24.1,⟨t24.2,t25⟩⟩⟩⟩,⟨⟨⟨t26,⟨t27,t3⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 exact _go 28 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe71_41) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_L (_p _v10)))) (_B 6 (_B 5 (_L _cqe71_5) (_L _cqe71_3)) (_B 7 (_L _cqe71_4) (_L _cqe71_6)))) (_B 12 (_B 10 (_B 9 (_L _cqe71_8) (_L _cqe71_20)) (_B 11 (_L _cqe71_7) (_L _cqe71_25))) (_B 14 (_B 13 (_L _cqe71_0) (_L _cqe71_38)) (_B 15 (_L _cqe71_26) (_L _cqe71_27))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe71_28) (_L _cqe71_32)) (_B 19 (_L _cqe71_34) (_L _cqe71_11))) (_B 22 (_B 21 (_L _cqe71_12) (_L (_p _v4))) (_B 23 (_L _cqe71_2) (_L _cqe71_1)))) (_B 28 (_B 26 (_B 25 (_L (_p _v12)) (_L (_p _v9))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 11 (_V 13 0xd71e0a60a1502973be20a540cdd6039306370a463edc290d71e0a3b7fa028bb57c0a2bc7e028428540a0c0795e83810400) (_J 11 (_V 13 0xb57c0a675c7829828540a5cef88295a9b00a4c18dc2918fb70a435c7828ef1f80a2ca9b028728540a0c0795e83810400) (_J 11 (_C 0 178 (_V 9 0x31801170e13030e030c020b06070702051a) (_C 6 0 (_C 0 179 (_V 9 0x31801170e13030e020b06070402051c031b) (_J 13 (_V 13 0x19fb80e62b0b8297ac2e0a5825a4f0393019fb80e3809726838df38a0a2f8b6c28ae77f0a2004b9d838432690a0c0730183810500) (_J 13 (_V 13 0x1103a0e64049dd43984f160a5eccbc2900127750e3805abd038d25300a2d1cb82882e7c0a1cf1f828302f36f0e05906429c0600) (_J 13 (_V 13 0xe2db0a64067ee0398ac2e0a5eb0b829603c4fc0e4c067ee038ef38a0a379dfc2880179bf0e1c04b9d838432690a0c0730183810500) (_C 2 166 (_V 7 0x1170513010d0402031d011c031b) (_C 11 89 (_V 4 0x1160106021e011c) (_J 9 (_V 13 0x19fb80e62b0b829709693c0e4c067ee038eac2e0a33ce2828be2db0a280972683893b510a2004b9d838432690a0c09e0d03810500) (_J 18 (_V 11 0x1a7720e52b0b82922d5f0a28b5782890bdd0a20f1f82840a150a0f0d40281142a0a760f6829c0100) (_V 13 0x1e3f00e5050a829f142a0a3c50a828d2d5f0a2956c8289b80b0a22b0b82853c7e0a102854283c3500a0405617039e0100))))))))) (_V 13 0x440d0a60ab642970353f20e51103428e0159260e3064d028b881d0a288e5c288b57a0a1078fc28303228b0e6c04b93439a0300))) (_V 13 0x417480e641935b839802bc420e541f6c8039388970a4419e18c390064d6e0e380b57a038b024a140e282206e0384016af40e0c494fa83812400)))) 26 ⟨⟨⟨⟨⟨bad,t0⟩,⟨t1,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13⟩⟩⟩,⟨⟨⟨t14,t15⟩,⟨t16,t18⟩⟩,⟨⟨t2,t23⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨⟨t25,t26⟩,⟨t27,t28.1⟩⟩,⟨⟨t28.2,t3⟩,⟨t4,t7⟩⟩⟩,⟨⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUL (height:h=64) : uxh.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOP base cur height
 ·exact uDOQ base cur height
 ·exact uDOR base cur height
 ·exact uDOS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70

section ProofsTEdgeCost8x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v2) (_m 126 _v0)) (_m 137 _v4)) (_m 87 _v5)) (_m 175 _v6)) (_m 184 _v7)) (_m 58 _v8)) (_m 147 (_n 0))) (_m 44 _v9)) (_m 24 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_5) (_B 5 (_L _cqe71_3) (_L _cqe71_4)))) (_B 9 (_B 7 (_L (_p _v5)) (_B 8 (_L (_p (_g _v5))) (_L _cqe71_13))) (_B 11 (_B 10 (_L _cqe71_14) (_L _cqe71_15)) (_B 12 (_L _cqe71_0) (_L _cqe71_16))))) (_B 20 (_B 16 (_B 14 (_L _cqe71_17) (_B 15 (_L _cqe71_18) (_L _cqe71_9))) (_B 18 (_B 17 (_L _cqe71_10) (_L _cqe71_2)) (_B 19 (_L (_p _v0)) (_L _cqe71_19)))) (_B 23 (_B 21 (_L _cqe71_1) (_B 22 (_L (_p _v9)) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x112011101050216) (_J 13 (_J 9 (_V 12 0x37057545004c029302ad0a44055028f02760a35102c0d2c28901b30a1c048828378020500) (_V 12 0x84151414019b0a47303c05e828d01d80a2c063828901050a1eb80d20080ea42810300)) (_J 13 (_J 12 (_V 13 0xb0542c44503c5034e832e02c50215c1df8106008054c281fc160100) (_J 12 (_V 3 0x20f010d010c) (_J 12 (_J 10 (_V 13 0x2c150b11020f140cb80a140857077e043a0318029b01fc160100) (_V 12 0xb0562444083c5032e02c505e48295c1ce80c6008059c2810100)) (_V 12 0xb055f84a2444e83c50346032e02c50215c1ce80c054c2810100)))) (_J 14 (_C 2 0 (_V 12 0xb054b8508c48e838b8355c1e241060089405d86004482960100) (_J 10 (_V 11 0x2c150b113a0eb80a57077e041802af011418fc160100) (_C 11 0 (_V 4 0x111010a0105021a) (_V 12 0x58150914740e160d014c0a2c3466b81c04482843002028f0a04089029a0200)))) (_J 14 (_V 3 0x10f010e010d) (_V 3 0x10f010e0117)))))) 22 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t11,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDNL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDNM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe71_42) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_3) (_B 5 (_L _cqe71_4) (_L _cqe71_6)))) (_B 9 (_B 7 (_L _cqe71_8) (_B 8 (_L _cqe71_20) (_L _cqe71_7))) (_B 11 (_B 10 (_L _cqe71_29) (_L _cqe71_0)) (_B 12 (_L _cqe71_21) (_L _cqe71_22))))) (_B 19 (_B 16 (_B 14 (_L _cqe71_23) (_B 15 (_L _cqe71_33) (_L _cqe71_30))) (_B 17 (_L _cqe71_24) (_B 18 (_L _cqe71_9) (_L _cqe71_10)))) (_B 22 (_B 20 (_L _cqe71_2) (_B 21 (_L (_p _v0)) (_L _cqe71_1))) (_B 24 (_B 23 (_L (_p _v12)) (_L (_p _v9))) (_B 25 (_L _0) (_L _0)))))) (_C 8 76 (_V 12 0x8417141502240a44063828d140b01ba0a28781a2415200807f4281e0180300) (_J 14 (_J 16 (_J 9 (_J 15 (_V 12 0x1415e0140c1101ba0a3eb834502cb426102078192008048c2810300) (_V 12 0x50543044063828fae0e140b01ba0a28b4261020781920080e2c2810300)) (_J 9 (_V 3 0x41101100109) (_V 12 0x5057805005a02912d10ae0d140b01ba0a2a1024781920080b742810300))) (_J 16 (_C 11 (-1) (_V 4 0x114011301040219) (_J 9 (_V 13 0x14150c11ae0e140b2c0a2d09840801ac0a180638283480201fd0a040c702990300) (_J 9 (_J 15 (_V 11 0x50540638294ae1001ba0a3c502e042610207819200807442810300) (_V 11 0x5056b840063828f140b01ba0a2a04261020781920080e2c2810300)) (_V 12 0x1415010d0a5004382912d10810d140b01ba0a2a1024781920080c282810300)))) (_J 16 (_V 13 0xdc17018e0a5a98541608291018e0a40048828ee80cce0a3206028b0a15e008091c2810500) (_V 12 0x2105c505406e829301c00a440638290ae0e140b01d80a180b14285480243010300)))) (_J 16 (_V 12 0x141538112d10e00eae0d140b01ba0a2a10207819200807f42810300) (_J 16 (_J 7 (_V 12 0x14153811e00eae0d140b01ba0a2a1020b41c7819200807f42810300) (_V 12 0x1415018e0a46b840063828e140b01ba0a2a1022041c7819200807f42810300)) (_J 16 (_V 13 0x3705c0638296a615fa11018e0a43a0333828c81805a4285780202470a0404882980500) (_V 12 0x8417141501ba0a4fe0480638290140b01d80a18085c28548024301ae180300)))))) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDNN (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqe71_42) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqe71_5) (_L _cqe71_3)))) (_B 9 (_B 7 (_L _cqe71_4) (_B 8 (_L _cqe71_6) (_L _cqe71_8))) (_B 10 (_L _cqe71_7) (_B 11 (_L _cqe71_25) (_L _cqe71_0))))) (_B 18 (_B 15 (_B 13 (_L _cqe71_26) (_B 14 (_L _cqe71_27) (_L _cqe71_28))) (_B 16 (_L _cqe71_32) (_B 17 (_L _cqe71_34) (_L _cqe71_9)))) (_B 21 (_B 19 (_L _cqe71_10) (_B 20 (_L (_p _v4)) (_L _cqe71_2))) (_B 23 (_B 22 (_L _cqe71_1) (_L (_p _v12))) (_B 24 (_L (_p _v9)) (_L _0)))))) (_J 10 (_V 13 0x1c60a596855a84c1c38291080f01440a38071828c01e90a280630289020a0a13600c0eb42810900) (_J 10 (_V 13 0x63029701c60a596855a84c05d0291080f01440a38071828c020a0a29741f600c0eb42810900) (_J 10 (_J 16 (_C 11 44 (_V 14 0x841701d10a5abc54056c294041c0a44074428c01220a280a7428701790a1ab811200e50080bc82980300) (_V 14 0x204594c5419882928310810c2e0a01080a240a0428802450a140570284900303210a0412282980600)) (_V 13 0x3705e985418480638290018e0a33382fa028c82005a428701220a11e00c091c2810500)) (_V 13 0xf91701760a5a484c07f82911c0f019e0a3805d828cb40a9309020a0a13600c0ff42810900)))) 24 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨t16,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t24.1,⟨t24.2,t25⟩⟩,⟨t26,⟨t27,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t3,t4⟩⟩,⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9X (height:h=32) : uyP.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNK base cur height
 ·exact uDNL base cur height
 ·exact uDNM base cur height
 ·exact uDNN base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxq : EdgeRate70 :=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem uDPR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 878 _v2) (_m 5734 _v0)) (_m 6612 _v4)) (_m 3949 _v5)) (_m 6101 _v6)) (_m 8000 _v7)) (_m 2633 _v8)) (_m 8000 (_n 0))) (_m 1975 _v9)) (_m 439 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_9))) (_B 19 (_B 18 (_L _cqe71_10) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x9a4c2961d410a551a8829481240a48f2442906ffe0a389cf028c8d3f0a253484287336d0a0c224c2820500) (_V 12 0x5c94296036e0a5535f029224570a410cc828e50080a311a802892e470a1c7b6c28305250a0a34f42810300)) (_J 14 (_J 13 (_V 13 0x7b70a580db8292036e0a400db828e0a490a347d0028c036e0a203db428716660a1006dc28233a70a04b3302970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 96 (_J 10 (_J 11 (_V 12 0x7b70a5867502920110036e0a34599828b1f400a280db82880f6d0a1c292428301b70a08519c2810100) (_J 11 (_V 13 0x1edc2960110036e0a340db828b1f400a280db82880f6d0a1c67502840a490a0c06dc28214670a04cea02970100) (_J 11 (_V 13 0x1edc29617d50a4804400db828d14670a2c7d0028a17d50a203db428701ff0a10292428301b70a080ff82970100) (_V 12 0x7b70a5804400db828d036e0a2c7d0028a0f6d0a1c67502840a490a0c06dc28217d50a04cea02970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x1edc296036e0a4829242911f400a283db428716660a10292428301b70a085f54281036e0a60b3302970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x7b70a5804400db828d1f400a300db82990f6d0a1c67502840a490a0c06dc28237150a04cea029a0100)))) (_C 2 32 (_J 10 (_J 11 (_V 12 0x7b70a5867502920110036e0a3806dc28d16660a2c7d0028a036e0a203db42870a490a0c519c2810100) (_J 11 (_V 13 0x1edc2960110036e0a3806dc28d036e0a2c7d0028a036e0a203db428719d40a10292428314670a04cea02970100) (_J 11 (_V 13 0x1edc29617d50a4804400db828e01b70a34519c28b1f400a285f542880f6d0a1c07fc2840a490a0c0ff82970100) (_V 12 0x7b70a5804400db828e01b70a340db828b1f400a283db428719d40a10292428317d50a04cea02970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x1edc296036e0a480db429101b70a347d0028a0f6d0a1c59982840a490a0c5f54281036e0a60b3302970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x7b70a5804400db828e01b70a347d0028c036e0a643db428719d40a10292428337150a04cea029a0100))))))) (_J 15 (_C 2 0 (_V 12 0x7b70a581f4029504620a4c292428f07d00a383db428719d40a1006dc282650114020a64cea02970100) (_J 10 (_V 11 0x7b70a580db82920a490a3c7d0028a0f6d0a1c599828401b70a085f54281036e0a64b3302970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x7b70a58292428f036e0a387d0028c036e0a683db428719d40a1006dc28237150a04cea029b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe71_43) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_3) (_B 5 (_L _cqe71_4) (_L _cqe71_6)))) (_B 9 (_B 7 (_L _cqe71_8) (_B 8 (_L _cqe71_20) (_L _cqe71_7))) (_B 11 (_B 10 (_L _cqe71_29) (_L _cqe71_0)) (_B 12 (_L _cqe71_21) (_L _cqe71_22))))) (_B 20 (_B 16 (_B 14 (_L _cqe71_23) (_B 15 (_L _cqe71_33) (_L _cqe71_30))) (_B 18 (_B 17 (_L _cqe71_24) (_L _cqe71_9)) (_B 19 (_L _cqe71_10) (_L _cqe71_2)))) (_B 23 (_B 21 (_L (_p _v0)) (_B 22 (_L _cqe71_1) (_L (_p _v12)))) (_B 25 (_B 24 (_L (_p _v9)) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 0 51 (_C 8 76 (_V 12 0x5c94297036e0a5404eb203917cf90a340db828b3fc40a2841102864eb20a1414942825e1e0a64d9642980300) (_J 16 (_J 14 (_J 9 (_J 15 (_V 12 0x36e0a549f1429418113fc40a3c7b6c28d036e0a2c1ee428917250a20411028605250a0879682810300) (_V 12 0x36e0a5460451a8028f1edb0a380db828b3fc40a281ee428917250a20411028605250a09f3e42810300)) (_J 9 (_V 3 0x41101100109) (_V 12 0xdb829527c50a50f72029107b90a407b6c28d036e0a2cff1028a17250a24411028605250a0978782810300))) (_V 12 0xdb829508f90a441ee429027c50a387b6c28d036e0a2cff1028a17250a20411028605250a08d9642810300)) (_J 16 (_C 11 (-1) (_V 4 0x11401130104021a) (_J 7 (_J 14 (_J 9 (_V 13 0xdb8295181117ff0a381b7028d036e0a2c1ee428917250a2140202863fc40a0c149428236590a05fe2029a0300) (_J 9 (_V 3 0x41101090107) (_V 12 0xdb829527c50a50f7202911edb0a340db828b3fc40a285c9428907b90a1c411028605250a0978782810300))) (_V 12 0xdb829508f90a449f1428e1edb0a340db828b3fc40a285c9428807b90a1c411028605250a08d9642810300)) (_V 13 0xdb829506dc0a5018447b6c290036e0a2c5c9428817220a1d40202863fc40a0c14942823d350a05fe2029a0300))) (_J 16 (_V 13 0x7b70a5c388029605da0a5423b02910e200a40211828c026c0a2815b02860cd30a1406dc28208b30a0429242990100) (_V 12 0x5c94297036e0a557238290036e0a2cff1028a10440a1a2b5428505250a0881ac2811edb0a6457b82980300))))) (_V 12 0x1ee4297036e0a54f6c02921edb0a340db828b3fc40a283db028810440a1814942825e1e0a049f142980300)) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨⟨t30,t31.1⟩,⟨t31.2,t4⟩⟩⟩,⟨⟨t5,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 exact _go 23 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe71_43) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqe71_5) (_L _cqe71_3)))) (_B 9 (_B 7 (_L _cqe71_4) (_B 8 (_L _cqe71_6) (_L _cqe71_8))) (_B 11 (_B 10 (_L _cqe71_20) (_L _cqe71_7)) (_B 12 (_L _cqe71_25) (_L _cqe71_0))))) (_B 20 (_B 16 (_B 14 (_L _cqe71_38) (_B 15 (_L _cqe71_26) (_L _cqe71_27))) (_B 18 (_B 17 (_L _cqe71_28) (_L _cqe71_32)) (_B 19 (_L _cqe71_9) (_L _cqe71_10)))) (_B 23 (_B 21 (_L (_p _v4)) (_B 22 (_L _cqe71_2) (_L _cqe71_1))) (_B 25 (_B 24 (_L (_p _v12)) (_L (_p _v9))) (_B 26 (_L _0) (_L _0)))))) (_J 11 (_V 13 0x249029701b70a5817d029422eb0a491044186429009240a38260828b07b70a28292428401b70a0c2d0c2810100) (_J 11 (_V 13 0x1edc29809240a5c06dc29605f40a501cb0292441106190a40249028e0a490a2c072c28701b70a0c2d0c2810100) (_J 11 (_C 11 44 (_V 14 0x5c942983d350a5c5f542960f1f0a555b442923d350a38958028b4c230a1c7d8c2861edb0a10149428301940a08fb182990300) (_J 13 (_V 13 0xe200a5c176829651cd0a48388028e148a0a3409b028c08460a2c1edc28a056c0a20292428401b70a0c22cc2810100) (_J 13 (_V 14 0x1edc2980b380a5c121429601170a402ce028e0a490a34167028b08d00a201c0c28703640a1406dc283092f0a041b202990100) (_J 13 (_V 13 0x7b70a60388029705da0a5882f42920e200a38211828d026c0a3015b02880cd30a1c292428401b70a0c22cc2810100) (_C 12 0 (_J 9 (_V 13 0xe200a5c176829651cd0a48388028e026c0a30211828b07b70a285228289056c0a20292428401b70a0c22cc2810100) (_V 14 0xdb829452470a4c0db828f036e0a341edc28a0e920a247d002881d420a14292428401b70a0c5f54281036e0a68ea102990100)) (_V 13 0x1edc29805da0a596c4c388028e026c0a30211828b056c0a20334c2870a490a1006dc28308b30a04388029a0100)))))) (_V 13 0x2c6a0a6112302973c700a5154a429205d20a451940290448c0a387b7828b19050a2972442840f6f0a0dcc4c2810900)))) 25 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨⟨t15,t16⟩,⟨t18,t2⟩⟩⟩⟩,⟨⟨⟨t23,⟨t24.1,t24.2⟩⟩,⟨⟨t25,t26⟩,⟨t28.1,t28.2⟩⟩⟩,⟨⟨t3,⟨t4,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUU (height:h=32) : uxq.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPR base cur height
 ·exact uDPS base cur height
 ·exact uDPT base cur height
 ·exact uDPU base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvI : EdgeRate70 :=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem uDPV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 19912 _v2) (_m 130089 _v0)) (_m 150000 _v4)) (_m 89602 _v5)) (_m 73500 _v6)) (_m 300000 _v7)) (_m 59735 _v8)) (_m 300000 (_n 0))) (_m 44801 _v9)) (_m 9956 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqe71_5) (_L _cqe71_3)) (_B 6 (_L _cqe71_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqe71_13) (_L _cqe71_14))) (_B 12 (_B 11 (_L _cqe71_15) (_L _cqe71_31)) (_B 13 (_L _cqe71_0) (_L _cqe71_16))))) (_B 21 (_B 17 (_B 15 (_L _cqe71_17) (_B 16 (_L _cqe71_18) (_L _cqe71_9))) (_B 19 (_B 18 (_L _cqe71_10) (_L _cqe71_2)) (_B 20 (_L (_p _v0)) (_L _cqe71_19)))) (_B 24 (_B 22 (_L _cqe71_1) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0xdac1439603690b0e54127e7c3940b71b00e4815786839009eccd0e3824fcd038c0d55d80e241b5828387048eb30e0f09d02820500) (_V 12 0x8340c3964dc80a541b77403920338760e4017d1ec38e0c84800e3019090c389041a060e1c0af01438374ac0a083be1f03810300)) (_J 14 (_J 13 (_V 13 0xaf010a59371c2924dc80a41372028ee9570a34124f8038c4dc80a2005780838701fc290e109b902820565340e040fe1483970100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 96 (_J 10 (_J 11 (_V 12 0xaf010a580927c039201104dc80a3407f0a438b0493e00e293720288015e020e1fa55c28326e40a0b45502810100) (_J 11 (_V 13 0x2bc0429601104dc80a35371c28b0493e00e293720288015e020e1c0927c0384e9570a0c9b90282d1540a04124f803970100) (_J 11 (_V 13 0x2bc04296011f1b0e480441372028dd1540a2c124f8038a011f1c0e20057808387012ad50e13a55c28326e40a080956a83970100) (_V 13 0xaf010a580441372028d4dc70a2c124f8038a0108015e020e1c0927c0384e9570a0c9b90282011f1b0e04124f803970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x2bc042964dc70a4ba55c2910493e00e2805780838701fc290e13a55c28326e40a08047c703814dc80a600fe1483970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0xaf010a580441372028d0493e00e313720299010a015e020e1c0927c0384e9570a0c9b9028205b2fc0e04124f8039a0100)))) (_C 2 32 (_J 10 (_J 11 (_V 12 0xaf010a580927c039201104dc80a389b9028d01fc290e2c124f8038a4dc80a20057808387e9570a0f45502810100) (_J 11 (_V 13 0x2bc0429601104dc80a389b9028d4dc70a2c124f8038a4dc80a200578083870249f00e13a55c283d1540a04124f803970100) (_J 11 (_V 13 0x2bc04296011f1b0e480441372028e26e40a37455028b0493e00e28047c70388015e020e1c04ab54384e9570a0c0956a83970100) (_V 13 0xaf010a580441372028e26e40a35371c28b0493e00e2804200578083870249f00e13a55c283011f1b0e04124f803970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x2bc042964dc70a49371c29126e40a34124f8038a015e020e1c07f0a4384e9570a0c047c703814dc80a600fe1483970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0xaf010a580441372028e26e40a34124f8038c4dc80a6404280578083870249f00e13a55c28305b2fc0e04124f8039a0100))))))) (_J 15 (_C 2 0 (_J 10 (_V 12 0x2bc042965fb40a5447b4293e9570a3d7ed028e0315100e280578083870249f00e109b90282d1540a64124f803970100) (_V 4 0x10e011a010a0119)) (_J 10 (_V 11 0xaf010a59371c292e9570a3c124f8038a015e020e1c07f0a438426e40a08047c703814dc80a640fe1483970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 12 0x15e020e580454074ab838f9b8e0a38249ef038c9b8d0a680af0103870493e00e1137202820b65f10e04249f0039b0200)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqe71_44) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqe71_3) (_B 5 (_L _cqe71_4) (_L _cqe71_6)))) (_B 9 (_B 7 (_L _cqe71_8) (_B 8 (_L _cqe71_20) (_L _cqe71_7))) (_B 10 (_L _cqe71_29) (_B 11 (_L _cqe71_0) (_L _cqe71_21))))) (_B 18 (_B 15 (_B 13 (_L _cqe71_22) (_B 14 (_L _cqe71_23) (_L _cqe71_33))) (_B 16 (_L _cqe71_30) (_B 17 (_L _cqe71_24) (_L _cqe71_9)))) (_B 21 (_B 19 (_L _cqe71_10) (_B 20 (_L _cqe71_2) (_L (_p _v0)))) (_B 23 (_B 22 (_L _cqe71_1) (_L (_p _v12))) (_B 24 (_L (_p _v9)) (_L _0)))))) (_J 16 (_J 9 (_J 15 (_J 14 (_V 12 0x4dc80a540f391c3940c1105a6b00e3d202428e0273fc0e35372028baf020a2408340c38806ddd00e19d2b02820300) (_V 12 0x1372029503864a0e440761a438f03863e0e380af01438d4dc80a2c0f391c38aaf020a2408340c38806ddd00e19d2b02820300)) (_V 12 0x4dc80a54157a9c3930c1103863e0e3c0af01438d4dc80a2d202428aaf020a2408340c3880c3c770e19d2b02820300)) (_J 9 (_V 3 0x41101100109) (_V 12 0x1372029503863e0e5015e040391af020a400af01438d4dc80a2c169ac038a020d030e241b774038674ac0a08157a9c3810300))) (_J 16 (_C 11 (-1) (_V 4 0x114011301040218) (_J 7 (_J 14 (_J 9 (_V 13 0x137202950c110220720e3a6e4c28d4dc80a2ebc08289020d030e2032120038605a6b00e0dd2b028201d8690e042d35803980300) (_J 9 (_V 3 0x41101090107) (_V 12 0x1372029503863e0e5015e04039102bc050e35372028b05a6b00e2808340c389af020a1c1b774038674ac0a08157a9c3810300))) (_V 12 0x13720295ca420a440e18f838e02bc050e35372028b05a6b00e2808340c388af020a1c1b774038674ac0a080761a43810300)) (_V 13 0x137202959b930a5018440af0143904dc80a2c08340c388020d030e1c32120038605a6b00e0dd2b02820273fc0e042d35803980300))) (_J 16 (_V 13 0x36b050e5c0e18f839601ae620e5422076839103863e0e40123acc38d01d7dc0e3012e0a038a0b71b00e18131494385c2740a0ae76c2810500) (_V 12 0x8340c3974dc80a540761a43930194780e440e18f839002bc050e35372028b03ce470e2822d8e438605ae7b0e15d2b02820300)))) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨t17,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨t27,⟨t30,t31.1⟩⟩⟩,⟨⟨t31.2,⟨t4,t5⟩⟩,⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 exact _go 29 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqe71_44) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqe71_5) (_L _cqe71_3)))) (_B 9 (_B 7 (_L _cqe71_4) (_B 8 (_L _cqe71_6) (_L _cqe71_8))) (_B 10 (_L _cqe71_20) (_B 11 (_L _cqe71_7) (_L _cqe71_25))))) (_B 18 (_B 15 (_B 13 (_L _cqe71_0) (_B 14 (_L _cqe71_38) (_L _cqe71_26))) (_B 16 (_L _cqe71_27) (_B 17 (_L _cqe71_28) (_L _cqe71_9)))) (_B 21 (_B 19 (_L _cqe71_10) (_B 20 (_L (_p _v4)) (_L _cqe71_1))) (_B 23 (_B 22 (_L (_p _v12)) (_L (_p _v9))) (_B 24 (_L _0) (_L _0)))))) (_J 11 (_V 13 0x249f10e55d2b02940249f40e4c251b9c39101d5450e400927c438e0286df0e2c08340c38a0493dc0e200af01438474ac0a0ca82c2810300) (_J 11 (_V 13 0x20d030e580927c439574ac0a500927d039301e7700e440755143900249f10e380af01438b0493dc0e21e77028774ac0a0ca82c2810300) (_J 11 (_C 11 44 (_V 14 0xdac143960d20130e541386a43941fe1ab0e4434804c38e09096f0e3020f9a838b136a1c0e1c2dc6c0386048eb30e1309d028305acb30e085b8d803970500) (_J 13 (_V 13 0x642430e540a5ee43940118d30e4c90f23c3910642430e3824660438d022b9f0e300eaa2838b036b050e28296374388048eb30e1309d02830500) (_J 13 (_V 14 0xdac143960416a40e54052f0039401f1790e4c06e1303900416a40e38123acc38d0112980e2c2b4cc038801573e0e1c054be4385c2740a0c0a97c83970500) (_J 13 (_V 13 0x36b050e5819090c3950297b90e5004634c3930e80b30e4419090c38e03aa8a0e3408ae7c38c0a58dd0e2016b9f0387048eb30e1309d02830500) (_C 12 0 (_J 9 (_V 13 0x642430e540a5ee43940118d30e4c90f23c3910642430e3808ae7c38c03aa8a0e2c0dac1438a0919810e24296374388048eb30e1309d02830500) (_V 14 0x13724293074ab70e49372028f4dc80a36bc0428a014a910e24124f803880297b90e17a55c28426e40a0c047c703814dc80a6014bdc83970100)) (_V 14 0x57808396d1530a500c8b9039201d8690e38d70428c0107160e2c16b2cc388f4ce0a1c04634c38501d2ae0e11372028301d8690e6008c6983970200)))))) (_V 13 0x14fbf0e5806b9843950381140e4c0a0c0c3910297b90e4006b98438ee9580a2ef51028a035cbc0e200af01438474ac0a0f166c2810300)))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t11,t12.1⟩⟩⟩,⟨⟨t12.2,⟨t13,t14⟩⟩,⟨t15,⟨t16,t18⟩⟩⟩⟩,⟨⟨⟨t2,⟨t23,t24.1⟩⟩,⟨t24.2,⟨t25,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t3,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uApc (height:h=32) : uvI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPV base cur height
 ·exact uDPW base cur height
 ·exact uDPX base cur height
 ·exact uDPY base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost8x70

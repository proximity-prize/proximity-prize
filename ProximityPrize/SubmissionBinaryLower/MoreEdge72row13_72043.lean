import ProximityPrize.SubmissionBinaryLower.BinPack24
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqfeb_0:_F:=(_p (_a (_s (_s (_m 2 _v2) _v1) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _cqfeb_1:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cqfeb_2:_F:=(_p (_s (_n 1) _v4))
private abbrev _cqfeb_3:_F:=(_p (_s (_s _v0 _v4) (_m 2 _v11)))
private abbrev _cqfeb_4:_F:=(_p (_s (_a (_m 2 _v11) _v4) _v0))
private abbrev _cqfeb_5:_F:=(_p (_a _v8 _v3))
private abbrev _cqfeb_6:_F:=(_p (_s _v5 (_m 4 _v3)))
private abbrev _cqfeb_7:_F:=(_p (_a (_s _v9 _v5) (_m 4 _v3)))
private abbrev _cqfeb_8:_F:=(_p (_s _v3 (_n 128)))
private abbrev _cqfeb_9:_F:=(_p (_s (_n 128) _v3))
private abbrev _cqfeb_10:_F:=(_p (_s _v4 _v7))
private abbrev _cqfeb_11:_F:=(_p (_s _v3 (_n 256)))
private abbrev _cqfeb_12:_F:=(_p (_s (_a _v0 _v6) _v1))
private abbrev _cqfeb_13:_F:=(_al (_p _v1) (_p (_a _v2 _v1)))
private abbrev _cqfeb_14:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v1))))
private abbrev _cqfeb_15:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) (_m 3 _v3))) (_p (_s _v10 (_m 4 _v3))))))
private abbrev _cqfeb_16:_F:=(_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_al (_p (_s (_a (_s _v2 _v0) _v1) _v3)) (_bo (_p (_a (_s _v2 _v0) _v1)) (_p (_s (_s _v0 _v1) _v2)))))
private abbrev _cqfeb_17:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v2 _v0) _v1) _v3))))
private abbrev _cqfeb_18:_F:=(_p (_a _v2 _v6))
private abbrev _cqfeb_19:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v3) _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 9 _v3))))))
private abbrev _cqfeb_20:_F:=(_p (_a (_s (_s _v1 (_m 2 _v5)) _v12) _v0))
private abbrev _cqfeb_21:_F:=(_p (_s (_s (_a (_m 2 _v5) _v12) _v0) _v1))
private abbrev _cqfeb_22:_F:=(_p (_s (_s (_a (_m 2 _v0) _v6) (_m 4 _v7)) _v1))
private abbrev _cqfeb_23:_F:=(_al (_p (_s _v0 (_n 2))) (_al (_p (_g _v0)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1)))))
private abbrev _cqfeb_24:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_p (_s (_m 4 _v3) _v5)))
private abbrev _cqfeb_25:_F:=(_al (_p (_s _v5 (_m 12 _v3))) (_al (_p (_s (_m 4 _v3) _v5)) (_p (_s _v9 _v5))))
private abbrev _cqfeb_26:_F:=(_p (_a (_s _v2 _v0) _v1))
private abbrev _cqfeb_27:_F:=(_p (_s (_s _v0 _v1) _v2))
private abbrev _cqfeb_28:_F:=(_p (_a (_a (_s _v8 _v5) _v0) _v6))
private abbrev _cqfeb_29:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p (_s _v8 (_m 6 _v3))) (_al (_p (_a (_a (_s (_s (_m 3 _v3) _v12) (_m 2 _v5)) _v1) _v0)) (_p (_a (_a (_s (_m 6 _v3) (_m 2 _v5)) _v0) _v6)))))
private abbrev _cqfeb_30:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v0)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v1)))
private abbrev _cqfeb_31:_F:=(_al (_p (_s _v8 _v5)) (_p (_s (_a _v0 _v6) _v3)))
private abbrev _cqfeb_32:_F:=(_al (_p (_g _v7)) (_p (_s _v0 (_n 2))))
private abbrev _cqfeb_33:_F:=(_p (_s (_n 256) _v3))
private abbrev _cqfeb_34:_F:=(_al (_p (_s _v5 (_m 8 _v3))) (_al (_p _v8) (_al (_p (_s (_a (_s _v3 _v2) _v0) _v1)) (_p (_s (_a (_s _v2 _v0) _v1) (_m 5 _v3))))))
private abbrev _cqfeb_35:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _cqfeb_36:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 924 _v2) (_m 6077 _v0)) (_m 7000 _v4)) (_m 4155 _v5)) (_m 1847 _v6)) (_m 14000 _v7)) (_m 2770 _v8)) (_m 2078 _v9)) (_m 462 _v10))))
private abbrev _cqfeb_37:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v2) (_m 66 _v0)) (_m 76 _v4)) (_m 45 _v5)) (_m 93 _v6)) (_m 100 _v7)) (_m 30 _v8)) (_m 28 _v9)) (_m 5 _v10))))
private abbrev _cqfeb_38:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 _v2) (_m 83 _v0)) (_m 96 _v4)) (_m 57 _v5)) (_m 13 _v6)) (_m 132 _v7)) (_m 38 _v8)) (_m 23 _v4)) (_m 34 _v9)) (_m 7 _v10))))
private abbrev _cqfeb_39:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 _v2) (_m 929 _v0)) (_m 1071 _v4)) (_m 637 _v5)) (_m 1376 _v6)) (_m 1296 _v7)) (_m 425 _v8)) (_m 2000 _v4)) (_m 319 _v9)) (_m 71 _v10))))
private abbrev _cqfeb_40:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 32718 _v2) (_m 215216 _v0)) (_m 247934 _v4)) (_m 147038 _v5)) (_m 32718 _v6)) (_m 300000 _v7)) (_m 98026 _v8)) (_m 73519 _v9)) (_m 16359 _v10))))
private abbrev _cqfeb_41:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 _v2) (_m 105 _v0)) (_m 121 _v4)) (_m 72 _v5)) (_m 147 _v6)) (_m 165 _v7)) (_m 48 _v8)) (_m 172 _v4)) (_m 36 _v9)) (_m 8 _v10))))
private abbrev _cqfeb_42:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 _v2) (_m 71711 _v0)) (_m 82645 _v4)) (_m 49074 _v5)) (_m 10934 _v6)) (_m 100000 _v7)) (_m 32716 _v8)) (_m 10934 _v4)) (_m 24537 _v9)) (_m 5467 _v10))))
private abbrev _cqfeb_43:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 _v2) (_m 67572 _v0)) (_m 77881 _v4)) (_m 46395 _v5)) (_m 100000 _v6)) (_m 94498 _v7)) (_m 30930 _v8)) (_m 100000 _v4)) (_m 23198 _v9)) (_m 5155 _v10))))
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE : EdgeRate70 :=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem uDOf (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_36) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqfeb_5) (_L _cqfeb_3)) (_B 6 (_L _cqfeb_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqfeb_12) (_L _cqfeb_13))) (_B 12 (_B 11 (_L _cqfeb_14) (_L _cqfeb_23)) (_B 13 (_L _cqfeb_1) (_L _cqfeb_15))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_16) (_B 16 (_L _cqfeb_17) (_L _cqfeb_8))) (_B 19 (_B 18 (_L _cqfeb_9) (_L _cqfeb_2)) (_B 20 (_L (_p _v0)) (_L _cqfeb_18)))) (_B 24 (_B 22 (_L _cqfeb_0) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0xa258296228e0a550e8429488b80a49025c29076b10a3a1ce028c993f0a25449c287361a0a0c24182820500) (_V 12 0x207829601340a546d602920ceb0a405ef428e31e00a3063c4289103b0a1c2b4828301ce0a08d5ec2810100)) (_J 14 (_J 13 (_V 12 0x207829617bd0a4c6d60292039c0a400e7028e0ad20a34dac028c039c0a2040ec28701ce0a08e92c2810100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 384 (_J 10 (_J 11 (_V 12 0x81e0a586d602920210039c0a345ef428b36b00a280e70288103b0a1c2b4828301ce0a080e6c2810100) (_J 11 (_V 13 0x20782960210039c0a340e6c28b36b00a280e70288103b0a1c6d602840ad20a0c0738282039b0a04dac02970100) (_J 11 (_V 13 0x207829607360a4808400e7028d039b0a2cdac028a07370a2040ec28714220a102b4828301ce0a08a1102970100) (_V 13 0x81e0a5808400e7028d039b0a2cdac028a0108103b0a1c6d602840ad20a0c073828207360a04dac02970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x2078296039b0a482b4829136b00a2840ec28717bd0a102b4828301ce0a081cdc281039c0a60bde82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0x81e0a5808400e7028d36b00a300e70299010a103b0a1c6d602840ad20a0c07382823de70a04dac029a0100)))) (_C 2 128 (_J 10 (_J 11 (_V 12 0x81e0a586d602920210039c0a38073828d17bd0a2cdac028a039c0a2040ec2870ad20a0c0e6c2810100) (_J 11 (_V 13 0x20782960210039c0a38073828d039b0a2cdac028a039c0a2040ec2871b580a102b48283039b0a04dac02970100) (_J 11 (_V 13 0x207829607360a4808400e7028e01ce0a340e6c28b36b00a281cdc288103b0a1c50882840ad20a0ca1102970100) (_V 13 0x81e0a5808400e7028e01ce0a340e6c28b36b00a28042040ec2871b580a102b4828307360a04dac02970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x2078296039b0a480e6829101ce0a34dac028a103b0a1c5ef42840ad20a0c1cdc281039c0a60bde82970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 13 0x81e0a5808400e7028e01ce0a34dac028c039c0a64042840ec2871b580a102b482833de70a04dac029a0100))))))) (_J 15 (_C 2 0 (_C 6 0 (_V 12 0x20782960dac0a5428442930ad20a3c36b028e103b0a1c6d6028401ce0a08873429a25680a64dac02970100) (_V 12 0x207829601340a54099c2920ad20a3c04d028e31e00a3040ec28718f10a100738282357b0a68c7882970100)) (_J 10 (_V 11 0x81e0a580e6c2920ad20a3cdac028a103b0a1c5ef428401ce0a081cdc281039c0a64bde82970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 12 0x103c0a580454569028f07360a39b57028c07350a6881d828736b00a100e702827bc70a05b58029b0200)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOg (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _go 25 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_36) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqfeb_3) (_L _cqfeb_4)) (_B 6 (_L _cqfeb_6) (_L _cqfeb_10)))) (_B 10 (_B 8 (_L _cqfeb_24) (_B 9 (_L _cqfeb_7) (_L _cqfeb_25))) (_B 12 (_B 11 (_L _cqfeb_1) (_L _cqfeb_26)) (_B 13 (_L _cqfeb_27) (_L _cqfeb_28))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_31) (_B 16 (_L _cqfeb_32) (_L _cqfeb_29))) (_B 19 (_B 18 (_L _cqfeb_8) (_L _cqfeb_9)) (_B 20 (_L _cqfeb_2) (_L (_p _v0))))) (_B 24 (_B 22 (_L _cqfeb_0) (_B 23 (_L (_p _v12)) (_L (_p _v9)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301040218) (_J 14 (_J 16 (_J 9 (_C 2 0 (_J 15 (_V 13 0x1cdc295039a0a4c30461cd028f20760a381cdc28b081f0a2461682884e6e0a0c15a82820ad10a6673702980300) (_V 12 0x3de70a56fda02931c11e4120a3d2ef828e3de70a2e1cd028a12f30a24e3482880ca20a0a81c42990700)) (_J 15 (_V 12 0x39b0a4c1044dac028f0ad20a380ad4289081e0a205ef428301ce0a081cdc281039c0a64bde82980100) (_C 11 0 (_V 4 0x113010f0104021a) (_C 1 0 (_V 13 0x4110ad20a380e7028b36af0a280ad4289081e0a2004186d6428301ce0a08f798281039c0a6cdac829a0100) (_V 13 0xf79c2957bc70a4c70452ef828e628a0a321cd028a12f30a24e34828843a10a0c3288282a0710a6e1d0829a0700))))) (_J 9 (_V 3 0x41101100109) (_V 12 0x4d02950e1f0a51180429315a80a440ad42900ad20a3404d028b07370a2820782892aa90a1807382820100))) (_J 16 (_C 2 0 (_J 7 (_J 9 (_J 15 (_V 13 0x1cdc295039a0a4c30461cd028f20760a381cdc28b081f0a2461682884e6e0a0c15a82820ad10a6673702980300) (_V 12 0x3de70a56fda02931c11e4120a3d2ef828e3de70a2e1cd028a12f30a24e3482880ca20a0a81c42990700)) (_J 9 (_V 3 0x41101090107) (_V 12 0xcc542958d820a52fda029397980a452ef828d33150a2ec9f028a38d20a244bcc2870ca20a09ffec2990700))) (_C 6 0 (_V 12 0x36b02950a110a502b482900dac0a2c2078288081d0a1c6d6028301ce0a08873429a25680a64dac02980100) (_V 12 0x4d029502670a4c2b4829001340a2cc78028a081e0a20207428718f10a0c0738282357b0a68c7882980100))) (_J 15 (_J 9 (_V 12 0x39b0a4c1044dac028f0ad20a380ad4289081e0a205ef428301ce0a081cdc281039c0a64bde82980100) (_J 9 (_V 11 0x39b0a4c2b4829036b00a3c2074289081e0a205ef428301ce0a081cdc281039c0a64bde82980100) (_V 12 0x4d029510d40a506d60293103e0a440ad42902d5e0a3c207428d01340a2c120828a081e0a2407382820100))) (_C 11 0 (_V 4 0x113010f0104021a) (_C 1 0 (_J 9 (_V 13 0x4110ad20a380e7028b36af0a280ad4289081e0a2004186d6428301ce0a08f798281039c0a6cdac829a0100) (_J 9 (_V 12 0xad20a400e7028b36af0a282074289081e0a2004186d6428301ce0a08f798281039c0a6cdac829a0100) (_V 12 0x4d02951b580a4c40f829102b50a40435028f081d0a3404d028b31e00a28207828901ce0a08b5782810100))) (_J 9 (_V 13 0xf79c2957bc70a4c70452ef828e628a0a321cd028a12f30a24e34828843a10a0c3288282a0710a6e1d0829a0700) (_J 9 (_V 12 0xf79c2957bc70a4d2ef8290628a0a321cd028a38cb0a24e34828843a10a0c3288282a0710a6e1d0829a0700) (_V 12 0xd728295bf680a4dc6c829112f30a406c4028f38cb0a35494028ca7a80a28e3482890ca20a0a206829b0700))))))) (_J 16 (_V 13 0x81e0a5c3bdc29606310a546d60293352f0a443bdc2900ad20a38231828c1dec0a28621428501ce0a084a402810100) (_V 12 0x207829701340a546d602931c3e0a4463c42900ad20a3804d028b31e00a28b1e428501ce0a0872282810100)))) (_J 16 (_V 12 0x4d029537e20a4c0d3c29102b50a40387c28e0ad20a3404d028b15560a2820782881c8a0a1807382820100) (_J 16 (_J 7 (_V 12 0x4d029537e20a4c0d3c2910e1f0a382b4828d01340a2c555828a081e0a200ad42871c8a0a1807382820100) (_V 12 0x4d029537e20a4c63c42910ad20a4063c428e01340a2c555828a081e0a2020742871c8a0a1807382820100)) (_J 16 (_V 13 0x81e0a5c21e429604070a546d6029314b90a4421e42900ad20a3411c828c26940a282e2428501ce0a085b902810100) (_V 12 0x207829701340a546d60293069a0a44387c2900ad20a3404d028b31e00a285b5428501ce0a0872282810100)))))) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t12.1,t12.2⟩,⟨t13,t14⟩⟩⟩,⟨⟨t15,⟨t16,t17⟩⟩,⟨⟨t2,t24.1⟩,⟨t24.2,t25⟩⟩⟩⟩,⟨⟨⟨t26,⟨t27,t30⟩⟩,⟨⟨t31.1,t31.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨t7,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _go 26 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqfeb_36) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 11 (_B 9 (_B 8 (_L _cqfeb_6) (_L _cqfeb_10)) (_B 10 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 13 (_B 12 (_L _cqfeb_19) (_L _cqfeb_1)) (_B 14 (_L _cqfeb_34) (_L _cqfeb_20))))) (_B 22 (_B 18 (_B 16 (_L _cqfeb_21) (_B 17 (_L _cqfeb_22) (_L _cqfeb_35))) (_B 20 (_B 19 (_L _cqfeb_8) (_L _cqfeb_9)) (_B 21 (_L _cqfeb_2) (_L _cqfeb_0)))) (_B 26 (_B 24 (_B 23 (_L (_p _v12)) (_L (_p _v9))) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 11 (_V 13 0x1b590a5815a829552080a51c3e829215ef0a406d6428e36ac0a30796c28b185a0a2881d8284056a0a0c98902810300) (_J 11 (_V 13 0x185a0a5c6d64296056a0a55e0b029418040a4857bc2901b590a38422028c20760a2c989028806010a1c15a82830300) (_J 11 (_C 0 357 (_V 9 0x31601150e12030e030c020b060707020518) (_C 11 178 (_V 4 0x114010602190118) (_J 13 (_V 13 0xef70a5818c42951b580a515d802920ef70a38574428d1dec0a30231828b081e0a282b4828401ce0a0c4a402810100) (_J 13 (_V 12 0x40f0297103b0a580e702955a1f0a50327c290103b0a38569028d09050a308dbc288039c0a0c18042980200) (_J 13 (_V 13 0x81e0a5c3bdc29606310a546d6029423340a483bdc28e08c60a3477b028c0db30a1c2b4828401ce0a0c4a402810100) (_J 17 (_J 9 (_V 13 0xef70a5818c42951b580a515d8029212900a443bdc28e0b5c0a30231828b081e0a2857442890ad20a1007382830100) (_V 13 0x1340a54099c29445ba0a4cc78029101340a34207828a081d0a2463c42850ad20a100738283039b0a04c7882990100)) (_C 7 0 (_V 14 0x3d5429536fb0a5004c31839318570a44615c28e02b50a30240828b30b40a29b45428540ec0a102b502830108170e6f68a82990600) (_C 2 334 (_V 9 0x2150d120111010e010d060c0207051c0e1b) (_C 11 179 (_V 9 0x21403120111010e010b02070206041d011c) (_J 9 (_V 13 0x6310a546d6029457600a483bdc2910ef70a3877b028c08c60a2c207828a15d10a242b4828401ce0a0c4a402810100) (_V 14 0x15a48293039c0a680e7028f039c0a34cc4c28c081e0a283d54289039d0a207bd42850ad20a1007382833a4a0a04f7a829d0100))))))))))) (_V 13 0xfeb0a5c508429652080a507d082921ef50a40508428e283c0a302b5028b086f0a2881d8284056a0a0c7bb02810300)))) 24 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨⟨t13,t14⟩,⟨t15,t16⟩⟩,⟨⟨t18,t2⟩,⟨t23,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t27⟩⟩,⟨⟨t28.1,t28.2⟩,⟨t4,t7⟩⟩⟩,⟨⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uApY (height:h=128) : uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOf base cur height
 ·exact uDOg base cur height
 ·exact uDOh base cur height
 ·exact uDOi base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043

section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 _v2) (_m 83 _v0)) (_m 96 _v4)) (_m 57 _v5)) (_m 13 _v6)) (_m 132 _v7)) (_m 38 _v8)) (_m 23 (_n 0))) (_m 34 _v9)) (_m 7 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 10 (_B 8 (_L (_p _v5)) (_B 9 (_L (_p (_g _v5))) (_L _cqfeb_12))) (_B 12 (_B 11 (_L _cqfeb_13) (_L _cqfeb_14)) (_B 13 (_L _cqfeb_23) (_L _cqfeb_1))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_15) (_B 16 (_L _cqfeb_16) (_L _cqfeb_17))) (_B 19 (_B 18 (_L _cqfeb_11) (_L _cqfeb_33)) (_B 20 (_L _cqfeb_2) (_L (_p _v0))))) (_B 25 (_B 23 (_B 22 (_L _cqfeb_18) (_L _cqfeb_0)) (_B 24 (_L (_p _v9)) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301060218) (_J 15 (_J 10 (_V 12 0xaa173116017e0a540780293e111019f0a3c074028d01d00a280474288be0423030500) (_V 12 0x66170d1601200a4e1c47e43c056028d01060a2aac21c810540c05602810300)) (_J 15 (_J 14 (_V 12 0x2217531460130d110d0f260e840d0d093908070384010100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_V 13 0x22170d1301110d0e840d0d0939085305260407038401a6180100) (_V 13 0x22170d1303110d0f070e840d0d093908530526048401a6180100)))) (_J 16 (_C 2 0 (_J 11 (_J 12 (_V 10 0x1985c3458048029372100d0f01060a30056028bab0815030300) (_J 12 (_V 11 0x1985c3459c840343c6830056028bab0801200a14540c09002980300) (_J 12 (_V 11 0x22173016601326105319830d830c39080703bf020100) (_V 12 0x1985c3459c8409c3c6830056028bab0801200a14540c686809002980300)))) (_V 4 0x10f011b010b011a)) (_J 11 (_V 11 0x22170d132610840b3908530507030d010d1aa6180100) (_C 11 0 (_V 4 0x113010b0106021c) (_V 11 0x221726100d0f840d0d1b3908600507039101c01c0100)))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119)))))) 24 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t19,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨⟨t6,t7⟩,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMl (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMm (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 exact _go 20 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqfeb_38) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 9 (_B 7 (_L _cqfeb_6) (_B 8 (_L _cqfeb_10) (_L _cqfeb_7))) (_B 11 (_B 10 (_L _cqfeb_25) (_L _cqfeb_1)) (_B 12 (_L _cqfeb_26) (_L _cqfeb_27))))) (_B 19 (_B 16 (_B 14 (_L _cqfeb_28) (_B 15 (_L _cqfeb_31) (_L _cqfeb_32))) (_B 17 (_L _cqfeb_29) (_B 18 (_L _cqfeb_11) (_L _cqfeb_33)))) (_B 22 (_B 20 (_L _cqfeb_2) (_B 21 (_L (_p _v0)) (_L _cqfeb_0))) (_B 24 (_B 23 (_L (_p _v12)) (_L (_p _v9))) (_B 25 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301050218) (_J 14 (_J 16 (_J 9 (_V 12 0x3456505007042938411720d0d0b720a2d096608e60715030300) (_J 9 (_V 3 0x41101100109) (_V 12 0xd15941401c10a4c05a02912d10720d0d0b720a6609e60715030300))) (_J 16 (_J 15 (_J 9 (_V 12 0xd159414db138411e60f720d0d0b720a2d09660815030300) (_J 9 (_V 11 0xd152b14721001580a3c342d142598236c10540c06d82980300) (_V 12 0xd15c114db13010e0a44b440044c28f450d0d0b450a660915030300))) (_C 11 0 (_V 4 0x113010f01050219) (_J 9 (_V 12 0x345407042938411940f720d0d0b720a2d096608e60715030300) (_J 9 (_V 12 0xd1572100d0b012d0a2914259820ac1c04182841503012d0a0408302990300) (_V 12 0x34576c4c04382912d10c10f450d0d0b01580a299824540c044c2810300))))) (_J 16 (_V 13 0xaa1701060a59b45405b429303a20a440418290be0e990c01060a2806b4286230326020500) (_V 12 0x66170d15db1301280a440418290720e0d0b01580a28074c286150352010300)))) (_J 16 (_V 12 0xd15012d0a4d9044b4425039c834342c041828a6608520715030300) (_J 16 (_V 12 0xd15012d0a4cdc44b44304391434342c041828a6608520715030300) (_J 16 (_V 13 0x2a85e50591c54064c29301680a465042f8353430054828a2607c90623030500) (_V 12 0x1985c34576c4d10465041c834342c056028aef06150352010300)))))) 24 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13,⟨t14,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨⟨t8,t9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMn (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqfeb_38) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 11 (_B 9 (_B 8 (_L _cqfeb_6) (_L _cqfeb_10)) (_B 10 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 13 (_B 12 (_L _cqfeb_19) (_L _cqfeb_1)) (_B 14 (_L _cqfeb_34) (_L _cqfeb_20))))) (_B 22 (_B 18 (_B 16 (_L _cqfeb_21) (_B 17 (_L _cqfeb_22) (_L _cqfeb_30))) (_B 20 (_B 19 (_L _cqfeb_35) (_L _cqfeb_11)) (_B 21 (_L _cqfeb_33) (_L _cqfeb_2)))) (_B 26 (_B 24 (_B 23 (_L _cqfeb_0) (_L (_p _v12))) (_B 25 (_L (_p _v9)) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 11 (_V 13 0x1780a5d04580a8829506040a4c7046ac4005e028e01780a30066828b01540a2805f028446030a00) (_J 11 (_V 13 0x55029801780a5d04580a8829501180a4c7046ac4005e028e01780a3005f028b460746030a00) (_J 11 (_C 0 716 (_V 9 0x31701160e13030e030c020b060707020519) (_J 13 (_V 13 0x560297911601ff0a541f4c29301580a38083c28d01580a331c2fb8280428284310326190700) (_J 13 (_V 12 0xaa029802640a5e08581628295151101790a40099028e02f80a34099028c8c03d2191400) (_J 13 (_V 13 0x3b8600560297911601ff0a540acc29301580a3b1c34056028c01210a1c0428284310326190700) (_J 9 (_V 13 0x560297911601ff0a541f4c29301580a38056028cc70bee0a020f0a240428284310326190700) (_C 2 664 (_V 12 0x428296016d0a54042828d02dd0a32a829cc26f8108c0c11c428202dd0a680aa42990500) (_C 2 665 (_C 6 0 (_V 12 0x428296016d0a54042828daa0a7309be04230301940a080b7429c02dd0a6c0aa42990500) (_V 11 0x124540428294840c220a170926040703911c0d1a53190100)) (_J 18 (_V 13 0x44183917921501690a500420292390e390b4c040e031a01531b34190200) (_C 11 358 (_V 9 0x21503130112010e010b02070206041d011b) (_V 14 0x4c42940d1c0d0f0d0d600c220a310924086d05260407036d01da1d0100)))))))))) (_V 13 0x47185c17c51571130b114c105c0e5c0c270b1f0a720415030300)))) 25 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨⟨t13,t14⟩,⟨t15,t16⟩⟩,⟨⟨t18,t2⟩,⟨t23,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨⟨t27,t28.1⟩,⟨t28.2,t4⟩⟩⟩,⟨⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9P (height:h=256) : uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMk base cur height
 ·exact uDMl base cur height
 ·exact uDMm base cur height
 ·exact uDMn base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk : EdgeRate70 :=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem uDOj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 _v2) (_m 929 _v0)) (_m 1071 _v4)) (_m 637 _v5)) (_m 1376 _v6)) (_m 1296 _v7)) (_m 425 _v8)) (_m 2000 (_n 0))) (_m 319 _v9)) (_m 71 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqfeb_5) (_B 5 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 9 (_B 7 (_L (_p _v5)) (_B 8 (_L (_p (_g _v5))) (_L _cqfeb_12))) (_B 11 (_B 10 (_L _cqfeb_13) (_L _cqfeb_14)) (_B 12 (_L _cqfeb_1) (_L _cqfeb_15))))) (_B 20 (_B 16 (_B 14 (_L _cqfeb_16) (_B 15 (_L _cqfeb_17) (_L _cqfeb_11))) (_B 18 (_B 17 (_L _cqfeb_33) (_L _cqfeb_2)) (_B 19 (_L (_p _v0)) (_L _cqfeb_18)))) (_B 23 (_B 21 (_L _cqfeb_0) (_B 22 (_L (_p _v9)) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x112011101050216) (_J 13 (_J 9 (_V 12 0x63b0a54190429408690a4c53ac29109d80a3c489428d4c0b18660a2431c4287084d0a0c058c2820500) (_V 12 0xef42958e140c8d0a4417a028f0ae30a3433e028b0b710a241ddc28704fb0a0f54086db82810300)) (_J 13 (_J 12 (_V 12 0x4fc29503a10a4810bc2918e0f8e0d01a90a30144028b8e08027d0a1d1c0827882810100) (_J 12 (_V 3 0x20f010d010c) (_J 12 (_J 10 (_V 13 0x4fc2958e11010f8e0c05100a2a382009f428703a10a1006a4283470204d20a041d082960100) (_V 12 0x4fc295042f0a44043e3830144028b8e17042f0a2809f428701a90a0d1c0829c02810100)) (_J 10 (_V 13 0x4fc2958e11010f8e0d470c05100a2a382009f428703a10a1006a428304d20a041d082960100) (_V 12 0x4fc295042f0a44043e38351c30144028b8e17042f0a2809f428701a90a0c29c02810100))))) (_J 14 (_C 2 0 (_V 12 0x4fc29501440a52d84806a428e01440a3409f4287042f0a111c080650281033e0a6021782960100) (_J 10 (_V 11 0x4fc2958e1101a90a38144028a027d0a1c0e84284470205600a0638601d082960100) (_C 11 0 (_V 4 0x111010a0105021a) (_V 11 0x4fc29501a90a3a3834144028b8e19027d0a1c10bc28447020a700a04217829a0100)))) (_J 14 (_V 3 0x10f010e010d) (_V 3 0x10f010e0117)))))) 22 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t11,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOl (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqfeb_39) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_B 4 (_L (_p _v10)) (_L _cqfeb_6)))) (_B 8 (_B 6 (_L _cqfeb_10) (_B 7 (_L _cqfeb_7) (_L _cqfeb_25))) (_B 9 (_L _cqfeb_1) (_B 10 (_L _cqfeb_26) (_L _cqfeb_27))))) (_B 17 (_B 14 (_B 12 (_L _cqfeb_28) (_B 13 (_L _cqfeb_31) (_L (_p _v4)))) (_B 15 (_L _cqfeb_29) (_B 16 (_L _cqfeb_11) (_L _cqfeb_33)))) (_B 20 (_B 18 (_L _cqfeb_2) (_B 19 (_L (_p _v0)) (_L _cqfeb_0))) (_B 21 (_L (_p _v12)) (_B 22 (_L (_p _v9)) (_L _0)))))) (_C 1 262 (_J 12 (_J 14 (_J 7 (_V 12 0x2384c19d829202150a44603c13ec28b8e0901410a1c0ef42860cf80a17540c25ec2810300) (_J 7 (_V 3 0x40f010e0107) (_V 12 0x8e1306760a4808542910a080a3c050428e04fb0a2e38240ef42870cf80a17540c25ec2810300))) (_J 14 (_J 7 (_V 12 0x2384c19d829202150a44603c13ec28b8e0901410a1c0ef42860cf80a17540c25ec2810300) (_J 7 (_V 12 0x2384c2dc429202150a44183c13ec28e8e0903ba0a1c0ef42860cf80a17540c39d82810300) (_V 12 0x8e1307b70a48085429107860a3c050428e03ba0a2e38240ef42870cf80a17540c2af02810300))) (_J 14 (_V 13 0x63b0a542dc429404bd0a4ca29428f0b710a382f2428d084d0a301ad028a065c0a144af828401630a0c32a42810500) (_V 12 0x3bd0a56384c33c828f0b710a3813ec28c8e0902150a202b8c28514660a13540c14682810300)))) (_J 14 (_V 12 0x8e13018a0a3c050428e06760a3013ec28b8e0902150a200ef42860ae30a17540c14682810300) (_J 14 (_V 12 0x2384d243c050428e07b70a300ee828b8e0902150a200ef42860ae30a17540c14682810300) (_J 14 (_V 13 0x13f0295073a0a5005bc29316e20a3c1ce828e06a40a2e98283a102850b240a1004702830a8f0a0414942960400) (_V 12 0x3bd0a56384c0bf028f06760a3813ec28b8e0902150a202b8c2850a700a13540c14682810300))))) (_V 12 0x6b1501430a4c0d4029003a10a3406a428b01f80a28482350191c0c38080cec2960100)) 22 ⟨⟨⟨⟨bad,t0⟩,⟨t1,⟨t10,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t3⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOm (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqfeb_39) (_L (_p _v6))) (_B 3 (_L (_p _v7)) (_B 4 (_L (_p _v10)) (_L _cqfeb_5)))) (_B 8 (_B 6 (_L _cqfeb_3) (_B 7 (_L _cqfeb_4) (_L _cqfeb_6))) (_B 9 (_L _cqfeb_10) (_B 10 (_L _cqfeb_7) (_L _cqfeb_19))))) (_B 16 (_B 13 (_B 12 (_L _cqfeb_20) (_L _cqfeb_21)) (_B 14 (_L _cqfeb_22) (_B 15 (_L _cqfeb_30) (_L _cqfeb_11)))) (_B 19 (_B 17 (_L _cqfeb_33) (_B 18 (_L (_p _v4)) (_L _cqfeb_0))) (_B 20 (_L (_p _v12)) (_B 21 (_L (_p _v9)) (_L _0)))))) (_J 10 (_V 13 0x17b0a4d1c480edc29105bb0a3c2c3bf43405ec28b018c0a2804fc28901a90a111c0c0d5c2810100) (_J 10 (_V 13 0x4fc294017b0a4d1c480edc29101340a3c2c3bf43405ec28b01a90a29341d1c0c0d5c2810100) (_J 10 (_C 11 358 (_V 14 0x18ec29416540a4c217829232c10a3c595028b0df60a2880dc28712250a18213428401630a0c20a028201c60a0491282950500) (_V 14 0x774293012d0a4822f4291175f0a40077428bb00a03bd0a2429f028808560a1413ec284d5030c990a0442b02950300)) (_V 13 0x1d102940b1b0a4c8a2c2910e310a3fc4382d9028d0b1b0a2c13f828a03f30a243bc4284027f0a0c811c2810900)))) 21 ⟨⟨⟨⟨bad,t0⟩,⟨t1,⟨t10,t11⟩⟩⟩,⟨⟨t12.1,⟨t12.2,t13⟩⟩,⟨t14,⟨t16,t18⟩⟩⟩⟩,⟨⟨⟨t24.1,t24.2⟩,⟨t25,⟨t26,t28.1⟩⟩⟩,⟨⟨t28.2,⟨t3,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUO (height:h=256) : uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOj base cur height
 ·exact uDOk base cur height
 ·exact uDOl base cur height
 ·exact uDOm base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70

section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMo (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_37) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqfeb_5) (_L _cqfeb_3)) (_B 6 (_L _cqfeb_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqfeb_12) (_L _cqfeb_13))) (_B 12 (_B 11 (_L _cqfeb_14) (_L _cqfeb_23)) (_B 13 (_L _cqfeb_1) (_L _cqfeb_15))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_16) (_B 16 (_L _cqfeb_17) (_L _cqfeb_11))) (_B 19 (_B 18 (_L _cqfeb_2) (_L (_p _v0))) (_B 20 (_L _cqfeb_18) (_L _cqfeb_0)))) (_B 24 (_B 22 (_L (_p _v9)) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 8 (-1) (_J 15 (_Z 22 15) (_J 15 (_J 9 (_V 12 0x23055d452484c05f0291b410014a0a3c803006fc289e107960319020500) (_V 12 0x54150a14e4116c10c60f01040a3340261c1d680c3c0807f42810300)) (_C 11 (-1) (_V 4 0x112011101050217) (_J 10 (_J 13 (_V 12 0x1c1542124c110a100a0f1e0d640a0a082d07050253010100) (_J 13 (_V 3 0x210010f010d) (_J 13 (_J 11 (_V 11 0x1c154c110a0d420b640a0a082d071e03050253010100) (_J 11 (_V 12 0x1c150a0d0a0b640a0a082d074c041e030502530198170100) (_J 11 (_V 11 0x1c154c110a0d420b640a4c082d071e03050211010100) (_V 11 0x1c150a0d0a0b640a2d074c041e0305025d0198170100)))) (_J 11 (_V 11 0x1c154c110a0f050d420b640a0a082d071e0353010100) (_J 11 (_V 12 0x1c150a0f050d0a0b640a0a082d074c041e03530198170100) (_J 11 (_V 11 0x1c154c110a0f050d420b640a4c082d071e0311010100) (_V 11 0x1c150a0f050d0a0b640a2d074c041e035d0198170100))))))) (_C 11 0 (_V 4 0x111010a01050219) (_J 13 (_V 12 0x1c154c110a100a0f1e0d640c420a0a082d070502b7010100) (_J 13 (_V 3 0x210010f010d) (_J 13 (_V 11 0x1c150a0d640c0a182d074c041e030502c10198190100) (_V 11 0x1c150a0f050d640c0a182d074c041e03c10198190100))))))))) (_C 11 (-1) (_V 4 0x112011101050217) (_J 14 (_J 9 (_V 12 0x8c1575149213017c0a440528290014a0a38803006fc289e107190296160500) (_V 12 0x54150a14e411c610c60e01040a3340261c1c3c0807f42815a160300)) (_J 14 (_V 12 0x1c1542124c110a100a0e640c0a082d070502b7011e160100) (_C 2 0 (_V 12 0x1c1519140f12190e2d074c0405021201411998171e160100) (_J 10 (_V 11 0x1c150a11640a2d07420405025d010a1984171e160100) (_C 11 0 (_V 4 0x111010a0105021b) (_V 11 0x1c150a0e640c0a1a2d074c040502c101981b1e160100)))))))) 22 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23⟩⟩,⟨⟨t4,t5⟩,⟨t6,t7⟩⟩⟩,⟨⟨t9,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMp (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _go 20 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqfeb_37) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqfeb_3) (_B 5 (_L _cqfeb_4) (_L _cqfeb_6)))) (_B 9 (_B 7 (_L _cqfeb_10) (_B 8 (_L _cqfeb_7) (_L _cqfeb_25))) (_B 10 (_L _cqfeb_1) (_B 11 (_L _cqfeb_26) (_L _cqfeb_27))))) (_B 18 (_B 15 (_B 13 (_L _cqfeb_28) (_B 14 (_L _cqfeb_32) (_L _cqfeb_29))) (_B 16 (_L _cqfeb_11) (_B 17 (_L _cqfeb_2) (_L (_p _v0))))) (_B 21 (_B 19 (_L _cqfeb_0) (_B 20 (_L (_p _v12)) (_L (_p _v9)))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 8 629 (_V 12 0x15050284b9040049028fd00c0a0a01040a2524143c0804b428176150300) (_J 14 (_J 8 (_V 12 0xa12761101e80a42103d683028289c21501c04102860f029f010300) (_J 8 (_V 3 0x40f010e0108) (_V 12 0x2849d84407a029001380a3c9c3968302829502004102860f029f010300))) (_J 14 (_C 11 (-1) (_V 4 0x111011001040216) (_J 8 (_V 12 0xa12761101e80a42103d683028289c21501c04102860f029f010300) (_J 8 (_C 2 0 (_V 12 0x19120f111e0e190a11081c074c0305021201411798160100) (_J 13 (_V 11 0xa101e0e640d11081c07420305025d010a1784160100) (_C 11 0 (_V 4 0x110010d01040218) (_V 12 0x2848504168382828041028933085407d0030f0201fd0a0406802980300)))) (_V 12 0xa129d11e410ea0f270e330c0a0a01040a2550203c0807282810300)))) (_J 14 (_V 13 0x23053404d584808602908c0fd00e7a0b9c06bf051902cf0196150500) (_V 12 0x54140a1201e80a424838f83028280410286db050f0229011c150300))))) 21 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t27,t30⟩⟩,⟨t31,⟨t4,t5⟩⟩⟩,⟨⟨t7,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMr (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _go 21 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqfeb_37) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqfeb_5))) (_B 6 (_B 5 (_L _cqfeb_6) (_L _cqfeb_7)) (_B 7 (_L _cqfeb_19) (_L _cqfeb_1)))) (_B 12 (_B 10 (_B 9 (_L _cqfeb_20) (_L _cqfeb_21)) (_B 11 (_L _cqfeb_22) (_L _cqfeb_30))) (_B 14 (_B 13 (_L _cqfeb_11) (_L _cqfeb_2)) (_B 15 (_L _cqfeb_0) (_B 16 (_L (_p _v12)) (_L (_p _v9))))))) (_J 6 (_V 13 0x3983cb4380aa828d047a0a30042ed02b982004bc286fc05010e0a0cb40808142810900) (_J 6 (_V 13 0x3f043983cb4380aa828dcc0c010bb40ae608010e0a18cc10b40808142810900) (_J 6 (_V 13 0x8c10d00f560e017c0a3410334022701de81afc12580c640805ac2810500) (_V 13 0xb710be0f02960a34042028c0b0be10abe085a064505010e0a0cb40808b42810900)))) 17 ⟨⟨⟨⟨bad,t0⟩,⟨t10,t11⟩⟩,⟨⟨t13,t16⟩,⟨t18,t2⟩⟩⟩,⟨⟨⟨t24.1,t24.2⟩,⟨t25,t26⟩⟩,⟨⟨t28,t4⟩,⟨t7,⟨t8,t9⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9Q (height:256≤h) : uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMo base cur height
 ·exact uDMp base cur height
 ·exact uDMq base cur height
 ·exact uDMr base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl : EdgeRate70 :=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem uDOn (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 exact _go 31 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_40) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 10 (_B 8 (_L (_p _v5)) (_B 9 (_L (_p (_g _v5))) (_L _cqfeb_12))) (_B 12 (_B 11 (_L _cqfeb_13) (_L _cqfeb_14)) (_B 13 (_L _cqfeb_23) (_L _cqfeb_1))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_15) (_B 16 (_L _cqfeb_16) (_L _cqfeb_17))) (_B 19 (_B 18 (_L _cqfeb_11) (_L _cqfeb_2)) (_B 20 (_L (_p _v0)) (_L _cqfeb_18)))) (_B 25 (_B 23 (_B 22 (_L _cqfeb_0) (_L (_p _v9))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 8 (-1) (_J 16 (_Z 23 16) (_J 16 (_J 10 (_V 12 0x166fac396014b300e5441505839412ea760e4823c378391106b700e4046da8038d11b6a00e282cdf58388077a920e1004fe0c3830500) (_V 12 0x47cbc3962a9a0a540f21f839201c9c60e440d22c039003e9780e340dcd2838a023e5e0e2005fba83843fe70a0c0fa5e03810100)) (_C 11 (-1) (_V 4 0x113011201060218) (_J 11 (_J 14 (_V 11 0x11f2f0e580d22c039303c87e0e49ff382917fce0a4005fba838e0493e00e2dff38289023e5e0e20ff9c2830100) (_J 14 (_V 3 0x2110110010e) (_J 14 (_V 12 0x11f2f0e59ff3829280117fce0a38124f8038b7fce0a2408f9783880348b00e1405fba83843fe70a0c1a45803980100) (_V 12 0x11f2f0e59ff3829280117fce0a40ff9c28e0493e00e2dff38289023e5e0e200d22c0385017eea0e101a45803980100)))) (_C 11 0 (_V 4 0x112010b0106021a) (_J 14 (_V 12 0x47cbc39603c87e0e49ff382917fce0a4005fba838e0493e00e340d22c038b7fce0a2408f9783883fe70a0c124f803810100) (_J 14 (_V 3 0x2110110010e) (_J 14 (_V 12 0x11f2f0e5a0045ff3828e0493e00e35ff38299023e5e0e200f21f8385017eea0e10ff9c2830513ae0e041e43f039a0100) (_V 12 0x11f2f0e5a0045ff382903fe70a38124f8038d7fce0a6408f97838803c87e0e1405fba83840513ae0e041e43f039a0100))))))))) (_C 11 (-1) (_V 4 0x113011201060218) (_J 15 (_J 10 (_V 12 0x166fac396014b300e5441505839412ea760e4841adc0391106b700e3c46da8038d11b6a00e282cdf58388013f830e0c1dea483970500) (_V 12 0x47cbc3962a9a0a540f21f83920348b00e440d22c038f03e9780e340dcd2838a023e5e0e20ff9c28303e9780e0405fba83970100)) (_J 15 (_V 12 0x47cbc3960348b00e4c0f21f83927fce0a45ff3828f0493e00e35ff38289023e5e0e20ff9c2830493e00e0405fba83970100) (_C 2 0 (_J 11 (_J 12 (_V 10 0x47cbc3962a9a0a540f21f83922a9a0a3c0dcd2838c03e9780e2c08f9783883fe70a0c05fba83970100) (_J 12 (_V 11 0x11f2f0e58aa682952a9a0a3d54d028c03e9780e2c08f97838803c87e0e14ff9c2830790fc0e6005fba83970100) (_J 12 (_V 11 0x11f2f0e580790fc39503c87e0e480d22c0399052cef0e3414b3bc38c023e5e0e20ff9c283082a0b0e0805fba83970100) (_V 12 0x47cbc3962a9a0a55ff3828f55340a300fa5e038b023e5e0e200f21f83853fe70a0d54d029a0790fc0e6005fba83970100)))) (_V 4 0x10f011b010b011a)) (_J 11 (_V 11 0x11f2f0e59ff382920493e00e2c08f9783880348b00e14ff9c2837fce0a05ff3829a0691600e6005fba83970100) (_C 11 0 (_V 4 0x112010b0106021c) (_V 12 0x47cbc3962a9a0a5554d02922a9a0a3c0fa5e038d023e5e0e200dcd283853fe70a0c0fa5e038106e6940e7005fba83970100)))))))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t19,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨⟨t7,t9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOo (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOp (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t16,t17,t24,t26,t27,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh4,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh4,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t14,t16,t17,t24,t26,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t2,t26,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t15,t16,t24,t27,t30,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t15,t16,t27,t30,t31,t4]
      ·linarith only[bad,hh3,t10,t15,t16,t2,t24,t27,t30,t31,t4,t7]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t16,t27,t30,t31,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
   ·clear * - t1 t10 t13 t2 t24 t26 t30 t31 t4 t7 t8 t9 bad; omega
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDOq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 exact _go 31 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqfeb_40) (_L (_p _v7))) (_B 3 (_L (_p _v10)) (_L _cqfeb_5))) (_B 6 (_B 5 (_L _cqfeb_6) (_L _cqfeb_7)) (_B 7 (_L _cqfeb_19) (_B 8 (_L _cqfeb_1) (_L _cqfeb_20))))) (_B 14 (_B 11 (_B 10 (_L _cqfeb_21) (_L _cqfeb_22)) (_B 12 (_L _cqfeb_30) (_B 13 (_L _cqfeb_11) (_L _cqfeb_2)))) (_B 16 (_B 15 (_L _cqfeb_0) (_L (_p _v12))) (_B 17 (_L (_p _v9)) (_B 18 (_L _0) (_L _0)))))) (_J 6 (_V 13 0x4d1dc0e3efed428e0a501c0e343ea21838c84af0a2c05eaf038a04d1dc0e2013477038704336f0e180d7634385047cbe0e0efed42820300) (_J 6 (_V 13 0x35d8d0e4013477038fbfb50a3829407038d0357880e3212bc28b017abc0e2813477038804d1dc0e1c11f2f8386d5e20a12fed42820300) (_J 6 (_C 0 716 (_V 9 0x30f010e0e0c030803070206060407010511) (_C 8 (-257) (_V 13 0x59beb0e4029677838f04484c0e384ba9d838d0a59de0e202967783870611920e1825ef983840797be0e0c04fe0c3820497ae0e0474b02920500) (_V 13 0x7da490e4030dac438f053c710e3869edc838d0c36b10e2030dac438706fa400e1822e34038401bf510e080475543810a78660e480f2f7c3910700))) (_V 13 0xb05130e40506b7038f3290f00e3456ecd038c0317390e2c308f4438a141adc0e20506b70387077d120e18173ab8385166fb60e0c0efa243820f00)))) 17 ⟨⟨⟨⟨bad,t1⟩,⟨t10,t11⟩⟩,⟨⟨t13,t16⟩,⟨t18,⟨t2,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,t25⟩,⟨t26,⟨t28,t4⟩⟩⟩,⟨⟨t7,t8⟩,⟨t9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUP (height:256≤h) : uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOn base cur height
 ·exact uDOo base cur height
 ·exact uDOp base cur height
 ·exact uDOq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70

section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMc (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 _v2) (_m 105 _v0)) (_m 121 _v4)) (_m 72 _v5)) (_m 147 _v6)) (_m 165 _v7)) (_m 48 _v8)) (_m 172 (_n 0))) (_m 36 _v9)) (_m 8 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqfeb_5) (_L _cqfeb_3)) (_B 6 (_L _cqfeb_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqfeb_12) (_L _cqfeb_13))) (_B 12 (_B 11 (_L _cqfeb_14) (_L _cqfeb_23)) (_B 13 (_L _cqfeb_1) (_L _cqfeb_15))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_16) (_B 16 (_L _cqfeb_17) (_L _cqfeb_8))) (_B 19 (_B 18 (_L _cqfeb_9) (_L _cqfeb_2)) (_B 20 (_L (_p _v0)) (_L _cqfeb_18)))) (_B 24 (_B 22 (_L _cqfeb_0) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x2d05afc577c500974292011d0a40083428e3d0c02cc0a2405a0287f00328020500) (_V 12 0x1b058405405ac292ab10013b0a3806bc28c014b0a27601e400c60080ce02810300)) (_J 14 (_J 13 (_V 12 0x9059a44de44840404038c03694304021201c200804a02810100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 384 (_J 10 (_J 11 (_V 11 0x24167912100d690ba50a100848073003080283010100) (_J 11 (_V 12 0x2416100d100ba50a100848077904300308028301f2170100) (_J 11 (_V 11 0x24167912100d690ba50a79084807300308021a010100) (_V 11 0x2416100d100ba50a48077904300308029301f2170100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x241610123011a50a480769043003080293011018d2170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x9058403694304065201de410c00c200804e0281f21a0100)))) (_C 2 128 (_J 10 (_J 11 (_V 11 0x24167912100e080d690ba50a10084807300383010100) (_J 11 (_V 12 0x2416100e080d100ba50a10084807790430038301f2170100) (_J 11 (_V 11 0x24167912100e080d690ba50a7908480730031a010100) (_V 11 0x2416100e080d100ba50a4807790430039301f2170100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x241610121011080da50a48076904300393011018d2170100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 11 0x90584038203694304065201de410c00c04e0281f21a0100))))))) (_J 15 (_C 2 0 (_V 12 0x9016a5156513c00fa50e01200a1c079028420025d0101af0a640f202970400) (_J 10 (_V 11 0x24161012300fa50a48076904080293011019d2170100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 11 0x9058c03c403a94304069201de410200804e0281f21b0100)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMd (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDMe (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 exact _go 20 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqfeb_41) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqfeb_3) (_B 5 (_L _cqfeb_4) (_L _cqfeb_6)))) (_B 9 (_B 7 (_L _cqfeb_10) (_B 8 (_L _cqfeb_7) (_L _cqfeb_25))) (_B 11 (_B 10 (_L _cqfeb_1) (_L _cqfeb_26)) (_B 12 (_L _cqfeb_27) (_L _cqfeb_28))))) (_B 20 (_B 16 (_B 14 (_L _cqfeb_31) (_B 15 (_L _cqfeb_32) (_L (_p _v4)))) (_B 18 (_B 17 (_L _cqfeb_29) (_L _cqfeb_8)) (_B 19 (_L _cqfeb_9) (_L _cqfeb_2)))) (_B 23 (_B 21 (_L (_p _v0)) (_B 22 (_L _cqfeb_0) (_L (_p _v12)))) (_B 25 (_B 24 (_L (_p _v9)) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 0 198 (_C 1 131 (_J 13 (_J 16 (_J 8 (_J 14 (_V 11 0x4056ec50045828e900c100a24086c0799061802f9010300) (_V 11 0x4054052c28e900d100a01160a249021b01e641860080a7c2810300)) (_J 8 (_V 3 0x41101100108) (_V 12 0x4056ec5004802912410900c100a01160a25b02264186008083c2810300))) (_J 16 (_C 11 (-1) (_V 4 0x11401130104021a) (_J 8 (_V 12 0x10155b0d350c100a24086c0701af0a180458283180201540a0408b029a0300) (_J 8 (_V 12 0x101535149010100a6c086c0701af0a180458283180201890a0408b029a0300) (_V 12 0x1015df14d81124106c0c100a01160a25b0226418600808cc2810300)))) (_J 16 (_V 13 0x2d05c052c296891504970a44052c290f00dc20b1609ff06021e0a14a00805682810500) (_V 12 0x1b05c4054045829301760a44052c290900d100a01af0a18093828518023e010300)))) (_J 16 (_V 12 0x10152b112410bb0d900c100a01160a25b01e6418600805502810300) (_J 16 (_V 12 0x101507112410df0d6c0c100a01160a25b01e6418600805502810300) (_J 16 (_V 6 0x11605110110020501190118) (_V 12 0x1b05c40540bf8291020f0a42403040280458289990603d60a14600805502980300))))) (_V 12 0x18174915c012550f600c720b1509300711061002bb190200)) (_V 12 0x905c40540480292900c100a01160a25201e64186008083c281bb180300)) 24 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨⟨t2,t24.1⟩,⟨t24.2,t25⟩⟩⟩⟩,⟨⟨⟨t26,⟨t27,t3⟩⟩,⟨⟨t30,t31.1⟩,⟨t31.2,t4⟩⟩⟩,⟨⟨t5,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDMf (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 exact _go 20 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqfeb_41) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 4 (_L (_p _v10)) (_B 5 (_L _cqfeb_5) (_L _cqfeb_6)))) (_B 9 (_B 7 (_L _cqfeb_10) (_B 8 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 11 (_B 10 (_L _cqfeb_19) (_L _cqfeb_1)) (_B 12 (_L _cqfeb_20) (_L _cqfeb_21))))) (_B 19 (_B 16 (_B 14 (_L _cqfeb_22) (_B 15 (_L _cqfeb_30) (_L _cqfeb_35))) (_B 17 (_L _cqfeb_8) (_B 18 (_L _cqfeb_9) (_L (_p _v4))))) (_B 22 (_B 20 (_L _cqfeb_0) (_B 21 (_L (_p _v12)) (_L (_p _v9)))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_J 9 (_V 13 0x791418138e1201f00a418435e42e1825b0202c1a4010600c04402810300) (_J 9 (_V 13 0x1b055e450604e3849a0418435e42e40242c186814600c04402810300) (_J 9 (_C 0 357 (_V 9 0x31401130e10030b030a0209060507020516) (_C 6 0 (_C 0 358 (_V 9 0x31401130e10030b02090605040205180317) (_J 15 (_J 7 (_V 13 0x52c294891307860a40583c052c28bc209b40801e20a1ffc1bc010a00c05102810500) (_V 13 0x2050204c0440291520f080b240814073306300408037b0161180100)) (_V 13 0xb41589130211014b0a3c052c28b160ac209ff06012e0a17c010a00c05682810500))) (_V 13 0x3614221302a40a44d82f38285025b022641a4010600c0884297f1160300))) (_V 13 0xd2029504960a501e5829206600a40d438173428d04960a2c090028901c80a201b0028401200a0c37582812400)))) 22 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨t10,⟨t11,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t18,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨t28.1,⟨t28.2,t3⟩⟩⟩,⟨⟨t7,⟨t8,t9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uB9N (height:h=128) : uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMc base cur height
 ·exact uDMd base cur height
 ·exact uDMe base cur height
 ·exact uDMf base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD : EdgeRate70 :=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem uDOX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 _v2) (_m 71711 _v0)) (_m 82645 _v4)) (_m 49074 _v5)) (_m 10934 _v6)) (_m 100000 _v7)) (_m 32716 _v8)) (_m 10934 (_n 0))) (_m 24537 _v9)) (_m 5467 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 10 (_B 8 (_L (_p _v5)) (_B 9 (_L (_p (_g _v5))) (_L _cqfeb_12))) (_B 12 (_B 11 (_L _cqfeb_13) (_L _cqfeb_14)) (_B 13 (_L _cqfeb_23) (_L _cqfeb_1))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_15) (_B 16 (_L _cqfeb_16) (_L _cqfeb_17))) (_B 19 (_B 18 (_L _cqfeb_8) (_L _cqfeb_9)) (_B 20 (_L _cqfeb_2) (_L (_p _v0))))) (_B 25 (_B 23 (_B 22 (_L _cqfeb_18) (_L _cqfeb_0)) (_B 24 (_L (_p _v9)) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114011301060218) (_J 15 (_J 10 (_V 12 0x77cf43976e810a5815c49c395064e290e4c0be67c39105789b0e3c179c7038d05e71c0e280ef9e8388027efc0e11ab1c2830500) (_V 12 0x47e2c3972ab60a580f21fc39301c8f90e440d217438f03e9080e340dcc4c38a023f160e2005fd9038440110a0c0fa4203810300)) (_J 15 (_J 14 (_V 12 0x17f6429701181f0e50050b543932ab60a44aad828f7fcc0a38061a8038d2ab60a26fec8288155b0a0c061a803810100) (_J 14 (_V 3 0x211010f010e) (_J 14 (_J 11 (_V 12 0x5fd90a5caad829356112ab60a38061a8038b2ab60a26fec828801181f0e15ff30284155b0a0c08c0f83980100) (_C 11 0 (_V 4 0x113010b0106021a) (_V 12 0x5fd90a5d5844aad828e0186a00e34aad8299bfb20a20050b543857fcc0a10556c28301b1560e040a16a839a0100))) (_J 11 (_V 12 0x5fd90a5caad829356112ab60a3c556c28e0186a00e2caad8289bfb20a2004607c3857fcc0a1008c0f83980100) (_C 11 0 (_V 4 0x113010b0106021a) (_V 12 0x5fd90a5d5844aad828f155b0a38061a8038d2ab60a66fec82880142d50e15ff3028401b1560e040a16a839a0100)))))) (_J 16 (_C 2 0 (_J 11 (_J 12 (_V 10 0x47e2c3972ab60a580f21fc393017f640e40aad828f0373130e300fa42038b023f160e2100442830300) (_J 12 (_V 11 0x11f8b0e5caad8296017f640e40aad828f556c0a300fa42038b023f160e200f21fc38540110a0c1e43f83980300) (_J 12 (_V 11 0xbfb20a5c050b543960285aa0e4ffe6029002303e0e640dcc4c38d0373130e3005fd903882ab60a0c15c49c3820200) (_V 12 0x47e2c3972ab60a5805fd9039080220a3d55b028c03e9080e2c08fc5838803c87f0e150044283556c0a681e43f83980300)))) (_V 4 0x10f011b010b011a)) (_J 11 (_V 11 0x5fd90a5caad82937fcc0a40061a8038bbfb20a2004607c385155b0a0caad82812ab60a6808c0f83980100) (_C 11 0 (_V 4 0x113010b0106021c) (_V 12 0x47e2c3972ab60a5955b0293017f640e40aad828f03e9080e3408fc583880373130e15004428303e9080e041b989839c0300)))) (_J 16 (_V 3 0x1110110010f) (_V 3 0x11101100119)))))) 24 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13.1,⟨t13.2,t14⟩⟩,⟨⟨t15,t16⟩,⟨t19,t2⟩⟩⟩⟩,⟨⟨⟨t20,⟨t21,t22⟩⟩,⟨⟨t23.1,t23.2⟩,⟨t4,t5⟩⟩⟩,⟨⟨⟨t6,t7⟩,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_42) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_3)) (_B 6 (_L _cqfeb_4) (_L _cqfeb_6)))) (_B 10 (_B 8 (_L _cqfeb_10) (_B 9 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 12 (_B 11 (_L _cqfeb_25) (_L _cqfeb_1)) (_B 13 (_L _cqfeb_26) (_L _cqfeb_27))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_28) (_B 16 (_L _cqfeb_31) (_L _cqfeb_32))) (_B 19 (_B 18 (_L _cqfeb_29) (_L _cqfeb_8)) (_B 20 (_L _cqfeb_9) (_L _cqfeb_2)))) (_B 24 (_B 22 (_L (_p _v0)) (_B 23 (_L _cqfeb_0) (_L (_p _v12)))) (_B 26 (_B 25 (_L (_p _v9)) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115011401050219) (_C 1 133 (_J 17 (_J 15 (_J 10 (_J 16 (_V 11 0x2ab60a58aad829503e9080e4005fd9038f2ab60a317f6428a011f8b0e240d217438440110a0c1a42e83990300) (_C 11 0 (_V 4 0x11401100105021b) (_V 11 0x2ab60a580ef948394017f640e3caad828c5fd90a28047e2c38903e9080e1c0dcc4c38440110a0c1b989839b0300))) (_J 10 (_V 3 0x4120111010a) (_V 12 0xaad829601f3af0e540d217439402fec80e497f64291017f640e38aad828c03e9080e2c047e2c38a40110a0c09a6903810300))) (_V 12 0xaad829603be520e51d12c2925fd90a4407cebc38f017f640e38aad828c0373130e2c047e2c38975f50a1d00442830300)) (_J 17 (_J 16 (_J 8 (_J 15 (_J 10 (_V 11 0x2ab60a58aad829503e9080e4005fd9038f2ab60a317f6428a011f8b0e240d217438440110a0c1a42e83990300) (_J 10 (_V 3 0x412010a0108) (_V 12 0xaad829601f3af0e540d217439402fec80e4809a690390017f640e38aad828c017f640e2c047e2c38a5fd90a2100442830300))) (_V 12 0xaad829603485d0e51d12c29275f50a4007cebc38f017f640e38aad828c0373130e2c047e2c3895fd90a2100442830300)) (_V 11 0x2ab60a58aad8295017f640e440fa4203902ab60a30047e2c389011f8b0e200d217438440110a0c1a42e83990300)) (_C 11 0 (_V 4 0x11401100105021b) (_J 8 (_J 15 (_J 10 (_V 12 0xaad8296017f640e3caad828c03be520e2d7f6428a011f8b0e24aad82870373130e11004428303be520e041b989839b0300) (_J 10 (_V 3 0x412010a0108) (_V 12 0xaad829603485d0e500bfb2039201f3af0e4005fd9038e2ab60a300fa42038b011f8b0e297f6428840110a0c09a6903810300))) (_V 12 0xaad829603be520e51d12c29201f3af0e3c05fd9038e2ab60a300dcc4c38b011f8b0e257f6428875f50a1d00442830300)) (_V 12 0xaad8296017f640e44aad828c03be520e2c047e2c389011f8b0e20aad82870373130e11004428303be520e041b989839b0300)))) (_J 17 (_V 13 0x5fd90a61aef42972ba60a5804607c394011b190e49aef42917fcc0a38b25828dd8080a2e5e50286155b0a0c4e0429a0100) (_V 12 0x47e2c3982ab60a580d2174394e8960a4807cebc391017f640e38aad828c03e9080e2c0c9eb038640110a0dd7d42810300)))) (_V 12 0xff98298c3090a5808c0f839401ff300e4ffe6028e0130a60e340bcd1c38b7fcc0a24aad828302f22b0e0807cebc39a0200))) 25 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t12.1⟩,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t15,t16⟩⟩,⟨⟨t17,t2⟩,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨⟨t30,t31.1⟩,⟨t31.2,t4⟩⟩⟩,⟨⟨t5,⟨t7,t8⟩⟩,⟨⟨t9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOa (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 exact _go 30 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfeb_42) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 10 (_B 8 (_L _cqfeb_6) (_B 9 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 12 (_B 11 (_L _cqfeb_19) (_L _cqfeb_1)) (_B 13 (_L _cqfeb_34) (_L _cqfeb_20))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_21) (_B 16 (_L _cqfeb_22) (_L _cqfeb_30))) (_B 19 (_B 18 (_L _cqfeb_8) (_L _cqfeb_9)) (_B 20 (_L _cqfeb_2) (_L _cqfeb_0)))) (_B 24 (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 10 (_V 13 0x336940e56008829405dfd00e4c299b4039158750a43f0a428f0336940e340cda5038b02cc3e0e2808fc5838902fec80e1200882830600) (_J 10 (_V 13 0x23f160e580cda5039580220a50177f403930234a00e4561d4290fc290a3c0cda5038d0336940e2c0bfb2038a8d280a1e00882830600) (_J 10 (_C 11 179 (_C 0 358 (_C 6 0 (_V 9 0x31501140e11030d020a0607040203190518) (_J 12 (_V 13 0x373130e5405b62c39405789b0e4c507ec03910373130e34141ba438c0373130e2c08162038a01df3d0e2409fbf03846ac70a0c06207c3820500) (_J 12 (_V 13 0x23f160e580cda5039580220a50177f403930234a00e4561d4290fc290a3c0cda5038d02fec80e300cda5038b8d280a1e00882830600) (_J 12 (_V 13 0x1df3d0e580dcc4c395016d8b0e5015e26c393081a2c0e440dcc4c38d0205880e300dcc4c38b0327ac0e1c09fbf03846ac70a0c06207c3820500) (_C 1 666 (_C 11 178 (_V 11 0x315011405130e11030d030b020a0607050607020a1b) (_V 14 0x4a6883960154830e5405520c38daad80a30186a0038b55c20a241181f038501ff300e1155b028308c0f80e6c07fd6c39a06c5580e66a6ac2980400)) (_V 7 0x1140a12030b020a0702031a0218)))))) (_J 12 (_V 13 0x373130e5405b62c39405789b0e4c507ec03910373130e34141ba438c0373130e2c08162038a01df3d0e2409fbf03846ac70a0c06207c3820500) (_J 12 (_V 12 0x2fec8296e3240a54aad8294020ccc0e4c46e42905fd10a3f8c9028dff980a338c9028b2ab60a0d1a502980200) (_J 12 (_V 13 0x29eef0e580fa42039501b1560e501ea364393049a820e440fa42038d0237b20e300fa42038b0294320e1c0dfa50384957d0a0c06207c3980700) (_C 7 0 (_J 8 (_V 13 0x373130e5405b62c39405789b0e4c507ec03910373130e340dcc4c38b0205880e28077cf43890506e90e2009fbf03846ac70a0c06207c3820500) (_V 11 0x2ab60a500d217439309a62e0e48aad828c011f8b0e24047e2c388017f640e11004428303e9080e640dcc4c3980300)) (_V 11 0x315011405130e11030d030b020a0607050607190a17)))))) (_V 14 0x47e2c395b5450a500627443930e0e7e0e48047e2c38d0652ac0e2da91828a023f160e24141ba438502fec80e1200882830533210e042837483970600)) (_V 13 0x270420e5811dcb03950991680e4c133490391afe70a400acb1438f04772c0e3411dcb038b01ab1c0e280538e038904fdf80e1356382830a00)))) 23 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨t13,⟨t15,t16⟩⟩,⟨⟨t18,t2⟩,⟨t23,t24.1⟩⟩⟩⟩,⟨⟨⟨t24.2,⟨t25,t26⟩⟩,⟨⟨t28.1,t28.2⟩,⟨t4,t7⟩⟩⟩,⟨⟨t8,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uApX (height:h=128) : uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOX base cur height
 ·exact uDOY base cur height
 ·exact uDOZ base cur height
 ·exact uDOa base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj : EdgeRate70 :=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem uDOb (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 exact _go 27 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 10 (_L c) (_B 11 (_L x) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 _v2) (_m 67572 _v0)) (_m 77881 _v4)) (_m 46395 _v5)) (_m 100000 _v6)) (_m 94498 _v7)) (_m 30930 _v8)) (_m 100000 (_n 0))) (_m 23198 _v9)) (_m 5155 _v10))))) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqfeb_5) (_L _cqfeb_3)) (_B 6 (_L _cqfeb_4) (_L (_p _v5))))) (_B 10 (_B 8 (_L (_p (_g _v5))) (_B 9 (_L _cqfeb_12) (_L _cqfeb_13))) (_B 12 (_B 11 (_L _cqfeb_14) (_L _cqfeb_23)) (_B 13 (_L _cqfeb_1) (_L _cqfeb_15))))) (_B 21 (_B 17 (_B 15 (_L _cqfeb_16) (_B 16 (_L _cqfeb_17) (_L _cqfeb_8))) (_B 19 (_B 18 (_L _cqfeb_9) (_L _cqfeb_2)) (_B 20 (_L (_p _v0)) (_L _cqfeb_18)))) (_B 24 (_B 22 (_L _cqfeb_0) (_B 23 (_L (_p _v9)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x113011201050217) (_J 14 (_J 9 (_V 12 0x7145839601c7880e5409884839405f11d0e480b2ea83900527c40e385e2828c06ef4c0e240e289c387025c1a0e0d92bc2820500) (_V 12 0x43f6839628460a540e42ac39201ad660e400c5f7038e03b24e0e300d0088389021fb10e1c05a9d83833c690a081f35703810300)) (_J 14 (_J 13 (_V 12 0x16a782960107f40e4c04c0e439228460a40a11828e78d20a3405c48838c28460a22d4ec28714230a080b3df03810100) (_J 13 (_V 3 0x210010e010d) (_J 13 (_C 2 384 (_J 10 (_J 11 (_V 11 0x5a9e0a5804c0e439228460a34041fd038b0171220e28a118288b53b0a1de34828314230a080579683810100) (_J 11 (_V 12 0x16a7829628460a34a11428b0171220e28a118288b53b0a1c04c0e438478d20a0c508c282015e5a0e040981c83970100) (_J 11 (_V 11 0x5a9e0a5804c0e439228460a34041fd038b0171220e2804c0e8388b53b0a1de34828314230a0959982810100) (_V 12 0x5a9e0a58a11828d28450a2c05c48838a0108b53b0a1c04c0e438478d20a0c508c28201869f0e040981c83970100)))) (_V 5 0x310010d0119010a0118)) (_J 10 (_V 12 0x16a7829628450a49e3482910171220e2ad4ec2870107f40e11e34828314230a08061a8038128460a60083fa03970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x5a9e0a58a11828d0171220e30a118299010ab53b0a1c04c0e438478d20a0c508c28202f7c20e040981c839a0100)))) (_C 2 128 (_J 10 (_J 11 (_V 11 0x5a9e0a5804c0e439228460a38508c28d0107f40e2c05c48838a28460a22d4ec28778d20a0c0579683810100) (_J 11 (_V 12 0x16a7829628460a38508c28d28450a2c05c48838a28460a22d4ec2870130390e11e348283015e5a0e040981c83970100) (_J 11 (_V 11 0x5a9e0a5804c0e439228460a38508c28d0107f40e2c05c48838a01303a0e22d4ec28778d20a0d59982810100) (_V 12 0x5a9e0a58a11828e14230a34a11428b0171220e280422d4ec2870130390e11e34828301869f0e040981c83970100)))) (_V 5 0x110010e0119010a0118)) (_J 10 (_V 12 0x16a7829628450a48a11829114230a3405c48838ab53b0a1c041fd038478d20a0c061a8038128460a60083fa03970100) (_C 11 0 (_V 4 0x112010a0105021a) (_V 12 0x5a9e0a58a11828e14230a3405c48838c28460a64042ad4ec2870130390e11e34828302f7c20e040981c839a0100))))))) (_J 15 (_C 2 0 (_V 12 0x2d4f0296b8910a55a01c293f1a40a3ee24428e016a760e1c0981c838428460a0b8e3428101d9270e641303903970200) (_J 10 (_V 11 0x5a9e0a58a11429278d20a3c05c48838ab53b0a1c041fd038414230a08061a8038128460a64083fa03970100) (_C 11 0 (_V 4 0x112010a0105021b) (_V 12 0xb53c0a580457c69028f508a0a380b890038c50890a6805a9d83870260720e10a11828205ef7d0e0413039039b0200)))) (_J 15 (_V 3 0x110010f010e) (_V 3 0x110010f0118)))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨⟨t11,t12.1⟩,⟨t12.2,t13.1⟩⟩⟩,⟨⟨t13.2,⟨t14,t15⟩⟩,⟨⟨t16,t19⟩,⟨t2,t20⟩⟩⟩⟩,⟨⟨⟨t21,⟨t22,t23.1⟩⟩,⟨⟨t23.2,t4⟩,⟨t5,t6⟩⟩⟩,⟨⟨t7,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOc (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOd (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 exact _go 29 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqfeb_43) (_B 2 (_L (_p _v6)) (_L (_p _v10)))) (_B 4 (_L _cqfeb_3) (_B 5 (_L _cqfeb_4) (_L _cqfeb_6)))) (_B 9 (_B 7 (_L _cqfeb_10) (_B 8 (_L _cqfeb_7) (_L _cqfeb_25))) (_B 10 (_L _cqfeb_1) (_B 11 (_L _cqfeb_26) (_L _cqfeb_27))))) (_B 18 (_B 15 (_B 13 (_L _cqfeb_28) (_B 14 (_L _cqfeb_31) (_L _cqfeb_32))) (_B 16 (_L _cqfeb_29) (_B 17 (_L _cqfeb_8) (_L _cqfeb_9)))) (_B 21 (_B 19 (_L _cqfeb_2) (_B 20 (_L (_p _v0)) (_L _cqfeb_0))) (_B 22 (_L (_p _v12)) (_B 23 (_L (_p _v9)) (_L _0)))))) (_J 13 (_J 15 (_J 8 (_J 14 (_V 12 0x28460a500756b03930c1002af190e3805a9d838c28460a296a7c288010fda0e1c040cd43863c690a080ac2603810300) (_V 12 0x28460a5030400d008838e016a760e34a11828a02af190e256a7c288010fda0e1c040cd43863c690a081b289c3810300)) (_J 8 (_V 3 0x410010f0108) (_V 12 0xa11829401d5ac0e4c0abc6439202d4f80e416a7c28f016a760e30a11828a010fda0e200ec9383863c690a080ac2603810300))) (_J 15 (_C 11 (-1) (_V 4 0x113011201040217) (_J 8 (_V 13 0xa1182940c10d96d0a36442428c28460a296a7c288010fda0e1c0ec93838602af190e0cf1a4282038a050e041578c83970300) (_J 8 (_V 12 0xa11829491090a4c05a9d838f28460a28043f5c388010fda0e1c0ec93838602af190e0cf1a4282041b0e0e041578c83970300) (_V 12 0xa11829402304b0e4c087ee83905a9f0a3c043f5c38c28460a280abc64389010fda0e20040cd43863c690a0816e9403810300)))) (_J 15 (_V 13 0x1c5160e580d00883950158800e502e21d83900340220e3c09706838d01e7a20e2c8e9c28901b0030e181548dc38564af0a080eed1c3810500) (_V 12 0x43f6839628460a500ead603900340220e3c05a9d838d28460a280abc643890103350e18172c243853c690a080e28143810300)))) (_J 15 (_V 12 0xa1182946b3c0a416a7c28f01d5ac0e3405a9d838c28460a280abc64389010fda0e1c040cd43863c690a080e28143810300) (_J 15 (_V 12 0xa118294109d0a416a7c28f02304b0e34043f5c38c28460a280abc64389010fda0e1c040cd43863c690a080e28143810300) (_J 15 (_V 13 0x1c5160e580756b0395dfae0a5011d0a039001d5ac0e3c09706838cf5fe0a2c081bbc38901b0030e1809f52c38564af0a0812b3ac3810500) (_V 12 0x43f6839628460a5359b029001d5ac0e3c05a9d838c28460a280abc643890103350e180bd8743853c690a080e28143810300))))) 23 ⟨⟨⟨⟨bad,⟨t0,t10⟩⟩,⟨t12.1,⟨t12.2,t13⟩⟩⟩,⟨⟨t14,⟨t16,t17⟩⟩,⟨t2,⟨t24.1,t24.2⟩⟩⟩⟩,⟨⟨⟨t25,⟨t26,t27⟩⟩,⟨t30,⟨t31.1,t31.2⟩⟩⟩,⟨⟨t4,⟨t5,t7⟩⟩,⟨t8,⟨t9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDOe (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 exact _go 30 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L w) (_L k))) (_B 4 (_L h) (_B 5 (_L e) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L c) (_L x)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqfeb_43) (_B 2 (_L (_p _v6)) (_L (_p _v7)))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfeb_5)) (_B 6 (_L _cqfeb_3) (_L _cqfeb_4)))) (_B 11 (_B 9 (_B 8 (_L _cqfeb_6) (_L _cqfeb_10)) (_B 10 (_L _cqfeb_24) (_L _cqfeb_7))) (_B 13 (_B 12 (_L _cqfeb_19) (_L _cqfeb_1)) (_B 14 (_L _cqfeb_34) (_L _cqfeb_20))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L _cqfeb_21) (_L _cqfeb_22)) (_B 18 (_L _cqfeb_30) (_L _cqfeb_35))) (_B 21 (_B 20 (_L _cqfeb_8) (_L _cqfeb_9)) (_B 22 (_L (_p _v4)) (_L _cqfeb_2)))) (_B 27 (_B 25 (_B 24 (_L _cqfeb_0) (_L (_p _v12))) (_B 26 (_L (_p _v9)) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 11 (_V 13 0x78ede0e6005a9d83970680c00e547488f039336c10a44144a8c390078ede0e381f8eb838b065f1c0e2821fb10384016a760e0c444dd83811200) (_J 11 (_V 13 0x65f1c0e641e3b78398016a760e5c1a03003950612480e4cdb042910512a30e401e3b7838e087ec40e2c061248387016a760e0c444dd83811200) (_J 11 (_C 0 357 (_V 9 0x31801170e13030e030c020b06070702051a) (_C 6 0 (_C 0 358 (_V 9 0x31801170e13030e020b06070402051c031b) (_J 13 (_V 13 0x340220e6005620039723a70a584b8bf03930340220e3812eccc38d01e7a20e2c07145838a01d3aa0e2009706838464af0a0c0e5e803810500) (_J 13 (_V 13 0x43f680e641738243980230900e5c047e8439005ce090e3816a76038d027dd80e2c103350388031d4e0e1fc6902830a9e2f0e0407513439c0c00) (_J 13 (_V 13 0x1c5160e640d00883980158800e5c8e9c2960794b80e4c0d008838e01e7a20e34074ea838802f61d0e1c09706838464af0a0c0e5e803810500) (_C 11 179 (_J 9 (_V 13 0x340220e6005620039712e2fc0e4c0d008838e23a70a30079e8838b01c5160e2812eccc38901b0030e2009706838464af0a0c0eed1c3810500) (_J 18 (_V 13 0x28460a5c247f7039403b24e0e48a11828d010fda0e28043f5c3890103350e1805a9d83843c690a0c106c3838102066a0e74110d5c39c0300) (_V 14 0x2d4f0299b8910a5cf41c296028ace0e4c07649c39201d9270e3804825838b0247d80e1fa754286f1a40a10a118283e38d0a04074ea839d0200))) (_V 14 0x43f5c398ab290a5f1dd42950d4b220e50043f5c38e64ae0a2c087ed038a05fa280e2012eccc38502d4ec0e11e3482830726450e0425d99839d0600)))))) (_C 2 331 (_V 13 0x10fda0e64061a803980186a00e5c040cd4395024bc60e4c061a8038eed8f0a1c05a9d83843c690a0c071c6838202946e0e700644f039a0300) (_V 13 0xb53c0a66d4ec298047bcb0e52d4ec28e0235760e32d4ec28bacce0a23c69028428460a0c04171c39c0542b60e6e95c829a0200)))) (_V 13 0x41d1e0e641932b83980721d80e541fd640393874d0a4419f464390064cae0e380b53b038b0241fe0e2821fb10384016a760e0c4956983811200)))) 26 ⟨⟨⟨⟨bad,⟨t0,t1⟩⟩,⟨⟨t10,t11⟩,⟨t12.1,t12.2⟩⟩⟩,⟨⟨⟨t13,t14⟩,⟨t15,t16⟩⟩,⟨⟨t18,t2⟩,⟨t23,t24.1⟩⟩⟩⟩,⟨⟨⟨⟨t24.2,t25⟩,⟨t26,t27⟩⟩,⟨⟨t28.1,t28.2⟩,⟨t3,t4⟩⟩⟩,⟨⟨⟨t7,t8⟩,⟨t9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBUN (height:h=128) : uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOb base cur height
 ·exact uDOc base cur height
 ·exact uDOd base cur height
 ·exact uDOe base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70

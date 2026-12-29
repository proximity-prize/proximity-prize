import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq287_0:_F:=(_p (_s (_n 1) _v10))
private abbrev _cq287_1:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cq287_2:_F:=(_p (_a (_s (_s (_m 2 _v3) _v2) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _cq287_3:_F:=(_p (_s (_s _v1 _v10) (_m 2 _v11)))
private abbrev _cq287_4:_F:=(_p (_s (_a (_m 2 _v11) _v10) _v1))
private abbrev _cq287_5:_F:=(_p (_s _v4 (_n 32)))
private abbrev _cq287_6:_F:=(_p (_s (_n 32) _v4))
private abbrev _cq287_7:_F:=(_le (_s (_s (_s (_m 8 _v3) (_m 4 _v2)) (_n 34)) (_m 31 _v6)) _v12)
private abbrev _cq287_8:_F:=(_p (_a _v5 _v4))
private abbrev _cq287_9:_F:=(_p (_a (_s _v8 _v9) (_m 4 _v4)))
private abbrev _cq287_10:_F:=(_p (_s _v9 (_m 4 _v4)))
private abbrev _cq287_11:_F:=(_p (_s _v10 _v7))
private abbrev _cq287_12:_F:=(_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) _v4)) (_bo (_p (_a (_s _v3 _v1) _v2)) (_p (_s (_s _v1 _v2) _v3)))))
private abbrev _cq287_13:_F:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) (_m 3 _v4))) (_p (_s _v0 (_m 4 _v4))))))
private abbrev _cq287_14:_F:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_p (_s (_a (_s _v3 _v1) _v2) _v4))))
private abbrev _cq287_15:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2))))
private abbrev _cq287_16:_F:=(_p (_s (_a _v1 _v6) _v2))
private abbrev _cq287_17:_F:=(_al (_p _v2) (_p (_a _v3 _v2)))
private abbrev _cq287_18:_F:=(_al (_p (_s _v9 (_m 12 _v4))) (_al (_p (_s (_m 4 _v4) _v9)) (_p (_s _v8 _v9))))
private abbrev _cq287_19:_F:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p (_s _v5 (_m 6 _v4))) (_al (_p (_a (_a (_s (_s (_m 3 _v4) _v13) (_m 2 _v9)) _v2) _v1)) (_p (_a (_a (_s (_m 6 _v4) (_m 2 _v9)) _v1) _v6)))))
private abbrev _cq287_20:_F:=(_p (_a (_a (_s _v5 _v9) _v1) _v6))
private abbrev _cq287_21:_F:=(_p (_a (_s _v3 _v1) _v2))
private abbrev _cq287_22:_F:=(_p (_s (_s _v1 _v2) _v3))
private abbrev _cq287_23:_F:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p _v5) (_al (_p (_s (_a (_s (_m 5 _v4) _v3) _v1) _v2)) (_p (_s (_a (_s _v3 _v1) _v2) (_m 9 _v4))))))
private abbrev _cq287_24:_F:=(_p (_a (_s (_s _v2 (_m 2 _v9)) _v13) _v1))
private abbrev _cq287_25:_F:=(_p (_s (_s (_a (_m 2 _v9) _v13) _v1) _v2))
private abbrev _cq287_26:_F:=(_p (_s (_s (_a (_m 2 _v1) _v6) (_m 4 _v7)) _v2))
private abbrev _cq287_27:_F:=(_p (_s _v4 (_n 64)))
private abbrev _cq287_28:_F:=(_p (_s (_n 64) _v4))
private abbrev _cq287_29:_F:=(_al (_p (_g _v7)) (_p (_s _v1 (_n 2))))
private abbrev _cq287_30:_F:=(_al (_p (_g _v7)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))
private abbrev _cq287_31:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v1)) (_m 2 _v10)) (_m 5 _v6)) (_n 2)) (_m 5 _v2)))
private abbrev _cq287_32:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 _v10)) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v12))))
private abbrev _cq287_33:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 125 _v1) (_m 125 _v10)) (_m 74 _v9)) (_m 114 _v6)) (_m 152 _v7)) (_m 50 _v5)) (_m 37 _v8)) (_m 8 _v0)) (_m 3 _v12))))
private abbrev _cq287_34:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v3) (_m 66 _v1)) (_m 75 _v10)) (_m 44 _v9)) (_m 96 _v6)) (_m 150 _v7)) (_m 30 _v5)) (_m 22 _v8)) (_m 5 _v0))))
private abbrev _cq287_35:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 _v1) (_m 62 _v10)) (_m 37 _v9)) (_m 57 _v6)) (_m 76 _v7)) (_m 25 _v5)) (_m 19 _v8)) (_m 4 _v0)) (_m 2 _v12))))
private abbrev _cq287_36:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 752 _v3) (_m 4991 _v1)) (_m 5743 _v10)) (_m 3384 _v9)) (_m 5239 _v6)) (_m 7000 _v7)) (_m 2256 _v5)) (_m 1692 _v8)) (_m 376 _v0))))
private abbrev _cq287_37:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 (_n 0))) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v12))))
private abbrev _cq287_38:_F:=(_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v1)) (_al (_p (_s _v2 (_n 2))) (_p (_g _v2)))))
private abbrev _cq287_39:_F:=(_al (_p (_s _v9 (_m 8 _v4))) (_p (_s (_m 4 _v4) _v9)))
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB99 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=32) (T:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,b,n,j,q,G,N,U,P⟩:=l
 obtain ⟨F,V,d,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 11 (_B 10 (_L g) (_L e)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_12) (_B 2 (_L _cq287_13) (_L _cq287_14))) (_B 5 (_B 4 (_L _cq287_5) (_L _cq287_6)) (_B 6 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 10 (_B 8 (_L (_p _v8)) (_B 9 (_L _cq287_37) (_L _cq287_0))) (_B 12 (_B 11 (_L (_p _v6)) (_L _cq287_1)) (_B 13 (_L (_p _v0)) (_L _cq287_15))))) (_B 21 (_B 17 (_B 15 (_L _cq287_3) (_B 16 (_L _cq287_4) (_L _cq287_7))) (_B 19 (_B 18 (_L (_p _v12)) (_L _cq287_8)) (_B 20 (_L _cq287_16) (_L (_p _v1))))) (_B 24 (_B 22 (_L _cq287_17) (_B 23 (_L _cq287_2) (_L (_p (_a _v3 _v6))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1140109010f0218) (_J 21 (_J 0 (_V 13 0x28071c1645177d094b037d00260b99154b0632120a0c05110508) (_J 0 (_J 1 (_V 13 0x80715141909080308000a011e0b0c130f06020c0a0a01100108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x807151419090e0308011e0b0c130f060a12020c0a0a01100108) (_V 14 0x80704090603080002011e0b0c130f06150e0a120a0a2a1801100108)))) (_J 2 (_J 13 (_V 10 0x8070a021e0d0f06190e020c170a011132180108) (_C 11 0 (_V 4 0x109010d010f021b) (_V 10 0x8070a021e0b0f06190e020c350a0111321b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0x1d80a1f5058170c28903750a0c170c280039a0a2c170c29503750a180938292760c061135103b08) (_J 0 (_J 1 (_V 13 0x80715141909080308000a011e0b0c130f06020c0a0a01100108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x807151419090e0308011e0b0c130f060a12020c0a0a01100108) (_V 14 0x80704090603080002011e0b0c130f06150e0a120a0a2a1801100108)))) (_J 2 (_J 13 (_V 10 0x8070a021e0d0f06190e020c170a011132180108) (_C 11 0 (_V 4 0x109010d010f021b) (_V 10 0x8070a021e0b0f06190e020c350a0111321b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨⟨T,U⟩,⟨V,b⟩⟩⟩,⟨⟨d,⟨j,n⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAA (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uCAB (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=32) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-32 ∧ 0≤32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 18 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_18) (_B 2 (_L _cq287_19) (_L (_p _v12)))) (_B 4 (_L _cq287_0) (_B 5 (_L (_p _v0)) (_L _cq287_32)))) (_B 9 (_B 7 (_L _cq287_1) (_B 8 (_L _cq287_5) (_L _cq287_6))) (_B 10 (_L _cq287_7) (_B 11 (_L (_p _v1)) (_L _cq287_2))))) (_B 18 (_B 15 (_B 13 (_L _cq287_20) (_B 14 (_L _cq287_29) (_L _cq287_9))) (_B 16 (_L _cq287_10) (_B 17 (_L (_p _v6)) (_L (_p _v8))))) (_B 21 (_B 19 (_L _cq287_3) (_B 20 (_L _cq287_4) (_L (_p _v13)))) (_B 22 (_L _cq287_21) (_B 23 (_L _cq287_22) (_L _0)))))) (_C 11 (-1) (_V 4 0x10a010301130217) (_J 1 (_J 0 (_V 12 0xac0b03750a2bb00fb01c093828c043a0a1ac400076028e760410022b093b05) (_J 0 (_V 3 0x40701010100) (_V 12 0x2b02c0dd428aec0305880a1ec404093828c043a0a180760280760410022b093b05))) (_J 1 (_J 0 (_V 12 0xac0b03750a2bb00fb01c093828c043a0a1ac400076028e760410022b093b05) (_J 0 (_J 13 (_V 11 0x150a0a011e0d0700080e041202041710010208170105) (_V 10 0x4030a01190d1e060700080e0204351001020105)) (_V 12 0x2e02c109828aec0304260a1ec404067428c040a0a18076028076040d022e093b05))) (_J 1 (_V 14 0x76029102130a50042428bec0305c30a1c084c281024e0a30058829602c60a180bfc28f7604250216093b05) (_V 12 0x1d80a45c02fb00c093828703750a04093828c052a0a18170c28f76041f021c093b05))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,K.2⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨V,W⟩⟩⟩,⟨⟨b.1,⟨b.2,j⟩⟩,⟨l.1,⟨l.2,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAC (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=32) (B:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0≤h-32 ∧ 0≤32-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_23) (_B 2 (_L (_p _v12)) (_L (_p _v0)))) (_B 4 (_L _cq287_24) (_B 5 (_L _cq287_25) (_L _cq287_32)))) (_B 9 (_B 7 (_L _cq287_0) (_B 8 (_L _cq287_2) (_L (_p _v13)))) (_B 10 (_L _cq287_8) (_B 11 (_L _cq287_30) (_L _cq287_5))))) (_B 18 (_B 15 (_B 13 (_L _cq287_6) (_B 14 (_L _cq287_10) (_L _cq287_7))) (_B 16 (_L (_p _v8)) (_B 17 (_L _cq287_9) (_L _cq287_26)))) (_B 21 (_B 19 (_L _cq287_31) (_B 20 (_L (_p _v6)) (_L _cq287_1))) (_B 23 (_B 22 (_L (_p _v7)) (_L (_p _v10))) (_B 24 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x7cc028803f80a1c21a828671740a2c08dc292141d0a447cc02831f0a0a0066c0290201c0a2419b028202380a07f8380cd8285) (_J 0 (_V 14 0x66c028f1f300a200fe0287086a0a1855a028b02370a4850742911f300a0c8070280055a0a3419b028202380a07f8380cd8285) (_J 0 (_C 1 89 (_V 14 0x180f450817070c06700b45032e005d0d1e0906020215030128170305) (_J 10 (_V 14 0x54201c1c6018050828c980a15030e0030103c090c027513060173170605) (_V 13 0x80f050704060f0a0f030a140a000f0d0a090202121301010105))) (_V 14 0x101e0a201af82961d100a2c177c2925b11101e0a0c905029409100a0028002900c800a240a002821e0101220a380500285)))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N.1⟩⟩⟩⟩,⟨⟨⟨N.2,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨b,d⟩⟩,⟨⟨l,m⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem uB9a (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (U:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 11 (_B 10 (_L g) (_L e)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_12) (_B 2 (_L _cq287_13) (_L _cq287_14))) (_B 5 (_B 4 (_L _cq287_27) (_L _cq287_28)) (_B 6 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 10 (_B 8 (_L (_p _v8)) (_B 9 (_L _cq287_37) (_L _cq287_0))) (_B 12 (_B 11 (_L (_p _v6)) (_L _cq287_1)) (_B 13 (_L (_p _v0)) (_L _cq287_15))))) (_B 21 (_B 17 (_B 15 (_L _cq287_7) (_B 16 (_L (_p _v1)) (_L _cq287_3))) (_B 19 (_B 18 (_L _cq287_4) (_L (_p _v12))) (_B 20 (_L _cq287_8) (_L _cq287_16)))) (_B 24 (_B 22 (_L _cq287_17) (_B 23 (_L _cq287_2) (_L (_p (_a _v3 _v6))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x10f010901110218) (_J 21 (_J 0 (_V 13 0x28071c1645177d094b037d00260b99154b0632130a0c05120508) (_J 0 (_J 1 (_V 13 0x807150f1909080308000a011e0b0c140f06020c0a0a010e0108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x807150f19090e0308011e0b0c140f060a13020c0a0a010e0108) (_V 13 0x807150f19090603080002011e0b0c140f060a130a0a010e0108)))) (_J 2 (_J 13 (_V 10 0x8070a021e0d0f061910020c170a011232180108) (_C 11 0 (_V 4 0x109010d0111021b) (_V 10 0x8070a021e0b0f061910020c350a0112321b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0x1d80a1f5058170c28903750a0c170c280039a0a2c170c29503750a180938293760c0612350e3b08) (_J 0 (_J 1 (_V 13 0x807150f1909080308000a011e0b0c140f06020c0a0a010e0108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x807150f19090e0308011e0b0c140f060a13020c0a0a010e0108) (_V 13 0x807150f19090603080002011e0b0c140f060a130a0a010e0108)))) (_J 2 (_J 13 (_V 10 0x8070a021e0d0f061910020c170a011232180108) (_C 11 0 (_V 4 0x109010d0111021b) (_V 10 0x8070a021e0b0f061910020c350a0112321b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S.1⟩⟩,⟨⟨S.2,U⟩,⟨V,W⟩⟩⟩,⟨⟨b,⟨j,n⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9b (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9c (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=64) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-64 ∧ 0≤64-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_18) (_B 2 (_L _cq287_19) (_L (_p _v12)))) (_B 4 (_L _cq287_0) (_B 5 (_L (_p _v0)) (_L _cq287_32)))) (_B 9 (_B 7 (_L _cq287_1) (_B 8 (_L _cq287_27) (_L _cq287_28))) (_B 10 (_L _cq287_7) (_B 11 (_L (_p _v1)) (_L _cq287_2))))) (_B 18 (_B 15 (_B 13 (_L _cq287_20) (_B 14 (_L _cq287_29) (_L _cq287_9))) (_B 16 (_L _cq287_10) (_B 17 (_L (_p _v6)) (_L (_p _v8))))) (_B 21 (_B 19 (_L _cq287_3) (_B 20 (_L _cq287_4) (_L (_p _v13)))) (_B 22 (_L _cq287_21) (_B 23 (_L _cq287_22) (_L _0)))))) (_C 11 (-1) (_V 4 0x10a010301130217) (_J 1 (_J 0 (_V 12 0xac0b03750a2bb00fb01c093828c043a0a1ac400076028e760410022b093b05) (_J 0 (_V 3 0x40701010100) (_V 12 0x2b02c0dd428aec0305880a1ec404093828c043a0a180760280760410022b093b05))) (_J 1 (_J 0 (_V 12 0xac0b03750a2bb00fb01c093828c043a0a1ac400076028e760410022b093b05) (_J 0 (_J 13 (_V 11 0x150a0a011e0d0700080e041202041710010208170105) (_V 10 0x4030a01190d1e060700080e0204351001020105)) (_V 12 0x2e02c109828aec0304260a1ec404067428c040a0a18076028076040d022e093b05))) (_J 1 (_V 14 0x76029102130a50042428bec0305c30a1c084c281024e0a30058829602c60a180bfc28f7604250216093b05) (_V 12 0x1d80a45c02fb00c093828703750a04093828c052a0a18170c28f76041f021c093b05))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,K.2⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨V,W⟩⟩⟩,⟨⟨b.1,⟨b.2,j⟩⟩,⟨l.1,⟨l.2,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9d (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64) (E:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨l,m,P,n,L,p,q,F,B,b,G,M,d⟩:=f
 obtain ⟨N,o,s,Q,t,A,u,y,z,Ua,Ub,C,S,T,Uc⟩:=j
 have H:0≤h-64 ∧ 0≤64-h:=by clear * - W;omega
 have hg:0<g:=by clear * - N W;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq287_23) (_B 2 (_L (_p _v13)) (_L _cq287_24))) (_B 4 (_L _cq287_25) (_B 5 (_L (_p _v12)) (_L _cq287_2)))) (_B 9 (_B 7 (_L (_p _v0)) (_B 8 (_L _cq287_27) (_L _cq287_28))) (_B 11 (_B 10 (_L _cq287_32) (_L _cq287_0)) (_B 12 (_L _cq287_8) (_L _cq287_10))))) (_B 20 (_B 16 (_B 14 (_L _cq287_7) (_B 15 (_L _cq287_1) (_L _cq287_9))) (_B 18 (_B 17 (_L _cq287_26) (_L _cq287_31)) (_B 19 (_L (_p _v8)) (_L _cq287_3)))) (_B 23 (_B 21 (_L _cq287_4) (_B 22 (_L (_p _v6)) (_L (_p _v7)))) (_B 25 (_B 24 (_L (_p _v10)) (_L _cq287_11)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x7cc028103f80a1421a828a71740a1c08dc291141d0a407cc02821f0a0a0066c028f201c0a2c19b028602380a13f8340cd8289) (_J 0 (_V 14 0x66c02921f300a040fe0285086a0a2855a028702370a4450742901f300a088070280055a0a3019b028602380a13f8340cd8289) (_J 0 (_C 11 89 (_C 6 0 (_V 11 0x3010105050a0e0703020200060c05140416031a0a19) (_V 13 0x8120f010505040a0f020a0e0a000f0c0a0b02060104121a0109)) (_V 15 0x54041c14050828815023d0e0e00300f5b1873133c0b0c06b2150604e6190609)) (_V 14 0x101e0a041af82971d100a1c177c2915b10101e0a08905028e09100a00280028f0c800a2c0a002861e0401220a340500289)))) 25 ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H.1,H.2⟩⟩,⟨⟨K,L⟩,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨⟨S,T⟩,⟨b,d.1⟩⟩⟩,⟨⟨d.2,⟨l,m⟩⟩,⟨⟨n,o⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem uCAE (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨O,o,N,p,L,m,n,f,q,H,P,T,M⟩:=j
 obtain ⟨G,V,b,B,s,t,u,C,A,E⟩:=l
 have F:0≤h-32 ∧ 0≤32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 11 (_B 10 (_L g) (_L e)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_12) (_B 2 (_L _cq287_15) (_L _cq287_13))) (_B 5 (_B 4 (_L _cq287_14) (_L _cq287_5)) (_B 6 (_L _cq287_6) (_L (_p _v9))))) (_B 10 (_B 8 (_L (_p (_g _v9))) (_B 9 (_L (_p _v8)) (_L _cq287_33))) (_B 12 (_B 11 (_L _cq287_0) (_L _cq287_3)) (_B 13 (_L _cq287_4) (_L _cq287_1))))) (_B 21 (_B 17 (_B 15 (_L (_p _v6)) (_B 16 (_L (_p _v0)) (_L _cq287_7))) (_B 19 (_B 18 (_L _cq287_8) (_L _cq287_16)) (_B 20 (_L (_p _v12)) (_L _cq287_17)))) (_B 24 (_B 22 (_L _cq287_2) (_B 23 (_L (_p _v1)) (_L (_p (_a _v3 _v6))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x116010a010c0218) (_J 20 (_J 0 (_V 13 0xb9088d1501570a5c09c428a01770a1009c4280c40d02fe0a5005c8287fa11280f0f130509) (_J 0 (_J 2 (_V 14 0x25080c0a180418003202980d24124a07710b080f890ee21803100109) (_J 2 (_V 3 0x20401000102) (_J 2 (_V 14 0x25080c0a16041802980d24124a07710b3211080f890ee21803100109) (_J 1 (_V 14 0x25080c0a0604180008020f0d890124124a07710b3211e21803100109) (_V 13 0x25087d0a060418000802980d241995014a073211ad0e03100109))))) (_J 3 (_J 1 (_V 10 0x2508320398014a077d0b080f720e0313fa180109) (_C 11 0 (_V 4 0x10a0101010c021b) (_V 10 0x9420c80e6035281df42c203c042828e0313fa1b0109))) (_J 3 (_V 3 0x10401030100) (_V 3 0x10401030119))))) (_J 0 (_V 13 0x25080c157d0a4b047d00680d7d144a073211080f590e03100109) (_J 0 (_J 2 (_V 14 0x25080c0a180418003202980d24124a07710b080f890ee21803100109) (_J 2 (_V 3 0x20401000102) (_J 2 (_V 14 0x25080c0a16041802980d24124a07710b3211080f890ee21803100109) (_J 1 (_V 14 0x25080c0a0604180008020f0d890124124a07710b3211e21803100109) (_V 13 0x25087d0a060418000802980d241995014a073211ad0e03100109))))) (_J 3 (_J 1 (_V 10 0x2508320398014a077d0b080f720e0313fa180109) (_C 11 0 (_V 4 0x10a0101010c021b) (_V 10 0x9420c80e6035281df42c203c042828e0313fa1b0109))) (_J 3 (_V 3 0x10401030100) (_V 3 0x10401030119))))))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F.1⟩,⟨F.2,G.1⟩⟩⟩,⟨⟨G.2,⟨H,K⟩⟩,⟨⟨L,M.1⟩,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,S⟩⟩,⟨⟨T,V⟩,⟨W,b⟩⟩⟩,⟨⟨f,⟨m,n⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAF (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uCAG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=32) (K:0≤fund) (M:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨N,n,T,o,E,V,p,O,l,d,F,q,U⟩:=f
 obtain ⟨W,P,s,Q,A,t,u,y,z,Ua,Ub,m,L,Uc,H,Ud,Ue,B⟩:=j
 have C:0≤h-32 ∧ 0≤32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - W b;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 21 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_18) (_B 2 (_L _cq287_19) (_L _cq287_5))) (_B 4 (_L _cq287_6) (_B 5 (_L _cq287_0) (_L (_p _v0))))) (_B 9 (_B 7 (_L _cq287_33) (_B 8 (_L _cq287_29) (_L (_p _v12)))) (_B 10 (_L _cq287_20) (_B 11 (_L _cq287_7) (_L (_p _v6)))))) (_B 18 (_B 15 (_B 13 (_L _cq287_2) (_B 14 (_L _cq287_11) (_L _cq287_9))) (_B 16 (_L _cq287_1) (_B 17 (_L _cq287_3) (_L _cq287_4)))) (_B 21 (_B 19 (_L (_p _v1)) (_B 20 (_L _cq287_10) (_L (_p _v8)))) (_B 23 (_B 22 (_L (_p _v13)) (_L _cq287_21)) (_B 24 (_L _cq287_22) (_L _0)))))) (_C 11 (-1) (_V 4 0x112010401110218) (_J 1 (_J 0 (_V 12 0xca04080232090d00250e980d4b100805400b030896180106) (_J 0 (_V 3 0x40201010100) (_V 12 0xc0c4b12a40468020d013209410f2500270d0805030a0106))) (_J 1 (_J 7 (_J 0 (_V 12 0x32040802980732090d00250e4b100805400b030896180106) (_J 0 (_V 11 0x402320198072500250e7d100805720b0308fa180106) (_V 12 0x4d028c0ec80a4853fc2840d1a0a0808bc28114b80a1c18dc28906370a00056028534084d0a2b06))) (_J 0 (_V 11 0x45428408024b0732090d00250e980d0805400b03080106) (_J 0 (_V 11 0x454284040232017d072500250e980d0805720b03080106) (_V 12 0xc0cb1044e020d0158072509340f2500340d0805030a0106)))) (_J 1 (_V 14 0x221c2940a5f0a5414c428c1ccf0a1076ec2820a5f0a042e1828906ea0a5c391028f0f360a4c076028542086f0a3b06) (_V 12 0x221c29402340a30733c2840c720a0845242810b860a2468e028f1d0a0a4c076028524088d0a3b06))))) 24 ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨T,⟨U.1,U.2⟩⟩⟩,⟨⟨V,⟨W,d⟩⟩,⟨⟨l,m.1⟩,⟨m.2,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCAH (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (K:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0≤h-32 ∧ 0≤32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cq287_23) (_L _cq287_0)) (_B 3 (_L (_p _v0)) (_B 4 (_L _cq287_24) (_L _cq287_25)))) (_B 8 (_B 6 (_L _cq287_30) (_B 7 (_L _cq287_5) (_L _cq287_6))) (_B 9 (_L _cq287_33) (_B 10 (_L (_p _v12)) (_L _cq287_2))))) (_B 17 (_B 14 (_B 12 (_L (_p _v13)) (_B 13 (_L (_p _v8)) (_L _cq287_8))) (_B 15 (_L _cq287_10) (_B 16 (_L _cq287_7) (_L _cq287_26)))) (_B 20 (_B 18 (_L _cq287_31) (_B 19 (_L (_p _v6)) (_L _cq287_9))) (_B 21 (_L _cq287_1) (_B 22 (_L _cq287_11) (_L _0)))))) (_J 0 (_V 14 0x4d5f0a2c275028abe350a040454d8386053d0a44ccb82904d5f0a0d298c2803b670a4d411828d0cd80a08097028902750a3c066c288) (_J 0 (_V 14 0x3b670a31357c28b09d40a2af8d42813bf00a1814f4291332e0a41357c28350460a003bf028e0cd80a08097028902750a3c066c288) (_J 0 (_J 5 (_V 14 0x250c4b0b190a7d01040634054b0332004c0e320d0802271203090108) (_V 14 0x250c190ab10104064b054b03320034154c0e320d0802271203090108)) (_V 14 0x35c300c5c28b05bd0a0411a8286cb11013c0a400c5c28303f80a5005a028001540a4c0bb828d78022d0f0f08)))) 22 ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.1,E.2⟩⟩⟩,⟨⟨F,⟨G.1,G.2⟩⟩,⟨H,⟨K,L⟩⟩⟩⟩,⟨⟨⟨M,⟨N,O⟩⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨V,W⟩⟩,⟨f,⟨j,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem uDPZ (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,l,m,b,q,E,O,N,L⟩:=f
 obtain ⟨F,U,d,A,s,t,G,B,C,V⟩:=j
 have T:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 10 (_L g) (_B 11 (_L e) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_15) (_B 2 (_L _cq287_13) (_L _cq287_12))) (_B 5 (_B 4 (_L (_p _v8)) (_L (_p _v9))) (_B 6 (_L (_p (_g _v9))) (_L _cq287_38)))) (_B 10 (_B 8 (_L _cq287_34) (_B 9 (_L (_p _v6)) (_L _cq287_3))) (_B 12 (_B 11 (_L _cq287_4) (_L _cq287_0)) (_B 13 (_L _cq287_8) (_L (_p _v0)))))) (_B 21 (_B 17 (_B 15 (_L _cq287_5) (_B 16 (_L _cq287_6) (_L _cq287_16))) (_B 19 (_B 18 (_L _cq287_14) (_L _cq287_1)) (_B 20 (_L _cq287_2) (_L _cq287_17)))) (_B 24 (_B 22 (_L (_p _v1)) (_B 23 (_L (_p (_a _v3 _v6))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 2 (_J 20 (_V 12 0x1603221308164b0b240e42020e1264142c051e0c050d0107) (_V 12 0x42030a13e10b6c0ec602019a0a4b4052101568303c340a702880307)) (_J 2 (_J 1 (_V 13 0x1603090b0a0e0a021e0196120a102c054209050dec0884170107) (_J 1 (_V 3 0x20e01020101) (_J 1 (_C 3 96 (_J 0 (_J 6 (_V 11 0x16034b0b0a01420696000a102c051e0c050d56080107) (_J 6 (_V 12 0x16030a01090696000a102c054b091e0c050d560896170107) (_J 6 (_V 11 0x16034b0b0a01420696004c102c051e0c050d14080107) (_V 12 0x16030a010906960001102c054b091e0c050d5f0896170107)))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 0x1603090b1e0f96002c0542091e0c050d60080a1884170107) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 12 0x16030a0196120a1901002c054b091e0c050df608961a0107)))) (_C 3 32 (_J 0 (_J 6 (_V 11 0x16034b0b0a020501420696000a102c051e0c56080107) (_J 6 (_V 12 0x16030a020501090696000a102c054b091e0c560896170107) (_J 6 (_V 11 0x16034b0b0a020501420696004c102c051e0c14080107) (_V 12 0x16030a0205010906960001102c054b091e0c5f0896170107)))) (_V 5 0x10e0102011901000118)) (_J 0 (_V 12 0x1603090b0a0f050196002c0542091e0c60080a1884170107) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 12 0x16030a02050196120a1901002c054b091e0cf608961a0107))))))) (_J 17 (_C 2 0 (_J 0 (_V 12 0x2c0301133c11120201280a01601658242836f420446404b02970207) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 12 0xb00c044cf044480804a0292580596090a0d01e50a2004b029b11190207))) (_V 12 0x9a03f61301e50a2f48440698298421201340a14a0248c340a7029950170707)) (_J 17 (_V 3 0x10e01110102) (_V 3 0x10e01110118)))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F.1⟩,⟨F.2,G⟩⟩⟩,⟨⟨H,⟨K,L.1⟩⟩,⟨⟨L.2,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨T.1,⟨T.2,U⟩⟩,⟨⟨V,W⟩,⟨b,d⟩⟩⟩,⟨⟨l,⟨m,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPa (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPb (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨F,m,P,n,C,b,o,G,d,T,H,p,U⟩:=f
 obtain ⟨V,W,q,Q,B,s,t,u,y,z,Ua,K,O,M,N,Ub,Uc,A⟩:=j
 have E:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 17 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_19) (_B 2 (_L _cq287_18) (_L _cq287_0))) (_B 4 (_L _cq287_5) (_B 5 (_L _cq287_6) (_L (_p _v6))))) (_B 9 (_B 7 (_L _cq287_2) (_B 8 (_L (_p _v0)) (_L _cq287_21))) (_B 10 (_L _cq287_22) (_B 11 (_L _cq287_34) (_L (_al (_p (_s _v5 _v9)) (_p (_s (_a _v1 _v6) _v4)))))))) (_B 18 (_B 15 (_B 13 (_L _cq287_29) (_B 14 (_L _cq287_20) (_L _cq287_1))) (_B 16 (_L _cq287_9) (_B 17 (_L (_p _v8)) (_L _cq287_3)))) (_B 21 (_B 19 (_L _cq287_4) (_B 20 (_L _cq287_10) (_L _cq287_11))) (_B 22 (_L (_p _v1)) (_B 23 (_L (_p _v13)) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010201120217) (_J 11 (_J 0 (_J 1 (_V 13 0xa0601ab0a08600d682c28206005083c0668294d0110f0701020a140680297030a) (_J 1 (_V 3 0x40301000101) (_V 12 0xa067615027b0a0b000c600168342821080406682940f07a805030a))) (_J 0 (_J 12 (_J 1 (_V 13 0x2819ac08600c066828c5a0d0a081801420f76110f07a805ec17030a) (_J 1 (_V 13 0x28184408300d6800066828c0a084201420fd0110f0701020a140680297030a) (_V 12 0x281a3857840a400c6000066828c420d0a0842010f07c005030a))) (_J 1 (_V 12 0xa06e1021803d00c5a0b0a08019a0a386005083c3c1c0a70285030a) (_J 1 (_V 12 0xa06e1020c035a00d00c0a08019a0a390805083c3c1c0a70285030a) (_V 12 0xa06e102900318008e0c420d0a08019a0a3908043c1c0968285030a)))) (_J 0 (_V 13 0x1b8434059581805dc28202f80a0f4002582de824065828e015a0a4c641c09d0285050a) (_V 12 0x10840281b840be00f4001682c2820066828e01760a4c3c1c0730285030a)))) (_J 0 (_V 12 0xa06027b0a08b80c6001d82d68342821083c06682940f073205030a) (_J 0 (_V 12 0xa06027b0a08580c6002382d08342821083c06682940f073205030a) (_J 0 (_V 13 0x6e107616380601770a0804d82837600960d3e09020e0a3a984c641c0ac0285050a) (_V 12 0x42100a06e102440376005a0d0a08019a0a3b084c3c1c0730285030a)))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨T,U.1⟩⟩⟩,⟨⟨U.2,⟨V,W⟩⟩,⟨b,⟨d,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPc (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨B,d,P,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨Q,W,n,T,o,A,p,q,s,t,u,F,S,y,G⟩:=V
 have H:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L (0:ℤ))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq287_23) (_L (_p _v6))) (_B 3 (_L _cq287_0) (_B 4 (_L (_p _v0)) (_L _cq287_24)))) (_B 7 (_B 6 (_L _cq287_25) (_L _cq287_30)) (_B 8 (_L _cq287_5) (_B 9 (_L _cq287_6) (_L _cq287_34))))) (_B 15 (_B 12 (_B 11 (_L _cq287_2) (_L (_p _v13))) (_B 13 (_L (_p _v8)) (_B 14 (_L _cq287_8) (_L _cq287_1)))) (_B 17 (_B 16 (_L _cq287_10) (_L _cq287_26)) (_B 18 (_L _cq287_9) (_B 19 (_L _cq287_11) (_L _0)))))) (_J 0 (_V 13 0x4c0b0f0ae102014e0a1cf441301248395801084568343c0c05202810309) (_J 0 (_V 13 0x10831302c3c2805cc28250073d104c045a009212140f0f03b6010309) (_J 0 (_J 6 (_V 13 0x6e0cd00b560a01770a08601c0658286d0047a00c40f960d1903de010509) (_V 13 0x1b831582805dc2821807d006d00401960a39e803103e5834640c09d02810509)) (_V 13 0xb830e02f8409901d5840e011a8387800504568343c0c04d02810309)))) 19 ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F.1⟩⟩⟩,⟨⟨F.2,G⟩,⟨H.1,⟨H.2,K⟩⟩⟩⟩,⟨⟨⟨L,M⟩,⟨N,⟨O,P⟩⟩⟩,⟨⟨Q,S⟩,⟨T,⟨W,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem uB9f (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (W:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 16 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 11 (_B 10 (_L g) (_L e)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_12) (_B 2 (_L _cq287_13) (_L _cq287_14))) (_B 5 (_B 4 (_L _cq287_27) (_L _cq287_28)) (_B 6 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 10 (_B 8 (_L (_p _v8)) (_B 9 (_L _cq287_35) (_L (_p _v6)))) (_B 12 (_B 11 (_L _cq287_0) (_L _cq287_1)) (_B 13 (_L (_p _v0)) (_L _cq287_15))))) (_B 21 (_B 17 (_B 15 (_L _cq287_3) (_B 16 (_L _cq287_4) (_L _cq287_7))) (_B 19 (_B 18 (_L _cq287_8) (_L _cq287_16)) (_B 20 (_L (_p _v12)) (_L (_p _v1))))) (_B 24 (_B 22 (_L _cq287_17) (_B 23 (_L _cq287_2) (_L (_p (_a _v3 _v6))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114010a010f0218) (_J 21 (_J 0 (_V 13 0x17c1d1c5aa05c04d828ab90301360a01802c05f4295b9067d11140c0a130508) (_J 0 (_J 1 (_V 13 0x130736143e0a1003100019014c0b18122506040c2f0902100108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x130736143e0a170310014c0b181225061911040c2f0902100108) (_V 14 0x1307080a0703100004014c0b18122506360e19112f096c1802100108)))) (_J 2 (_J 13 (_V 10 0x130719024c0d25063e0e040c390902137c180108) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 0x130719024c0b25063e0e040c850902137c1b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0x130708163e0a25033e002c0b3e1525061911040c0f0902100108) (_J 0 (_J 1 (_V 13 0x130736143e0a1003100019014c0b18122506040c2f0902100108) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 0x130736143e0a170310014c0b181225061911040c2f0902100108) (_V 14 0x1307080a0703100004014c0b18122506360e19112f096c1802100108)))) (_J 2 (_J 13 (_V 10 0x130719024c0d25063e0e040c390902137c180108) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 0x130719024c0b25063e0e040c850902137c1b0108))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨⟨T,U⟩,⟨W,b⟩⟩⟩,⟨⟨d,⟨j,n⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9h (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=64) (F:0≤fund) (K:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,m,L,n,C,O,o,M,f,U,G,p,V⟩:=W
 obtain ⟨P,j,q,Q,A,s,t,u,y,z,Ua,l,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq287_18) (_B 2 (_L _cq287_19) (_L _cq287_0))) (_B 4 (_L _cq287_27) (_B 5 (_L _cq287_28) (_L (_p _v12))))) (_B 9 (_B 7 (_L (_p _v0)) (_B 8 (_L _cq287_35) (_L _cq287_7))) (_B 10 (_L _cq287_1) (_B 11 (_L _cq287_2) (_L _cq287_20))))) (_B 18 (_B 15 (_B 13 (_L (_p _v1)) (_B 14 (_L _cq287_10) (_L _cq287_9))) (_B 16 (_L (_p _v8)) (_B 17 (_L _cq287_3) (_L _cq287_4)))) (_B 21 (_B 19 (_L (_p _v6)) (_B 20 (_L (_p _v13)) (_L _cq287_11))) (_B 22 (_L _cq287_21) (_B 23 (_L _cq287_22) (_L _0)))))) (_C 11 (-1) (_V 4 0x10c010201110217) (_J 1 (_J 0 (_V 12 0x1b00a28221c28c0e4a0a08076028305c30a2c2b10289019d0a00118428eec060a056c083b07) (_J 0 (_V 3 0x40301010100) (_V 12 0x1b00a28221c28c0e4a0a0833a0283019d0a04170c28b0ac40a241184280ec060a056c083b07))) (_J 1 (_J 0 (_V 12 0x1b00a28221c28c0e4a0a08076028305c30a2c2b10289019d0a00118428eec060a056c083b07) (_J 0 (_V 12 0x4c02020319011200130e4c143e100406391202057c170107) (_V 12 0x1cc0a28289028c0e4a0a0826b8283019d0a04109828b0a540a241184280ec06030573083b07))) (_J 1 (_V 14 0x15e50a3c66542930ceb0a291dc828248990a0c66542811ccf0a2c443829623e80a24955828d049c0a1804d428501190a20049c287) (_V 12 0x4610a3c047028a0e4a0a0817f828308870a04170c28b0d140a24392828dec062f0547083b07))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨U,⟨V.1,V.2⟩⟩⟩,⟨⟨d,⟨f,j⟩⟩,⟨l.1,⟨l.2,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB9i (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64) (H:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t,o,b,y,C,z,Ua,L,K,S,E,M,p⟩:=q
 obtain ⟨N,u,U,T,Ub,A,Uc,Ud,Ue,Uf,O,F,d,j,V⟩:=s
 have B:0≤h-64 ∧ 0≤64-h:=by clear * - n;omega
 have hg:0<g:=by clear * - N n;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _go 25 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq287_23) (_B 2 (_L _cq287_27) (_L _cq287_28))) (_B 5 (_B 4 (_L _cq287_0) (_L (_p _v0))) (_B 6 (_L _cq287_24) (_L _cq287_25)))) (_B 11 (_B 9 (_B 8 (_L _cq287_35) (_L (_p _v12))) (_B 10 (_L (_p _v13)) (_L _cq287_2))) (_B 13 (_B 12 (_L _cq287_8) (_L _cq287_10)) (_B 14 (_L (_al (_p (_s _v9 (_m 8 _v4))) (_al (_p _v5) (_al (_p (_s (_a (_s _v4 _v3) _v1) _v2)) (_p (_s (_a (_s _v3 _v1) _v2) (_m 5 _v4))))))) (_L _cq287_7))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p _v8)) (_L _cq287_9)) (_B 18 (_L _cq287_39) (_L _cq287_30))) (_B 21 (_B 20 (_L _cq287_1) (_L _cq287_26)) (_B 22 (_L _cq287_31) (_L (_p _v7))))) (_B 27 (_B 25 (_B 24 (_L _cq287_3) (_L _cq287_4)) (_B 26 (_L (_p _v6)) (_L _cq287_11))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x26440a2413d028a5e740a0e2624281028b0a54663429426440a1495d82801e810a40a08c28b066c0a1007e4288013d0a38066c287) (_J 0 (_V 14 0x1e810a3c991028904f40a2979d02831bd40a040a2c295198d0a50991028528230a001bd428c066c0a1007e4288013d0a38066c287) (_J 0 (_C 3 166 (_C 8 0 (_J 18 (_J 13 (_V 4 0x401010d0110011c) (_J 13 (_V 14 0x2860a3c0f8028901310a2820f028302de0a04055429403e00a140d4828d01b20a000b5828c88042e08160e2207) (_J 13 (_V 14 0x579428f2ade0a24479828a47720a0dcc042812ade0a14725028d0ffc0a4cac6428c1ccf0a2c127028401670a239c38049c287) (_C 6 0 (_V 9 0x109020a0d010105010d020c0816061d051b) (_C 2 333 (_V 13 0x4c3cf824f80c050c2814c123e05570c190b040402083e1e391d0107) (_V 13 0x7c28f80c078c28224133e002510190b0404541602085d1e121c0107)))))) (_V 13 0x260f260a7c035701511251052b00580c320b08040408211b0207)) (_V 13 0x5109260a7c03570151052b00580c320b08040408261c211b0207)) (_C 1 179 (_V 7 0x109030101050100020c021c011b) (_J 17 (_V 14 0xab7828911e60a291dc82830104a90e04ab782850ffc0a4c725028015e50a4103f82911ccf0a2c127028401670a239c38049c287) (_C 11 89 (_V 4 0x1030118021d011c) (_V 12 0x4c03ad02131012114c1a3e17190b0404391902087c1d0107))))) (_V 14 0x503c04a828901a60a0c07f828163152b14012a0a140930293a000aa10fa0b2804140e0a07)))) 27 ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨⟨C,E⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨⟨G,H⟩,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,Q⟩⟩⟩⟩,⟨⟨⟨⟨S,T⟩,⟨U,V⟩⟩,⟨⟨b,d⟩,⟨j,o⟩⟩⟩,⟨⟨⟨p.1,p.2⟩,⟨t,u⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem uDPd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨L,o,V,p,M,l,m,d,q,E,P,N,F⟩:=f
 obtain ⟨G,W,b,A,s,t,H,B,C,U⟩:=j
 have T:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 4 (_L k) (_B 5 (_L h) (_L D)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L c))) (_B 10 (_L g) (_B 11 (_L e) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_15) (_B 2 (_L _cq287_13) (_L _cq287_12))) (_B 5 (_B 4 (_L (_p _v8)) (_L _cq287_3)) (_B 6 (_L _cq287_4) (_L (_p _v9))))) (_B 10 (_B 8 (_L (_p (_g _v9))) (_B 9 (_L _cq287_38) (_L _cq287_36))) (_B 12 (_B 11 (_L (_p _v6)) (_L _cq287_0)) (_B 13 (_L _cq287_8) (_L (_p _v0)))))) (_B 21 (_B 17 (_B 15 (_L _cq287_5) (_B 16 (_L _cq287_6) (_L _cq287_14))) (_B 19 (_B 18 (_L _cq287_1) (_L _cq287_16)) (_B 20 (_L _cq287_17) (_L _cq287_2)))) (_B 24 (_B 22 (_L (_p _v1)) (_B 23 (_L (_p (_a _v3 _v6))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b01050217) (_J 2 (_J 19 (_V 12 0x843028319600a50f5ac296702b0a2cd5ac28e617b0a088ce02917adb0a4d08602872c100a301d6028d0509) (_V 12 0x4f5028302f00a510d3428b200d0a38e9f428246480a44f5b429327a80a1c69c028c04680a35eb7428a0309)) (_J 2 (_J 1 (_V 13 0x69c0a0c0bc028b02f00a380bc028208d00a046d6029102f00a4834e0287137f0a1005e028d2cdf0a289bf82970109) (_J 1 (_V 3 0x20e01020101) (_J 1 (_C 3 96 (_J 0 (_J 8 (_V 11 0x69c0a0c59bc28b02f00a044dfc2881b580a000bc02920d380a1c234028c01780a34461c28a0109) (_J 8 (_V 12 0x1a7028302f00a040bc02881b580a000bc02920d380a1c59bc28408d00a3005e028d11870a28b3782970109) (_J 8 (_V 12 0x1a7028314770a2c0bc028111870a206d6028014770a4834e028701f80a10234028c01780a340fc02970109) (_V 11 0x69c0a0c0bc028102f00a206d602800d380a1c59bc28408d00a3005e028d14770a28b3782970109)))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 0x1a7028302f00a2c234028f1b580a0034e0287137f0a10234028c01780a3451dc28a02f00a609bf82970109) (_C 11 0 (_V 4 0x10b01000105021a) (_V 11 0x69c0a0c0bc02811b580a440bc02990d380a1c59bc28408d00a3005e028d2fcf0a28b37829a0109)))) (_C 3 32 (_J 0 (_J 8 (_V 11 0x69c0a0c59bc28b02f00a0805e0281137f0a206d6028002f00a4834e028708d00a30461c28a0109) (_J 8 (_V 12 0x1a7028302f00a0805e028102f00a206d6028002f00a4834e0287166f0a10234028c11870a28b3782970109) (_J 8 (_V 12 0x1a7028314770a2c0bc028201780a04461c2881b580a0051dc2920d380a1c07e028408d00a300fc02970109) (_V 11 0x69c0a0c0bc028201780a040bc02881b580a0034e0287166f0a10234028c14770a28b3782970109)))) (_V 5 0x10e0102011901000118)) (_J 0 (_V 12 0x1a7028302f00a2c0bc028f01780a046d602800d380a1c4dfc28408d00a3051dc28a02f00a609bf82970109) (_C 11 0 (_V 4 0x10b01000105021a) (_V 11 0x69c0a0c0bc028201780a046d6029102f00a6434e0287166f0a10234028c2fcf0a28b37829a0109))))))) (_J 16 (_C 2 0 (_J 0 (_V 11 0x69c0a0c234029002f00a086d602800d380a1c59bc28401780a3451dc28a02f00a64b3782970109) (_C 11 0 (_V 4 0x10b01000105021b) (_V 11 0x69c0a0c234029002f00a086d602910d380a1c59bc28401780a34bf3c28a2cde0a6c0bc02990109))) (_V 12 0x2e440a0cbf3c2945f9e0a2cf6c02904b0e0a60b04572202873d6b0a10292028d7add0a65eb582970709)) (_J 16 (_V 3 0x10e01100102) (_V 3 0x10e01100118)))))) 23 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F.1⟩,⟨F.2,G.1⟩⟩⟩,⟨⟨G.2,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,P⟩⟩⟩⟩,⟨⟨⟨T.1,⟨T.2,U⟩⟩,⟨⟨V,W⟩,⟨b,d⟩⟩⟩,⟨⟨l,⟨m,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPe (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPf (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (t:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨N,u,S,y,E,W,z,H,s,f,B,Ua,O⟩:=p
 obtain ⟨o,j,L,M,A,Ub,Uc,Ud,Ue,Uf,Ug,G,T,F,K,Uh,Ui,P⟩:=q
 have Q:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq287_18) (_B 2 (_L (_p _v0)) (_L _cq287_36))) (_B 5 (_B 4 (_L _cq287_0) (_L (_al (_p (_s _v5 _v9)) (_p (_s (_a _v1 _v6) _v4))))) (_B 6 (_L _cq287_21) (_L _cq287_22)))) (_B 10 (_B 8 (_L _cq287_2) (_B 9 (_L _cq287_29) (_L _cq287_39))) (_B 12 (_B 11 (_L _cq287_9) (_L (_p _v6))) (_B 13 (_L _cq287_3) (_L _cq287_4))))) (_B 21 (_B 17 (_B 15 (_L _cq287_19) (_B 16 (_L _cq287_5) (_L _cq287_6))) (_B 19 (_B 18 (_L _cq287_1) (_L _cq287_20)) (_B 20 (_L (_p _v1)) (_L (_p _v8))))) (_B 25 (_B 23 (_B 22 (_L _cq287_11) (_L _cq287_10)) (_B 24 (_L (_p _v13)) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1130103010d0218) (_C 1 52 (_J 14 (_J 0 (_J 4 (_C 10 0 (_V 11 0x2f00a1c8bf42931a700a480bc0285069c0a004f5028a46480a5411a02811a250a2e265429a0302) (_C 3 0 (_V 12 0x2fcf0a1cf6c02842fcf0a14b0443db02802e440a2ae12028c0a480a05eb7429b1b3f0a6805c2403980702) (_J 8 (_V 11 0x2f00a0c6d6028808d00a1008d0280069c0a284dfc28c01780a0451dc28b02f00a6c9bf82980102) (_C 11 0 (_V 4 0x1030108010d021c) (_V 12 0xbc028705e00a0c69c028402f00a151920291069c0a004f5028a3d6d0a3011a02817add0a2deb6829c0302))))) (_V 12 0xbc0287434d0a0c8bf428f22fd0a1069c029202f00a151920291069c0a004f5028a04680a04f5c028b0302)) (_J 0 (_V 3 0x40f010e0100) (_V 12 0xbc028722fd0a4d0d3428334e00a3c1a7028e1a700a480bc028546480a444f5028004680a0581b428b0302))) (_J 14 (_J 8 (_J 9 (_J 4 (_J 0 (_C 2 0 (_V 11 0x1b580a20234028402f00a1408d0280069c0a2859bc28c01780a0451dc28b02f00a68b3782980102) (_V 12 0x14770a1ca3b82832c081a700a108078286069c0a004f5028a1a5f0a3011a028134950a68d2f82980302)) (_J 0 (_V 3 0x40f01000109) (_V 12 0xbc028722fd0a4d0d3428334e00a3d19202881a700a480bc028513d40a001a7028904680a04689428b0302))) (_V 12 0xbc0287434d0a0c223428f3d700a208bf42841a700a480bc028508d80a444f5028a069c0a2411a02810302)) (_C 3 0 (_V 12 0x14770a1c2e9c2931a700a38b02051dc28513d40a284f50289434d0a3011a028134950a6a1a682980302) (_V 11 0x2f00a0c234028e1b580a201a7028a069c0a244dfc28c01780a0451dc28b02f00a689bf82980102))) (_C 11 0 (_V 4 0x1030108010d021a) (_J 9 (_J 4 (_J 0 (_V 12 0xbc028705e00a0c69c028402f00a151920291069c0a004f5028a3d6d0a3011a02817add0a2deb6829a0302) (_J 0 (_V 3 0x40f01000109) (_V 12 0xbc0287434d0a0cd38028f22fd0a2069c029202f00a15192029113d40a001a7028904680a0581b428b0302))) (_V 12 0xbc028780bd0a0c223428f22fd0a1069c029202f00a14236029113d40a281a702893d700a5411a02810302)) (_V 12 0xbc028705e00a0c69c028e02f00a15192029113d40a284f502893d6d0a3011a02817add0a2deb6829a0302)))) (_J 14 (_V 13 0x2e440a5181b429726ff0a1e74242830166c10e3d81b428e3db00a48e5b8286236c0a4688082960a480a053c482990702) (_V 12 0x4f5029402f00a1d0d342838bfa0a3d81b428e1a700a480bc028546480a46ce8829604680a04f5c02990302)))) (_V 12 0x1a7029402f00a1e265428334e00a4069c029202f00a1434e028a46480a5411a02811a250a2c8bf42990302))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,G.2⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O.1,O.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨⟨S,T⟩,⟨W,f⟩⟩⟩,⟨⟨⟨j,o⟩,⟨s,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uDPg (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (d:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨K,f,b,j,B,l,m,L,M,O,C,N,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,F⟩:=W
 have G:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L x) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L k) (_L h)) (_B 6 (_L D) (_L i)))) (_B 10 (_B 8 (_L v) (_B 9 (_L c) (_L g))) (_B 12 (_B 11 (_L e) (_L (0:ℤ))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq287_23) (_L _cq287_0)) (_B 3 (_L (_p _v0)) (_B 4 (_L _cq287_24) (_L _cq287_25)))) (_B 7 (_B 6 (_L _cq287_30) (_L _cq287_5)) (_B 8 (_L _cq287_6) (_B 9 (_L _cq287_36) (_L (_p _v6)))))) (_B 15 (_B 12 (_B 11 (_L _cq287_2) (_L (_p _v13))) (_B 13 (_L _cq287_8) (_B 14 (_L (_p _v8)) (_L _cq287_10)))) (_B 17 (_B 16 (_L _cq287_9) (_L _cq287_26)) (_B 18 (_L _cq287_31) (_B 19 (_L _cq287_1) (_L _0)))))) (_J 0 (_V 13 0x47270a2c34e028ac60d0a04046ec038601ed0a44c13829047270a0d2c782803b7c0a3d3d4028c0d380a095a602890908) (_J 0 (_V 13 0x3b7c0a351c9c28b0d380a2b18342813e880a1807b4291304e0a411c9c2834f500a003e8828e0d380a095a602890908) (_J 0 (_J 5 (_C 1 89 (_V 13 0x4f5028d34950a2c51dc28a434d0a052c082862c0534950a0c807828041820a3869c028c04680a0868d82930308) (_V 13 0x9ea0a2c18f828a434d0a05f07028739100a1427a828303ac0a004f5028f1a700a3011a02822aab0a24b39c2930308)) (_V 13 0x1a7028d05130a2859bc2818a060c490a143124283070c0a481cd82800b5a0a38234028c01780a0831282890108)) (_V 13 0xd4a0a344f3428b400f0a046ae0286019f0a44520829013cd0a0c2340280068a0a3c69c028c04680a0883202890308)))) 19 ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.1,E.2⟩⟩⟩,⟨⟨F,G.1⟩,⟨G.2,⟨H,K⟩⟩⟩⟩,⟨⟨⟨L,M⟩,⟨N,⟨O,P⟩⟩⟩,⟨⟨Q,S⟩,⟨T,⟨b,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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

import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fMz
abbrev Wa:_F:=(_p (_s oH (_m 8 oJ)))
abbrev Wb:_F:=(_p (_s (_a (_n 7) (_m 8 oJ)) oH))
abbrev Wc:_F:=(_p (_s pI (_m 2 pR)))
abbrev We:_F:=(_p (_s (_a (_n 1) (_m 2 pR)) pI))
abbrev Wf:_F:=(_p (_s (_a (_s (_s (_m 2 oA) oW) (_m 4 qE)) (_m 3 oI)) rM))
abbrev Wg:_F:=(_p (_a Dl oI))
abbrev Wh:_F:=(_p (_s oI rM))
abbrev Wi:_F:=(_p (_s (_s lT oD) (_m 2 rX)))
abbrev Wj:_F:=(_p (_g (_s (_s lT oD) (_m 2 rX))))
abbrev Wk:_F:=(_p (_s (_n 1) oD))
abbrev Wl:_F:=(_p (_a tR (_n 1)))
abbrev Wm:_F:=(_p (_s oH (_n 4)))
abbrev Wo:_F:=(_p (_s oH (_m 4 sZ)))
abbrev Wp:_F:=(_p (_g (_s oH (_m 4 sZ))))
abbrev Wq:_F:=(_p (_s (_a (_s (_s (_m 1 tP) DP) oA) lT) oW))
abbrev Wr:_F:=(_p (_g (_s (_a (_s (_s (_m 1 tP) DP) oA) lT) oW)))
abbrev Ws:_F:=(_p (_s (_a tR tP) (_m 2 tS)))
abbrev Wt:_F:=(_p (_s tP (_m 2 tS)))
abbrev Wu:_F:=(_p (_a (_s (_n 1) tP) (_m 2 tS)))
abbrev Wv:_F:=(jQ (_p (_s oD (_n 1))) (jQ (_p (_s oI (_n 1))) (jQ (_p (_s (_n 1) pI)) (jQ (_p (_s pI (_n 3))) (_p (_s Dl (_n 2)))))))
abbrev Wn:_F:=(jQ (_p (_g oD)) (jQ (_p (_s (_n 2) lT)) (jQ (_p (_s pI (_n 2))) (jQ (Bp (_p (_s oI (_n 1))) (_p (_g pI))) (_p (_s Dl (_n 2)))))))
abbrev Wd:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 24 oA) (_m 6 lT)) (_m (-6) oD)) (_m (-14) oW)) (_m (-4) oH)) (_m 56 oI)) (_m (-15) rM)) (_m (-39) qE)) (_m 4 (_m 1 tR))) (_m 3 (_m 2 pR))) (_m 4 (_m 8 oJ))) (_m 2 Dl))))
abbrev Wx:_F:=(jQ (_p (_g qE)) (_p (_s oD (_n 1))))
abbrev Ww:_F:=(jQ (_p (_s (_n 2) lT)) (jQ (_p (_g oD)) (jQ (_p (_s pI (_n 1))) (jQ (_p (_s oI (_n 1))) (_p (_s Dl (_n 3)))))))
abbrev Wy:_F:=(jQ (_p (_g qE)) (Bp (_p (_s lT (_n 2))) (_p (_g oW))))
abbrev Wz:_F:=(jQ (_p (_a (_s (_a (_m 1 tR) oA) lT) oW)) (_p (_s (_a (_s (_m 1 tR) oA) lT) oW)))
abbrev WA:_F:=(jQ (_p (_s oA (_n 1))) (jQ (_p (_s (_n (-1)) oA)) (jQ (_p (_s lT (_n 2))) (jQ (_p (_g lT)) (jQ (_p (_s oW (_n 1))) (jQ (_p (_s (_n (-1)) oW)) (jQ (_p (_s oI (_n 1))) (_p (_s Dl (_n 2))))))))))
abbrev WB:_F:=(jQ (_p (_s (_a oW lT) (_m 2 oH))) (_p (_s (_a lT oI) (_m 2 oH))))
abbrev WC:_F:=(jQ (_p (_s (_a lT oI) oW)) (Bp (_p (_a (_s (_s oW (_m 2 oH)) pI) lT)) (_p (_s (_a (_a (_g oW) (_m 2 oH)) pI) lT))))
abbrev WD:_F:=(_p (_s (_a (_a (_s (_a (_m 4 oH) (_m 4 lT)) (_m 2 oD)) (_m 5 oI)) (_n 2)) (_m 5 oW)))
abbrev WE:_F:=(jQ (_p (_g qE)) (Bp (_p (_s pI (_n 1))) (_p (_s (_n 1) pI))))
end fMz
open fMz
section ProofsTLocalF2Nosingle73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Nosingle73
section ProofsTLocalF2Final73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final73
section ProofsTLocalShort72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalShort72
section ProofsTLocalF2Wide73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
lemma lRu(wa:Mid72 i k r e w g a y)(ft:Frame 2 0 i b v k r e w g a z u n D):
  0<=24*k+6*r-6*e-14*w-4*g+56*i-15*b-39*v+4*D+3*(a-a%2)+4*(g-g%8)+2*y:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain⟨mi0,mi1,mi2,mi3,mi4⟩:=wa;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨P,zz,ve,ht⟩
 have G:0<=i:=by omega
 have H:0<=i-b:=by omega
 have K:0<=v:=by omega
 have L:0<=1-e:=by omega
 have W:0<=r:=by omega
 have F:0<=k+i:=by omega
 have M:0<=2*k-w-4*v+3*i-b:=by omega
 have p:0<=a:=by omega
 have t:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have j:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have d:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have A:0<=D+1:=by omega
 have m:0<=g/\0<=-(g):=by omega
 have B:0<=r+i-w:=by omega
 have q:0<=-v\/0<=r-2/\0<=-w:=by omega
 have f:0<=1*D+k-r+w\/0<=1*D-k+r-w:=by omega
 have s:0<=y+i:=by exact mi0
 have wb:0<=k-1\/0<=-1-k\/0<=r-2\/0<=-r\/0<=w-1\/0<=-1-w\/0<=i-1\/0<=y-2:=by clear*-mi4 g0 ii;omega
 by_contra! c
 have o:0<=-1-((24)*k+(6)*r+-6*e+-14*w+-4*g+(56)*i+-15*b+-39*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-c;omega
 exact Hc 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 14 (_L D) (_L y))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wd) (_B 2 (_L (_p oI)) (_L Wh))) (_B 5 (_B 4 (_L (_p pI)) (_L Wi)) (_B 6 (_L Wj) (_L Wa)))) (_B 10 (_B 8 (_L Wb) (_B 9 (_L Wc) (_L We))) (_B 12 (_B 11 (_L Wl) (_L (_p oH))) (_B 13 (_L (_p (_g oH))) (_L (_p (_s (_a lT oI) oW))))))) (_B 21 (_B 17 (_B 15 (_L Wy) (_B 16 (_L Wz) (_L (_p qE)))) (_B 19 (_B 18 (_L Wk) (_L (_p lT))) (_B 20 (_L (_p (_a oA oI))) (_L Wf)))) (_B 24 (_B 22 (_L Wg) (_B 23 (_L WA) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21701090103) (_C 1 (-1) (_V 3 0x818010b0107) (_C 12 (-1) (_V 4 0x219011201110105) (_J 15 (_J 14 (_C 2 0 (_V 14 0x215081a0c19201806170e141110040f040d040c0604010207010100) (_C 12 0 (_V 14 0x215101b141a201806170e11040f270e120d040c08050f0215010100) (_V 14 0x215081b201806170c1402110910020d040c040a040403020d010100))) (_V 13 0x81580181817271402131811100f211a280e100c15024c010400)) (_J 22 (_V 14 0x221608150e198018181727141111100f010d100c070415024d010400) (_J 22 (_V 13 0xf1602150c19201806170e140b131110040c040a060401020100) (_J 22 (_V 13 0xe16061560181217261412112310040f0c0c080a070229010300) (_J 22 (_V 14 0x1116081530198018181727142213100f010d100c180415022b010400) (_J 22 (_V 13 0x6160215201806170e1406111110040f020d040c010209010100) (_J 22 (_V 13 0x1116081530198018181727141213100c100a180415023c010400) (_J 22 (_V 14 0x291606151c1960181217261404112310040f0c0c080a0e0407020300) (_V 14 0x2160419201806170a14081304110110040f040c020405020d010100)))))))))))) 23 (_6 o (_2 G H) (_2 p t.1) (_2 t.2 j.1) j.2 (_2 d.1 d.2) (_2 A m.1) (_2 m.2 B) q (_2 f K) (_2 L W) (_2 F M) s (_2 wb iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel);rcases ht with ⟨gr,wd,fd,wf,wc⟩|⟨kn,lg,vr,un,np,we⟩|⟨wm,wv,wp,va⟩
 have G:0<=i:=by omega
 have H:0<=i-b:=by omega
 have Q:0<=b:=by omega
 have K:0<=v:=by omega
 have V:0<=e:=by omega
 have L:0<=1-e:=by omega
 have M:0<=2*k-w-4*v+3*i-b:=by omega
 have p:0<=a:=by omega
 have t:0<=z:=by omega
 have h:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have j:0<=g-4*(g/4)/\0<=-(g-4*(g/4)):=by omega
 have d:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have x:0<=1*u-z-k+r-w/\0<=-(1*u-z-k+r-w):=by omega
 have A:0<=D+u-2*(u/2):=by omega
 have m:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have B:0<=D+1:=by omega
 have C:0<=g-4:=by omega
 have q:0<=z/\0<=-(z):=by omega
 have R:0<=-v\/0<=e-1:=by omega
 have f:0<=r-g:=by omega
 have I:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 have J:0<=r+i-w\/0<=w-2*g-a+r/\0<=-w+2*g+a-r:=by omega
 have T:0<=2*r+i-w:=by omega
 have s:0<=y+i:=by exact mi0
 have E:0<=-e\/0<=2-r\/0<=a-2\/0<=i-1/\0<=-a\/0<=y-2:=by clear*-mi1 P ii an eu;omega
 have N:0<=2-r\/0<=-e\/0<=a-1\/0<=i-1\/0<=y-3:=by clear*-mi2 P ii an eu;omega
 have O:0<=e-1\/0<=i-1\/0<=1-a\/0<=a-3\/0<=y-2:=by clear*-mi3 ii en;omega
 by_contra! c
 have o:0<=-1-((24)*k+(6)*r+-6*e+-14*w+-4*g+(56)*i+-15*b+-39*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-c;omega
 exact Hc 14 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L Wd) (_B 2 (_L (_p oI)) (_L Wh))) (_B 4 (_L (_p pI)) (_B 5 (_L (_p DP)) (_L Wi)))) (_B 9 (_B 7 (_L Wj) (_B 8 (_L Wo) (_L Wp))) (_B 10 (_L Wa) (_B 11 (_L Wb) (_L Wc))))) (_B 18 (_B 15 (_B 13 (_L We) (_B 14 (_L Wq) (_L Wr))) (_B 16 (_L Ws) (_B 17 (_L Wt) (_L Wu)))) (_B 21 (_B 19 (_L (_p rM)) (_B 20 (_L Wl) (_L Wm))) (_B 23 (_B 22 (_L (_p DP)) (_L (_p (_g DP)))) (_B 24 (_L Wx) (_L (_p (_s lT oH)))))))) (_B 38 (_B 31 (_B 28 (_B 26 (_L WB) (_B 27 (_L WC) (_L (_p (_s (_a (_m 2 lT) oI) oW))))) (_B 29 (_L (_p qE)) (_B 30 (_L (_p oD)) (_L Wk)))) (_B 34 (_B 32 (_L Wf) (_B 33 (_L Wg) (_L Wn))) (_B 36 (_B 35 (_L Ww) (_L Wv)) (_B 37 (_L _0) (_L _0))))) (_B 44 (_B 41 (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))) (_B 42 (_L _0) (_B 43 (_L _0) (_L _0)))) (_B 47 (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x224010c0103) (_C 1 (-1) (_V 3 0x8250114010a) (_J 26 (_J 25 (_C 12 1 (_V 5 0x226011e011801140106) (_C 5 2 (_V 13 0x2200827202506240c1f061e091c06190814041303020f010100) (_C 2 1 (_V 14 0x2200c280227082620250624121f021e211c02190413031204050100) (_J 33 (_C 15 1 (_V 15 0x621022004290428202506240c1f091c02190413040d040403020f010100) (_C 16 0 (_V 3 0x129022a0111) (_C 13 (-1) (_J 23 (_C 11 1 (_V 17 0x6210220102c042b102a20250624081f0e1a07170816080f080e0408070209010100) (_V 14 0x6210220102c06240c1f091c041a02190413040a040703020b010100)) (_Z 23 33)) (_V 12 0x6210220042b202506240c1f091c041a021903020b010100)))) (_J 33 (_V 3 0x12101180114) (_J 33 (_C 9 0 (_V 3 0x1210229010c) (_C 11 1 (_V 15 0x22006290826102a20250c1f021e091c021a04130408040503020d010100) (_V 14 0x2200629102a0c1f061e091c041a02190413040a040703020b010100))) (_J 33 (_V 12 0xd210220202506240c1f061e091c021a0418041303020100) (_C 0 4 (_C 16 0 (_V 17 0x6210c291c26082a60251224261f041e231c0c130411040d0e05040407022f010300) (_V 17 0x22104290426082a202506240a1f041e011c081a0416040f040e020505020d010100)) (_C 11 1 (_V 3 0x129042a0108) (_C 12 3 (_V 6 0x22b042a011e011801070106) (_V 13 0x221082b06240c1f021e091c021a0413040a040503020f010100))))))))))) (_V 13 0x220202506240c1f061e091c021a041904140413030209010100)) (_C 12 1 (_V 5 0x227011e011801140106) (_C 16 0 (_J 33 (_V 17 0x1e210a202028a0251e24441f4d1c0e1a081414131011100d10040e0307023b010500) (_J 33 (_V 3 0x12101180114) (_J 33 (_V 17 0x1d210a202028a025441f1e1e4d1c0e1a081414131011100d0f0c100407023b010500) (_J 33 (_V 18 0x252106201028082760251224281f0e1e2b1c061a0c130811080d04050804060305020300) (_J 34 (_V 3 0x12201180114) (_J 34 (_V 17 0x1e220a212028a0251e24441f4d1c0e1a081414131011100d10040e03070245010500) (_J 34 (_V 18 0x62206211028082760251224281f0e1e2b1c061a0c130811080d0405080405022b010300) (_J 34 (_V 17 0x2f2206210828042760251224261f101e231c0c180c130411040d0205040407020300) (_V 18 0x6221028082760251224281f0e1e2b1c061a0c130811080d04050804060305022b010300))))))))) (_C 2 2 (_V 15 0x220102908280c2720250624121f211c041804160312040f040e06050100) (_C 5 5 (_J 23 (_V 14 0x2200e2a1829042720250624041e04182717041302050f0227010100) (_C 11 1 (_V 16 0x820a02b052a122948278025271f0c260c1710130c0c2808240515024e010400) (_V 18 0x208005402ab4d2a24281824271f181e2a1a12160210100f120e100a54072a0315024e010400))) (_C 9 0 (_C 11 1 (_V 7 0x42c022b012a01260118010c0108) (_C 1 0 (_V 4 0x82d042c010a0107) (_V 13 0x220202d02240c1f061e091c022608180413020c03020f010100))) (_J 35 (_C 16 1 (_V 17 0x220082c0a2b042920250c1f061e091c021a04130411040d020b040403020f010100) (_C 15 4 (_V 18 0x620182c1e2b0827142d6025281f0e1e2b1c061a0c0f080d060b04050804050225010300) (_C 5 6 (_V 17 0xa230820282b44272b2e122d8025271f081a12161013120e080b220515024e010400) (_C 2 3 (_C 6 0 (_V 6 0x330022f012e011f041c0112) (_V 13 0x220022b0f3020250c1f061e091c022608180413020c03020100)) (_C 11 1 (_V 16 0x323022012272830022f20250b1f051c03260413030c0a080905040211010100) (_C 1 0 (_V 4 0x8310430010a0107) (_V 13 0x220022b20310c1f061e091c022608180413020c03020f010100))))))) (_J 35 (_V 13 0xf230220022b20250c1f061e091c022608180413020c03020100) (_J 35 (_V 3 0x123022b010b) (_J 35 (_C 2 3 (_C 16 1 (_V 17 0x2230220062b0429082d20250c1f061e091c021a04130411040d040403020f010100) (_V 17 0x22302200e2c062b0c27042d2025121f211c021a021602130312020f020e06050100)) (_C 9 1 (_C 12 2 (_J 23 (_C 11 1 (_V 16 0x220182c0c27482f162d20250e260e18271704130e0c120806050f0227010100) (_V 6 0x42f022e011e011801070106)) (_C 11 1 (_V 16 0x820122c5227c82f0a2d8025271f112611171013110c3208290515024e010400) (_V 6 0x42f022e011e011801070106))) (_C 5 7 (_V 15 0x8230820122c182b192f202e8025271f081e081a1013100515024e010400) (_C 0 5 (_V 8 0x230012f022e022d011d0126010c0105) (_C 11 1 (_V 3 0x43101300108) (_C 1 0 (_V 4 0x8320431010a0107) (_V 13 0x220022b20320c1f061e091c022608180413020c03020f010100)))))) (_C 3 4 (_V 14 0x2200c27082e062d20250c1f091c021b04180413060503020d010100) (_C 0 4 (_V 14 0x220082f082e022d20250c1f061e091c02260413020c03020f010100) (_C 11 1 (_V 3 0x430012f0108) (_C 12 3 (_V 6 0x2310430011e011801070106) (_V 15 0x2200831022d0c1f021e091c022604180413020c040a040503020f010100))))))) (_C 4 0 (_V 13 0x223062c022b20250c1f091c022608180413020c030211010100) (_C 0 4 (_V 15 0x223022c022b1027082d20250c1f091c02260413020c0805030211010100) (_C 11 1 (_V 3 0x42e012d0108) (_C 12 3 (_V 6 0x22f042e011e011801070106) (_V 15 0x223022b082f0c1f021e091c022604180413020c040a0405030211010100))))))))))))))))) 36 (_6 (_q o G H) (_q p t h.1) (_q h.2 j.1 j.2) (_q d.1 d.2 l.1) (_q l.2 x.1 x.2) (_q A m.1 m.2) (_q Q B C) (_4 q.1 q.2 R f) (_q I J T) (_q K V L) (_q M s E) (_4 N O iX iX) (_q iX iX iX) (_q iX iX iX) (_q iX iX iX) (_4 iX iX iX iX)) (by decide+kernel)
 have G:0<=i:=by omega
 have H:0<=i-b:=by omega
 have Q:0<=b:=by omega
 have K:0<=v:=by omega
 have L:0<=1-e:=by omega
 have W:0<=r:=by omega
 have F:0<=k+i:=by omega
 have M:0<=2*k-w-4*v+3*i-b:=by omega
 have p:0<=a:=by omega
 have h:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have d:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have C:0<=g-4:=by omega
 have f:0<=k-r+w/\0<=-(k-r+w):=by omega
 have U:0<=r+i-g+1*D:=by omega
 have s:0<=y+i:=by exact mi0
 have E:0<=-e\/0<=2-r\/0<=a-2\/0<=i-1/\0<=-a\/0<=y-2:=by clear*-mi1 P ii an eu;omega
 by_contra! c
 have o:0<=-1-((24)*k+(6)*r+-6*e+-14*w+-4*g+(56)*i+-15*b+-39*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-c;omega
 exact Hc 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 14 (_L D) (_L y))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L Wd) (_B 2 (_L (_p oI)) (_L Wh))) (_B 5 (_B 4 (_L (_p pI)) (_L Wi)) (_B 6 (_L Wj) (_L Wa)))) (_B 11 (_B 9 (_B 8 (_L Wb) (_L Wc)) (_B 10 (_L We) (_L (_p rM)))) (_B 13 (_B 12 (_L Wm) (_L (_p (_a (_s oA lT) oW)))) (_B 14 (_L (_p (_g (_a (_s oA lT) oW)))) (_L (_p (_a (_s (_a lT oI) oH) (_m 1 tR)))))))) (_B 22 (_B 18 (_B 16 (_L (_p qE)) (_B 17 (_L Wk) (_L (_p lT)))) (_B 20 (_B 19 (_L (_p (_a oA oI))) (_L Wf)) (_B 21 (_L Wg) (_L Wn)))) (_B 26 (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21601090103) (_C 1 (-1) (_V 3 0x817010b0107) (_C 12 (-1) (_V 4 0x218011101100105) (_C 6 0 (_C 4 0 (_V 12 0x214061a201706160c130212090f040e020d030209010100) (_C 2 0 (_V 9 0x31b011a031902180113040f010c010a0104) (_C 12 0 (_V 13 0x814231b8017121c181627132110100e110d090515023e010400) (_J 21 (_Z 26 21) (_J 21 (_V 4 0x115011a021c0104) (_J 21 (_C 9 0 (_V 3 0x115021d0109) (_V 12 0x214021b2017061d0c130610090f040e020d03020b010100)) (_J 21 (_Z 25 21) (_V 12 0x215021b201706160c130610090f040e020d03020d010100)))))))) (_V 13 0x6141d1904186017121626131010230f0c0e040d020407020300))))) 22 (_6 o (_2 G H) (_2 p h.1) (_2 h.2 d.1) (_2 d.2 l.1) (_2 l.2 Q) (_2 C f.1) (_2 f.2 U) K (_2 L W) (_2 F M) (_2 s E) (_2 iX iX) (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
 have G:0<=i:=by omega
 have H:0<=i-b:=by omega
 have Q:0<=b:=by omega
 have K:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have V:0<=e:=by omega
 have L:0<=1-e:=by omega
 have M:0<=2*k-w-4*v+3*i-b:=by omega
 have p:0<=a:=by omega
 have t:0<=z:=by omega
 have h:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have j:0<=g-4*(g/4)/\0<=-(g-4*(g/4)):=by omega
 have d:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have x:0<=1*u-z-k+r-w/\0<=-(1*u-z-k+r-w):=by omega
 have A:0<=D+u-2*(u/2):=by omega
 have m:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have B:0<=D+1:=by omega
 have C:0<=g-4:=by omega
 have q:0<=z/\0<=-(z):=by omega
 have f:0<=w-2*g-a+r/\0<=-(w-2*g-a+r):=by omega
 have I:0<=2*r+i-4*v-w:=by omega
 have S:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have J:0<=-v\/0<=a-1/\0<=1-a:=by omega
 have s:0<=y+i:=by exact mi0
 have E:0<=-e\/0<=2-r\/0<=a-2\/0<=i-1/\0<=-a\/0<=y-2:=by clear*-mi1 P ii an eu;omega
 have N:0<=2-r\/0<=-e\/0<=a-1\/0<=i-1\/0<=y-3:=by clear*-mi2 P ii an eu;omega
 have O:0<=e-1\/0<=i-1\/0<=1-a\/0<=a-3\/0<=y-2:=by clear*-mi3 ii en;omega
 by_contra! c
 have o:0<=-1-((24)*k+(6)*r+-6*e+-14*w+-4*g+(56)*i+-15*b+-39*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-c;omega
 exact Hc 15 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 32 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L Wd) (_L (_p oI))) (_B 3 (_L Wh) (_L (_p pI)))) (_B 6 (_B 5 (_L (_p DP)) (_L Wi)) (_B 7 (_L Wj) (_L Wo)))) (_B 12 (_B 10 (_B 9 (_L Wp) (_L Wa)) (_B 11 (_L Wb) (_L Wc))) (_B 14 (_B 13 (_L We) (_L Wq)) (_B 15 (_L Wr) (_L Ws))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Wt) (_L Wu)) (_B 19 (_L (_p rM)) (_L Wl))) (_B 22 (_B 21 (_L Wm) (_L (_p DP))) (_B 23 (_L (_p (_g DP))) (_L (_p (_a (_s (_s oW (_m 2 oH)) pI) lT)))))) (_B 28 (_B 26 (_B 25 (_L (_p (_g (_a (_s (_s oW (_m 2 oH)) pI) lT)))) (_L (_p (_s (_s (_a (_m 2 lT) oI) (_m 4 qE)) oW)))) (_B 27 (_L WD) (_L WE))) (_B 30 (_B 29 (_L (_p qE)) (_L (_p (_s (_s (_n 1) oI) qE)))) (_B 31 (_L (_p oD)) (_L Wk)))))) (_B 48 (_B 40 (_B 36 (_B 34 (_B 33 (_L Wf) (_L Wg)) (_B 35 (_L Wn) (_L Ww))) (_B 38 (_B 37 (_L Wv) (_L _0)) (_B 39 (_L _0) (_L _0)))) (_B 44 (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0))))) (_B 56 (_B 52 (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))) (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0)))) (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_B 64 (_L _0) (_L _0)))))))) (_C 9 (-1) (_V 3 0x225010c0103) (_C 1 (-1) (_V 3 0x8260114010a) (_C 3 2 (_V 7 0x327011d051c0119011702140103) (_C 12 1 (_J 34 (_V 4 0x122022801270106) (_J 34 (_Z 39 34) (_J 34 (_V 9 0x5221228071f051d051c011a051706140906) (_J 34 (_C 2 1 (_V 14 0x6220221082a0427202606251020061f191c02170413011202030100) (_C 11 1 (_V 15 0xe294e220221802b182a142720260625061f271d0e18041320080f020100) (_V 10 0x82b0628031f011d051c01190117020703060103))) (_C 6 0 (_J 35 (_Z 39 35) (_J 35 (_V 4 0x123022801270106) (_J 35 (_V 8 0x52305291228071f011a051706140906) (_J 35 (_Z 41 35) (_C 2 2 (_V 11 0x22a032902280120011f041c01170214011201060103) (_C 0 4 (_C 5 5 (_J 27 (_V 14 0x223182a0427102c20260625061f271b0217041302030f0229010100) (_V 7 0x228012c011f011b011702140106)) (_V 7 0x42b05290828052c021f011a0406)) (_V 8 0x62b05291228071f011a051709060503))))))) (_C 11 1 (_V 15 0x222202a11290827202602250c20061f091c02180413020c080803020100) (_V 10 0x82a0628031f011d051c01190117020703060103))))))) (_C 16 0 (_J 34 (_V 17 0x1e220a212029a0261e2544204d1c0e17081414131011100d10040e0307023b010500) (_J 34 (_Z 39 34) (_J 34 (_V 17 0x1d220a212029a02644201e1f4d1c0e17081414131011100d0f0c100407023b010500) (_J 34 (_V 18 0x25220621102908286026122528200e1f2b1c06170c130811080d04050804060305020300) (_J 35 (_Z 39 35) (_J 35 (_V 17 0x1e230a222029a0261e2544204d1c0e17081414131011100d10040e03070245010500) (_J 35 (_V 18 0xf23062210290828602628200e1f2b1c06170c130811080d090c0405080405022b010300) (_J 35 (_V 18 0x2b230622102908286026122528200e1f2b1c06170c130811080d04050804060305020300) (_V 18 0x623102908286026122528200e1f2b1c06170c130811080d04050804060305022b010300))))))))) (_C 5 4 (_V 18 0x2210a2a08291028202606250a20021e011c02170416040f040e08050203050213010100) (_C 2 2 (_C 6 0 (_V 6 0x32c022b012a0120041c0112) (_V 15 0x221062c082b0828202606251020021f191c021704130112040502030100)) (_C 0 4 (_C 8 0 (_C 5 5 (_V 13 0x2210e2e272d042c182b0c2820260625041306050f0227010100) (_C 6 0 (_C 2 3 (_C 9 1 (_C 9 0 (_V 8 0x12e022c02280232011e0118010c0105) (_C 13 (-1) (_J 36 (_C 16 1 (_V 10 0x22e022c012b0234023101180111010d010c0104) (_V 13 0x224022c0428023401330231013001180116010f010e010c0205)) (_J 36 (_Z 47 36) (_J 36 (_V 3 0x1240232010b) (_J 36 (_C 16 1 (_V 10 0x22e022c012b0234023101180111010d010c0104) (_V 13 0x124023401330530062f0220081c0117011602140212010f010e)) (_V 13 0x224042c0c280632043020260e20111c0413060501020d010100))))) (_V 13 0x221042c0c2804330632043020260e20111c060501020b010100))) (_V 14 0x22112311030062f20261420061f291c0617081404130512060b0100)) (_V 15 0xa21c32d5e2c02287830a026071f0b1a0f1814130f0c01054b028c010500)) (_V 15 0x8212c2c122b4028492f802627200a1e011a0c1810130c0c200515020400))) (_V 15 0x4211e2d142c052a182840261820031906180813060c0c0506021b010200)) (_C 11 1 (_V 3 0x42d012c0108) (_C 1 0 (_V 4 0x82e042d010a0107) (_C 5 11 (_V 14 0x621602e062f122524200e1f1b1c021a0a170c130a03090223010300) (_C 12 2 (_V 15 0x221202e34300b2f06250c20201f451c0f19021704131a06020303020100) (_C 2 6 (_V 15 0x221202e0831083006251020021f191c0217041301120405020306010100) (_C 8 0 (_C 0 10 (_V 14 0x122101200abaa0cc057c2b2d83102250e1f141a1a1824131a0c8702fb010900) (_C 3 7 (_V 14 0x221202e61342e3318310625061f751c27191917041319030f020100) (_C 11 2 (_V 3 0x43501330108) (_C 16 7 (_J 34 (_V 18 0x1e220a21a02e203620351e2544204d1c0e1714131011100d080710040e0307023b010500) (_J 34 (_Z 52 34) (_J 34 (_V 18 0x1d220a21a02e2036203544201e1f4d1c0e1714131011100d0f0c0807100407023b010500) (_J 34 (_V 17 0x25220621602e1036043412252820121f2b1c06170c130811080d0804060305020300) (_J 35 (_Z 52 35) (_J 35 (_V 18 0x1e230a22a02e203620351e2544204d1c0e1714131011100d080710040e03070245010500) (_J 35 (_V 18 0xe230a22a02e203620351e2544201e1f4d1c0e1714131011100d08071004070245010500) (_J 35 (_V 17 0x2b230622602e1036043412252820121f2b1c06170c130811080d0804060305020300) (_V 18 0xa23a02e203620351e2544201e1f4d1c0e1714131011100d080710040e03070245010500))))))))) (_C 12 3 (_V 4 0x2370134011f0106) (_C 5 16 (_V 18 0x221202e0a380c370836023406250a20011c02170416040f040e06050203050213010100) (_C 11 3 (_V 18 0x208600b805c02b92d3820362820021e041c0d1a0c181016100f100e0c0c5c0814020b010400) (_C 1 1 (_V 4 0x83a0439010a0107) (_C 5 27 (_V 14 0x621063b603a122524200e1f1b1c021a0a170c130a03090223010300) (_C 12 6 (_V 15 0x221343c0b3b203a06250c20201f451c0f19021704131a06020303020100) (_C 2 14 (_V 15 0x221083d083c203a06251020021f191c0217041301120405020306010100) (_C 0 22 (_V 14 0x1221a83ed83d01200ae8057c2b202250e1f141a1a1824131a0c8702fb010900) (_C 11 5 (_V 3 0x43f013e0108) (_C 1 2 (_V 4 0x840043f010a0107) (_V 14 0x1221604036256c20261f511c081a16172413180a16031b025f010900))))))))))))))) (_V 14 0x621202e3b3212252420121f081902170c13080a0203090225010300))))))))))))))) 37 (_6 (_4 o G H p) (_4 t h.1 h.2 j.1) (_4 j.2 d.1 d.2 l.1) (_4 l.2 x.1 x.2 A) (_4 m.1 m.2 Q B) (_4 C q.1 q.2 f.1) (_4 f.2 I S J) (_4 K h4 V L) (_4 M s E N) (_4 O iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX (_2 iX iX))) (by decide+kernel)

import ProximityPrize.SubmissionBinaryLower.APCert78A
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2c01
open scoped Classical
structure Vars where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
 e : ℤ
 f : ℤ
 g : ℤ
 h : ℤ
 i : ℤ
 j : ℤ
 k : ℤ
 l : ℤ
 m : ℤ
 n : ℤ
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a2:=0<=3+2*v.c+(-2)*v.d+v.e
abbrev a3:=0<=8+2*v.a+v.b+4*v.f
abbrev a4:=0<=2+(-2)*v.a+(-1)*v.b+4*v.g
abbrev a5:=0<=1+(-1)*v.b
abbrev a6:=0<=(-2)*v.d+v.f+(-1)*v.g
abbrev a7:=0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h
abbrev a8:=0<=(-2)*v.e+v.f+v.h
abbrev a9:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h
abbrev a10:=0<=v.i
abbrev a11:=0<=v.c+(-2)*v.d+v.e+v.g+v.j+(-1)*v.k
abbrev a14:=0<=1+(-1)*v.b+(-1)*v.e+2*v.l
abbrev a15:=0<=(-1)*v.a+(-1)*v.c+v.d+v.k+(-1)*v.l
abbrev a20:=0<=v.e+(-1)*v.f+v.g+v.m
abbrev a22:=0<=1+(-1)*v.e+(-1)*v.m+2*v.n
abbrev a23:=0<=v.c+(-1)*v.d+v.j+(-1)*v.n
abbrev a27:=0<=(-999999997)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.g+(-4040)*v.i+(-259100646)*v.j
abbrev a28:=0<=2+v.f+v.g
abbrev a29:=0<=1+v.n
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/a7 v\/False
abbrev c6:=a8 v\/a9 v\/False
abbrev c7:=a10 v\/False
abbrev c8:=a11 v\/False
abbrev c9:=a14 v\/False
abbrev c10:=a15 v\/False
abbrev c11:=a20 v\/False
abbrev c12:=a22 v\/False
abbrev c13:=a23 v\/False
abbrev c14:=a27 v\/False
abbrev c17:=¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a14 v\/¬a11 v\/¬a10 v\/¬a8 v\/¬a7 v\/¬a5 v\/¬a3 v\/¬a2 v\/¬a1 v\/a29 v\/False
abbrev c19:=¬a28 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a10 v\/¬a9 v\/¬a7 v\/¬a5 v\/¬a3 v\/¬a2 v\/¬a1 v\/a6 v\/False
abbrev c21:=¬a29 v\/¬a28 v\/¬a27 v\/¬a23 v\/¬a15 v\/¬a14 v\/¬a11 v\/¬a10 v\/¬a8 v\/¬a7 v\/¬a5 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c23:=¬a28 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a14 v\/¬a11 v\/¬a10 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c15:=¬a4 v\/¬a3 v\/a28 v\/False
abbrev c22:=a6 v\/False
private abbrev c24 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
 b4:c4 v
 b5:c5 v
 b6:c6 v
 b7:c7 v
 b8:c8 v
 b9:c9 v
 b10:c10 v
 b11:c11 v
 b12:c12 v
 b13:c13 v
 b14:c14 v
 b17:c17 v
 b19:c19 v
 b21:c21 v
 b23:c23 v
private theorem aux17 (v:Vars):c17 v:=by
 classical
 by_contra bad
 simp only [c17,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-999999997)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.g+(-4040)*v.i+(-259100646)*v.j:=by unfold a27 at h0;omega
 have r1:0<=v.c+(-1)*v.d+v.j+(-1)*v.n:=by unfold a23 at h1;omega
 have r2:0<=1+(-1)*v.e+(-1)*v.m+2*v.n:=by unfold a22 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.g+v.m:=by unfold a20 at h3;omega
 have r4:0<=(-1)*v.a+(-1)*v.c+v.d+v.k+(-1)*v.l:=by unfold a15 at h4;omega
 have r5:0<=1+(-1)*v.b+(-1)*v.e+2*v.l:=by unfold a14 at h5;omega
 have r6:0<=v.c+(-2)*v.d+v.e+v.g+v.j+(-1)*v.k:=by unfold a11 at h6;omega
 have r7:0<=v.i:=by unfold a10 at h7;omega
 have r8:0<=(-2)*v.e+v.f+v.h:=by unfold a8 at h8;omega
 have r9:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a7 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a5 at h10;omega
 have r11:0<=8+2*v.a+v.b+4*v.f:=by unfold a3 at h11;omega
 have r12:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-2)+(-1)*v.n:=by unfold a29 at h14;omega
 have impossible:(0:ℤ)<=(-12067154):=by linear_combination r0+74451224*r1+74451224*r2+74451224*r3+184649422*r4+92324711*r5+184649422*r6+4040*r7+92324708*r8+92324708*r9+3464916*r10+38164255*r11+220426800*r12+57625372*r13+74451224*r14
 omega
private theorem aux19 (v:Vars):c19 v:=by
 classical
 by_contra bad
 simp only [c19,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=2+v.f+v.g:=by unfold a28 at h0;omega
 have r1:0<=(-999999997)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.g+(-4040)*v.i+(-259100646)*v.j:=by unfold a27 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.j+(-1)*v.n:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.e+(-1)*v.m+2*v.n:=by unfold a22 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.g+v.m:=by unfold a20 at h4;omega
 have r5:0<=v.i:=by unfold a10 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a9 at h6;omega
 have r7:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a7 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a5 at h8;omega
 have r9:0<=8+2*v.a+v.b+4*v.f:=by unfold a3 at h9;omega
 have r10:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+2*v.d+(-1)*v.f+v.g:=by unfold a6 at h12;omega
 have impossible:(0:ℤ)<=(-21003899):=by linear_combination 129550320*r0+r1+259100646*r2+129550323*r3+129550323*r4+4040*r5+46162357*r6+46162357*r7+3464916*r8+42632626*r9+81939738*r10+6994647*r11+3*r12
 omega
private theorem aux21 (v:Vars):c21 v:=by
 classical
 by_contra bad
 simp only [c21,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=1+v.n:=by unfold a29 at h0;omega
 have r1:0<=2+v.f+v.g:=by unfold a28 at h1;omega
 have r2:0<=(-999999997)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.g+(-4040)*v.i+(-259100646)*v.j:=by unfold a27 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.j+(-1)*v.n:=by unfold a23 at h3;omega
 have r4:0<=(-1)*v.a+(-1)*v.c+v.d+v.k+(-1)*v.l:=by unfold a15 at h4;omega
 have r5:0<=1+(-1)*v.b+(-1)*v.e+2*v.l:=by unfold a14 at h5;omega
 have r6:0<=v.c+(-2)*v.d+v.e+v.g+v.j+(-1)*v.k:=by unfold a11 at h6;omega
 have r7:0<=v.i:=by unfold a10 at h7;omega
 have r8:0<=(-2)*v.e+v.f+v.h:=by unfold a8 at h8;omega
 have r9:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a7 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a5 at h10;omega
 have r11:0<=8+2*v.a+v.b+4*v.f:=by unfold a3 at h11;omega
 have r12:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have impossible:(0:ℤ)<=(-12067154):=by linear_combination 74451224*r0+74451224*r1+r2+74451224*r3+184649422*r4+92324711*r5+184649422*r6+4040*r7+92324708*r8+92324708*r9+3464916*r10+938643*r11+220426800*r12+94850984*r13
 omega
private theorem aux23 (v:Vars):c23 v:=by
 classical
 by_contra bad
 simp only [c23,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=2+v.f+v.g:=by unfold a28 at h0;omega
 have r1:0<=(-999999997)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.g+(-4040)*v.i+(-259100646)*v.j:=by unfold a27 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.j+(-1)*v.n:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.e+(-1)*v.m+2*v.n:=by unfold a22 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.g+v.m:=by unfold a20 at h4;omega
 have r5:0<=(-1)*v.a+(-1)*v.c+v.d+v.k+(-1)*v.l:=by unfold a15 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.e+2*v.l:=by unfold a14 at h6;omega
 have r7:0<=v.c+(-2)*v.d+v.e+v.g+v.j+(-1)*v.k:=by unfold a11 at h7;omega
 have r8:0<=v.i:=by unfold a10 at h8;omega
 have r9:0<=(-2)*v.d+v.f+(-1)*v.g:=by unfold a6 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a5 at h10;omega
 have r11:0<=8+2*v.a+v.b+4*v.f:=by unfold a3 at h11;omega
 have r12:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have impossible:(0:ℤ)<=(-21003896):=by linear_combination 129550320*r0+r1+166775932*r2+83387966*r3+83387966*r4+92324714*r5+46162357*r6+92324714*r7+4040*r8+46162354*r9+3464916*r10+42632626*r11+81939738*r12+6994647*r13
 omega
theorem p15 (v:Vars) (_:Base v):c15 v:=by
 unfold c15 a3 a4 a28
 omega
theorem p22 (v:Vars) (b:Base v):c22 v:=by
 have:=b.b14
 have:=b.b13
 have:=b.b12
 have:=b.b11
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=p15 v b
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b19
 have:=b.b6
 have:=b.b17
 have:=b.b21
 classical
 by_contra bad
 simp_all only [c22,c14,c13,c12,c11,c10,c9,c8,c7,c3,c2,c15,c5,c4,c1,c0,c19,c6,c17,c21,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p24 (v:Vars) (b:Base v):c24 v:=by
 have:=b.b3
 have:=b.b2
 have:=p15 v b
 have:=b.b14
 have:=b.b13
 have:=b.b12
 have:=b.b11
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b23
 have:=p22 v b
 simp_all only [c24,c3,c2,c15,c14,c13,c12,c11,c10,c9,c8,c7,c4,c1,c0,c23,c22,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zhR zhk zhV zho zhe zes zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-2)*zhR)+zhk)>=(-3)))
  (h2:(((2*zhA)+zp__7+(4*zhV))>=(-8)))
  (h3:((((-2)*zhA)+((-1)*zp__7)+(4*zho))>=(-2)))
  (h4:(zp__7<=1))
  (h5:(((((-2)*zho)+(2*zhV)+((-4)*zhR))>=0)\/((((-2)*zhe)+((-4)*zhpr)+(4*zhR)+(2*zhV))>=0)))
  (h6:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+(2*zhk)+(2*zhV)+((-8)*zhR))>=0)))
  (h7:(zes>=0))
  (h8:(((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))>=((2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk+((-1)*((zp__7+zhk)%2))))/\((¬(((zp__7+zhk)%2)=1))\/((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))=((-1)+(2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk)))))
  (h9:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk)))))
  : 0<=(999999996+(6929832*zhA)+(259100646*zho)+(262855212*zhV)+(330655408*zhpr)+((-515304830)*zhR)+(128102095*zhk)+(259100646*zhgd)+(4040*zes)):=by
  by_contra! bad
  let zd0:ℤ:=(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2)
  let zd1:ℤ:=((zp__7+zhk)/2)
  let zd2:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd3:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zhR,zhk,zhV,zho,zhe,zes,zhgd,zd0,zd1,zd2,zd3⟩
  apply p24 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a4
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a5
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a6 a7
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a8 a9
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a10
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a11
    dsimp only [v]
    clear * -
    omega
  · unfold c9 a14
    dsimp only [v]
    clear * -
    omega
  · unfold c10 a15
    dsimp only [v]
    clear * - h8
    omega
  · unfold c11 a20
    dsimp only [v]
    clear * -
    omega
  · unfold c12 a22
    dsimp only [v]
    clear * -
    omega
  · unfold c13 a23
    dsimp only [v]
    clear * - h9
    omega
  · unfold c14 a27
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux17 v
  ·exact aux19 v
  ·exact aux21 v
  ·exact aux23 v
end SquareAPCompactx2c01
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2c02
open scoped Classical
structure Vars where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
 e : ℤ
 f : ℤ
 g : ℤ
 h : ℤ
 i : ℤ
 j : ℤ
 k : ℤ
 l : ℤ
 m : ℤ
 n : ℤ
 o : ℤ
 p : ℤ
 q : ℤ
 r : ℤ
 s : ℤ
 t : ℤ
 u : ℤ
 v : ℤ
 w : ℤ
 x : ℤ
 y : ℤ
 z : ℤ
 A : ℤ
 B : ℤ
 C : ℤ
 D : ℤ
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a2:=0<=3+2*v.c+(-2)*v.d+v.e
abbrev a3:=0<=1+v.e
abbrev a4:=0<=7+2*v.a+v.b+4*v.f
abbrev a5:=0<=4+2*v.f+v.g
abbrev a6:=0<=2+v.e+(-1)*v.g
abbrev a7:=0<=v.h
abbrev a8:=0<=v.i
abbrev a10:=0<=v.b
abbrev a11:=0<=1+(-1)*v.b
abbrev a12:=0<=(-2)*v.d+v.f+(-1)*v.i
abbrev a13:=0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h
abbrev a14:=0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h
abbrev a15:=0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i
abbrev a16:=0<=(-2)*v.e+v.f+v.h
abbrev a17:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h
abbrev a18:=0<=2*v.e+(-1)*v.f+(-1)*v.h
abbrev a19:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+3*v.e
abbrev a20:=0<=v.j
abbrev a21:=0<=(-1)+(-1)*v.j+v.k
abbrev a22:=0<=1+(-1)*v.k
abbrev a23:=0<=(-2)*v.a+(-1)*v.b+v.k+v.l
abbrev a24:=0<=1+4*v.i+(-1)*v.l
abbrev a26:=0<=4*v.h+(-4)*v.i+(-1)*v.k
abbrev a27:=0<=4*v.h+(-1)*v.l
abbrev a28:=0<=(-4)*v.h+4*v.i+v.k
abbrev a29:=0<=(-4)*v.i+(-1)*v.k+v.l
abbrev a30:=0<=4*v.i+v.k+(-1)*v.l
abbrev a31:=0<=v.m
abbrev a32:=0<=v.n
abbrev a40:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+(-1)*v.k+v.p
abbrev a41:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q
abbrev a42:=0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q
abbrev a43:=0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p
abbrev a44:=0<=2*v.h+(-1)*v.p+v.q
abbrev a45:=0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.l+4*v.n+(-2)*v.p
abbrev a46:=0<=2*v.a+v.b+(-4)*v.h+(-1)*v.m+4*v.n
abbrev a47:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p
abbrev a50:=0<=(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p
abbrev a51:=0<=(-1)*v.h+(-1)*v.n+v.p
abbrev a52:=0<=(-1)*v.e+(-1)*v.k+v.p
abbrev a53:=0<=(-1)*v.e+v.h+(-1)*v.k+v.n
abbrev a54:=0<=v.e+(-1)*v.h+v.k+(-1)*v.n
abbrev a55:=0<=v.e+v.k+(-1)*v.p
abbrev a56:=0<=v.h+v.n+(-1)*v.p
abbrev a57:=0<=4*v.n+v.q
abbrev a58:=0<=v.r
abbrev a59:=0<=v.b+v.q+(-2)*v.t
abbrev a60:=0<=1+(-1)*v.b+(-1)*v.q+2*v.t
abbrev a61:=0<=(-1)*v.s
abbrev a62:=0<=(-1)*v.b+(-1)*v.q+2*v.t
abbrev a64:=0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.q+2*v.r
abbrev a65:=0<=(-1)+2*v.a+v.b+v.q+(-2)*v.r
abbrev a73:=0<=v.c+(-2)*v.d+v.e+v.i+v.w+(-1)*v.x
abbrev a74:=0<=(-1)*v.c+2*v.d+(-1)*v.e+(-1)*v.i+(-1)*v.w+v.x
abbrev a75:=0<=v.b+v.e+(-2)*v.y
abbrev a76:=0<=1+(-1)*v.b+(-1)*v.e+2*v.y
abbrev a78:=0<=(-1)*v.b+(-1)*v.e+2*v.y
abbrev a81:=0<=v.i+v.w+(-1)*v.z
abbrev a82:=0<=(-1)*v.i+(-1)*v.w+v.z
abbrev a83:=0<=(-1)*v.a+(-1)*v.d+v.e+(-1)*v.y+v.z
abbrev a84:=0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z
abbrev a85:=0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.z
abbrev a86:=0<=v.h+(-1)*v.i+(-1)*v.A
abbrev a87:=0<=(-1)*v.h+v.i+v.A
abbrev a89:=0<=1+(-1)*v.A+2*v.B
abbrev a90:=0<=v.w+(-1)*v.B
abbrev a91:=0<=(-1)*v.A+2*v.B
abbrev a92:=0<=1+2*v.w+(-1)*v.A
abbrev a93:=0<=(-1)+(-2)*v.w+v.A
abbrev a94:=0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C
abbrev a95:=0<=v.e+(-1)*v.f+v.i+v.C
abbrev a97:=0<=1+(-1)*v.e+(-1)*v.C+2*v.D
abbrev a98:=0<=v.c+(-1)*v.d+v.w+(-1)*v.D
abbrev a100:=0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C
abbrev a101:=0<=(-1)+(-2)*v.c+2*v.d+v.e+(-2)*v.w+v.C
abbrev a102:=0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w
abbrev a103:=0<=v.B
abbrev a104:=0<=v.b+v.c+(-1)*v.d+(-1)*v.t+(-1)*v.y
abbrev a105:=0<=(-2)+(-1)*v.f
abbrev a106:=0<=(-2)+(-1)*v.x
abbrev a107:=0<=(-1)*v.b
abbrev a108:=0<=2*v.a+2*v.b+2*v.d+(-1)*v.t+(-1)*v.w+(-1)*v.B+v.C
abbrev a109:=0<=(-1)+v.a
abbrev a110:=0<=(-4)+(-3)*v.a+(-2)*v.b+v.c+(-4)*v.d+(-2)*v.f+v.h+(-2)*v.i+v.t+v.z+(-1)*v.C
abbrev a111:=0<=2+3*v.a+2*v.b+v.c+(-1)*v.e+2*v.f+(-1)*v.t+(-1)*v.z
abbrev a112:=0<=v.a
abbrev a113:=0<=1+(-1)*v.z
abbrev a114:=0<=(-2)*v.a+(-1)*v.b+(-1)*v.c+v.e+(-1)*v.h+v.i+(-1)*v.n+v.p+v.z
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/False
abbrev c6:=a7 v\/False
abbrev c7:=a8 v\/False
abbrev c9:=a10 v\/False
abbrev c10:=a11 v\/False
abbrev c11:=a12 v\/a13 v\/False
abbrev c12:=a14 v\/a15 v\/False
abbrev c13:=a16 v\/a17 v\/False
abbrev c14:=a18 v\/a19 v\/False
abbrev c15:=a20 v\/False
abbrev c16:=a21 v\/False
abbrev c17:=a22 v\/False
abbrev c18:=a23 v\/False
abbrev c19:=a24 v\/False
abbrev c21:=a26 v\/a27 v\/False
abbrev c22:=a28 v\/a29 v\/False
abbrev c25:=a31 v\/False
abbrev c26:=a32 v\/False
abbrev c47:=a41 v\/a44 v\/False
abbrev c53:=a41 v\/a43 v\/False
abbrev c54:=a42 v\/a43 v\/False
abbrev c59:=a45 v\/a46 v\/a47 v\/False
abbrev c74:=a47 v\/a50 v\/False
abbrev c87:=a51 v\/a52 v\/a54 v\/False
abbrev c88:=a51 v\/a52 v\/False
abbrev c107:=a53 v\/a55 v\/False
abbrev c108:=a54 v\/a55 v\/False
abbrev c113:=a57 v\/False
abbrev c114:=a58 v\/False
abbrev c115:=a59 v\/False
abbrev c116:=a60 v\/False
abbrev c118:=a61 v\/a62 v\/False
abbrev c122:=¬a61 v\/¬a60 v\/a62 v\/a64 v\/False
abbrev c125:=¬a61 v\/¬a60 v\/a62 v\/a65 v\/False
abbrev c127:=¬a60 v\/a62 v\/a65 v\/False
abbrev c403:=a73 v\/False
abbrev c404:=a74 v\/False
abbrev c405:=a75 v\/False
abbrev c406:=a76 v\/False
abbrev c410:=a81 v\/False
abbrev c411:=a82 v\/False
abbrev c412:=a83 v\/False
abbrev c414:=¬a76 v\/a78 v\/a85 v\/False
abbrev c415:=a86 v\/False
abbrev c416:=a87 v\/False
abbrev c418:=a89 v\/False
abbrev c419:=a90 v\/False
abbrev c421:=¬a89 v\/a91 v\/a93 v\/False
abbrev c422:=a94 v\/False
abbrev c423:=a95 v\/False
abbrev c425:=a97 v\/False
abbrev c426:=a98 v\/False
abbrev c429:=a102 v\/False
abbrev c436:=¬a102 v\/¬a95 v\/¬a81 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/a85 v\/a101 v\/False
abbrev c443:=¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a57 v\/¬a54 v\/¬a42 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/a91 v\/False
abbrev c447:=¬a102 v\/¬a100 v\/¬a95 v\/¬a89 v\/¬a87 v\/¬a81 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a4 v\/¬a2 v\/a85 v\/a103 v\/False
abbrev c452:=¬a104 v\/¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a78 v\/¬a62 v\/¬a57 v\/¬a54 v\/¬a41 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a4 v\/a15 v\/a91 v\/False
abbrev c454:=¬a104 v\/¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a78 v\/¬a65 v\/¬a60 v\/¬a58 v\/¬a41 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a2 v\/a15 v\/a91 v\/False
abbrev c457:=¬a102 v\/¬a100 v\/¬a95 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a4 v\/¬a2 v\/a14 v\/False
abbrev c459:=¬a102 v\/¬a100 v\/¬a95 v\/¬a89 v\/¬a87 v\/¬a85 v\/¬a82 v\/¬a54 v\/¬a32 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a18 v\/¬a15 v\/¬a13 v\/¬a11 v\/a103 v\/False
abbrev c461:=¬a102 v\/¬a100 v\/¬a95 v\/¬a89 v\/¬a87 v\/¬a85 v\/¬a82 v\/¬a55 v\/¬a40 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a2 v\/a103 v\/False
abbrev c464:=¬a103 v\/¬a102 v\/¬a90 v\/¬a65 v\/¬a58 v\/¬a42 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a4 v\/¬a2 v\/a15 v\/False
abbrev c466:=¬a103 v\/¬a102 v\/¬a101 v\/¬a94 v\/¬a90 v\/¬a81 v\/¬a65 v\/¬a58 v\/¬a42 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a14 v\/¬a11 v\/¬a2 v\/a85 v\/False
abbrev c468:=¬a102 v\/¬a95 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a4 v\/¬a2 v\/a101 v\/False
abbrev c475:=¬a102 v\/¬a100 v\/¬a95 v\/¬a73 v\/¬a52 v\/¬a43 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a2 v\/a105 v\/a106 v\/False
abbrev c484:=¬a104 v\/¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a82 v\/¬a78 v\/¬a62 v\/¬a55 v\/¬a47 v\/¬a41 v\/¬a31 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a4 v\/a91 v\/a110 v\/False
abbrev c492:=¬a108 v\/¬a104 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a89 v\/¬a87 v\/¬a82 v\/¬a78 v\/¬a62 v\/¬a57 v\/¬a55 v\/¬a50 v\/¬a41 v\/¬a30 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a4 v\/¬a2 v\/a110 v\/False
abbrev c503:=¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a85 v\/¬a82 v\/¬a55 v\/¬a40 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a2 v\/a91 v\/False
abbrev c508:=¬a102 v\/¬a84 v\/¬a81 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a8 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/a19 v\/False
abbrev c511:=¬a102 v\/¬a100 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a28 v\/¬a22 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a105 v\/False
abbrev c523:=¬a108 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a89 v\/¬a87 v\/¬a62 v\/¬a52 v\/¬a50 v\/¬a41 v\/¬a32 v\/¬a30 v\/¬a20 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/a51 v\/False
abbrev c525:=¬a103 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a86 v\/¬a55 v\/¬a47 v\/¬a31 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/a91 v\/False
abbrev c540:=¬a102 v\/¬a100 v\/¬a95 v\/¬a73 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a7 v\/¬a4 v\/¬a2 v\/a15 v\/a106 v\/False
abbrev c546:=¬a112 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a54 v\/¬a32 v\/¬a22 v\/¬a20 v\/¬a16 v\/¬a14 v\/¬a10 v\/¬a8 v\/a105 v\/False
abbrev c547:=¬a112 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a54 v\/¬a32 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a10 v\/¬a8 v\/a105 v\/False
abbrev c549:=¬a107 v\/¬a102 v\/¬a84 v\/¬a81 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a2 v\/¬a1 v\/a105 v\/a113 v\/False
abbrev c557:=¬a112 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a55 v\/¬a47 v\/¬a31 v\/¬a30 v\/¬a22 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a2 v\/a105 v\/a107 v\/False
abbrev c584:=¬a112 v\/¬a102 v\/¬a100 v\/¬a95 v\/¬a55 v\/¬a40 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a10 v\/¬a8 v\/¬a2 v\/a105 v\/False
abbrev c586:=¬a102 v\/¬a95 v\/¬a85 v\/¬a82 v\/¬a54 v\/¬a32 v\/¬a30 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a4 v\/a13 v\/a101 v\/False
abbrev c607:=¬a102 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a55 v\/¬a47 v\/¬a31 v\/¬a30 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a6 v\/¬a5 v\/¬a4 v\/a13 v\/a101 v\/False
abbrev c430:=¬a52 v\/¬a19 v\/a40 v\/False
abbrev c431:=¬a55 v\/¬a51 v\/a54 v\/False
abbrev c432:=¬a30 v\/¬a26 v\/a27 v\/False
abbrev c433:=¬a24 v\/¬a21 v\/¬a20 v\/a30 v\/False
abbrev c438:=¬a90 v\/¬a89 v\/a92 v\/False
abbrev c439:=¬a101 v\/¬a94 v\/¬a92 v\/¬a87 v\/a13 v\/False
abbrev c442:=¬a98 v\/¬a97 v\/a100 v\/False
abbrev c445:=¬a53 v\/¬a43 v\/¬a18 v\/¬a17 v\/a56 v\/False
abbrev c446:=¬a101 v\/¬a94 v\/¬a91 v\/¬a90 v\/¬a87 v\/¬a14 v\/False
abbrev c449:=¬a100 v\/¬a95 v\/¬a85 v\/¬a82 v\/¬a17 v\/a15 v\/False
abbrev c450:=¬a75 v\/¬a59 v\/¬a42 v\/¬a22 v\/¬a17 v\/¬a14 v\/a104 v\/False
abbrev c456:=¬a56 v\/¬a54 v\/a55 v\/False
abbrev c471:=¬a52 v\/¬a43 v\/¬a17 v\/a16 v\/False
abbrev c473:=¬a102 v\/¬a100 v\/¬a95 v\/¬a55 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/a43 v\/a105 v\/False
abbrev c477:=¬a105 v\/¬a101 v\/¬a95 v\/¬a86 v\/¬a59 v\/¬a42 v\/¬a22 v\/¬a14 v\/¬a4 v\/a91 v\/a107 v\/a108 v\/False
abbrev c479:=¬a107 v\/¬a105 v\/¬a4 v\/a109 v\/False
abbrev c480:=¬a95 v\/¬a93 v\/¬a86 v\/¬a13 v\/a101 v\/False
abbrev c481:=¬a108 v\/¬a105 v\/¬a100 v\/¬a94 v\/¬a89 v\/¬a87 v\/¬a62 v\/¬a41 v\/¬a21 v\/¬a20 v\/¬a13 v\/¬a11 v\/a109 v\/False
abbrev c483:=¬a50 v\/¬a46 v\/a47 v\/False
abbrev c486:=¬a110 v\/¬a109 v\/¬a108 v\/¬a101 v\/¬a94 v\/¬a89 v\/¬a87 v\/¬a81 v\/¬a59 v\/¬a42 v\/¬a22 v\/¬a14 v\/¬a4 v\/a111 v\/False
abbrev c488:=¬a109 v\/¬a101 v\/¬a95 v\/¬a86 v\/¬a59 v\/¬a42 v\/¬a22 v\/¬a14 v\/¬a10 v\/¬a4 v\/a91 v\/a108 v\/False
abbrev c490:=¬a111 v\/¬a110 v\/¬a101 v\/¬a95 v\/¬a81 v\/¬a59 v\/¬a42 v\/¬a22 v\/¬a14 v\/¬a4 v\/a15 v\/False
abbrev c496:=¬a105 v\/¬a103 v\/¬a86 v\/¬a16 v\/¬a13 v\/¬a8 v\/¬a2 v\/a91 v\/False
abbrev c502:=a40 v\/a43 v\/False
abbrev c507:=¬a83 v\/¬a76 v\/a84 v\/False
abbrev c510:=¬a15 v\/¬a13 v\/a12 v\/False
abbrev c518:=¬a106 v\/¬a83 v\/¬a81 v\/¬a78 v\/¬a74 v\/¬a2 v\/¬a1 v\/False
abbrev c521:=¬a44 v\/¬a40 v\/a41 v\/False
abbrev c529:=¬a105 v\/¬a51 v\/¬a43 v\/¬a32 v\/¬a22 v\/¬a17 v\/¬a7 v\/a52 v\/False
abbrev c530:=¬a105 v\/¬a55 v\/¬a51 v\/¬a32 v\/¬a22 v\/¬a17 v\/¬a7 v\/a40 v\/False
abbrev c533:=¬a105 v\/¬a13 v\/¬a3 v\/¬a2 v\/a18 v\/False
abbrev c535:=¬a101 v\/¬a94 v\/¬a81 v\/¬a15 v\/a17 v\/a85 v\/False
abbrev c537:=¬a105 v\/¬a85 v\/¬a82 v\/¬a73 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a16 v\/¬a13 v\/¬a2 v\/a106 v\/False
abbrev c538:=¬a106 v\/¬a105 v\/¬a84 v\/¬a81 v\/¬a74 v\/¬a4 v\/¬a2 v\/False
abbrev c544:=¬a11 v\/¬a1 v\/a112 v\/False
abbrev c551:=¬a113 v\/¬a106 v\/¬a100 v\/¬a95 v\/¬a84 v\/¬a81 v\/¬a74 v\/¬a55 v\/¬a47 v\/¬a31 v\/¬a30 v\/¬a22 v\/¬a18 v\/¬a14 v\/¬a1 v\/a105 v\/False
abbrev c559:=¬a84 v\/¬a52 v\/¬a50 v\/¬a30 v\/¬a18 v\/¬a13 v\/a114 v\/False
abbrev c580:=¬a114 v\/¬a85 v\/¬a55 v\/¬a45 v\/¬a29 v\/¬a16 v\/¬a14 v\/False
abbrev c597:=¬a18 v\/¬a17 v\/a19 v\/False
abbrev c615:=¬a92 v\/¬a87 v\/¬a85 v\/¬a82 v\/¬a55 v\/¬a50 v\/¬a40 v\/¬a30 v\/a54 v\/False
abbrev c435:=a27 v\/False
abbrev c437:=¬a12 v\/a85 v\/a101 v\/False
abbrev c444:=¬a103 v\/¬a54 v\/¬a42 v\/¬a15 v\/¬a13 v\/a91 v\/False
abbrev c448:=¬a17 v\/¬a13 v\/a85 v\/a103 v\/False
abbrev c455:=¬a101 v\/¬a54 v\/¬a53 v\/¬a18 v\/¬a17 v\/a15 v\/a56 v\/False
abbrev c458:=¬a15 v\/a14 v\/False
abbrev c460:=¬a101 v\/¬a18 v\/¬a17 v\/a55 v\/False
abbrev c463:=a14 v\/False
abbrev c465:=¬a65 v\/¬a42 v\/¬a17 v\/¬a13 v\/a15 v\/False
abbrev c467:=¬a101 v\/¬a65 v\/¬a42 v\/¬a17 v\/¬a13 v\/a85 v\/False
abbrev c470:=¬a54 v\/¬a42 v\/¬a41 v\/¬a17 v\/¬a13 v\/a85 v\/False
abbrev c472:=¬a52 v\/¬a43 v\/a16 v\/False
abbrev c474:=¬a55 v\/¬a17 v\/¬a13 v\/a43 v\/a105 v\/False
abbrev c476:=¬a55 v\/¬a52 v\/¬a17 v\/¬a13 v\/a105 v\/a106 v\/False
abbrev c478:=¬a105 v\/¬a101 v\/¬a42 v\/a91 v\/a107 v\/a108 v\/False
abbrev c482:=¬a105 v\/¬a62 v\/¬a42 v\/¬a41 v\/¬a13 v\/a91 v\/a109 v\/False
abbrev c487:=¬a110 v\/¬a109 v\/¬a108 v\/¬a101 v\/¬a42 v\/¬a14 v\/a111 v\/False
abbrev c489:=¬a109 v\/¬a101 v\/¬a42 v\/¬a14 v\/a108 v\/False
abbrev c491:=¬a110 v\/¬a109 v\/¬a101 v\/¬a42 v\/a15 v\/False
abbrev c495:=¬a109 v\/¬a104 v\/¬a103 v\/¬a78 v\/¬a62 v\/¬a55 v\/¬a42 v\/¬a41 v\/¬a13 v\/a15 v\/a51 v\/a91 v\/False
abbrev c497:=¬a105 v\/¬a104 v\/¬a103 v\/¬a78 v\/¬a62 v\/¬a55 v\/¬a42 v\/¬a13 v\/a15 v\/a51 v\/a91 v\/False
abbrev c509:=¬a12 v\/a19 v\/False
abbrev c512:=¬a28 v\/¬a16 v\/¬a13 v\/a105 v\/False
abbrev c515:=¬a65 v\/¬a64 v\/¬a55 v\/¬a52 v\/¬a42 v\/¬a17 v\/¬a13 v\/a91 v\/False
abbrev c517:=¬a55 v\/¬a52 v\/¬a42 v\/¬a17 v\/¬a13 v\/a62 v\/False
abbrev c520:=¬a55 v\/¬a42 v\/¬a17 v\/¬a13 v\/a15 v\/a51 v\/False
abbrev c522:=¬a40 v\/a41 v\/False
abbrev c526:=¬a55 v\/¬a42 v\/¬a17 v\/¬a13 v\/a51 v\/a85 v\/False
abbrev c528:=¬a55 v\/¬a42 v\/¬a17 v\/¬a13 v\/a51 v\/False
abbrev c531:=¬a105 v\/¬a55 v\/¬a17 v\/¬a13 v\/a52 v\/False
abbrev c534:=¬a105 v\/¬a55 v\/¬a13 v\/a16 v\/False
abbrev c536:=¬a105 v\/¬a16 v\/¬a15 v\/¬a13 v\/a85 v\/False
abbrev c542:=¬a105 v\/¬a16 v\/¬a13 v\/False
abbrev c543:=¬a105 v\/¬a13 v\/False
abbrev c548:=¬a54 v\/a105 v\/False
abbrev c550:=¬a107 v\/¬a16 v\/¬a13 v\/a105 v\/a113 v\/False
abbrev c552:=¬a113 v\/¬a106 v\/¬a55 v\/¬a47 v\/¬a18 v\/False
abbrev c558:=¬a106 v\/¬a55 v\/¬a47 v\/¬a16 v\/¬a13 v\/False
abbrev c560:=¬a52 v\/¬a50 v\/¬a18 v\/¬a13 v\/a114 v\/False
abbrev c581:=¬a106 v\/¬a55 v\/¬a16 v\/¬a13 v\/False
abbrev c583:=¬a106 v\/¬a55 v\/¬a13 v\/False
abbrev c585:=¬a13 v\/False
abbrev c587:=¬a54 v\/False
private abbrev c616 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
 b4:c4 v
 b5:c5 v
 b6:c6 v
 b7:c7 v
 b9:c9 v
 b10:c10 v
 b11:c11 v
 b12:c12 v
 b13:c13 v
 b14:c14 v
 b15:c15 v
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b21:c21 v
 b22:c22 v
 b25:c25 v
 b26:c26 v
 b47:c47 v
 b53:c53 v
 b54:c54 v
 b59:c59 v
 b74:c74 v
 b87:c87 v
 b88:c88 v
 b107:c107 v
 b108:c108 v
 b113:c113 v
 b114:c114 v
 b115:c115 v
 b116:c116 v
 b118:c118 v
 b122:c122 v
 b125:c125 v
 b127:c127 v
 b403:c403 v
 b404:c404 v
 b405:c405 v
 b406:c406 v
 b410:c410 v
 b411:c411 v
 b412:c412 v
 b414:c414 v
 b415:c415 v
 b416:c416 v
 b418:c418 v
 b419:c419 v
 b421:c421 v
 b422:c422 v
 b423:c423 v
 b425:c425 v
 b426:c426 v
 b429:c429 v
 b436:c436 v
 b443:c443 v
 b447:c447 v
 b452:c452 v
 b454:c454 v
 b457:c457 v
 b459:c459 v
 b461:c461 v
 b464:c464 v
 b466:c466 v
 b468:c468 v
 b475:c475 v
 b484:c484 v
 b492:c492 v
 b503:c503 v
 b508:c508 v
 b511:c511 v
 b523:c523 v
 b525:c525 v
 b540:c540 v
 b546:c546 v
 b547:c547 v
 b549:c549 v
 b557:c557 v
 b584:c584 v
 b586:c586 v
 b607:c607 v
private theorem aux436 (v:Vars):c436 v:=by
 classical
 by_contra bad
 simp only [c436,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h1;omega
 have r2:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h2;omega
 have r3:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h3;omega
 have r4:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.k:=by unfold a22 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.i:=by unfold a8 at h9;omega
 have r10:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a85 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a101 at h13;omega
 have impossible:(0:ℤ)<=(-6599500):=by linear_combination r0+83387966*r1+92324714*r2+25392933*r3+25392933*r4+50785866*r5+4040*r6+46162354*r7+3464916*r8+27978588*r9+75020206*r10+81939738*r11+46162357*r12+83387966*r13
 omega
private theorem aux443 (v:Vars):c443 v:=by
 classical
 by_contra bad
 simp only [c443,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.B:=by unfold a103 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h4;omega
 have r5:0<=4*v.n+v.q:=by unfold a57 at h5;omega
 have r6:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h6;omega
 have r7:0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a42 at h7;omega
 have r8:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a22 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h12;omega
 have r13:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=v.i:=by unfold a8 at h15;omega
 have r16:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h16;omega
 have r17:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h17;omega
 have impossible:(0:ℤ)<=(-276891710):=by linear_combination 1394115616*r0+2*r1+259100646*r2+259100646*r3+697057808*r4+128102095*r5+512408380*r6+128102095*r7+225050318*r8+225050318*r9+1090611111*r10+8080*r11+440853612*r12+369298850*r13+6929832*r14+496810794*r15+103878055*r16+697057808*r17
 omega
private theorem aux447 (v:Vars):c447 v:=by
 classical
 by_contra bad
 simp only [c447,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a89 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a87 at h4;omega
 have r5:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h5;omega
 have r6:0<=4*v.h+(-1)*v.l:=by unfold a27 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h7;omega
 have r8:0<=1+(-1)*v.k:=by unfold a22 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h13;omega
 have r14:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a85 at h15;omega
 have r16:0<=(-1)+(-1)*v.B:=by unfold a103 at h16;omega
 have impossible:(0:ℤ)<=(-31992433):=by linear_combination r0+101571732*r1+101571732*r2+101571732*r3+101571732*r4+55957182*r5+18398286*r6+18398286*r7+18398286*r8+4040*r9+32173060*r10+4194472*r11+3464916*r12+82014853*r13+67950444*r14+27978591*r15+203143464*r16
 omega
private theorem aux452 (v:Vars):c452 v:=by
 classical
 by_contra bad
 simp only [c452,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=v.b+v.c+(-1)*v.d+(-1)*v.t+(-1)*v.y:=by unfold a104 at h0;omega
 have r1:0<=v.B:=by unfold a103 at h1;omega
 have r2:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h2;omega
 have r3:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.e+2*v.y:=by unfold a78 at h6;omega
 have r7:0<=(-1)*v.b+(-1)*v.q+2*v.t:=by unfold a62 at h7;omega
 have r8:0<=4*v.n+v.q:=by unfold a57 at h8;omega
 have r9:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a41 at h10;omega
 have r11:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h12;omega
 have r13:0<=1+(-1)*v.k:=by unfold a22 at h13;omega
 have r14:0<=v.j:=by unfold a20 at h14;omega
 have r15:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=(-1)+(-2)*v.c+4*v.d+(-1)*v.h+v.i:=by unfold a15 at h18;omega
 have r19:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h19;omega
 have impossible:(0:ℤ)<=(-820848):=by linear_combination 165603598*r0+34643416*r1+r2+129550323*r3+129550323*r4+17321708*r5+82801799*r6+82801799*r7+22650148*r8+90600592*r9+60151651*r10+29723360*r11+29723360*r12+89895661*r13+4040*r14+19045827*r15+3464916*r16+93339927*r17+27978591*r18+17321708*r19
 omega
private theorem aux454 (v:Vars):c454 v:=by
 classical
 by_contra bad
 simp only [c454,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=v.b+v.c+(-1)*v.d+(-1)*v.t+(-1)*v.y:=by unfold a104 at h0;omega
 have r1:0<=v.B:=by unfold a103 at h1;omega
 have r2:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h2;omega
 have r3:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.e+2*v.y:=by unfold a78 at h6;omega
 have r7:0<=(-1)+2*v.a+v.b+v.q+(-2)*v.r:=by unfold a65 at h7;omega
 have r8:0<=1+(-1)*v.b+(-1)*v.q+2*v.t:=by unfold a60 at h8;omega
 have r9:0<=v.r:=by unfold a58 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a41 at h10;omega
 have r11:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h12;omega
 have r13:0<=1+(-1)*v.k:=by unfold a22 at h13;omega
 have r14:0<=v.j:=by unfold a20 at h14;omega
 have r15:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h17;omega
 have r18:0<=(-1)+(-2)*v.c+4*v.d+(-1)*v.h+v.i:=by unfold a15 at h18;omega
 have r19:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h19;omega
 have impossible:(0:ℤ)<=(-130088386):=by linear_combination 448362714*r0+600161648*r1+r2+129550323*r3+129550323*r4+300080824*r5+224181357*r6+164029706*r7+224181357*r8+328059412*r9+60151651*r10+100413139*r11+100413139*r12+140674627*r13+4040*r14+392405535*r15+3464916*r16+231980150*r17+27978591*r18+300080824*r19
 omega
private theorem aux457 (v:Vars):c457 v:=by
 classical
 by_contra bad
 simp only [c457,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h3;omega
 have r4:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.k:=by unfold a22 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.i:=by unfold a8 at h9;omega
 have r10:0<=v.h:=by unfold a7 at h10;omega
 have r11:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=(-1)+(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a14 at h13;omega
 have impossible:(0:ℤ)<=(-77234847):=by linear_combination 2*r0+259100646*r1+259100646*r2+96948223*r3+96948223*r4+193896446*r5+8080*r6+184649422*r7+6929832*r8+55957176*r9+184649428*r10+103878055*r11+256204190*r12+369298850*r13
 omega
private theorem aux459 (v:Vars):c459 v:=by
 classical
 by_contra bad
 simp only [c459,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a89 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a87 at h4;omega
 have r5:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.z:=by unfold a85 at h5;omega
 have r6:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h6;omega
 have r7:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h7;omega
 have r8:0<=v.n:=by unfold a32 at h8;omega
 have r9:0<=4*v.h+(-1)*v.l:=by unfold a27 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a18 at h13;omega
 have r14:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h14;omega
 have r15:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=(-1)+(-1)*v.B:=by unfold a103 at h17;omega
 have impossible:(0:ℤ)<=(-1452152378):=by linear_combination r0+793467940*r1+793467940*r2+1549710268*r3+1549710268*r4+663917617*r5+1327835234*r6+135900888*r7+135900888*r8+660452701*r9+660452701*r10+796353589*r11+4040*r12+328059412*r13+756242328*r14+1384382564*r15+3464916*r16+3099420536*r17
 omega
private theorem aux461 (v:Vars):c461 v:=by
 classical
 by_contra bad
 simp only [c461,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a89 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a87 at h4;omega
 have r5:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.z:=by unfold a85 at h5;omega
 have r6:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h6;omega
 have r7:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+(-1)*v.k+v.p:=by unfold a40 at h8;omega
 have r9:0<=4*v.h+(-1)*v.l:=by unfold a27 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h13;omega
 have r14:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h16;omega
 have r17:0<=(-1)+(-1)*v.B:=by unfold a103 at h17;omega
 have impossible:(0:ℤ)<=(-1316251490):=by linear_combination r0+1053576908*r1+1053576908*r2+1413809380*r3+1413809380*r4+924026585*r5+1848053170*r6+328059412*r7+328059412*r8+592502257*r9+592502257*r10+592502257*r11+4040*r12+360232472*r13+1316432120*r14+3464916*r15+67950444*r16+2827618760*r17
 omega
private theorem aux464 (v:Vars):c464 v:=by
 classical
 by_contra bad
 simp only [c464,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.B:=by unfold a103 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=v.w+(-1)*v.B:=by unfold a90 at h2;omega
 have r3:0<=(-1)+2*v.a+v.b+v.q+(-2)*v.r:=by unfold a65 at h3;omega
 have r4:0<=v.r:=by unfold a58 at h4;omega
 have r5:0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a42 at h5;omega
 have r6:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h7;omega
 have r8:0<=1+(-1)*v.k:=by unfold a22 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h13;omega
 have r14:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have r15:0<=(-1)+(-2)*v.c+4*v.d+(-1)*v.h+v.i:=by unfold a15 at h15;omega
 have impossible:(0:ℤ)<=(-8762041):=by linear_combination 1036402584*r0+4*r1+1036402584*r2+315057822*r3+630115644*r4+315057822*r5+231122055*r6+231122055*r7+777301932*r8+16160*r9+555664426*r10+186365582*r11+13859664*r12+170530501*r13+586859598*r14+111914364*r15
 omega
private theorem aux466 (v:Vars):c466 v:=by
 classical
 by_contra bad
 simp only [c466,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.B:=by unfold a103 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=(-1)+(-2)*v.c+2*v.d+v.e+(-2)*v.w+v.C:=by unfold a101 at h2;omega
 have r3:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C:=by unfold a94 at h3;omega
 have r4:0<=v.w+(-1)*v.B:=by unfold a90 at h4;omega
 have r5:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h5;omega
 have r6:0<=(-1)+2*v.a+v.b+v.q+(-2)*v.r:=by unfold a65 at h6;omega
 have r7:0<=v.r:=by unfold a58 at h7;omega
 have r8:0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a42 at h8;omega
 have r9:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h13;omega
 have r14:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h16;omega
 have r17:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a85 at h17;omega
 have impossible:(0:ℤ)<=(-326291152):=by linear_combination 600161648*r0+r1+394711858*r2+394711858*r3+600161648*r4+448362714*r5+164029706*r6+328059412*r7+164029706*r8+100413139*r9+100413139*r10+364855984*r11+4040*r12+196202766*r13+131856646*r14+3464916*r15+231980150*r16+224181357*r17
 omega
private theorem aux468 (v:Vars):c468 v:=by
 classical
 by_contra bad
 simp only [c468,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h1;omega
 have r2:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h2;omega
 have r3:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h3;omega
 have r4:0<=1+(-1)*v.k:=by unfold a22 at h4;omega
 have r5:0<=v.j:=by unfold a20 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h6;omega
 have r7:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.i:=by unfold a8 at h9;omega
 have r10:0<=v.h:=by unfold a7 at h10;omega
 have r11:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a101 at h13;omega
 have impossible:(0:ℤ)<=(-26397997):=by linear_combination 4*r0+518201292*r1+101571735*r2+101571735*r3+203143470*r4+16160*r5+184649422*r6+184649434*r7+13859664*r8+111914352*r9+12*r10+300080821*r11+327758958*r12+518201292*r13
 omega
private theorem aux475 (v:Vars):c475 v:=by
 classical
 by_contra bad
 simp only [c475,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=v.c+(-2)*v.d+v.e+v.i+v.w+(-1)*v.x:=by unfold a73 at h3;omega
 have r4:0<=(-1)*v.e+(-1)*v.k+v.p:=by unfold a52 at h4;omega
 have r5:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a43 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h7;omega
 have r8:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.i:=by unfold a8 at h10;omega
 have r11:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=1+v.f:=by unfold a105 at h12;omega
 have r13:0<=1+v.x:=by unfold a106 at h13;omega
 have impossible:(0:ℤ)<=(-103268397):=by linear_combination r0+30295780*r1+30295780*r2+198509086*r3+3464916*r4+3464916*r5+4040*r6+95789624*r7+95789624*r8+3464916*r9+30295780*r10+131567005*r11+101571744*r12+198509086*r13
 omega
private theorem aux484 (v:Vars):c484 v:=by
 classical
 by_contra bad
 simp only [c484,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=v.b+v.c+(-1)*v.d+(-1)*v.t+(-1)*v.y:=by unfold a104 at h0;omega
 have r1:0<=v.B:=by unfold a103 at h1;omega
 have r2:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h2;omega
 have r3:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h5;omega
 have r6:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h6;omega
 have r7:0<=(-1)*v.b+(-1)*v.e+2*v.y:=by unfold a78 at h7;omega
 have r8:0<=(-1)*v.b+(-1)*v.q+2*v.t:=by unfold a62 at h8;omega
 have r9:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a47 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a41 at h11;omega
 have r12:0<=v.m:=by unfold a31 at h12;omega
 have r13:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h14;omega
 have r15:0<=1+(-1)*v.k:=by unfold a22 at h15;omega
 have r16:0<=v.j:=by unfold a20 at h16;omega
 have r17:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h17;omega
 have r18:0<=1+(-1)*v.b:=by unfold a11 at h18;omega
 have r19:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h19;omega
 have r20:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h20;omega
 have r21:0<=3+3*v.a+2*v.b+(-1)*v.c+4*v.d+2*v.f+(-1)*v.h+2*v.i+(-1)*v.t+(-1)*v.z+v.C:=by unfold a110 at h21;omega
 have impossible:(0:ℤ)<=(-45916623):=by linear_combination 406603632*r0+543603576*r1+4*r2+555506080*r3+480896504*r4+271801788*r5+74609576*r6+203301816*r7+240606604*r8+309106564*r9+154553282*r10+240606604*r11+154553282*r12+188174573*r13+33621291*r14+444849106*r15+16160*r16+60192292*r17+13859664*r18+330726477*r19+271801788*r20+74609576*r21
 omega
private theorem aux492 (v:Vars):c492 v:=by
 classical
 by_contra bad
 simp only [c492,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=2*v.a+2*v.b+2*v.d+(-1)*v.t+(-1)*v.w+(-1)*v.B+v.C:=by unfold a108 at h0;omega
 have r1:0<=v.b+v.c+(-1)*v.d+(-1)*v.t+(-1)*v.y:=by unfold a104 at h1;omega
 have r2:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h2;omega
 have r3:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a89 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a87 at h6;omega
 have r7:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h7;omega
 have r8:0<=(-1)*v.b+(-1)*v.e+2*v.y:=by unfold a78 at h8;omega
 have r9:0<=(-1)*v.b+(-1)*v.q+2*v.t:=by unfold a62 at h9;omega
 have r10:0<=4*v.n+v.q:=by unfold a57 at h10;omega
 have r11:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h11;omega
 have r12:0<=(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p:=by unfold a50 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a41 at h13;omega
 have r14:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h14;omega
 have r15:0<=1+(-1)*v.k:=by unfold a22 at h15;omega
 have r16:0<=v.j:=by unfold a20 at h16;omega
 have r17:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h17;omega
 have r18:0<=1+(-1)*v.b:=by unfold a11 at h18;omega
 have r19:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h19;omega
 have r20:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h20;omega
 have r21:0<=3+3*v.a+2*v.b+(-1)*v.c+4*v.d+2*v.f+(-1)*v.h+2*v.i+(-1)*v.t+(-1)*v.z+v.C:=by unfold a110 at h21;omega
 have impossible:(0:ℤ)<=(-59756510):=by linear_combination 157528902*r0+157099874*r1+r2+208314777*r3+50785869*r4+78764451*r5+78764451*r6+6*r7+78549937*r8+157314391*r9+32387580*r10+64775160*r11+32387580*r12+124926811*r13+32387580*r14+4623509*r15+4040*r16+171089165*r17+82229367*r18+35637976*r19+49552158*r20+6*r21
 omega
private theorem aux503 (v:Vars):c503 v:=by
 classical
 by_contra bad
 simp only [c503,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.B:=by unfold a103 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h4;omega
 have r5:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.z:=by unfold a85 at h5;omega
 have r6:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h6;omega
 have r7:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+(-1)*v.k+v.p:=by unfold a40 at h8;omega
 have r9:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h13;omega
 have r14:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h16;omega
 have r17:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h17;omega
 have impossible:(0:ℤ)<=(-266139501):=by linear_combination 1912399296*r0+r1+1053576908*r2+1053576908*r3+956199648*r4+924026585*r5+1848053170*r6+328059412*r7+328059412*r8+592502257*r9+592502257*r10+1185004514*r11+4040*r12+360232472*r13+1316432120*r14+3464916*r15+67950444*r16+956199648*r17
 omega
private theorem aux508 (v:Vars):c508 v:=by
 classical
 by_contra bad
 simp only [c508,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h1;omega
 have r2:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h2;omega
 have r3:0<=v.j:=by unfold a20 at h3;omega
 have r4:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h4;omega
 have r5:0<=1+(-1)*v.b:=by unfold a11 at h5;omega
 have r6:0<=v.i:=by unfold a8 at h6;omega
 have r7:0<=2+v.e+(-1)*v.g:=by unfold a6 at h7;omega
 have r8:0<=4+2*v.f+v.g:=by unfold a5 at h8;omega
 have r9:0<=1+v.e:=by unfold a3 at h9;omega
 have r10:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b+4*v.d+(-3)*v.e:=by unfold a19 at h11;omega
 have impossible:(0:ℤ)<=(-18432176):=by linear_combination r0+129550323*r1+259100646*r2+4040*r3+228804866*r4+3464916*r5+228804866*r6+17025173*r7+17025173*r8+215244612*r9+165327704*r10+133015239*r11
 omega
private theorem aux511 (v:Vars):c511 v:=by
 classical
 by_contra bad
 simp only [c511,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h3;omega
 have r4:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h4;omega
 have r5:0<=(-4)*v.h+4*v.i+v.k:=by unfold a28 at h5;omega
 have r6:0<=1+(-1)*v.k:=by unfold a22 at h6;omega
 have r7:0<=v.j:=by unfold a20 at h7;omega
 have r8:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h8;omega
 have r9:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=1+v.f:=by unfold a105 at h13;omega
 have impossible:(0:ℤ)<=(-24454324):=by linear_combination r0+37225612*r1+37225612*r2+92324711*r3+184649422*r4+9306403*r5+9306403*r6+4040*r7+55099096*r8+17873484*r9+3464916*r10+145975576*r11+95789627*r12+227108244*r13
 omega
private theorem aux523 (v:Vars):c523 v:=by
 classical
 by_contra bad
 simp only [c523,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=2*v.a+2*v.b+2*v.d+(-1)*v.t+(-1)*v.w+(-1)*v.B+v.C:=by unfold a108 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a89 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a87 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.q+2*v.t:=by unfold a62 at h6;omega
 have r7:0<=(-1)*v.e+(-1)*v.k+v.p:=by unfold a52 at h7;omega
 have r8:0<=(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p:=by unfold a50 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a41 at h9;omega
 have r10:0<=v.n:=by unfold a32 at h10;omega
 have r11:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h13;omega
 have r14:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=v.i:=by unfold a8 at h16;omega
 have r17:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h18;omega
 have r19:0<=(-1)+v.h+v.n+(-1)*v.p:=by unfold a51 at h19;omega
 have impossible:(0:ℤ)<=(-261274614):=by linear_combination 535454248*r0+3*r1+656378093*r2+120923845*r3+267727124*r4+267727124*r5+267727124*r6+9247018*r7+138487071*r8+267727124*r9+267727124*r10+138487071*r11+12120*r12+276974133*r13+830922417*r14+278121872*r15+111676818*r16+19641766*r17+393553303*r18+286221160*r19
 omega
private theorem aux525 (v:Vars):c525 v:=by
 classical
 by_contra bad
 simp only [c525,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.B:=by unfold a103 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a86 at h4;omega
 have r5:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a47 at h6;omega
 have r7:0<=v.m:=by unfold a31 at h7;omega
 have r8:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a22 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=2*v.c+(-4)*v.d+v.h+(-1)*v.i:=by unfold a15 at h12;omega
 have r13:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=v.i:=by unfold a8 at h15;omega
 have r16:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h16;omega
 have r17:0<=(-1)+v.A+(-2)*v.B:=by unfold a91 at h17;omega
 have impossible:(0:ℤ)<=(-169477135):=by linear_combination 1763414472*r0+4*r1+518201292*r2+518201292*r3+881707236*r4+512408380*r5+256204190*r6+256204190*r7+321998541*r8+65794351*r9+1156405462*r10+16160*r11+369298844*r12+226189320*r13+13859664*r14+481213208*r15+335858205*r16+881707236*r17
 omega
private theorem aux540 (v:Vars):c540 v:=by
 classical
 by_contra bad
 simp only [c540,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h1;omega
 have r2:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h2;omega
 have r3:0<=v.c+(-2)*v.d+v.e+v.i+v.w+(-1)*v.x:=by unfold a73 at h3;omega
 have r4:0<=v.j:=by unfold a20 at h4;omega
 have r5:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h5;omega
 have r6:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a11 at h7;omega
 have r8:0<=v.h:=by unfold a7 at h8;omega
 have r9:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h9;omega
 have r10:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h10;omega
 have r11:0<=(-1)+(-2)*v.c+4*v.d+(-1)*v.h+v.i:=by unfold a15 at h11;omega
 have r12:0<=1+v.x:=by unfold a106 at h12;omega
 have impossible:(0:ℤ)<=(-95977299):=by linear_combination 3*r0+55838418*r1+55838418*r2+665625102*r3+12120*r4+415771480*r5+387053582*r6+10394748*r7+27120520*r8+10394748*r9+550224143*r10+55838418*r11+665625102*r12
 omega
private theorem aux546 (v:Vars):c546 v:=by
 classical
 by_contra bad
 simp only [c546,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.a:=by unfold a112 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h4;omega
 have r5:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h5;omega
 have r6:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h6;omega
 have r7:0<=v.n:=by unfold a32 at h7;omega
 have r8:0<=1+(-1)*v.k:=by unfold a22 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=v.b:=by unfold a10 at h12;omega
 have r13:0<=v.i:=by unfold a8 at h13;omega
 have r14:0<=1+v.f:=by unfold a105 at h14;omega
 have impossible:(0:ℤ)<=(-145975607):=by linear_combination 191579254*r0+r1+37225612*r2+37225612*r3+92324711*r4+184649422*r5+220426800*r6+220426800*r7+220426800*r8+4040*r9+92324708*r10+128102092*r11+92324711*r12+37225612*r13+335858208*r14
 omega
private theorem aux547 (v:Vars):c547 v:=by
 classical
 by_contra bad
 simp only [c547,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.a:=by unfold a112 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h4;omega
 have r5:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h5;omega
 have r6:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h6;omega
 have r7:0<=v.n:=by unfold a32 at h7;omega
 have r8:0<=1+(-1)*v.k:=by unfold a22 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=v.b:=by unfold a10 at h12;omega
 have r13:0<=v.i:=by unfold a8 at h13;omega
 have r14:0<=1+v.f:=by unfold a105 at h14;omega
 have impossible:(0:ℤ)<=(-238300315):=by linear_combination 99254546*r0+r1+129550320*r2+129550320*r3+3*r4+6*r5+81939738*r6+81939738*r7+81939738*r8+4040*r9+46162354*r10+35777384*r11+46162357*r12+129550320*r13+382020562*r14
 omega
private theorem aux549 (v:Vars):c549 v:=by
 classical
 by_contra bad
 simp only [c549,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=(-1)*v.b:=by unfold a107 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h2;omega
 have r3:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h3;omega
 have r4:0<=v.j:=by unfold a20 at h4;omega
 have r5:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h5;omega
 have r6:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h6;omega
 have r7:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h7;omega
 have r8:0<=2*v.a+v.b:=by unfold a1 at h8;omega
 have r9:0<=1+v.f:=by unfold a105 at h9;omega
 have r10:0<=(-2)+v.z:=by unfold a113 at h10;omega
 have impossible:(0:ℤ)<=(-31):=by linear_combination 3464916*r0+r1+92324711*r2+259100646*r3+4040*r4+129550320*r5+129550320*r6+294878024*r7+95789627*r8+3754572*r9+74451224*r10
 omega
private theorem aux557 (v:Vars):c557 v:=by
 classical
 by_contra bad
 simp only [c557,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.a:=by unfold a112 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h4;omega
 have r5:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h5;omega
 have r6:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a47 at h7;omega
 have r8:0<=v.m:=by unfold a31 at h8;omega
 have r9:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a22 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h12;omega
 have r13:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have r15:0<=1+v.f:=by unfold a105 at h15;omega
 have r16:0<=(-1)+v.b:=by unfold a107 at h16;omega
 have impossible:(0:ℤ)<=(-83018339):=by linear_combination 210192060*r0+r1+37225612*r2+37225612*r3+92324711*r4+184649422*r5+18612806*r6+9306403*r7+9306403*r8+9306403*r9+37225612*r10+4040*r11+73711902*r12+36486290*r13+164588382*r14+189882632*r15+101631114*r16
 omega
private theorem aux584 (v:Vars):c584 v:=by
 classical
 by_contra bad
 simp only [c584,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.a:=by unfold a112 at h0;omega
 have r1:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h1;omega
 have r2:0<=1+2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a100 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+(-1)*v.k+v.p:=by unfold a40 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h7;omega
 have r8:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=v.b:=by unfold a10 at h9;omega
 have r10:0<=v.i:=by unfold a8 at h10;omega
 have r11:0<=3+2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=1+v.f:=by unfold a105 at h12;omega
 have impossible:(0:ℤ)<=(-312721169):=by linear_combination 198509086*r0+2*r1+259100646*r2+259100646*r3+92324711*r4+92324711*r5+8080*r6+92324705*r7+92324705*r8+92324711*r9+259100646*r10+163879467*r11+600161660*r12
 omega
private theorem aux586 (v:Vars):c586 v:=by
 classical
 by_contra bad
 simp only [c586,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h1;omega
 have r2:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.z:=by unfold a85 at h2;omega
 have r3:0<=(-1)*v.i+(-1)*v.w+v.z:=by unfold a82 at h3;omega
 have r4:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a54 at h4;omega
 have r5:0<=v.n:=by unfold a32 at h5;omega
 have r6:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h6;omega
 have r7:0<=4*v.h+(-1)*v.l:=by unfold a27 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h8;omega
 have r9:0<=1+(-1)*v.k:=by unfold a22 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h13;omega
 have r14:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a101 at h15;omega
 have impossible:(0:ℤ)<=(-8401659):=by linear_combination r0+137349116*r1+7798793*r2+15597586*r3+135900888*r4+135900888*r5+59368155*r6+26980575*r7+86348730*r8+281617773*r9+4040*r10+100123504*r11+3464916*r12+82014853*r13+27978588*r14+137349116*r15
 omega
private theorem aux607 (v:Vars):c607 v:=by
 classical
 by_contra bad
 simp only [c607,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-831810938)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.w:=by unfold a102 at h0;omega
 have r1:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a95 at h1;omega
 have r2:0<=1+(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e+2*v.z:=by unfold a84 at h2;omega
 have r3:0<=v.i+v.w+(-1)*v.z:=by unfold a81 at h3;omega
 have r4:0<=v.e+v.k+(-1)*v.p:=by unfold a55 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a47 at h5;omega
 have r6:0<=v.m:=by unfold a31 at h6;omega
 have r7:0<=4*v.i+v.k+(-1)*v.l:=by unfold a30 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h8;omega
 have r9:0<=1+(-1)*v.k:=by unfold a22 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2+v.e+(-1)*v.g:=by unfold a6 at h13;omega
 have r14:0<=4+2*v.f+v.g:=by unfold a5 at h14;omega
 have r15:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h15;omega
 have r16:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h16;omega
 have r17:0<=2*v.c+(-2)*v.d+(-1)*v.e+2*v.w+(-1)*v.C:=by unfold a101 at h17;omega
 have impossible:(0:ℤ)<=(-22390953):=by linear_combination r0+69398672*r1+60151651*r2+120303302*r3+47964516*r4+23982258*r5+23982258*r6+25392933*r7+1410675*r8+98750382*r9+4040*r10+32173060*r11+3464916*r12+19985928*r13+19985928*r14+89009500*r15+95929032*r16+69398672*r17
 omega
theorem p430 (v:Vars) (_:Base v):c430 v:=by
 unfold c430 a19 a40 a52
 omega
theorem p431 (v:Vars) (_:Base v):c431 v:=by
 unfold c431 a51 a54 a55
 omega
theorem p432 (v:Vars) (_:Base v):c432 v:=by
 unfold c432 a26 a27 a30
 omega
theorem p433 (v:Vars) (_:Base v):c433 v:=by
 unfold c433 a20 a21 a24 a30
 omega
theorem p438 (v:Vars) (_:Base v):c438 v:=by
 unfold c438 a89 a90 a92
 omega
theorem p439 (v:Vars) (_:Base v):c439 v:=by
 unfold c439 a13 a87 a92 a94 a101
 omega
theorem p442 (v:Vars) (_:Base v):c442 v:=by
 unfold c442 a97 a98 a100
 omega
theorem p445 (v:Vars) (_:Base v):c445 v:=by
 unfold c445 a17 a18 a43 a53 a56
 omega
theorem p446 (v:Vars) (_:Base v):c446 v:=by
 unfold c446 a14 a87 a90 a91 a94 a101
 omega
theorem p449 (v:Vars) (_:Base v):c449 v:=by
 unfold c449 a15 a17 a82 a85 a95 a100
 omega
theorem p450 (v:Vars) (_:Base v):c450 v:=by
 unfold c450 a14 a17 a22 a42 a59 a75 a104
 omega
theorem p456 (v:Vars) (_:Base v):c456 v:=by
 unfold c456 a54 a55 a56
 omega
theorem p471 (v:Vars) (_:Base v):c471 v:=by
 unfold c471 a16 a17 a43 a52
 omega
theorem p473 (v:Vars) (_:Base v):c473 v:=by
 unfold c473 a2 a4 a8 a11 a13 a17 a20 a43 a55 a95 a100 a102 a105
 omega
theorem p477 (v:Vars) (_:Base v):c477 v:=by
 unfold c477 a4 a14 a22 a42 a59 a86 a91 a95 a101 a105 a107 a108
 omega
theorem p479 (v:Vars) (_:Base v):c479 v:=by
 unfold c479 a4 a105 a107 a109
 omega
theorem p480 (v:Vars) (_:Base v):c480 v:=by
 unfold c480 a13 a86 a93 a95 a101
 omega
theorem p481 (v:Vars) (_:Base v):c481 v:=by
 unfold c481 a11 a13 a20 a21 a41 a62 a87 a89 a94 a100 a105 a108 a109
 omega
theorem p483 (v:Vars) (_:Base v):c483 v:=by
 unfold c483 a46 a47 a50
 omega
theorem p486 (v:Vars) (_:Base v):c486 v:=by
 unfold c486 a4 a14 a22 a42 a59 a81 a87 a89 a94 a101 a108 a109 a110 a111
 omega
theorem p488 (v:Vars) (_:Base v):c488 v:=by
 unfold c488 a4 a10 a14 a22 a42 a59 a86 a91 a95 a101 a108 a109
 omega
theorem p490 (v:Vars) (_:Base v):c490 v:=by
 unfold c490 a4 a14 a15 a22 a42 a59 a81 a95 a101 a110 a111
 omega
theorem p496 (v:Vars) (_:Base v):c496 v:=by
 unfold c496 a2 a8 a13 a16 a86 a91 a103 a105
 omega
theorem p502 (v:Vars) (_:Base v):c502 v:=by
 unfold c502 a40 a43
 omega
theorem p507 (v:Vars) (_:Base v):c507 v:=by
 unfold c507 a76 a83 a84
 omega
theorem p510 (v:Vars) (_:Base v):c510 v:=by
 unfold c510 a12 a13 a15
 omega
theorem p518 (v:Vars) (_:Base v):c518 v:=by
 unfold c518 a1 a2 a74 a78 a81 a83 a106
 omega
theorem p521 (v:Vars) (_:Base v):c521 v:=by
 unfold c521 a40 a41 a44
 omega
theorem p529 (v:Vars) (_:Base v):c529 v:=by
 unfold c529 a7 a17 a22 a32 a43 a51 a52 a105
 omega
theorem p530 (v:Vars) (_:Base v):c530 v:=by
 unfold c530 a7 a17 a22 a32 a40 a51 a55 a105
 omega
theorem p533 (v:Vars) (_:Base v):c533 v:=by
 unfold c533 a2 a3 a13 a18 a105
 omega
theorem p535 (v:Vars) (_:Base v):c535 v:=by
 unfold c535 a15 a17 a81 a85 a94 a101
 omega
theorem p537 (v:Vars) (_:Base v):c537 v:=by
 unfold c537 a2 a13 a16 a22 a23 a27 a73 a82 a85 a105 a106
 omega
theorem p538 (v:Vars) (_:Base v):c538 v:=by
 unfold c538 a2 a4 a74 a81 a84 a105 a106
 omega
theorem p544 (v:Vars) (_:Base v):c544 v:=by
 unfold c544 a1 a11 a112
 omega
theorem p551 (v:Vars) (_:Base v):c551 v:=by
 unfold c551 a1 a14 a18 a22 a30 a31 a47 a55 a74 a81 a84 a95 a100 a105 a106 a113
 omega
theorem p559 (v:Vars) (_:Base v):c559 v:=by
 unfold c559 a13 a18 a30 a50 a52 a84 a114
 omega
theorem p580 (v:Vars) (_:Base v):c580 v:=by
 unfold c580 a14 a16 a29 a45 a55 a85 a114
 omega
theorem p597 (v:Vars) (_:Base v):c597 v:=by
 unfold c597 a17 a18 a19
 omega
theorem p615 (v:Vars) (_:Base v):c615 v:=by
 unfold c615 a30 a40 a50 a54 a55 a82 a85 a87 a92
 omega
theorem p435 (v:Vars) (b:Base v):c435 v:=by
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=b.b21
 have:=p432 v b
 have:=p433 v b
 classical
 by_contra bad
 simp_all only [c435,c19,c16,c15,c21,c432,c433,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p437 (v:Vars) (b:Base v):c437 v:=by
 have:=b.b429
 have:=b.b423
 have:=b.b410
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b436
 classical
 by_contra bad
 simp_all only [c437,c429,c423,c410,c19,c16,c15,c433,c18,c17,c10,c7,c3,c1,c436,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p444 (v:Vars) (b:Base v):c444 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b415
 have:=b.b113
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b7
 have:=b.b3
 have:=b.b443
 classical
 by_contra bad
 simp_all only [c444,c429,c426,c425,c442,c423,c415,c113,c19,c16,c15,c433,c18,c17,c10,c7,c3,c443,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p448 (v:Vars) (b:Base v):c448 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=b.b410
 have:=b.b18
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b3
 have:=b.b1
 have:=b.b447
 have:=p435 v b
 classical
 by_contra bad
 simp_all only [c448,c429,c426,c425,c442,c423,c418,c416,c410,c18,c17,c15,c10,c3,c1,c447,c435,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p455 (v:Vars) (b:Base v):c455 v:=by
 have:=b.b405
 have:=b.b115
 have:=p445 v b
 have:=b.b54
 have:=b.b17
 have:=b.b12
 have:=p450 v b
 have:=b.b422
 have:=b.b419
 have:=b.b418
 have:=p438 v b
 have:=b.b416
 have:=p439 v b
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b411
 have:=p449 v b
 have:=p448 v b
 have:=b.b429
 have:=b.b415
 have:=b.b406
 have:=b.b414
 have:=b.b113
 have:=b.b53
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b10
 have:=b.b3
 have:=p446 v b
 have:=b.b452
 have:=b.b118
 have:=b.b116
 have:=b.b114
 have:=b.b1
 have:=b.b454
 have:=b.b125
 classical
 by_contra bad
 simp_all only [c455,c405,c115,c445,c54,c17,c12,c450,c422,c419,c418,c438,c416,c439,c426,c425,c442,c423,c411,c449,c448,c429,c415,c406,c414,c113,c53,c19,c16,c15,c433,c18,c10,c3,c446,c452,c118,c116,c114,c1,c454,c125,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p458 (v:Vars) (b:Base v):c458 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b457
 classical
 by_contra bad
 simp_all only [c458,c429,c426,c425,c442,c423,c19,c16,c15,c433,c18,c17,c10,c7,c6,c3,c1,c457,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p460 (v:Vars) (b:Base v):c460 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=b.b410
 have:=p435 v b
 have:=b.b18
 have:=b.b17
 have:=b.b15
 have:=b.b422
 have:=b.b419
 have:=p438 v b
 have:=p439 v b
 have:=b.b10
 have:=b.b3
 have:=b.b1
 have:=b.b415
 have:=b.b113
 have:=b.b108
 have:=b.b107
 have:=p456 v b
 have:=p445 v b
 have:=b.b54
 have:=b.b19
 have:=b.b16
 have:=p433 v b
 have:=p455 v b
 have:=b.b7
 have:=p458 v b
 have:=p446 v b
 have:=b.b443
 have:=b.b447
 have:=b.b411
 have:=b.b26
 have:=b.b459
 classical
 by_contra bad
 simp_all only [c460,c429,c426,c425,c442,c423,c418,c416,c410,c435,c18,c17,c15,c422,c419,c438,c439,c10,c3,c1,c415,c113,c108,c107,c456,c445,c54,c19,c16,c433,c455,c7,c458,c446,c443,c447,c411,c26,c459,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p463 (v:Vars) (b:Base v):c463 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b12
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b457
 classical
 by_contra bad
 simp_all only [c463,c429,c426,c425,c442,c423,c19,c16,c15,c433,c18,c17,c12,c10,c7,c6,c3,c1,c457,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p465 (v:Vars) (b:Base v):c465 v:=by
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b411
 have:=p449 v b
 have:=b.b429
 have:=b.b419
 have:=b.b114
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b12
 have:=b.b10
 have:=b.b3
 have:=b.b1
 have:=b.b464
 have:=p448 v b
 classical
 by_contra bad
 simp_all only [c465,c426,c425,c442,c423,c411,c449,c429,c419,c114,c19,c16,c15,c433,c18,c17,c12,c10,c3,c1,c464,c448,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p467 (v:Vars) (b:Base v):c467 v:=by
 have:=p448 v b
 have:=b.b429
 have:=b.b422
 have:=b.b419
 have:=b.b410
 have:=b.b114
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=p465 v b
 have:=p463 v b
 have:=b.b10
 have:=b.b1
 have:=b.b466
 classical
 by_contra bad
 simp_all only [c467,c448,c429,c422,c419,c410,c114,c19,c16,c15,c433,c18,c17,c465,c463,c10,c1,c466,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p470 (v:Vars) (b:Base v):c470 v:=by
 have:=p448 v b
 have:=b.b405
 have:=b.b115
 have:=b.b17
 have:=p463 v b
 have:=p450 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b415
 have:=b.b406
 have:=b.b414
 have:=b.b116
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b468
 have:=p467 v b
 have:=b.b127
 have:=b.b113
 have:=b.b422
 have:=b.b419
 have:=b.b416
 have:=p446 v b
 have:=b.b452
 have:=p444 v b
 classical
 by_contra bad
 simp_all only [c470,c448,c405,c115,c17,c463,c450,c429,c426,c425,c442,c423,c415,c406,c414,c116,c19,c16,c15,c433,c18,c10,c7,c6,c3,c1,c468,c467,c127,c113,c422,c419,c416,c446,c452,c444,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p472 (v:Vars) (b:Base v):c472 v:=by
 have:=b.b13
 have:=p471 v b
 classical
 by_contra bad
 simp_all only [c472,c13,c471,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p474 (v:Vars) (b:Base v):c474 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b15
 have:=b.b10
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=p473 v b
 classical
 by_contra bad
 simp_all only [c474,c429,c426,c425,c442,c423,c15,c10,c7,c3,c1,c473,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p476 (v:Vars) (b:Base v):c476 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b15
 have:=b.b10
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=p473 v b
 have:=b.b403
 have:=b.b475
 have:=p472 v b
 classical
 by_contra bad
 simp_all only [c476,c429,c426,c425,c442,c423,c15,c10,c7,c3,c1,c473,c403,c475,c472,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p478 (v:Vars) (b:Base v):c478 v:=by
 have:=b.b423
 have:=b.b415
 have:=b.b115
 have:=b.b17
 have:=b.b3
 have:=p477 v b
 have:=p463 v b
 classical
 by_contra bad
 simp_all only [c478,c423,c415,c115,c17,c3,c477,c463,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p482 (v:Vars) (b:Base v):c482 v:=by
 have:=b.b423
 have:=b.b418
 have:=b.b421
 have:=b.b415
 have:=p480 v b
 have:=b.b3
 have:=p479 v b
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b422
 have:=b.b416
 have:=b.b16
 have:=b.b15
 have:=b.b10
 have:=p481 v b
 have:=p478 v b
 classical
 by_contra bad
 simp_all only [c482,c423,c418,c421,c415,c480,c3,c479,c426,c425,c442,c422,c416,c16,c15,c10,c481,c478,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p487 (v:Vars) (b:Base v):c487 v:=by
 have:=b.b422
 have:=b.b418
 have:=b.b416
 have:=b.b410
 have:=b.b115
 have:=b.b17
 have:=b.b3
 have:=p486 v b
 classical
 by_contra bad
 simp_all only [c487,c422,c418,c416,c410,c115,c17,c3,c486,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p489 (v:Vars) (b:Base v):c489 v:=by
 have:=b.b423
 have:=b.b415
 have:=b.b115
 have:=b.b17
 have:=b.b9
 have:=b.b3
 have:=b.b422
 have:=b.b419
 have:=b.b416
 have:=p446 v b
 have:=p488 v b
 classical
 by_contra bad
 simp_all only [c489,c423,c415,c115,c17,c9,c3,c422,c419,c416,c446,c488,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p491 (v:Vars) (b:Base v):c491 v:=by
 have:=b.b423
 have:=b.b415
 have:=b.b115
 have:=b.b17
 have:=b.b12
 have:=b.b9
 have:=b.b3
 have:=b.b422
 have:=b.b419
 have:=b.b416
 have:=p446 v b
 have:=p488 v b
 have:=b.b410
 have:=p490 v b
 have:=p487 v b
 classical
 by_contra bad
 simp_all only [c491,c423,c415,c115,c17,c12,c9,c3,c422,c419,c416,c446,c488,c410,c490,c487,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p495 (v:Vars) (b:Base v):c495 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b415
 have:=b.b411
 have:=b.b25
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b3
 have:=b.b418
 have:=b.b421
 have:=p480 v b
 have:=p491 v b
 have:=b.b484
 have:=b.b115
 have:=b.b12
 have:=b.b9
 have:=p488 v b
 have:=b.b416
 have:=b.b113
 have:=b.b1
 have:=b.b492
 have:=b.b74
 classical
 by_contra bad
 simp_all only [c495,c429,c426,c425,c442,c423,c415,c411,c25,c19,c16,c15,c433,c18,c17,c10,c3,c418,c421,c480,c491,c484,c115,c12,c9,c488,c416,c113,c1,c492,c74,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p497 (v:Vars) (b:Base v):c497 v:=by
 have:=b.b88
 have:=b.b415
 have:=b.b7
 have:=b.b1
 have:=p496 v b
 have:=p472 v b
 have:=b.b53
 have:=p482 v b
 have:=p495 v b
 classical
 by_contra bad
 simp_all only [c497,c88,c415,c7,c1,c496,c472,c53,c482,c495,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p509 (v:Vars) (b:Base v):c509 v:=by
 have:=b.b429
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b15
 have:=b.b10
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=b.b508
 classical
 by_contra bad
 simp_all only [c509,c429,c412,c406,c507,c410,c15,c10,c7,c5,c4,c2,c1,c508,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p512 (v:Vars) (b:Base v):c512 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b1
 have:=b.b0
 have:=b.b511
 classical
 by_contra bad
 simp_all only [c512,c429,c426,c425,c442,c423,c412,c406,c507,c410,c17,c15,c10,c1,c0,c511,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p515 (v:Vars) (b:Base v):c515 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b468
 have:=p467 v b
 have:=b.b411
 have:=p465 v b
 have:=p510 v b
 have:=p509 v b
 have:=p430 v b
 have:=p435 v b
 have:=b.b461
 have:=b.b415
 have:=b.b503
 classical
 by_contra bad
 simp_all only [c515,c429,c426,c425,c442,c423,c418,c416,c19,c16,c15,c433,c18,c17,c10,c7,c6,c3,c1,c468,c467,c411,c465,c510,c509,c430,c435,c461,c415,c503,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p517 (v:Vars) (b:Base v):c517 v:=by
 have:=b.b429
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b468
 have:=b.b422
 have:=b.b118
 have:=b.b116
 have:=b.b125
 have:=b.b122
 have:=p515 v b
 have:=b.b419
 have:=b.b416
 have:=p463 v b
 have:=p446 v b
 classical
 by_contra bad
 simp_all only [c517,c429,c423,c19,c16,c15,c433,c18,c17,c10,c7,c6,c3,c1,c468,c422,c118,c116,c125,c122,c515,c419,c416,c463,c446,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p520 (v:Vars) (b:Base v):c520 v:=by
 have:=b.b88
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b403
 have:=b.b15
 have:=b.b10
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b412
 have:=b.b410
 have:=b.b406
 have:=b.b411
 have:=p449 v b
 have:=b.b414
 have:=b.b404
 have:=b.b0
 have:=p518 v b
 have:=b.b540
 have:=p472 v b
 have:=p474 v b
 have:=b.b405
 have:=b.b115
 have:=b.b17
 have:=b.b12
 have:=p450 v b
 have:=p448 v b
 have:=p517 v b
 have:=b.b19
 have:=b.b16
 have:=p433 v b
 have:=b.b18
 have:=b.b7
 have:=b.b468
 have:=b.b422
 have:=b.b419
 have:=b.b416
 have:=p446 v b
 have:=p497 v b
 classical
 by_contra bad
 simp_all only [c520,c88,c429,c426,c425,c442,c423,c403,c15,c10,c6,c3,c1,c412,c410,c406,c411,c449,c414,c404,c0,c518,c540,c472,c474,c405,c115,c17,c12,c450,c448,c517,c19,c16,c433,c18,c7,c468,c422,c419,c416,c446,c497,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p522 (v:Vars) (b:Base v):c522 v:=by
 have:=b.b47
 have:=p521 v b
 classical
 by_contra bad
 simp_all only [c522,c47,c521,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p526 (v:Vars) (b:Base v):c526 v:=by
 have:=b.b88
 have:=b.b412
 have:=b.b410
 have:=b.b406
 have:=b.b414
 have:=b.b404
 have:=b.b1
 have:=b.b0
 have:=p518 v b
 have:=p476 v b
 have:=p517 v b
 have:=p448 v b
 have:=b.b415
 have:=b.b7
 have:=b.b429
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b6
 have:=b.b3
 have:=b.b468
 have:=b.b422
 have:=b.b419
 have:=b.b416
 have:=p463 v b
 have:=p446 v b
 have:=p496 v b
 have:=p472 v b
 have:=b.b53
 have:=p482 v b
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b418
 have:=b.b25
 have:=p520 v b
 have:=b.b525
 have:=b.b74
 have:=b.b26
 have:=b.b523
 have:=p489 v b
 classical
 by_contra bad
 simp_all only [c526,c88,c412,c410,c406,c414,c404,c1,c0,c518,c476,c517,c448,c415,c7,c429,c423,c19,c16,c15,c433,c18,c17,c10,c6,c3,c468,c422,c419,c416,c463,c446,c496,c472,c53,c482,c426,c425,c442,c418,c25,c520,c525,c74,c26,c523,c489,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p528 (v:Vars) (b:Base v):c528 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=p526 v b
 have:=b.b411
 have:=b.b88
 have:=p520 v b
 have:=p510 v b
 have:=p509 v b
 have:=p430 v b
 have:=p435 v b
 have:=b.b18
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b1
 have:=b.b461
 have:=b.b415
 have:=b.b19
 have:=b.b16
 have:=p433 v b
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b468
 have:=b.b422
 have:=b.b419
 have:=p463 v b
 have:=p446 v b
 have:=b.b503
 classical
 by_contra bad
 simp_all only [c528,c429,c426,c425,c442,c423,c418,c416,c526,c411,c88,c520,c510,c509,c430,c435,c18,c17,c15,c10,c1,c461,c415,c19,c16,c433,c7,c6,c3,c468,c422,c419,c463,c446,c503,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p531 (v:Vars) (b:Base v):c531 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=b.b88
 have:=p431 v b
 have:=b.b26
 have:=b.b17
 have:=b.b6
 have:=p529 v b
 have:=b.b54
 have:=p530 v b
 have:=p522 v b
 have:=p470 v b
 have:=b.b411
 have:=p435 v b
 have:=b.b18
 have:=b.b15
 have:=b.b2
 have:=b.b1
 have:=p533 v b
 have:=p449 v b
 have:=b.b10
 have:=b.b459
 have:=b.b415
 have:=b.b19
 have:=b.b16
 have:=p433 v b
 have:=b.b7
 have:=b.b3
 have:=b.b468
 have:=b.b422
 have:=b.b419
 have:=p463 v b
 have:=p446 v b
 have:=b.b503
 classical
 by_contra bad
 simp_all only [c531,c429,c426,c425,c442,c423,c418,c416,c88,c431,c26,c17,c6,c529,c54,c530,c522,c470,c411,c435,c18,c15,c2,c1,c533,c449,c10,c459,c415,c19,c16,c433,c7,c3,c468,c422,c419,c463,c446,c503,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p534 (v:Vars) (b:Base v):c534 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b418
 have:=b.b416
 have:=b.b13
 have:=p531 v b
 have:=p471 v b
 have:=b.b54
 have:=p528 v b
 have:=p431 v b
 have:=b.b2
 have:=b.b1
 have:=p533 v b
 have:=p597 v b
 have:=p430 v b
 have:=p522 v b
 have:=p470 v b
 have:=b.b411
 have:=b.b26
 have:=p435 v b
 have:=b.b18
 have:=b.b17
 have:=b.b15
 have:=p449 v b
 have:=b.b10
 have:=b.b459
 have:=b.b415
 have:=b.b19
 have:=b.b16
 have:=p433 v b
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b468
 have:=b.b422
 have:=b.b419
 have:=p463 v b
 have:=p446 v b
 have:=b.b503
 classical
 by_contra bad
 simp_all only [c534,c429,c426,c425,c442,c423,c418,c416,c13,c531,c471,c54,c528,c431,c2,c1,c533,c597,c430,c522,c470,c411,c26,c435,c18,c17,c15,c449,c10,c459,c415,c19,c16,c433,c7,c6,c3,c468,c422,c419,c463,c446,c503,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p536 (v:Vars) (b:Base v):c536 v:=by
 have:=p510 v b
 have:=p437 v b
 have:=b.b422
 have:=b.b410
 have:=p535 v b
 have:=b.b415
 have:=b.b7
 have:=b.b1
 have:=b.b419
 have:=b.b416
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b6
 have:=b.b3
 have:=b.b457
 have:=p446 v b
 have:=p496 v b
 have:=p448 v b
 classical
 by_contra bad
 simp_all only [c536,c510,c437,c422,c410,c535,c415,c7,c1,c419,c416,c429,c426,c425,c442,c423,c19,c16,c15,c433,c18,c17,c10,c6,c3,c457,c446,c496,c448,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p542 (v:Vars) (b:Base v):c542 v:=by
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b403
 have:=b.b15
 have:=b.b10
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b404
 have:=p538 v b
 have:=b.b540
 have:=p536 v b
 have:=b.b411
 have:=p435 v b
 have:=b.b18
 have:=b.b17
 have:=p537 v b
 classical
 by_contra bad
 simp_all only [c542,c429,c426,c425,c442,c423,c403,c15,c10,c6,c3,c1,c412,c406,c507,c410,c404,c538,c540,c536,c411,c435,c18,c17,c537,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p543 (v:Vars) (b:Base v):c543 v:=by
 have:=b.b429
 have:=b.b423
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=p542 v b
 have:=b.b13
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b468
 have:=b.b2
 have:=p533 v b
 have:=p460 v b
 have:=p534 v b
 classical
 by_contra bad
 simp_all only [c543,c429,c423,c19,c16,c15,c433,c18,c17,c542,c13,c10,c7,c6,c3,c1,c468,c2,c533,c460,c534,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p548 (v:Vars) (b:Base v):c548 v:=by
 have:=b.b10
 have:=b.b0
 have:=p544 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b26
 have:=b.b17
 have:=b.b15
 have:=p463 v b
 have:=b.b9
 have:=b.b7
 have:=b.b546
 have:=b.b547
 have:=b.b13
 classical
 by_contra bad
 simp_all only [c548,c10,c0,c544,c429,c426,c425,c442,c423,c412,c406,c507,c410,c26,c17,c15,c463,c9,c7,c546,c547,c13,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p550 (v:Vars) (b:Base v):c550 v:=by
 have:=b.b429
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b15
 have:=b.b1
 have:=b.b0
 have:=b.b549
 classical
 by_contra bad
 simp_all only [c550,c429,c412,c406,c507,c410,c15,c1,c0,c549,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p552 (v:Vars) (b:Base v):c552 v:=by
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b404
 have:=b.b25
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b17
 have:=b.b0
 have:=b.b3
 have:=b.b1
 have:=p538 v b
 have:=p551 v b
 have:=p463 v b
 classical
 by_contra bad
 simp_all only [c552,c426,c425,c442,c423,c412,c406,c507,c410,c404,c25,c19,c16,c15,c433,c17,c0,c3,c1,c538,c551,c463,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p558 (v:Vars) (b:Base v):c558 v:=by
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b404
 have:=b.b3
 have:=b.b1
 have:=p538 v b
 have:=p548 v b
 have:=p431 v b
 have:=b.b10
 have:=b.b0
 have:=p544 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b25
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b17
 have:=b.b557
 have:=p550 v b
 have:=p552 v b
 have:=b.b14
 have:=b.b9
 have:=b.b7
 have:=b.b584
 have:=p430 v b
 have:=b.b87
 classical
 by_contra bad
 simp_all only [c558,c412,c406,c507,c410,c404,c3,c1,c538,c548,c431,c10,c0,c544,c429,c426,c425,c442,c423,c25,c19,c16,c15,c433,c17,c557,c550,c552,c14,c9,c7,c584,c430,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p560 (v:Vars) (b:Base v):c560 v:=by
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=p559 v b
 classical
 by_contra bad
 simp_all only [c560,c412,c406,c507,c19,c16,c15,c433,c559,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p581 (v:Vars) (b:Base v):c581 v:=by
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b404
 have:=b.b3
 have:=b.b1
 have:=p538 v b
 have:=p548 v b
 have:=p431 v b
 have:=b.b87
 have:=p558 v b
 have:=b.b74
 have:=b.b0
 have:=p518 v b
 have:=b.b414
 have:=p483 v b
 have:=b.b59
 have:=p512 v b
 have:=b.b22
 have:=p463 v b
 have:=p580 v b
 have:=p560 v b
 have:=b.b10
 have:=p544 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b15
 have:=b.b9
 have:=b.b7
 have:=b.b584
 have:=p430 v b
 have:=b.b14
 classical
 by_contra bad
 simp_all only [c581,c412,c406,c507,c410,c404,c3,c1,c538,c548,c431,c87,c558,c74,c0,c518,c414,c483,c59,c512,c22,c463,c580,c560,c10,c544,c429,c426,c425,c442,c423,c15,c9,c7,c584,c430,c14,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p583 (v:Vars) (b:Base v):c583 v:=by
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b404
 have:=b.b3
 have:=b.b1
 have:=p538 v b
 have:=p548 v b
 have:=p431 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=b.b15
 have:=p581 v b
 have:=b.b13
 have:=b.b10
 have:=b.b7
 have:=p473 v b
 have:=p472 v b
 have:=b.b87
 classical
 by_contra bad
 simp_all only [c583,c412,c406,c507,c410,c404,c3,c1,c538,c548,c431,c429,c426,c425,c442,c423,c15,c581,c13,c10,c7,c473,c472,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p585 (v:Vars) (b:Base v):c585 v:=by
 have:=b.b10
 have:=b.b0
 have:=p544 v b
 have:=b.b429
 have:=b.b426
 have:=b.b425
 have:=p442 v b
 have:=b.b423
 have:=p543 v b
 have:=p548 v b
 have:=b.b108
 have:=b.b403
 have:=p431 v b
 have:=b.b87
 have:=b.b15
 have:=p583 v b
 have:=p476 v b
 have:=b.b13
 have:=b.b7
 have:=b.b1
 have:=b.b475
 have:=p502 v b
 have:=b.b9
 have:=b.b584
 classical
 by_contra bad
 simp_all only [c585,c10,c0,c544,c429,c426,c425,c442,c423,c543,c548,c108,c403,c431,c87,c15,c583,c476,c13,c7,c1,c475,c502,c9,c584,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p587 (v:Vars) (b:Base v):c587 v:=by
 have:=p585 v b
 have:=b.b11
 have:=b.b429
 have:=b.b423
 have:=b.b411
 have:=b.b26
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=p435 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b3
 have:=b.b422
 have:=b.b419
 have:=b.b418
 have:=p438 v b
 have:=b.b416
 have:=p439 v b
 have:=b.b586
 have:=p437 v b
 classical
 by_contra bad
 simp_all only [c587,c585,c11,c429,c423,c411,c26,c19,c16,c15,c433,c435,c18,c17,c10,c3,c422,c419,c418,c438,c416,c439,c586,c437,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p616 (v:Vars) (b:Base v):c616 v:=by
 have:=b.b419
 have:=b.b418
 have:=p438 v b
 have:=b.b416
 have:=p585 v b
 have:=b.b11
 have:=b.b422
 have:=p439 v b
 have:=p437 v b
 have:=b.b411
 have:=p587 v b
 have:=b.b108
 have:=b.b429
 have:=b.b423
 have:=b.b412
 have:=b.b406
 have:=p507 v b
 have:=b.b410
 have:=b.b25
 have:=b.b19
 have:=b.b16
 have:=b.b15
 have:=p433 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b607
 have:=b.b74
 have:=p431 v b
 have:=b.b87
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b508
 have:=p430 v b
 have:=p615 v b
 simp_all only [c616,c419,c418,c438,c416,c585,c11,c422,c439,c437,c411,c587,c108,c429,c423,c412,c406,c507,c410,c25,c19,c16,c15,c433,c18,c17,c10,c5,c4,c3,c607,c74,c431,c87,c7,c2,c1,c508,c430,c615,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zhR zhk zhV zp__8 zhe zho zes zsiteM zfo zg0 zhrd zpd zctr zhAc zbool_eat zbool_ebt zhBc zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-2)*zhR)+zhk)>=(-3)))
  (h2:(zhk>=(-1)))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=(-7)))
  (h4:(((2*zhV)+zp__8)>=(-4)))
  (h5:(((2*zhk)+((-2)*zp__8))>=(-4)))
  (h6:(zhe>=0))
  (h7:(zho>=0))
  (h9:(zp__7>=0))
  (h10:(zp__7<=1))
  (h11:(((((-2)*zho)+(2*zhV)+((-4)*zhR))>=0)\/((((-2)*zhe)+((-4)*zhpr)+(4*zhR)+(2*zhV))>=0)))
  (h12:((((2*zhe)+(4*zhpr)+((-4)*zhR)+((-2)*zhV))>=0)\/(((2*zhe)+((-2)*zho)+(4*zhpr)+((-8)*zhR))>=0)))
  (h13:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+(2*zhk)+(2*zhV)+((-8)*zhR))>=0)))
  (h14:(((((-2)*zhe)+(4*zhk)+((-2)*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(6*zhk)+((-8)*zhR))>=0)))
  (h15:(zes>=0))
  (h16:(zes<=((-1)+zsiteM)))
  (h17:(zsiteM<=1))
  (h18:(zfo>=((2*zhA)+zp__7+((-1)*zsiteM))))
  (h19:(zfo<=(1+(4*zho))))
  (h20:((zfo=(4*zhe))\/((zsiteM+(4*zho))<=(4*zhe))))
  (h21:(((4*zhe)<=(zsiteM+(4*zho)))\/(zfo=(zsiteM+(4*zho)))))
  (h23:(zg0>=0))
  (h24:(zhrd>=0))
  (h26:(((zpd=((2*zhe)+zctr))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((zpd=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(((2*zhe)+zctr)<=zpd)/\(((2*zhe)+zctr)<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))))
  (h27:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))/\((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))<=(4*zhrd))/\((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))<=(zg0+(4*zhe))))))
  (h28:((((2*zpd)=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/(((2*zpd)=((2*zhk)+(2*zsiteM)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))/\(((2*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zhe)+(2*zhrd))<=((2*zhk)+(2*zsiteM))))))
  (h29:(((4*zhrd)+zctr)>=0))
  (h30:(zhAc>=0))
  (h31:(((zbool_eat<=0)/\((2*zhAc)>=((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))/\((¬(((zp__7+zctr)%2)=1))\/((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))\/((¬(zbool_eat<=0))/\(((zp__7+zctr)%2)=0))))
  (h34:(((2*(((2*zho)+(2*zhgd))/2))>=((2*zhA)+zp__7+(2*zhR)+((-1)*zhk)+((-1)*((zp__7+zhk)%2))))/\((¬(((zp__7+zhk)%2)=1))\/((2*(((2*zho)+(2*zhgd))/2))=((-1)+(2*zhA)+zp__7+(2*zhR)+((-1)*zhk))))))
  (h35:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h36:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk)))))
  : 0<=(831810937+(6929832*zhA)+(259100646*zho)+(262855212*zhV)+(330655408*zhpr)+((-515304830)*zhR)+(128102095*zhk)+(259100646*zhgd)+(4040*zes)):=by
  by_contra! bad
  let zd0:ℤ:=((zfo+zsiteM+zp__7+zg0)/2)
  let zd1:ℤ:=((zp__7+zctr)/2)
  let zd2:ℤ:=(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2)
  let zd3:ℤ:=((zp__7+zhk)/2)
  let zd4:ℤ:=(((2*zho)+(2*zhgd))/2)
  let zd5:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd6:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd7:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd8:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zhR,zhk,zhV,zp__8,zhe,zho,zes,zsiteM,zfo,zg0,zhrd,zd0,zpd,zctr,zhAc,zbool_eat,zd1,zbool_ebt,zhBc,zhgd,zd2,zd3,zd4,zd5,zd6,zd7,zd8⟩
  apply p616 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a4
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a5
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a6
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a7
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a8
    dsimp only [v]
    clear * - h7
    omega
  · unfold c9 a10
    dsimp only [v]
    clear * - h9
    omega
  · unfold c10 a11
    dsimp only [v]
    clear * - h10
    omega
  · unfold c11 a12 a13
    dsimp only [v]
    clear * - h11
    omega
  · unfold c12 a14 a15
    dsimp only [v]
    clear * - h12
    omega
  · unfold c13 a16 a17
    dsimp only [v]
    clear * - h13
    omega
  · unfold c14 a18 a19
    dsimp only [v]
    clear * - h14
    omega
  · unfold c15 a20
    dsimp only [v]
    clear * - h15
    omega
  · unfold c16 a21
    dsimp only [v]
    clear * - h16
    omega
  · unfold c17 a22
    dsimp only [v]
    clear * - h17
    omega
  · unfold c18 a23
    dsimp only [v]
    clear * - h18
    omega
  · unfold c19 a24
    dsimp only [v]
    clear * - h19
    omega
  · unfold c21 a26 a27
    dsimp only [v]
    clear * - h20
    omega
  · unfold c22 a28 a29
    dsimp only [v]
    clear * - h21
    omega
  · unfold c25 a31
    dsimp only [v]
    clear * - h23
    omega
  · unfold c26 a32
    dsimp only [v]
    clear * - h24
    omega
  · unfold c47 a41 a44
    dsimp only [v]
    clear * - h26
    omega
  · unfold c53 a41 a43
    dsimp only [v]
    clear * - h26
    omega
  · unfold c54 a42 a43
    dsimp only [v]
    clear * - h26
    omega
  · unfold c59 a45 a46 a47
    dsimp only [v]
    clear * - h27
    omega
  · unfold c74 a47 a50
    dsimp only [v]
    clear * - h27
    omega
  · unfold c87 a51 a52 a54
    dsimp only [v]
    clear * - h28
    omega
  · unfold c88 a51 a52
    dsimp only [v]
    clear * - h28
    omega
  · unfold c107 a53 a55
    dsimp only [v]
    clear * - h28
    omega
  · unfold c108 a54 a55
    dsimp only [v]
    clear * - h28
    omega
  · unfold c113 a57
    dsimp only [v]
    clear * - h29
    omega
  · unfold c114 a58
    dsimp only [v]
    clear * - h30
    omega
  · unfold c115 a59
    dsimp only [v]
    clear * -
    omega
  · unfold c116 a60
    dsimp only [v]
    clear * -
    omega
  · unfold c118 a61 a62
    dsimp only [v]
    clear * - h31
    omega
  · unfold c122 a60 a61 a62 a64
    dsimp only [v]
    clear * - h31
    omega
  · unfold c125 a60 a61 a62 a65
    dsimp only [v]
    clear * - h31
    omega
  · unfold c127 a60 a62 a65
    dsimp only [v]
    clear * - h31
    omega
  · unfold c403 a73
    dsimp only [v]
    clear * -
    omega
  · unfold c404 a74
    dsimp only [v]
    clear * -
    omega
  · unfold c405 a75
    dsimp only [v]
    clear * -
    omega
  · unfold c406 a76
    dsimp only [v]
    clear * -
    omega
  · unfold c410 a81
    dsimp only [v]
    clear * -
    omega
  · unfold c411 a82
    dsimp only [v]
    clear * -
    omega
  · unfold c412 a83
    dsimp only [v]
    clear * - h34
    omega
  · unfold c414 a76 a78 a85
    dsimp only [v]
    clear * - h34
    omega
  · unfold c415 a86
    dsimp only [v]
    clear * -
    omega
  · unfold c416 a87
    dsimp only [v]
    clear * -
    omega
  · unfold c418 a89
    dsimp only [v]
    clear * -
    omega
  · unfold c419 a90
    dsimp only [v]
    clear * - h35
    omega
  · unfold c421 a89 a91 a93
    dsimp only [v]
    clear * - h35
    omega
  · unfold c422 a94
    dsimp only [v]
    clear * -
    omega
  · unfold c423 a95
    dsimp only [v]
    clear * -
    omega
  · unfold c425 a97
    dsimp only [v]
    clear * -
    omega
  · unfold c426 a98
    dsimp only [v]
    clear * - h36
    omega
  · unfold c429 a102
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux436 v
  ·exact aux443 v
  ·exact aux447 v
  ·exact aux452 v
  ·exact aux454 v
  ·exact aux457 v
  ·exact aux459 v
  ·exact aux461 v
  ·exact aux464 v
  ·exact aux466 v
  ·exact aux468 v
  ·exact aux475 v
  ·exact aux484 v
  ·exact aux492 v
  ·exact aux503 v
  ·exact aux508 v
  ·exact aux511 v
  ·exact aux523 v
  ·exact aux525 v
  ·exact aux540 v
  ·exact aux546 v
  ·exact aux547 v
  ·exact aux549 v
  ·exact aux557 v
  ·exact aux584 v
  ·exact aux586 v
  ·exact aux607 v
end SquareAPCompactx2c02
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2c03
open scoped Classical
structure Vars where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
 e : ℤ
 f : ℤ
 g : ℤ
 h : ℤ
 i : ℤ
 j : ℤ
 k : ℤ
 l : ℤ
 m : ℤ
 n : ℤ
 o : ℤ
 p : ℤ
 q : ℤ
 r : ℤ
 s : ℤ
 t : ℤ
 u : ℤ
 v : ℤ
 w : ℤ
 x : ℤ
 y : ℤ
 z : ℤ
 A : ℤ
 B : ℤ
 C : ℤ
 D : ℤ
 E : ℤ
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a3:=0<=(-4)+v.c+2*v.d+(-2)*v.e
abbrev a4:=0<=(-8)+2*v.a+v.b+4*v.f
abbrev a9:=0<=1+(-1)*v.b
abbrev a10:=0<=(-2)*v.e+v.f+(-1)*v.i
abbrev a11:=0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h
abbrev a13:=0<=2*v.d+(-4)*v.e+v.h+(-1)*v.i
abbrev a14:=0<=(-2)*v.c+v.f+v.h
abbrev a15:=0<=(-2)*v.a+(-1)*v.b+v.c+(-4)*v.e+v.f+v.h
abbrev a16:=0<=v.j
abbrev a17:=0<=(-1)+(-1)*v.j+v.k
abbrev a18:=0<=1+(-1)*v.k
abbrev a19:=0<=1+4*v.i+(-1)*v.l
abbrev a20:=0<=(-1)*v.k
abbrev a21:=0<=(-2)+(-2)*v.a+(-1)*v.b+v.l
abbrev a23:=0<=4*v.h+(-4)*v.i+(-1)*v.k
abbrev a24:=0<=4*v.h+(-1)*v.l
abbrev a28:=0<=v.m
abbrev a38:=0<=(-2)*v.a+(-1)*v.b+2*v.c+(-4)*v.e+2*v.h+(-1)*v.k+v.q
abbrev a39:=0<=2*v.a+v.b+(-2)*v.c+4*v.e+(-2)*v.h+v.k+(-1)*v.q
abbrev a40:=0<=2*v.a+v.b+(-2)*v.c+4*v.e+v.k+(-1)*v.p
abbrev a42:=0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.l+4*v.n+(-2)*v.p
abbrev a43:=0<=2*v.a+v.b+(-4)*v.h+(-1)*v.m+4*v.n
abbrev a48:=0<=(-1)*v.h+(-1)*v.n+v.p
abbrev a49:=0<=(-1)*v.c+(-1)*v.k+v.p
abbrev a60:=0<=v.t
abbrev a61:=0<=v.b+v.q+(-2)*v.v
abbrev a62:=0<=1+(-1)*v.b+(-1)*v.q+2*v.v
abbrev a63:=0<=(-1)*v.u
abbrev a64:=0<=(-1)*v.b+(-1)*v.q+2*v.v
abbrev a67:=0<=(-1)+2*v.a+v.b+v.q+(-2)*v.t
abbrev a75:=0<=v.c+v.d+(-2)*v.e+v.i+v.y+(-1)*v.z
abbrev a78:=0<=1+(-1)*v.b+(-1)*v.c+2*v.A
abbrev a79:=0<=(-1)*v.a+(-1)*v.d+v.e+v.z+(-1)*v.A
abbrev a83:=0<=v.h+(-1)*v.i+(-1)*v.B
abbrev a84:=0<=(-1)*v.h+v.i+v.B
abbrev a86:=0<=1+(-1)*v.B+2*v.C
abbrev a87:=0<=v.y+(-1)*v.C
abbrev a92:=0<=v.c+(-1)*v.f+v.i+v.D
abbrev a94:=0<=1+(-1)*v.c+(-1)*v.D+2*v.E
abbrev a95:=0<=v.d+(-1)*v.e+v.y+(-1)*v.E
abbrev a99:=0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y
abbrev a100:=0<=(-1)+v.i
abbrev a101:=0<=(-1)+v.h
abbrev c0:=a1 v\/False
abbrev c1:=a3 v\/False
abbrev c2:=a4 v\/False
abbrev c4:=a9 v\/False
abbrev c5:=a10 v\/a11 v\/False
abbrev c7:=a14 v\/a15 v\/False
abbrev c8:=a16 v\/False
abbrev c9:=a17 v\/False
abbrev c10:=a18 v\/False
abbrev c11:=a19 v\/False
abbrev c12:=¬a18 v\/a20 v\/a21 v\/False
abbrev c14:=a23 v\/a24 v\/False
abbrev c16:=a28 v\/False
abbrev c17:=a38 v\/a40 v\/False
abbrev c18:=a39 v\/a40 v\/False
abbrev c19:=a42 v\/a43 v\/False
abbrev c20:=a48 v\/a49 v\/False
abbrev c21:=a60 v\/False
abbrev c22:=a61 v\/False
abbrev c23:=a62 v\/False
abbrev c24:=a63 v\/a64 v\/False
abbrev c25:=¬a63 v\/¬a62 v\/a64 v\/a67 v\/False
abbrev c26:=a75 v\/False
abbrev c27:=a78 v\/False
abbrev c28:=a79 v\/False
abbrev c29:=a83 v\/False
abbrev c30:=a84 v\/False
abbrev c31:=a86 v\/False
abbrev c32:=a87 v\/False
abbrev c33:=a92 v\/False
abbrev c34:=a94 v\/False
abbrev c35:=a95 v\/False
abbrev c36:=a99 v\/False
abbrev c44:=¬a101 v\/¬a99 v\/¬a87 v\/¬a86 v\/¬a84 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a10 v\/¬a9 v\/¬a4 v\/¬a3 v\/¬a1 v\/a11 v\/False
abbrev c46:=¬a101 v\/¬a99 v\/¬a87 v\/¬a86 v\/¬a84 v\/¬a79 v\/¬a78 v\/¬a75 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a14 v\/¬a11 v\/¬a9 v\/¬a3 v\/¬a1 v\/False
abbrev c53:=¬a99 v\/¬a95 v\/¬a94 v\/¬a92 v\/¬a48 v\/¬a42 v\/¬a40 v\/¬a24 v\/¬a21 v\/¬a19 v\/¬a18 v\/¬a16 v\/¬a15 v\/¬a11 v\/¬a9 v\/¬a3 v\/a14 v\/False
abbrev c56:=¬a101 v\/¬a99 v\/¬a87 v\/¬a86 v\/¬a84 v\/¬a48 v\/¬a43 v\/¬a40 v\/¬a28 v\/¬a21 v\/¬a19 v\/¬a18 v\/¬a16 v\/¬a15 v\/¬a11 v\/¬a9 v\/¬a3 v\/¬a1 v\/False
abbrev c58:=¬a99 v\/¬a87 v\/¬a86 v\/¬a84 v\/¬a67 v\/¬a60 v\/¬a39 v\/¬a24 v\/¬a21 v\/¬a19 v\/¬a18 v\/¬a16 v\/¬a15 v\/¬a11 v\/¬a9 v\/¬a3 v\/a13 v\/False
abbrev c61:=¬a84 v\/¬a83 v\/¬a64 v\/¬a61 v\/¬a39 v\/¬a38 v\/¬a18 v\/a20 v\/False
abbrev c63:=¬a100 v\/¬a99 v\/¬a87 v\/¬a86 v\/¬a84 v\/¬a24 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a9 v\/¬a4 v\/¬a3 v\/False
abbrev c37:=¬a20 v\/¬a17 v\/¬a16 v\/False
abbrev c38:=¬a23 v\/¬a19 v\/a20 v\/a24 v\/False
abbrev c40:=¬a21 v\/¬a19 v\/¬a1 v\/a100 v\/False
abbrev c42:=¬a24 v\/¬a21 v\/¬a1 v\/a101 v\/False
abbrev c55:=¬a49 v\/¬a40 v\/¬a15 v\/a14 v\/False
abbrev c39:=a24 v\/False
abbrev c41:=a100 v\/False
abbrev c43:=a101 v\/False
abbrev c45:=a11 v\/False
abbrev c48:=¬a14 v\/False
abbrev c57:=¬a40 v\/a14 v\/False
abbrev c62:=¬a64 v\/False
private abbrev c64 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b4:c4 v
 b5:c5 v
 b7:c7 v
 b8:c8 v
 b9:c9 v
 b10:c10 v
 b11:c11 v
 b12:c12 v
 b14:c14 v
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b20:c20 v
 b21:c21 v
 b22:c22 v
 b23:c23 v
 b24:c24 v
 b25:c25 v
 b26:c26 v
 b27:c27 v
 b28:c28 v
 b29:c29 v
 b30:c30 v
 b31:c31 v
 b32:c32 v
 b33:c33 v
 b34:c34 v
 b35:c35 v
 b36:c36 v
 b44:c44 v
 b46:c46 v
 b53:c53 v
 b56:c56 v
 b58:c58 v
 b61:c61 v
 b63:c63 v
private theorem aux44 (v:Vars):c44 v:=by
 classical
 by_contra bad
 simp only [c44,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-1)+v.h:=by unfold a101 at h0;omega
 have r1:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h1;omega
 have r2:0<=v.y+(-1)*v.C:=by unfold a87 at h2;omega
 have r3:0<=1+(-1)*v.B+2*v.C:=by unfold a86 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h4;omega
 have r5:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h5;omega
 have r6:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h6;omega
 have r7:0<=v.j:=by unfold a16 at h7;omega
 have r8:0<=(-2)*v.e+v.f+(-1)*v.i:=by unfold a10 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a9 at h9;omega
 have r10:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+2*v.d+(-2)*v.e+(-1)*v.f+v.h:=by unfold a11 at h13;omega
 have impossible:(0:ℤ)<=(-32068447):=by linear_combination 184649428*r0+2*r1+518201292*r2+259100646*r3+259100646*r4+110937517*r5+110937517*r6+8080*r7+184649422*r8+6929832*r9+103878055*r10+256204190*r11+13989294*r12+74451218*r13
 omega
private theorem aux46 (v:Vars):c46 v:=by
 classical
 by_contra bad
 simp only [c46,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+v.h:=by unfold a101 at h0;omega
 have r1:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h1;omega
 have r2:0<=v.y+(-1)*v.C:=by unfold a87 at h2;omega
 have r3:0<=1+(-1)*v.B+2*v.C:=by unfold a86 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h4;omega
 have r5:0<=(-1)*v.a+(-1)*v.d+v.e+v.z+(-1)*v.A:=by unfold a79 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.c+2*v.A:=by unfold a78 at h6;omega
 have r7:0<=v.c+v.d+(-2)*v.e+v.i+v.y+(-1)*v.z:=by unfold a75 at h7;omega
 have r8:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h8;omega
 have r9:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h9;omega
 have r10:0<=v.j:=by unfold a16 at h10;omega
 have r11:0<=(-2)*v.c+v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h:=by unfold a11 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a9 at h13;omega
 have r14:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have impossible:(0:ℤ)<=(-140402369):=by linear_combination 38477136*r0+r1+74451224*r2+37225612*r3+37225612*r4+184649422*r5+92324711*r6+184649422*r7+9306403*r8+9306403*r9+4040*r10+130801844*r11+132053368*r12+3464916*r13+297381072*r14+105096030*r15
 omega
private theorem aux53 (v:Vars):c53 v:=by
 classical
 by_contra bad
 simp only [c53,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h0;omega
 have r1:0<=v.d+(-1)*v.e+v.y+(-1)*v.E:=by unfold a95 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.D+2*v.E:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-1)*v.f+v.i+v.D:=by unfold a92 at h3;omega
 have r4:0<=(-1)*v.h+(-1)*v.n+v.p:=by unfold a48 at h4;omega
 have r5:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.l+4*v.n+(-2)*v.p:=by unfold a42 at h5;omega
 have r6:0<=2*v.a+v.b+(-2)*v.c+4*v.e+v.k+(-1)*v.p:=by unfold a40 at h6;omega
 have r7:0<=4*v.h+(-1)*v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h8;omega
 have r9:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a18 at h10;omega
 have r11:0<=v.j:=by unfold a16 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.c+(-4)*v.e+v.f+v.h:=by unfold a15 at h12;omega
 have r13:0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h:=by unfold a11 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a9 at h14;omega
 have r15:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h15;omega
 have r16:0<=(-1)+2*v.c+(-1)*v.f+(-1)*v.h:=by unfold a14 at h16;omega
 have impossible:(0:ℤ)<=(-1338031596):=by linear_combination 4*r0+1036402584*r1+518201292*r2+518201292*r3+5137036228*r4+1284259057*r5+2568518114*r6+956199648*r7+2370009028*r8+129550323*r9+1284259057*r10+16160*r11+2753167536*r12+128692252*r13+13859664*r14+271801776*r15+1312237648*r16
 omega
private theorem aux56 (v:Vars):c56 v:=by
 classical
 by_contra bad
 simp only [c56,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+v.h:=by unfold a101 at h0;omega
 have r1:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h1;omega
 have r2:0<=v.y+(-1)*v.C:=by unfold a87 at h2;omega
 have r3:0<=1+(-1)*v.B+2*v.C:=by unfold a86 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h4;omega
 have r5:0<=(-1)*v.h+(-1)*v.n+v.p:=by unfold a48 at h5;omega
 have r6:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.m+4*v.n:=by unfold a43 at h6;omega
 have r7:0<=2*v.a+v.b+(-2)*v.c+4*v.e+v.k+(-1)*v.p:=by unfold a40 at h7;omega
 have r8:0<=v.m:=by unfold a28 at h8;omega
 have r9:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h9;omega
 have r10:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a18 at h11;omega
 have r12:0<=v.j:=by unfold a16 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+v.c+(-4)*v.e+v.f+v.h:=by unfold a15 at h13;omega
 have r14:0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h:=by unfold a11 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a9 at h15;omega
 have r16:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h16;omega
 have r17:0<=2*v.a+v.b:=by unfold a1 at h17;omega
 have impossible:(0:ℤ)<=(-107545090):=by linear_combination 2400646592*r0+8*r1+2072805168*r2+1036402584*r3+1036402584*r4+1200323284*r5+300080821*r6+1200323284*r7+300080821*r8+259100646*r9+259100646*r10+1200323284*r11+32320*r12+1569622128*r13+533219568*r14+27719328*r15+1855841200*r16+356037997*r17
 omega
private theorem aux58 (v:Vars):c58 v:=by
 classical
 by_contra bad
 simp only [c58,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h0;omega
 have r1:0<=v.y+(-1)*v.C:=by unfold a87 at h1;omega
 have r2:0<=1+(-1)*v.B+2*v.C:=by unfold a86 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h3;omega
 have r4:0<=(-1)+2*v.a+v.b+v.q+(-2)*v.t:=by unfold a67 at h4;omega
 have r5:0<=v.t:=by unfold a60 at h5;omega
 have r6:0<=2*v.a+v.b+(-2)*v.c+4*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a39 at h6;omega
 have r7:0<=4*v.h+(-1)*v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h8;omega
 have r9:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a18 at h10;omega
 have r11:0<=v.j:=by unfold a16 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.c+(-4)*v.e+v.f+v.h:=by unfold a15 at h12;omega
 have r13:0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h:=by unfold a11 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a9 at h14;omega
 have r15:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h15;omega
 have r16:0<=(-1)+(-2)*v.d+4*v.e+(-1)*v.h+v.i:=by unfold a13 at h16;omega
 have impossible:(0:ℤ)<=(-34427078):=by linear_combination r0+259100646*r1+129550323*r2+129550323*r3+164029706*r4+328059412*r5+164029706*r6+75020206*r7+100413139*r8+25392933*r9+164029706*r10+4040*r11+224181357*r12+38673855*r13+3464916*r14+231980150*r15+27978591*r16
 omega
private theorem aux61 (v:Vars):c61 v:=by
 classical
 by_contra bad
 simp only [c61,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h0;omega
 have r1:0<=v.h+(-1)*v.i+(-1)*v.B:=by unfold a83 at h1;omega
 have r2:0<=(-1)*v.b+(-1)*v.q+2*v.v:=by unfold a64 at h2;omega
 have r3:0<=v.b+v.q+(-2)*v.v:=by unfold a61 at h3;omega
 have r4:0<=2*v.a+v.b+(-2)*v.c+4*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a39 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+2*v.c+(-4)*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a38 at h5;omega
 have r6:0<=1+(-1)*v.k:=by unfold a18 at h6;omega
 have r7:0<=(-1)+v.k:=by unfold a20 at h7;omega
 have raw0:0<=1+2*v.a+(-2)*v.c+4*v.e+(-2)*v.h+(-2)*v.q+2*v.v:=by linear_combination r6+r4+r2
 have round0:0<=v.a+(-1)*v.c+2*v.e+(-1)*v.h+(-1)*v.q+v.v:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r3+r5+r7+2*round0
 omega
private theorem aux63 (v:Vars):c63 v:=by
 classical
 by_contra bad
 simp only [c63,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-1)+v.i:=by unfold a100 at h0;omega
 have r1:0<=963890219+(-6929832)*v.a+(-128102095)*v.c+(-330655408)*v.d+515304830*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a99 at h1;omega
 have r2:0<=v.y+(-1)*v.C:=by unfold a87 at h2;omega
 have r3:0<=1+(-1)*v.B+2*v.C:=by unfold a86 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.B:=by unfold a84 at h4;omega
 have r5:0<=4*v.h+(-1)*v.l:=by unfold a24 at h5;omega
 have r6:0<=(-2)+(-2)*v.a+(-1)*v.b+v.l:=by unfold a21 at h6;omega
 have r7:0<=1+4*v.i+(-1)*v.l:=by unfold a19 at h7;omega
 have r8:0<=v.j:=by unfold a16 at h8;omega
 have r9:0<=2*v.d+(-4)*v.e+v.h+(-1)*v.i:=by unfold a13 at h9;omega
 have r10:0<=(-2)*v.d+2*v.e+v.f+(-1)*v.h:=by unfold a11 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a9 at h11;omega
 have r12:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=(-4)+v.c+2*v.d+(-2)*v.e:=by unfold a3 at h13;omega
 have impossible:(0:ℤ)<=(-45747468):=by linear_combination 240606604*r0+2*r1+518201292*r2+259100646*r3+259100646*r4+46162357*r5+96948223*r6+50785866*r7+8080*r8+184649422*r9+110198204*r10+6929832*r11+103878055*r12+256204190*r13
 omega
theorem p37 (v:Vars) (_:Base v):c37 v:=by
 unfold c37 a16 a17 a20
 omega
theorem p38 (v:Vars) (_:Base v):c38 v:=by
 unfold c38 a19 a20 a23 a24
 omega
theorem p40 (v:Vars) (_:Base v):c40 v:=by
 unfold c40 a1 a19 a21 a100
 omega
theorem p42 (v:Vars) (_:Base v):c42 v:=by
 unfold c42 a1 a21 a24 a101
 omega
theorem p55 (v:Vars) (_:Base v):c55 v:=by
 unfold c55 a14 a15 a40 a49
 omega
theorem p39 (v:Vars) (b:Base v):c39 v:=by
 have:=b.b14
 have:=b.b11
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=p38 v b
 classical
 by_contra bad
 simp_all only [c39,c14,c11,c9,c8,c37,c38,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p41 (v:Vars) (b:Base v):c41 v:=by
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b11
 have:=b.b0
 have:=p40 v b
 have:=b.b12
 classical
 by_contra bad
 simp_all only [c41,c10,c9,c8,c37,c11,c0,c40,c12,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p43 (v:Vars) (b:Base v):c43 v:=by
 have:=p39 v b
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b12
 have:=b.b0
 have:=p42 v b
 classical
 by_contra bad
 simp_all only [c43,c39,c10,c9,c8,c37,c12,c0,c42,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p45 (v:Vars) (b:Base v):c45 v:=by
 have:=p43 v b
 have:=b.b36
 have:=b.b32
 have:=b.b31
 have:=b.b30
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b12
 have:=b.b11
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b44
 classical
 by_contra bad
 simp_all only [c45,c43,c36,c32,c31,c30,c10,c9,c8,c37,c12,c11,c5,c4,c2,c1,c0,c44,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p48 (v:Vars) (b:Base v):c48 v:=by
 have:=p43 v b
 have:=b.b36
 have:=b.b32
 have:=b.b31
 have:=b.b30
 have:=b.b28
 have:=b.b27
 have:=b.b26
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b12
 have:=b.b11
 have:=p45 v b
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b46
 classical
 by_contra bad
 simp_all only [c48,c43,c36,c32,c31,c30,c28,c27,c26,c10,c9,c8,c37,c12,c11,c45,c4,c1,c0,c46,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p57 (v:Vars) (b:Base v):c57 v:=by
 have:=b.b36
 have:=b.b35
 have:=b.b34
 have:=b.b33
 have:=b.b7
 have:=p55 v b
 have:=b.b20
 have:=p39 v b
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b12
 have:=b.b11
 have:=p45 v b
 have:=b.b4
 have:=b.b1
 have:=b.b53
 have:=p43 v b
 have:=b.b32
 have:=b.b31
 have:=b.b30
 have:=b.b16
 have:=b.b0
 have:=b.b56
 have:=b.b19
 classical
 by_contra bad
 simp_all only [c57,c36,c35,c34,c33,c7,c55,c20,c39,c10,c9,c8,c37,c12,c11,c45,c4,c1,c53,c43,c32,c31,c30,c16,c0,c56,c19,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p62 (v:Vars) (b:Base v):c62 v:=by
 have:=b.b30
 have:=b.b29
 have:=b.b22
 have:=p48 v b
 have:=p57 v b
 have:=b.b18
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b61
 classical
 by_contra bad
 simp_all only [c62,c30,c29,c22,c48,c57,c18,c17,c10,c9,c8,c37,c61,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p64 (v:Vars) (b:Base v):c64 v:=by
 have:=p41 v b
 have:=b.b36
 have:=b.b32
 have:=b.b31
 have:=b.b30
 have:=p39 v b
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p37 v b
 have:=b.b12
 have:=b.b11
 have:=p62 v b
 have:=b.b24
 have:=b.b23
 have:=b.b25
 have:=b.b21
 have:=p48 v b
 have:=p57 v b
 have:=b.b18
 have:=b.b7
 have:=p45 v b
 have:=b.b4
 have:=b.b1
 have:=b.b58
 have:=b.b2
 have:=b.b63
 simp_all only [c64,c41,c36,c32,c31,c30,c39,c10,c9,c8,c37,c12,c11,c62,c24,c23,c25,c21,c48,c57,c18,c7,c45,c4,c1,c58,c2,c63,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhk zhpr zhR zhV zp__8 zhe zho zes zsiteM zfo zg0 zhrd zpd zctr zhAd zhAc zbool_eat zbool_ebt zhBc zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h2:(((2*zhpr)+((-2)*zhR)+zhk)>=4))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=8))
  (h8:(zp__7<=1))
  (h9:(((((-2)*zho)+(2*zhV)+((-4)*zhR))>=0)\/((((-2)*zhe)+((-4)*zhpr)+(4*zhR)+(2*zhV))>=0)))
  (h11:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+(2*zhk)+(2*zhV)+((-8)*zhR))>=0)))
  (h12:(zes>=0))
  (h13:(zes<=((-1)+zsiteM)))
  (h14:(zsiteM<=1))
  (h15:(zfo<=(1+(4*zho))))
  (h16:((¬(zsiteM=1))\/(zfo>=(2+(2*zhA)+zp__7))))
  (h17:((zfo=(4*zhe))\/((zsiteM+(4*zho))<=(4*zhe))))
  (h19:(zg0>=0))
  (h22:(((zpd=((2*zhe)+zctr))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((zpd=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(((2*zhe)+zctr)<=zpd)/\(((2*zhe)+zctr)<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))))
  (h23:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))/\((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))<=(4*zhrd))/\((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))<=(zg0+(4*zhe))))))
  (h24:((((2*zpd)=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/(((2*zpd)=((2*zhk)+(2*zsiteM)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))/\(((2*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zhe)+(2*zhrd))<=((2*zhk)+(2*zsiteM))))))
  (h26:(zhAc>=0))
  (h27:(((zbool_eat<=0)/\((2*zhAc)>=((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))/\((¬(((zp__7+zctr)%2)=1))\/((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))\/((¬(zbool_eat<=0))/\(((zp__7+zctr)%2)=0))))
  (h29:(((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))>=((2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk+((-1)*((zp__7+zhk)%2))))/\((¬(((zp__7+zhk)%2)=1))\/((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))=((-1)+(2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk)))))
  (h30:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h31:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk)))))
  : 0<=((-963890220)+(6929832*zhA)+(259100646*zho)+(262855212*zhV)+(330655408*zhpr)+((-515304830)*zhR)+(128102095*zhk)+(259100646*zhgd)+(4040*zes)):=by
  by_contra! bad
  let zd0:ℤ:=((zfo+zsiteM+zp__7+zg0)/2)
  let zd1:ℤ:=(zp__7/2)
  let zd2:ℤ:=((zp__7+zctr)/2)
  let zd3:ℤ:=(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2)
  let zd4:ℤ:=((zp__7+zhk)/2)
  let zd5:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd6:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd7:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd8:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)/2)
  let v:Vars := ⟨zhA,zp__7,zhk,zhpr,zhR,zhV,zp__8,zhe,zho,zes,zsiteM,zfo,zg0,zhrd,zd0,zpd,zctr,zhAd,zd1,zhAc,zbool_eat,zd2,zbool_ebt,zhBc,zhgd,zd3,zd4,zd5,zd6,zd7,zd8⟩
  apply p64 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a3
    dsimp only [v]
    clear * - h2
    omega
  · unfold c2 a4
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a9
    dsimp only [v]
    clear * - h8
    omega
  · unfold c5 a10 a11
    dsimp only [v]
    clear * - h9
    omega
  · unfold c7 a14 a15
    dsimp only [v]
    clear * - h11
    omega
  · unfold c8 a16
    dsimp only [v]
    clear * - h12
    omega
  · unfold c9 a17
    dsimp only [v]
    clear * - h13
    omega
  · unfold c10 a18
    dsimp only [v]
    clear * - h14
    omega
  · unfold c11 a19
    dsimp only [v]
    clear * - h15
    omega
  · unfold c12 a18 a20 a21
    dsimp only [v]
    clear * - h16
    omega
  · unfold c14 a23 a24
    dsimp only [v]
    clear * - h17
    omega
  · unfold c16 a28
    dsimp only [v]
    clear * - h19
    omega
  · unfold c17 a38 a40
    dsimp only [v]
    clear * - h22
    omega
  · unfold c18 a39 a40
    dsimp only [v]
    clear * - h22
    omega
  · unfold c19 a42 a43
    dsimp only [v]
    clear * - h23
    omega
  · unfold c20 a48 a49
    dsimp only [v]
    clear * - h24
    omega
  · unfold c21 a60
    dsimp only [v]
    clear * - h26
    omega
  · unfold c22 a61
    dsimp only [v]
    clear * -
    omega
  · unfold c23 a62
    dsimp only [v]
    clear * -
    omega
  · unfold c24 a63 a64
    dsimp only [v]
    clear * - h27
    omega
  · unfold c25 a62 a63 a64 a67
    dsimp only [v]
    clear * - h27
    omega
  · unfold c26 a75
    dsimp only [v]
    clear * -
    omega
  · unfold c27 a78
    dsimp only [v]
    clear * -
    omega
  · unfold c28 a79
    dsimp only [v]
    clear * - h29
    omega
  · unfold c29 a83
    dsimp only [v]
    clear * -
    omega
  · unfold c30 a84
    dsimp only [v]
    clear * -
    omega
  · unfold c31 a86
    dsimp only [v]
    clear * -
    omega
  · unfold c32 a87
    dsimp only [v]
    clear * - h30
    omega
  · unfold c33 a92
    dsimp only [v]
    clear * -
    omega
  · unfold c34 a94
    dsimp only [v]
    clear * -
    omega
  · unfold c35 a95
    dsimp only [v]
    clear * - h31
    omega
  · unfold c36 a99
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux44 v
  ·exact aux46 v
  ·exact aux53 v
  ·exact aux56 v
  ·exact aux58 v
  ·exact aux61 v
  ·exact aux63 v
end SquareAPCompactx2c03
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactu00
open scoped Classical
structure Vars where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
 e : ℤ
 f : ℤ
 g : ℤ
 h : ℤ
 i : ℤ
 j : ℤ
 k : ℤ
section
variable (v:Vars)
abbrev a1:=0<=v.a
abbrev a2:=0<=2*v.b+(-1)*v.c
abbrev a3:=0<=v.a+2*v.d
abbrev a4:=0<=2+(-1)*v.a+4*v.e
abbrev a5:=0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f
abbrev a6:=0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g
abbrev a7:=0<=v.d+2*v.e+(-4)*v.f+4*v.g
abbrev a8:=0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g
abbrev a9:=0<=v.a+v.c+(-2)*v.i
abbrev a10:=0<=1+(-1)*v.a+(-1)*v.c+2*v.i
abbrev a11:=0<=(-1)*v.b+v.c+v.h+(-1)*v.i
abbrev a12:=0<=(-1)*v.a+(-1)*v.c+2*v.i
abbrev a13:=0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h
abbrev a14:=0<=(-1)+v.a+2*v.b+(-1)*v.c+(-2)*v.h
abbrev a15:=0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j
abbrev a16:=0<=v.b+(-2)*v.c+(-1)*v.h+v.j
abbrev a17:=0<=v.c+v.f+(-2)*v.k
abbrev a18:=0<=1+(-1)*v.c+(-1)*v.f+2*v.k
abbrev a19:=0<=v.j+(-1)*v.k
abbrev a20:=0<=(-1)*v.c+(-1)*v.f+2*v.k
abbrev a21:=0<=1+(-1)*v.c+(-1)*v.f+2*v.j
abbrev a22:=0<=(-1)+v.c+v.f+(-2)*v.j
abbrev a23:=0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h
abbrev a24:=0<=(-1)+v.b
abbrev a25:=0<=(-1)*v.c
abbrev a26:=0<=v.e
abbrev a28:=0<=(-1)+v.f
abbrev a29:=0<=5*v.b+(-1)*v.c+2*v.e+v.f+v.h
abbrev a30:=0<=(-1)+(-1)*v.j
abbrev a31:=0<=(-1)*v.h
abbrev a32:=0<=v.i
abbrev a33:=0<=(-1)+v.a
abbrev a34:=0<=v.c+(-1)*v.e+(-1)*v.g+v.j
abbrev a35:=0<=(-1)*v.d
abbrev a36:=0<=(-1)*v.g
abbrev a37:=0<=(-1)+v.a+2*v.b+(-1)*v.c+(-1)*v.h
abbrev a38:=0<=(-1)*v.a+(-1)*v.b+v.h+v.k
abbrev a39:=0<=(-1)+v.i
abbrev a40:=0<=(-1)+(-1)*v.d
abbrev a41:=0<=1+(-1)*v.c+v.e+v.g+(-1)*v.j
abbrev a42:=0<=(-2)+v.b
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/a6 v\/False
abbrev c5:=a7 v\/a8 v\/False
abbrev c6:=a9 v\/False
abbrev c7:=a10 v\/False
abbrev c8:=a11 v\/False
abbrev c9:=¬a10 v\/a12 v\/a13 v\/False
abbrev c10:=¬a10 v\/a12 v\/a14 v\/False
abbrev c11:=a15 v\/False
abbrev c12:=a16 v\/False
abbrev c13:=a17 v\/False
abbrev c14:=a18 v\/False
abbrev c15:=a19 v\/False
abbrev c17:=¬a18 v\/a20 v\/a22 v\/False
abbrev c18:=a23 v\/False
abbrev c32:=¬a28 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a5 v\/¬a3 v\/¬a2 v\/a14 v\/False
abbrev c34:=¬a26 v\/¬a23 v\/¬a13 v\/¬a5 v\/¬a3 v\/¬a2 v\/¬a1 v\/a25 v\/False
abbrev c36:=¬a26 v\/¬a25 v\/¬a23 v\/¬a15 v\/¬a13 v\/¬a3 v\/¬a2 v\/a29 v\/a30 v\/False
abbrev c40:=¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a13 v\/¬a3 v\/¬a2 v\/a28 v\/a31 v\/False
abbrev c42:=¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a13 v\/¬a10 v\/¬a3 v\/¬a2 v\/¬a1 v\/a32 v\/False
abbrev c47:=¬a30 v\/¬a28 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a14 v\/¬a5 v\/¬a4 v\/¬a2 v\/False
abbrev c49:=¬a32 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a9 v\/¬a6 v\/¬a3 v\/¬a2 v\/a31 v\/a33 v\/a34 v\/False
abbrev c51:=¬a26 v\/¬a25 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a2 v\/a31 v\/a35 v\/False
abbrev c53:=¬a31 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a6 v\/¬a2 v\/a36 v\/False
abbrev c57:=¬a26 v\/¬a23 v\/¬a20 v\/¬a13 v\/¬a3 v\/¬a2 v\/a25 v\/a33 v\/a38 v\/False
abbrev c64:=¬a33 v\/¬a25 v\/¬a23 v\/¬a13 v\/¬a7 v\/¬a6 v\/¬a2 v\/a5 v\/a28 v\/False
abbrev c67:=¬a33 v\/¬a26 v\/¬a23 v\/¬a13 v\/¬a7 v\/¬a6 v\/¬a3 v\/¬a2 v\/a25 v\/False
abbrev c69:=¬a32 v\/¬a28 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a13 v\/¬a7 v\/¬a6 v\/¬a2 v\/a12 v\/False
abbrev c71:=¬a37 v\/¬a28 v\/¬a26 v\/¬a24 v\/¬a23 v\/¬a13 v\/¬a7 v\/¬a6 v\/¬a2 v\/False
abbrev c75:=¬a36 v\/¬a32 v\/¬a28 v\/¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a9 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c77:=¬a32 v\/¬a28 v\/¬a26 v\/¬a23 v\/¬a20 v\/¬a19 v\/¬a15 v\/¬a9 v\/¬a8 v\/¬a6 v\/¬a2 v\/¬a1 v\/False
abbrev c81:=¬a33 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a12 v\/¬a2 v\/a30 v\/a39 v\/a40 v\/False
abbrev c83:=¬a30 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a6 v\/¬a3 v\/¬a2 v\/a14 v\/a36 v\/False
abbrev c85:=¬a40 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a8 v\/¬a6 v\/¬a3 v\/¬a2 v\/a30 v\/False
abbrev c87:=¬a39 v\/¬a33 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a13 v\/¬a9 v\/¬a8 v\/¬a6 v\/¬a2 v\/False
abbrev c90:=¬a26 v\/¬a23 v\/¬a22 v\/¬a15 v\/¬a8 v\/¬a2 v\/¬a1 v\/a14 v\/a41 v\/a42 v\/False
abbrev c94:=¬a41 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a13 v\/¬a8 v\/¬a6 v\/¬a2 v\/¬a1 v\/False
abbrev c96:=¬a28 v\/¬a26 v\/¬a23 v\/¬a7 v\/¬a6 v\/¬a2 v\/¬a1 v\/a8 v\/a14 v\/False
abbrev c19:=¬a19 v\/¬a18 v\/a21 v\/False
abbrev c20:=¬a11 v\/¬a10 v\/a13 v\/False
abbrev c21:=¬a2 v\/a24 v\/a25 v\/False
abbrev c23:=¬a4 v\/¬a1 v\/a26 v\/False
abbrev c38:=¬a29 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a15 v\/¬a5 v\/¬a2 v\/a30 v\/False
abbrev c44:=¬a32 v\/¬a31 v\/¬a30 v\/¬a16 v\/¬a13 v\/¬a2 v\/a12 v\/False
abbrev c46:=¬a14 v\/¬a12 v\/¬a11 v\/False
abbrev c55:=¬a14 v\/¬a2 v\/¬a1 v\/a37 v\/False
abbrev c59:=¬a38 v\/¬a17 v\/¬a14 v\/¬a1 v\/a28 v\/False
abbrev c61:=¬a21 v\/¬a15 v\/¬a14 v\/¬a8 v\/a7 v\/False
abbrev c63:=¬a25 v\/¬a15 v\/¬a14 v\/a30 v\/a33 v\/False
abbrev c66:=¬a22 v\/¬a16 v\/¬a13 v\/¬a1 v\/a25 v\/a28 v\/False
abbrev c73:=¬a32 v\/¬a26 v\/¬a23 v\/¬a9 v\/¬a3 v\/¬a2 v\/¬a1 v\/a14 v\/a28 v\/False
abbrev c79:=¬a35 v\/¬a34 v\/¬a26 v\/¬a25 v\/¬a22 v\/¬a8 v\/¬a1 v\/False
abbrev c92:=¬a42 v\/¬a26 v\/¬a23 v\/¬a21 v\/¬a15 v\/¬a8 v\/¬a6 v\/¬a2 v\/¬a1 v\/a14 v\/False
abbrev c33:=¬a5 v\/a14 v\/False
abbrev c39:=¬a5 v\/a30 v\/False
abbrev c41:=a28 v\/a31 v\/False
abbrev c45:=¬a31 v\/¬a30 v\/a12 v\/False
abbrev c48:=¬a5 v\/False
abbrev c52:=¬a25 v\/a31 v\/a35 v\/False
abbrev c58:=¬a20 v\/a25 v\/a33 v\/a38 v\/False
abbrev c62:=¬a14 v\/a7 v\/False
abbrev c65:=¬a25 v\/¬a14 v\/a28 v\/a30 v\/False
abbrev c68:=a12 v\/a28 v\/False
abbrev c70:=¬a25 v\/a12 v\/False
abbrev c72:=a12 v\/False
abbrev c74:=a28 v\/False
abbrev c76:=¬a36 v\/¬a8 v\/False
abbrev c78:=¬a20 v\/¬a8 v\/False
abbrev c80:=¬a34 v\/¬a25 v\/¬a8 v\/False
abbrev c84:=¬a30 v\/a36 v\/False
abbrev c86:=¬a40 v\/¬a8 v\/False
abbrev c88:=¬a33 v\/¬a8 v\/False
abbrev c89:=¬a25 v\/¬a8 v\/False
abbrev c93:=¬a42 v\/¬a8 v\/False
abbrev c95:=¬a8 v\/False
private abbrev c97 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
 b4:c4 v
 b5:c5 v
 b6:c6 v
 b7:c7 v
 b8:c8 v
 b9:c9 v
 b10:c10 v
 b11:c11 v
 b12:c12 v
 b13:c13 v
 b14:c14 v
 b15:c15 v
 b17:c17 v
 b18:c18 v
 b32:c32 v
 b34:c34 v
 b36:c36 v
 b40:c40 v
 b42:c42 v
 b47:c47 v
 b49:c49 v
 b51:c51 v
 b53:c53 v
 b57:c57 v
 b64:c64 v
 b67:c67 v
 b69:c69 v
 b71:c71 v
 b75:c75 v
 b77:c77 v
 b81:c81 v
 b83:c83 v
 b85:c85 v
 b87:c87 v
 b90:c90 v
 b94:c94 v
 b96:c96 v
private theorem aux32 (v:Vars):c32 v:=by
 classical
 by_contra bad
 simp only [c32,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.f:=by unfold a28 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f:=by unfold a5 at h5;omega
 have r6:0<=v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a14 at h8;omega
 have impossible:(0:ℤ)<=(-33086893):=by linear_combination 97504637*r0+182809612*r1+r2+64417745*r3+128835490*r4+53974126*r5+10443619*r6+240480587*r7+10443619*r8
 omega
private theorem aux34 (v:Vars):c34 v:=by
 classical
 by_contra bad
 simp only [c34,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h2;omega
 have r3:0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f:=by unfold a5 at h3;omega
 have r4:0<=v.a+2*v.d:=by unfold a3 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c:=by unfold a2 at h5;omega
 have r6:0<=v.a:=by unfold a1 at h6;omega
 have r7:0<=(-1)+v.c:=by unfold a25 at h7;omega
 have impossible:(0:ℤ)<=(-20887235):=by linear_combination 149722720*r0+r1+74861364*r2+37430680*r3+18715342*r4+240480587*r5+56146022*r6+95748598*r7
 omega
private theorem aux36 (v:Vars):c36 v:=by
 classical
 by_contra bad
 simp only [c36,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)*v.c:=by unfold a25 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h4;omega
 have r5:0<=v.a+2*v.d:=by unfold a3 at h5;omega
 have r6:0<=2*v.b+(-1)*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)+(-5)*v.b+v.c+(-2)*v.e+(-1)*v.f+(-1)*v.h:=by unfold a29 at h7;omega
 have r8:0<=v.j:=by unfold a30 at h8;omega
 have impossible:(0:ℤ)<=(-37430679):=by linear_combination 224584080*r0+91404808*r1+r2+149722724*r3+37430682*r4+37430682*r5+465064667*r6+74861360*r7+149722724*r8
 omega
private theorem aux40 (v:Vars):c40 v:=by
 classical
 by_contra bad
 simp only [c40,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h4;omega
 have r5:0<=v.a+2*v.d:=by unfold a3 at h5;omega
 have r6:0<=2*v.b+(-1)*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)*v.f:=by unfold a28 at h7;omega
 have r8:0<=(-1)+v.h:=by unfold a31 at h8;omega
 have impossible:(0:ℤ)<=(-6099826):=by linear_combination 74861360*r0+r1+10443619*r2+20887238*r3+37430682*r4+37430682*r5+213493524*r6+64417741*r7+53974126*r8
 omega
private theorem aux42 (v:Vars):c42 v:=by
 classical
 by_contra bad
 simp only [c42,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h4;omega
 have r5:0<=1+(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a10 at h5;omega
 have r6:0<=v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=v.a:=by unfold a1 at h8;omega
 have r9:0<=(-1)+(-1)*v.i:=by unfold a32 at h9;omega
 have impossible:(0:ℤ)<=(-53974119):=by linear_combination 74861360*r0+r1+74861360*r2+149722720*r3+4*r4+128835482*r5+37430682*r6+240480587*r7+91404804*r8+257670964*r9
 omega
private theorem aux47 (v:Vars):c47 v:=by
 classical
 by_contra bad
 simp only [c47,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+(-1)*v.j:=by unfold a30 at h0;omega
 have r1:0<=(-1)+v.f:=by unfold a28 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=(-1)+v.a+2*v.b+(-1)*v.c+(-2)*v.h:=by unfold a14 at h5;omega
 have r6:0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f:=by unfold a5 at h6;omega
 have r7:0<=2+(-1)*v.a+4*v.e:=by unfold a4 at h7;omega
 have r8:0<=2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have impossible:(0:ℤ)<=(-201524959):=by linear_combination 182809612*r0+297273560*r1+r2+222412192*r3+262014772*r4+56146022*r5+74861364*r6+56146022*r7+240480587*r8
 omega
private theorem aux49 (v:Vars):c49 v:=by
 classical
 by_contra bad
 simp only [c49,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=v.i:=by unfold a32 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h4;omega
 have r5:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h5;omega
 have r6:0<=v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)+v.h:=by unfold a31 at h8;omega
 have r9:0<=(-1)*v.a:=by unfold a33 at h9;omega
 have r10:0<=(-1)+(-1)*v.c+v.e+v.g+(-1)*v.j:=by unfold a34 at h10;omega
 have impossible:(0:ℤ)<=(-9):=by linear_combination 191497196*r0+r1+149722720*r2+149722720*r3+95748598*r4+37430680*r5+18715342*r6+315341943*r7+8*r8+114463940*r9+149722720*r10
 omega
private theorem aux51 (v:Vars):c51 v:=by
 classical
 by_contra bad
 simp only [c51,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)*v.c:=by unfold a25 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c:=by unfold a2 at h5;omega
 have r6:0<=(-1)+v.h:=by unfold a31 at h6;omega
 have r7:0<=(-1)+v.d:=by unfold a35 at h7;omega
 have impossible:(0:ℤ)<=(-13):=by linear_combination 74861360*r0+128835482*r1+r2+74861360*r3+149722720*r4+240480583*r5+8*r6+74861364*r7
 omega
private theorem aux53 (v:Vars):c53 v:=by
 classical
 by_contra bad
 simp only [c53,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)*v.h:=by unfold a31 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)*v.c:=by unfold a25 at h2;omega
 have r3:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h3;omega
 have r4:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h4;omega
 have r5:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h5;omega
 have r6:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)+v.g:=by unfold a36 at h8;omega
 have impossible:(0:ℤ)<=(-74861369):=by linear_combination 299445448*r0+224584088*r1+428280938*r2+r3+224584088*r4+449168176*r5+74861364*r6+539926039*r7+299445456*r8
 omega
private theorem aux57 (v:Vars):c57 v:=by
 classical
 by_contra bad
 simp only [c57,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a20 at h2;omega
 have r3:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h3;omega
 have r4:0<=v.a+2*v.d:=by unfold a3 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c:=by unfold a2 at h5;omega
 have r6:0<=(-1)+v.c:=by unfold a25 at h6;omega
 have r7:0<=(-1)*v.a:=by unfold a33 at h7;omega
 have r8:0<=(-1)+v.a+v.b+(-1)*v.h+(-1)*v.k:=by unfold a38 at h8;omega
 have impossible:(0:ℤ)<=(-20887235):=by linear_combination 74861360*r0+r1+74861360*r2+149722724*r3+37430682*r4+240480587*r5+20887238*r6+37430678*r7+149722720*r8
 omega
private theorem aux64 (v:Vars):c64 v:=by
 classical
 by_contra bad
 simp only [c64,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a33 at h0;omega
 have r1:0<=(-1)*v.c:=by unfold a25 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h3;omega
 have r4:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h4;omega
 have r5:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h5;omega
 have r6:0<=2*v.b+(-1)*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)+2*v.c+(-1)*v.d+2*v.e+2*v.f:=by unfold a5 at h7;omega
 have r8:0<=(-1)*v.f:=by unfold a28 at h8;omega
 have impossible:(0:ℤ)<=(-37430681):=by linear_combination 74861364*r0+53974122*r1+r2+74861364*r3+56146022*r4+56146022*r5+352772631*r6+37430680*r7+37430676*r8
 omega
private theorem aux67 (v:Vars):c67 v:=by
 classical
 by_contra bad
 simp only [c67,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a33 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h3;omega
 have r4:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h4;omega
 have r5:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h5;omega
 have r6:0<=v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)+v.c:=by unfold a25 at h8;omega
 have impossible:(0:ℤ)<=(-20887237):=by linear_combination 74861362*r0+74861360*r1+r2+74861364*r3+37430680*r4+37430680*r5+2*r6+315341947*r7+20887238*r8
 omega
private theorem aux69 (v:Vars):c69 v:=by
 classical
 by_contra bad
 simp only [c69,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=v.i:=by unfold a32 at h0;omega
 have r1:0<=(-1)+v.f:=by unfold a28 at h1;omega
 have r2:0<=v.e:=by unfold a26 at h2;omega
 have r3:0<=(-1)*v.c:=by unfold a25 at h3;omega
 have r4:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h5;omega
 have r6:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h6;omega
 have r7:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h7;omega
 have r8:0<=2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have r9:0<=(-1)+v.a+v.c+(-2)*v.i:=by unfold a12 at h9;omega
 have impossible:(0:ℤ)<=(-5):=by linear_combination 149722728*r0+4*r1+74861360*r2+53974126*r3+r4+74861364*r5+37430682*r6+37430682*r7+315341951*r8+74861364*r9
 omega
private theorem aux71 (v:Vars):c71 v:=by
 classical
 by_contra bad
 simp only [c71,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a+2*v.b+(-1)*v.c+(-1)*v.h:=by unfold a37 at h0;omega
 have r1:0<=(-1)+v.f:=by unfold a28 at h1;omega
 have r2:0<=v.e:=by unfold a26 at h2;omega
 have r3:0<=(-1)+v.b:=by unfold a24 at h3;omega
 have r4:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h5;omega
 have r6:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h6;omega
 have r7:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h7;omega
 have r8:0<=2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have impossible:(0:ℤ)<=(-41774481):=by linear_combination 149722728*r0+4*r1+74861360*r2+41774476*r3+r4+149722728*r5+37430682*r6+37430682*r7+219593349*r8
 omega
private theorem aux75 (v:Vars):c75 v:=by
 classical
 by_contra bad
 simp only [c75,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)*v.g:=by unfold a36 at h0;omega
 have r1:0<=v.i:=by unfold a32 at h1;omega
 have r2:0<=(-1)+v.f:=by unfold a28 at h2;omega
 have r3:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h3;omega
 have r4:0<=v.j+(-1)*v.k:=by unfold a19 at h4;omega
 have r5:0<=1+(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a18 at h5;omega
 have r6:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h6;omega
 have r7:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h7;omega
 have r8:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h8;omega
 have r9:0<=v.a+2*v.d:=by unfold a3 at h9;omega
 have r10:0<=2*v.b+(-1)*v.c:=by unfold a2 at h10;omega
 have r11:0<=v.a:=by unfold a1 at h11;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 149722720*r0+41774460*r1+74861364*r2+r3+149722728*r4+74861364*r5+149722728*r6+20887230*r7+37430680*r8+18715342*r9+240480587*r10+35258788*r11
 omega
private theorem aux77 (v:Vars):c77 v:=by
 classical
 by_contra bad
 simp only [c77,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=v.i:=by unfold a32 at h0;omega
 have r1:0<=(-1)+v.f:=by unfold a28 at h1;omega
 have r2:0<=v.e:=by unfold a26 at h2;omega
 have r3:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h3;omega
 have r4:0<=(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a20 at h4;omega
 have r5:0<=v.j+(-1)*v.k:=by unfold a19 at h5;omega
 have r6:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h6;omega
 have r7:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h7;omega
 have r8:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h8;omega
 have r9:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h9;omega
 have r10:0<=2*v.b+(-1)*v.c:=by unfold a2 at h10;omega
 have r11:0<=v.a:=by unfold a1 at h11;omega
 have impossible:(0:ℤ)<=(-5):=by linear_combination 41774476*r0+4*r1+74861360*r2+r3+74861364*r4+149722728*r5+149722728*r6+20887238*r7+37430682*r8+37430682*r9+315341951*r10+53974126*r11
 omega
private theorem aux81 (v:Vars):c81 v:=by
 classical
 by_contra bad
 simp only [c81,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=(-1)+v.a:=by unfold a33 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a12 at h5;omega
 have r6:0<=2*v.b+(-1)*v.c:=by unfold a2 at h6;omega
 have r7:0<=v.j:=by unfold a30 at h7;omega
 have r8:0<=(-1)*v.i:=by unfold a39 at h8;omega
 have r9:0<=v.d:=by unfold a40 at h9;omega
 have impossible:(0:ℤ)<=(-53974135):=by linear_combination 128835494*r0+74861360*r1+r2+74861360*r3+149722728*r4+128835494*r5+240480587*r6+8*r7+257670988*r8+74861364*r9
 omega
private theorem aux83 (v:Vars):c83 v:=by
 classical
 by_contra bad
 simp only [c83,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=(-1)+(-1)*v.j:=by unfold a30 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h5;omega
 have r6:0<=v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a14 at h8;omega
 have r9:0<=(-1)+v.g:=by unfold a36 at h9;omega
 have impossible:(0:ℤ)<=(-165434477):=by linear_combination 174122044*r0+141035152*r1+r2+141035152*r3+107948260*r4+33086896*r5+20887234*r6+306654379*r7+20887234*r8+132347584*r9
 omega
private theorem aux85 (v:Vars):c85 v:=by
 classical
 by_contra bad
 simp only [c85,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=(-1)+(-1)*v.d:=by unfold a40 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h5;omega
 have r6:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h6;omega
 have r7:0<=v.a+2*v.d:=by unfold a3 at h7;omega
 have r8:0<=2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have r9:0<=v.j:=by unfold a30 at h9;omega
 have impossible:(0:ℤ)<=(-87061036):=by linear_combination 236783754*r0+149722720*r1+2*r2+149722720*r3+299445456*r4+64417747*r5+64417747*r6+128835494*r7+609796668*r8+16*r9
 omega
private theorem aux87 (v:Vars):c87 v:=by
 classical
 by_contra bad
 simp only [c87,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=(-1)+v.i:=by unfold a39 at h0;omega
 have r1:0<=(-1)+v.a:=by unfold a33 at h1;omega
 have r2:0<=v.e:=by unfold a26 at h2;omega
 have r3:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h3;omega
 have r4:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h4;omega
 have r5:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h5;omega
 have r6:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h6;omega
 have r7:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h7;omega
 have r8:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h8;omega
 have r9:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h9;omega
 have r10:0<=2*v.b+(-1)*v.c:=by unfold a2 at h10;omega
 have impossible:(0:ℤ)<=(-20887251):=by linear_combination 41774492*r0+53974122*r1+74861360*r2+r3+74861360*r4+149722720*r5+4*r6+20887246*r7+37430682*r8+37430682*r9+315341951*r10
 omega
private theorem aux90 (v:Vars):c90 v:=by
 classical
 by_contra bad
 simp only [c90,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=v.e:=by unfold a26 at h0;omega
 have r1:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=(-1)+v.c+v.f+(-2)*v.j:=by unfold a22 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c:=by unfold a2 at h5;omega
 have r6:0<=v.a:=by unfold a1 at h6;omega
 have r7:0<=(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a14 at h7;omega
 have r8:0<=(-2)+v.c+(-1)*v.e+(-1)*v.g+v.j:=by unfold a41 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a42 at h9;omega
 have impossible:(0:ℤ)<=(-116635861):=by linear_combination 224584088*r0+r1+74861368*r2+149722720*r3+74861364*r4+519038797*r5+149722732*r6+4*r7+299445456*r8+557116420*r9
 omega
private theorem aux94 (v:Vars):c94 v:=by
 classical
 by_contra bad
 simp only [c94,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=1+(-1)*v.c+v.e+v.g+(-1)*v.j:=by unfold a41 at h0;omega
 have r1:0<=(-1)+v.b:=by unfold a24 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h5;omega
 have r6:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h6;omega
 have r7:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h7;omega
 have r8:0<=2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have r9:0<=v.a:=by unfold a1 at h9;omega
 have impossible:(0:ℤ)<=(-41774489):=by linear_combination 149722720*r0+341219932*r1+r2+149722720*r3+149722720*r4+4*r5+18715342*r6+56146022*r7+182162665*r8+37430688*r9
 omega
private theorem aux96 (v:Vars):c96 v:=by
 classical
 by_contra bad
 simp only [c96,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.f:=by unfold a28 at h0;omega
 have r1:0<=v.e:=by unfold a26 at h1;omega
 have r2:0<=(-1)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h2;omega
 have r3:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h3;omega
 have r4:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c:=by unfold a2 at h5;omega
 have r6:0<=v.a:=by unfold a1 at h6;omega
 have r7:0<=(-1)+2*v.a+4*v.c+(-1)*v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a8 at h7;omega
 have r8:0<=(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a14 at h8;omega
 have impossible:(0:ℤ)<=(-31330867):=by linear_combination 20887246*r0+149722720*r1+2*r2+85304983*r3+74861364*r4+630683902*r5+128835490*r6+10443619*r7+149722728*r8
 omega
theorem p19 (v:Vars) (_:Base v):c19 v:=by
 unfold c19 a18 a19 a21
 omega
theorem p20 (v:Vars) (_:Base v):c20 v:=by
 unfold c20 a10 a11 a13
 omega
theorem p21 (v:Vars) (_:Base v):c21 v:=by
 unfold c21 a2 a24 a25
 omega
theorem p23 (v:Vars) (_:Base v):c23 v:=by
 unfold c23 a1 a4 a26
 omega
theorem p38 (v:Vars) (_:Base v):c38 v:=by
 unfold c38 a2 a5 a15 a23 a25 a26 a29 a30
 omega
theorem p44 (v:Vars) (_:Base v):c44 v:=by
 unfold c44 a2 a12 a13 a16 a30 a31 a32
 omega
theorem p46 (v:Vars) (_:Base v):c46 v:=by
 unfold c46 a11 a12 a14
 omega
theorem p55 (v:Vars) (_:Base v):c55 v:=by
 unfold c55 a1 a2 a14 a37
 omega
theorem p59 (v:Vars) (_:Base v):c59 v:=by
 unfold c59 a1 a14 a17 a28 a38
 omega
theorem p61 (v:Vars) (_:Base v):c61 v:=by
 unfold c61 a7 a8 a14 a15 a21
 omega
theorem p63 (v:Vars) (_:Base v):c63 v:=by
 unfold c63 a14 a15 a25 a30 a33
 omega
theorem p66 (v:Vars) (_:Base v):c66 v:=by
 unfold c66 a1 a13 a16 a22 a25 a28
 omega
theorem p73 (v:Vars) (_:Base v):c73 v:=by
 unfold c73 a1 a2 a3 a9 a14 a23 a26 a28 a32
 omega
theorem p79 (v:Vars) (_:Base v):c79 v:=by
 unfold c79 a1 a8 a22 a25 a26 a34 a35
 omega
theorem p92 (v:Vars) (_:Base v):c92 v:=by
 unfold c92 a1 a2 a6 a8 a14 a15 a21 a23 a26 a42
 omega
theorem p33 (v:Vars) (b:Base v):c33 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b6
 have:=b.b32
 have:=p73 v b
 classical
 by_contra bad
 simp_all only [c33,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c42,c6,c32,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p39 (v:Vars) (b:Base v):c39 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b34
 have:=b.b11
 have:=b.b36
 have:=p38 v b
 classical
 by_contra bad
 simp_all only [c39,c3,c0,c23,c18,c8,c7,c20,c2,c1,c34,c11,c36,c38,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p41 (v:Vars) (b:Base v):c41 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b40
 classical
 by_contra bad
 simp_all only [c41,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c40,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p45 (v:Vars) (b:Base v):c45 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b7
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b12
 have:=p44 v b
 classical
 by_contra bad
 simp_all only [c45,c3,c0,c23,c18,c15,c14,c19,c11,c7,c9,c2,c1,c42,c12,c44,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p48 (v:Vars) (b:Base v):c48 v:=by
 have:=p39 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p33 v b
 have:=b.b3
 have:=b.b1
 have:=b.b47
 have:=p41 v b
 have:=b.b8
 have:=p46 v b
 have:=p45 v b
 classical
 by_contra bad
 simp_all only [c48,c39,c18,c15,c14,c19,c11,c33,c3,c1,c47,c41,c8,c46,c45,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p52 (v:Vars) (b:Base v):c52 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b1
 have:=b.b51
 classical
 by_contra bad
 simp_all only [c52,c3,c0,c23,c18,c15,c14,c19,c11,c1,c51,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p58 (v:Vars) (b:Base v):c58 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b57
 classical
 by_contra bad
 simp_all only [c58,c3,c0,c23,c18,c8,c7,c20,c2,c1,c57,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p62 (v:Vars) (b:Base v):c62 v:=by
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b5
 have:=p61 v b
 classical
 by_contra bad
 simp_all only [c62,c15,c14,c19,c11,c5,c61,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p65 (v:Vars) (b:Base v):c65 v:=by
 have:=b.b11
 have:=p63 v b
 have:=b.b18
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=p62 v b
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b2
 have:=b.b1
 have:=b.b36
 have:=p38 v b
 have:=b.b4
 have:=b.b64
 classical
 by_contra bad
 simp_all only [c65,c11,c63,c18,c8,c7,c20,c62,c3,c0,c23,c2,c1,c36,c38,c4,c64,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p68 (v:Vars) (b:Base v):c68 v:=by
 have:=b.b14
 have:=b.b7
 have:=b.b10
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=p19 v b
 have:=b.b11
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b40
 have:=b.b12
 have:=p44 v b
 have:=p65 v b
 have:=p62 v b
 have:=p39 v b
 have:=b.b4
 have:=b.b67
 have:=b.b13
 have:=p59 v b
 have:=p58 v b
 have:=p66 v b
 have:=b.b17
 classical
 by_contra bad
 simp_all only [c68,c14,c7,c10,c3,c0,c23,c18,c15,c19,c11,c9,c2,c1,c42,c40,c12,c44,c65,c62,c39,c4,c67,c13,c59,c58,c66,c17,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p70 (v:Vars) (b:Base v):c70 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b7
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=p68 v b
 have:=b.b10
 have:=p62 v b
 have:=p48 v b
 have:=b.b4
 have:=b.b69
 classical
 by_contra bad
 simp_all only [c70,c3,c0,c23,c18,c15,c14,c19,c11,c7,c9,c2,c1,c42,c68,c10,c62,c48,c4,c69,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p72 (v:Vars) (b:Base v):c72 v:=by
 have:=b.b7
 have:=b.b10
 have:=b.b1
 have:=b.b0
 have:=p55 v b
 have:=p68 v b
 have:=b.b3
 have:=p23 v b
 have:=p70 v b
 have:=p21 v b
 have:=b.b18
 have:=b.b9
 have:=p62 v b
 have:=p48 v b
 have:=b.b4
 have:=b.b71
 classical
 by_contra bad
 simp_all only [c72,c7,c10,c1,c0,c55,c68,c3,c23,c70,c21,c18,c9,c62,c48,c4,c71,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p74 (v:Vars) (b:Base v):c74 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b6
 have:=p73 v b
 have:=p68 v b
 have:=p46 v b
 classical
 by_contra bad
 simp_all only [c74,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c42,c6,c73,c68,c46,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p76 (v:Vars) (b:Base v):c76 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b6
 have:=b.b75
 have:=p74 v b
 classical
 by_contra bad
 simp_all only [c76,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c42,c6,c75,c74,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p78 (v:Vars) (b:Base v):c78 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=p74 v b
 have:=b.b6
 have:=p48 v b
 have:=b.b4
 have:=b.b77
 classical
 by_contra bad
 simp_all only [c78,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c42,c74,c6,c48,c4,c77,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p80 (v:Vars) (b:Base v):c80 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p48 v b
 have:=b.b4
 have:=b.b1
 have:=p76 v b
 have:=b.b53
 have:=p78 v b
 have:=b.b17
 have:=p79 v b
 have:=p52 v b
 classical
 by_contra bad
 simp_all only [c80,c3,c0,c23,c18,c15,c14,c19,c11,c48,c4,c1,c76,c53,c78,c17,c79,c52,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p84 (v:Vars) (b:Base v):c84 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p48 v b
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p72 v b
 have:=b.b8
 have:=p46 v b
 have:=b.b83
 classical
 by_contra bad
 simp_all only [c84,c3,c0,c23,c18,c15,c14,c19,c11,c48,c4,c2,c1,c72,c8,c46,c83,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p86 (v:Vars) (b:Base v):c86 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p48 v b
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p76 v b
 have:=p84 v b
 have:=b.b85
 classical
 by_contra bad
 simp_all only [c86,c3,c0,c23,c18,c15,c14,c19,c11,c48,c4,c2,c1,c76,c84,c85,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p88 (v:Vars) (b:Base v):c88 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p72 v b
 have:=b.b1
 have:=p76 v b
 have:=p84 v b
 have:=p86 v b
 have:=b.b81
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b6
 have:=p48 v b
 have:=b.b4
 have:=b.b87
 classical
 by_contra bad
 simp_all only [c88,c3,c0,c23,c18,c15,c14,c19,c11,c72,c1,c76,c84,c86,c81,c8,c7,c20,c6,c48,c4,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p89 (v:Vars) (b:Base v):c89 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b42
 have:=b.b6
 have:=p48 v b
 have:=b.b4
 have:=p88 v b
 have:=p80 v b
 have:=b.b49
 have:=p76 v b
 have:=b.b53
 classical
 by_contra bad
 simp_all only [c89,c3,c0,c23,c18,c15,c14,c19,c11,c8,c7,c20,c2,c1,c42,c6,c48,c4,c88,c80,c49,c76,c53,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p93 (v:Vars) (b:Base v):c93 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p19 v b
 have:=b.b11
 have:=p48 v b
 have:=b.b4
 have:=b.b1
 have:=p72 v b
 have:=b.b8
 have:=p46 v b
 have:=p92 v b
 classical
 by_contra bad
 simp_all only [c93,c3,c0,c23,c18,c15,c14,c19,c11,c48,c4,c1,c72,c8,c46,c92,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p95 (v:Vars) (b:Base v):c95 v:=by
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=b.b14
 have:=p78 v b
 have:=b.b17
 have:=b.b11
 have:=b.b1
 have:=p72 v b
 have:=b.b8
 have:=p46 v b
 have:=p93 v b
 have:=b.b90
 have:=p89 v b
 have:=p21 v b
 have:=b.b15
 have:=p19 v b
 have:=b.b7
 have:=p20 v b
 have:=p48 v b
 have:=b.b4
 have:=b.b94
 classical
 by_contra bad
 simp_all only [c95,c3,c0,c23,c18,c14,c78,c17,c11,c1,c72,c8,c46,c93,c90,c89,c21,c15,c19,c7,c20,c48,c4,c94,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p97 (v:Vars) (b:Base v):c97 v:=by
 have:=p74 v b
 have:=b.b3
 have:=b.b0
 have:=p23 v b
 have:=b.b18
 have:=p95 v b
 have:=b.b5
 have:=p48 v b
 have:=b.b4
 have:=b.b1
 have:=p72 v b
 have:=b.b8
 have:=p46 v b
 have:=b.b96
 simp_all only [c97,c74,c3,c0,c23,c18,c95,c5,c48,c4,c1,c72,c8,c46,c96,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zp__0 zhpr zp__10 zp__6 zho zhk zhe zhap:ℤ}
  (h0:(zp__0>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=0))
  (h2:((zp__0+(2*zp__6))>=0))
  (h3:((((-1)*zp__0)+(4*zho))>=(-2)))
  (h4:(((((-2)*zho)+((-2)*zhk)+zp__6+((-2)*zp__10))>=0)\/((((-2)*zho)+((-4)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+zp__6)>=0)))
  (h5:((((2*zho)+(4*zhe)+((-4)*zhk)+zp__6)>=0)\/((((-2)*zp__0)+(2*zho)+(4*zhe)+((-2)*zhk)+zp__6+((-4)*zp__10))>=0)))
  (h6:(((2*zhap)>=(zp__0+(2*zhpr)+((-1)*zp__10)+((-1)*((zp__0+zp__10)%2))))/\((¬(((zp__0+zp__10)%2)=1))\/((2*zhap)=((-1)+zp__0+(2*zhpr)+((-1)*zp__10))))))
  (h7:(((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))=((-1)+zhk+zp__10)))))
  : 0<=((74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-144731985)*zp__10)+((-74861360)*zhk)+(149722728*zhap)):=by
  by_contra! bad
  let zd0:ℤ:=((zp__0+zp__10)/2)
  let zd1:ℤ:=(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2)
  let zd2:ℤ:=((zhk+zp__10)/2)
  let v:Vars := ⟨zp__0,zhpr,zp__10,zp__6,zho,zhk,zhe,zhap,zd0,zd1,zd2⟩
  apply p97 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a4
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a5 a6
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a7 a8
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a9
    dsimp only [v]
    clear * -
    omega
  · unfold c7 a10
    dsimp only [v]
    clear * -
    omega
  · unfold c8 a11
    dsimp only [v]
    clear * - h6
    omega
  · unfold c9 a10 a12 a13
    dsimp only [v]
    clear * - h6
    omega
  · unfold c10 a10 a12 a14
    dsimp only [v]
    clear * - h6
    omega
  · unfold c11 a15
    dsimp only [v]
    clear * -
    omega
  · unfold c12 a16
    dsimp only [v]
    clear * -
    omega
  · unfold c13 a17
    dsimp only [v]
    clear * -
    omega
  · unfold c14 a18
    dsimp only [v]
    clear * -
    omega
  · unfold c15 a19
    dsimp only [v]
    clear * - h7
    omega
  · unfold c17 a18 a20 a22
    dsimp only [v]
    clear * - h7
    omega
  · unfold c18 a23
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux32 v
  ·exact aux34 v
  ·exact aux36 v
  ·exact aux40 v
  ·exact aux42 v
  ·exact aux47 v
  ·exact aux49 v
  ·exact aux51 v
  ·exact aux53 v
  ·exact aux57 v
  ·exact aux64 v
  ·exact aux67 v
  ·exact aux69 v
  ·exact aux71 v
  ·exact aux75 v
  ·exact aux77 v
  ·exact aux81 v
  ·exact aux83 v
  ·exact aux85 v
  ·exact aux87 v
  ·exact aux90 v
  ·exact aux94 v
  ·exact aux96 v
end SquareAPCompactu00
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactu01
open scoped Classical
structure Vars where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
 e : ℤ
 f : ℤ
 g : ℤ
 h : ℤ
 i : ℤ
 j : ℤ
 k : ℤ
section
variable (v:Vars)
abbrev a1:=0<=v.a
abbrev a2:=0<=3+2*v.b+(-1)*v.c
abbrev a3:=0<=8+v.a+2*v.d
abbrev a4:=0<=2+(-1)*v.a+4*v.e
abbrev a5:=0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f
abbrev a6:=0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g
abbrev a7:=0<=v.d+2*v.e+(-4)*v.f+4*v.g
abbrev a8:=0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g
abbrev a9:=0<=v.a+v.c+(-2)*v.i
abbrev a10:=0<=1+(-1)*v.a+(-1)*v.c+2*v.i
abbrev a11:=0<=(-1)*v.b+v.c+v.h+(-1)*v.i
abbrev a13:=0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h
abbrev a15:=0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j
abbrev a18:=0<=1+(-1)*v.c+(-1)*v.f+2*v.k
abbrev a19:=0<=v.j+(-1)*v.k
abbrev a23:=0<=(-999999997)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h
abbrev a24:=0<=(-1)+(-1)*v.i
abbrev a25:=0<=(-1)+(-1)*v.e
abbrev a26:=0<=1+v.b
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/a6 v\/False
abbrev c5:=a7 v\/a8 v\/False
abbrev c6:=a9 v\/False
abbrev c7:=a10 v\/False
abbrev c8:=a11 v\/False
abbrev c11:=a15 v\/False
abbrev c14:=a18 v\/False
abbrev c15:=a19 v\/False
abbrev c17:=a23 v\/False
abbrev c18:=¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a11 v\/¬a9 v\/¬a5 v\/¬a4 v\/¬a3 v\/¬a2 v\/a24 v\/False
abbrev c21:=¬a24 v\/¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a13 v\/¬a10 v\/¬a3 v\/¬a2 v\/¬a1 v\/a25 v\/False
abbrev c25:=¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a13 v\/¬a9 v\/¬a8 v\/¬a6 v\/¬a2 v\/a24 v\/a25 v\/a26 v\/False
abbrev c20:=¬a11 v\/¬a10 v\/a13 v\/False
abbrev c23:=¬a25 v\/¬a4 v\/¬a1 v\/False
abbrev c27:=¬a26 v\/¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a13 v\/¬a8 v\/¬a6 v\/¬a2 v\/¬a1 v\/a25 v\/False
abbrev c29:=¬a23 v\/¬a11 v\/¬a10 v\/¬a7 v\/¬a6 v\/¬a3 v\/¬a2 v\/¬a1 v\/a24 v\/a25 v\/False
abbrev c22:=¬a24 v\/a25 v\/False
abbrev c26:=¬a8 v\/a26 v\/False
abbrev c28:=¬a8 v\/False
private abbrev c30 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
 b4:c4 v
 b5:c5 v
 b6:c6 v
 b7:c7 v
 b8:c8 v
 b11:c11 v
 b14:c14 v
 b15:c15 v
 b17:c17 v
 b18:c18 v
 b21:c21 v
 b25:c25 v
private theorem aux18 (v:Vars):c18 v:=by
 classical
 by_contra bad
 simp only [c18,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=(-999999997)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h0;omega
 have r1:0<=v.j+(-1)*v.k:=by unfold a19 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a18 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=(-1)*v.b+v.c+v.h+(-1)*v.i:=by unfold a11 at h4;omega
 have r5:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h5;omega
 have r6:0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f:=by unfold a5 at h6;omega
 have r7:0<=2+(-1)*v.a+4*v.e:=by unfold a4 at h7;omega
 have r8:0<=8+v.a+2*v.d:=by unfold a3 at h8;omega
 have r9:0<=3+2*v.b+(-1)*v.c:=by unfold a2 at h9;omega
 have r10:0<=v.i:=by unfold a24 at h10;omega
 have impossible:(0:ℤ)<=(-151062940):=by linear_combination 3*r0+8687584*r1+4343792*r2+8687584*r3+440480600*r4+53974118*r5+110120144*r6+111206092*r7+57231974*r8+721441761*r9+548428836*r10
 omega
private theorem aux21 (v:Vars):c21 v:=by
 classical
 by_contra bad
 simp only [c21,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=(-1)+(-1)*v.i:=by unfold a24 at h0;omega
 have r1:0<=(-999999997)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h1;omega
 have r2:0<=v.j+(-1)*v.k:=by unfold a19 at h2;omega
 have r3:0<=1+(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a18 at h3;omega
 have r4:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h4;omega
 have r5:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h5;omega
 have r6:0<=1+(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a10 at h6;omega
 have r7:0<=8+v.a+2*v.d:=by unfold a3 at h7;omega
 have r8:0<=3+2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have r9:0<=v.a:=by unfold a1 at h9;omega
 have r10:0<=v.e:=by unfold a25 at h10;omega
 have impossible:(0:ℤ)<=(-33086898):=by linear_combination 257670964*r0+r1+149722720*r2+74861360*r3+149722720*r4+4*r5+128835482*r6+37430682*r7+240480587*r8+91404804*r9+74861360*r10
 omega
private theorem aux25 (v:Vars):c25 v:=by
 classical
 by_contra bad
 simp only [c25,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-999999997)+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h0;omega
 have r1:0<=v.j+(-1)*v.k:=by unfold a19 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a18 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=1+(-1)*v.a+(-2)*v.b+v.c+2*v.h:=by unfold a13 at h4;omega
 have r5:0<=v.a+v.c+(-2)*v.i:=by unfold a9 at h5;omega
 have r6:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h6;omega
 have r7:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h7;omega
 have r8:0<=3+2*v.b+(-1)*v.c:=by unfold a2 at h8;omega
 have r9:0<=v.i:=by unfold a24 at h9;omega
 have r10:0<=v.e:=by unfold a25 at h10;omega
 have r11:0<=(-2)+(-1)*v.b:=by unfold a26 at h11;omega
 have impossible:(0:ℤ)<=(-33086902):=by linear_combination r0+149722720*r1+74861360*r2+149722720*r3+4*r4+74861368*r5+37430682*r6+37430682*r7+369316073*r8+149722736*r9+74861360*r10+107948244*r11
 omega
theorem p20 (v:Vars) (_:Base v):c20 v:=by
 unfold c20 a10 a11 a13
 omega
theorem p23 (v:Vars) (_:Base v):c23 v:=by
 unfold c23 a1 a4 a25
 omega
theorem p27 (v:Vars) (_:Base v):c27 v:=by
 unfold c27 a1 a2 a6 a8 a13 a15 a18 a19 a23 a25 a26
 omega
theorem p29 (v:Vars) (_:Base v):c29 v:=by
 unfold c29 a1 a2 a3 a6 a7 a10 a11 a23 a24 a25
 omega
theorem p22 (v:Vars) (b:Base v):c22 v:=by
 have:=b.b17
 have:=b.b15
 have:=b.b14
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p20 v b
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b21
 classical
 by_contra bad
 simp_all only [c22,c17,c15,c14,c11,c8,c7,c20,c2,c1,c0,c21,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p26 (v:Vars) (b:Base v):c26 v:=by
 have:=b.b17
 have:=b.b15
 have:=b.b14
 have:=b.b11
 have:=b.b8
 have:=b.b6
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=p23 v b
 have:=p22 v b
 have:=b.b18
 have:=b.b7
 have:=p20 v b
 have:=b.b25
 have:=b.b4
 classical
 by_contra bad
 simp_all only [c26,c17,c15,c14,c11,c8,c6,c3,c2,c1,c0,c23,c22,c18,c7,c20,c25,c4,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p28 (v:Vars) (b:Base v):c28 v:=by
 have:=b.b17
 have:=b.b15
 have:=b.b14
 have:=b.b11
 have:=b.b8
 have:=b.b6
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=p23 v b
 have:=p22 v b
 have:=b.b18
 have:=p26 v b
 have:=b.b7
 have:=p20 v b
 have:=p27 v b
 have:=b.b4
 classical
 by_contra bad
 simp_all only [c28,c17,c15,c14,c11,c8,c6,c3,c2,c1,c0,c23,c22,c18,c26,c7,c20,c27,c4,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p30 (v:Vars) (b:Base v):c30 v:=by
 have:=b.b17
 have:=b.b15
 have:=b.b14
 have:=b.b11
 have:=b.b8
 have:=b.b6
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=p23 v b
 have:=p22 v b
 have:=b.b18
 have:=b.b7
 have:=p28 v b
 have:=b.b5
 have:=p29 v b
 have:=b.b4
 simp_all only [c30,c17,c15,c14,c11,c8,c6,c3,c2,c1,c0,c23,c22,c18,c7,c28,c5,c29,c4,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zp__0 zhpr zp__10 zp__6 zho zhk zhe zhap:ℤ}
  (h0:(zp__0>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h2:((zp__0+(2*zp__6))>=(-8)))
  (h3:((((-1)*zp__0)+(4*zho))>=(-2)))
  (h4:(((((-2)*zho)+((-2)*zhk)+zp__6+((-2)*zp__10))>=0)\/((((-2)*zho)+((-4)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+zp__6)>=0)))
  (h5:((((2*zho)+(4*zhe)+((-4)*zhk)+zp__6)>=0)\/((((-2)*zp__0)+(2*zho)+(4*zhe)+((-2)*zhk)+zp__6+((-4)*zp__10))>=0)))
  (h6:(((2*zhap)>=(zp__0+(2*zhpr)+((-1)*zp__10)+((-1)*((zp__0+zp__10)%2))))/\((¬(((zp__0+zp__10)%2)=1))\/((2*zhap)=((-1)+zp__0+(2*zhpr)+((-1)*zp__10))))))
  (h7:(((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))=((-1)+zhk+zp__10)))))
  : 0<=(999999996+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-144731985)*zp__10)+((-74861360)*zhk)+(149722728*zhap)):=by
  by_contra! bad
  let zd0:ℤ:=((zp__0+zp__10)/2)
  let zd1:ℤ:=(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2)
  let zd2:ℤ:=((zhk+zp__10)/2)
  let v:Vars := ⟨zp__0,zhpr,zp__10,zp__6,zho,zhk,zhe,zhap,zd0,zd1,zd2⟩
  apply p30 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a4
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a5 a6
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a7 a8
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a9
    dsimp only [v]
    clear * -
    omega
  · unfold c7 a10
    dsimp only [v]
    clear * -
    omega
  · unfold c8 a11
    dsimp only [v]
    clear * - h6
    omega
  · unfold c11 a15
    dsimp only [v]
    clear * -
    omega
  · unfold c14 a18
    dsimp only [v]
    clear * -
    omega
  · unfold c15 a19
    dsimp only [v]
    clear * - h7
    omega
  · unfold c17 a23
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux18 v
  ·exact aux21 v
  ·exact aux25 v
end SquareAPCompactu01
end

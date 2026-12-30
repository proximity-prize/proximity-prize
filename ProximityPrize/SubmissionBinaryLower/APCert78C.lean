import ProximityPrize.SubmissionBinaryLower.APCert78B
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactu03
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
abbrev a2:=0<=(-4)+2*v.b+(-1)*v.c
abbrev a3:=0<=(-8)+v.a+2*v.d
abbrev a4:=0<=2+(-1)*v.a+4*v.e
abbrev a5:=0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f
abbrev a6:=0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g
abbrev a7:=0<=v.d+2*v.e+(-4)*v.f+4*v.g
abbrev a8:=0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g
abbrev a10:=0<=1+(-1)*v.a+(-1)*v.c+2*v.i
abbrev a11:=0<=(-1)*v.b+v.c+v.h+(-1)*v.i
abbrev a15:=0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j
abbrev a18:=0<=1+(-1)*v.c+(-1)*v.f+2*v.k
abbrev a19:=0<=v.j+(-1)*v.k
abbrev a21:=0<=1+(-1)*v.c+(-1)*v.f+2*v.j
abbrev a23:=0<=989626612+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/a6 v\/False
abbrev c5:=a7 v\/a8 v\/False
abbrev c7:=a10 v\/False
abbrev c8:=a11 v\/False
abbrev c11:=a15 v\/False
abbrev c14:=a18 v\/False
abbrev c15:=a19 v\/False
abbrev c18:=a23 v\/False
abbrev c19:=¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a11 v\/¬a10 v\/¬a5 v\/¬a4 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c20:=¬a23 v\/¬a11 v\/¬a10 v\/¬a7 v\/¬a6 v\/¬a4 v\/¬a3 v\/¬a2 v\/¬a1 v\/a8 v\/False
abbrev c23:=¬a23 v\/¬a21 v\/¬a15 v\/¬a11 v\/¬a10 v\/¬a8 v\/¬a6 v\/¬a4 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c22:=¬a19 v\/¬a18 v\/a21 v\/False
abbrev c21:=a8 v\/False
private abbrev c24 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
 b4:c4 v
 b5:c5 v
 b7:c7 v
 b8:c8 v
 b11:c11 v
 b14:c14 v
 b15:c15 v
 b18:c18 v
 b19:c19 v
 b20:c20 v
 b23:c23 v
private theorem aux19 (v:Vars):c19 v:=by
 classical
 by_contra bad
 simp only [c19,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=989626612+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h0;omega
 have r1:0<=v.j+(-1)*v.k:=by unfold a19 at h1;omega
 have r2:0<=1+(-1)*v.c+(-1)*v.f+2*v.k:=by unfold a18 at h2;omega
 have r3:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h3;omega
 have r4:0<=(-1)*v.b+v.c+v.h+(-1)*v.i:=by unfold a11 at h4;omega
 have r5:0<=1+(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a10 at h5;omega
 have r6:0<=(-2)*v.c+v.d+(-2)*v.e+(-2)*v.f:=by unfold a5 at h6;omega
 have r7:0<=2+(-1)*v.a+4*v.e:=by unfold a4 at h7;omega
 have r8:0<=(-8)+v.a+2*v.d:=by unfold a3 at h8;omega
 have r9:0<=(-4)+2*v.b+(-1)*v.c:=by unfold a2 at h9;omega
 have r10:0<=v.a:=by unfold a1 at h10;omega
 have impossible:(0:ℤ)<=(-312517478):=by linear_combination 6*r0+382994392*r1+191497196*r2+382994392*r3+515341976*r4+257670988*r5+128835482*r6+176709781*r7+160166351*r8+1442883522*r9+274214418*r10
 omega
private theorem aux20 (v:Vars):c20 v:=by
 classical
 by_contra bad
 simp only [c20,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=989626612+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h0;omega
 have r1:0<=(-1)*v.b+v.c+v.h+(-1)*v.i:=by unfold a11 at h1;omega
 have r2:0<=1+(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a10 at h2;omega
 have r3:0<=v.d+2*v.e+(-4)*v.f+4*v.g:=by unfold a7 at h3;omega
 have r4:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h4;omega
 have r5:0<=2+(-1)*v.a+4*v.e:=by unfold a4 at h5;omega
 have r6:0<=(-8)+v.a+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=(-4)+2*v.b+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=v.a:=by unfold a1 at h8;omega
 have r9:0<=(-1)+2*v.a+4*v.c+(-1)*v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a8 at h9;omega
 have impossible:(0:ℤ)<=(-329341915):=by linear_combination 2*r0+299445456*r1+149722728*r2+74861360*r3+64417741*r4+37430680*r5+10443623*r6+609796656*r7+155822547*r8+10443619*r9
 omega
private theorem aux23 (v:Vars):c23 v:=by
 classical
 by_contra bad
 simp only [c23,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=989626612+(-331238446)*v.b+144731985*v.c+(-74861364)*v.d+(-74861360)*v.e+74861360*v.f+(-149722728)*v.h:=by unfold a23 at h0;omega
 have r1:0<=1+(-1)*v.c+(-1)*v.f+2*v.j:=by unfold a21 at h1;omega
 have r2:0<=(-1)*v.b+2*v.c+v.h+(-1)*v.j:=by unfold a15 at h2;omega
 have r3:0<=(-1)*v.b+v.c+v.h+(-1)*v.i:=by unfold a11 at h3;omega
 have r4:0<=1+(-1)*v.a+(-1)*v.c+2*v.i:=by unfold a10 at h4;omega
 have r5:0<=(-2)*v.a+(-4)*v.c+v.d+2*v.e+(-2)*v.f+4*v.g:=by unfold a8 at h5;omega
 have r6:0<=(-4)*v.b+2*v.c+v.d+(-2)*v.e+2*v.f+(-4)*v.g:=by unfold a6 at h6;omega
 have r7:0<=2+(-1)*v.a+4*v.e:=by unfold a4 at h7;omega
 have r8:0<=(-8)+v.a+2*v.d:=by unfold a3 at h8;omega
 have r9:0<=(-4)+2*v.b+(-1)*v.c:=by unfold a2 at h9;omega
 have r10:0<=v.a:=by unfold a1 at h10;omega
 have impossible:(0:ℤ)<=(-318898296):=by linear_combination 2*r0+149722720*r1+299445440*r2+16*r3+8*r4+64417741*r5+64417741*r6+37430680*r7+10443623*r8+609796656*r9+155822547*r10
 omega
theorem p22 (v:Vars) (_:Base v):c22 v:=by
 unfold c22 a18 a19 a21
 omega
theorem p21 (v:Vars) (b:Base v):c21 v:=by
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b19
 have:=b.b5
 have:=b.b20
 have:=b.b4
 classical
 by_contra bad
 simp_all only [c21,c18,c15,c14,c11,c8,c7,c3,c2,c1,c0,c19,c5,c20,c4,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p24 (v:Vars) (b:Base v):c24 v:=by
 have:=b.b18
 have:=b.b15
 have:=b.b14
 have:=p22 v b
 have:=b.b11
 have:=b.b8
 have:=b.b7
 have:=p21 v b
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b19
 have:=b.b4
 have:=b.b23
 simp_all only [c24,c18,c15,c14,c22,c11,c8,c7,c21,c3,c2,c1,c0,c19,c4,c23,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zp__0 zhpr zp__10 zp__6 zho zhk zhe zhap:ℤ}
  (h0:(zp__0>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=4))
  (h2:((zp__0+(2*zp__6))>=8))
  (h3:((((-1)*zp__0)+(4*zho))>=(-2)))
  (h4:(((((-2)*zho)+((-2)*zhk)+zp__6+((-2)*zp__10))>=0)\/((((-2)*zho)+((-4)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+zp__6)>=0)))
  (h5:((((2*zho)+(4*zhe)+((-4)*zhk)+zp__6)>=0)\/((((-2)*zp__0)+(2*zho)+(4*zhe)+((-2)*zhk)+zp__6+((-4)*zp__10))>=0)))
  (h6:(((2*zhap)>=(zp__0+(2*zhpr)+((-1)*zp__10)+((-1)*((zp__0+zp__10)%2))))/\((¬(((zp__0+zp__10)%2)=1))\/((2*zhap)=((-1)+zp__0+(2*zhpr)+((-1)*zp__10))))))
  (h7:(((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2))=((-1)+zhk+zp__10)))))
  : 0<=((-989626613)+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-144731985)*zp__10)+((-74861360)*zhk)+(149722728*zhap)):=by
  by_contra! bad
  let zd0:ℤ:=((zp__0+zp__10)/2)
  let zd1:ℤ:=(((2*zhap)+(4*zp__10)+((-2)*zhpr))/2)
  let zd2:ℤ:=((zhk+zp__10)/2)
  let v:Vars := ⟨zp__0,zhpr,zp__10,zp__6,zho,zhk,zhe,zhap,zd0,zd1,zd2⟩
  apply p24 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c18 a23
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux19 v
  ·exact aux20 v
  ·exact aux23 v
end SquareAPCompactu03
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactparu02c0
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
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+(-1)*v.b
abbrev a2:=0<=3+(-1)*v.b+2*v.c
abbrev a3:=0<=(-2)*v.d+(-4)*v.e+v.f
abbrev a4:=0<=(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g
abbrev a5:=0<=7+2*v.a+(-1)*v.b+2*v.f
abbrev a6:=0<=2+(-2)*v.a+v.b+4*v.d
abbrev a7:=0<=v.b
abbrev a8:=0<=(-5)+(-1)*v.f
abbrev a9:=0<=3+v.f
abbrev a10:=0<=(-2)*v.a+v.b
abbrev a11:=0<=(-2)+2*v.a+(-1)*v.b
abbrev a12:=0<=(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g
abbrev a13:=0<=4*v.b+2*v.d+(-8)*v.e+v.f+4*v.g
abbrev a14:=0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h
abbrev a15:=0<=(-1)*v.a+v.b+(-1)*v.c+v.h
abbrev a16:=0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h
abbrev a17:=0<=v.d
abbrev a18:=0<=(-1)+v.a
abbrev a19:=0<=(-2)+v.a+(-1)*v.c
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/a4 v\/False
abbrev c3:=a5 v\/False
abbrev c4:=a6 v\/False
abbrev c5:=a7 v\/a8 v\/a9 v\/a10 v\/a11 v\/False
abbrev c6:=a12 v\/a13 v\/False
abbrev c7:=a14 v\/False
abbrev c8:=a15 v\/False
abbrev c9:=a16 v\/False
abbrev c12:=¬a17 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a9 v\/¬a1 v\/a18 v\/a19 v\/False
abbrev c18:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a7 v\/¬a5 v\/¬a3 v\/¬a2 v\/False
abbrev c22:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a9 v\/¬a4 v\/¬a2 v\/a10 v\/False
abbrev c31:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a4 v\/¬a1 v\/a8 v\/a19 v\/False
abbrev c34:=¬a17 v\/¬a16 v\/¬a15 v\/¬a9 v\/¬a7 v\/¬a3 v\/¬a2 v\/¬a1 v\/False
abbrev c36:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a12 v\/¬a4 v\/¬a1 v\/a19 v\/False
abbrev c39:=¬a17 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a11 v\/¬a5 v\/¬a2 v\/a18 v\/False
abbrev c41:=¬a18 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/a7 v\/False
abbrev c42:=¬a18 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/False
abbrev c45:=¬a16 v\/¬a15 v\/¬a14 v\/¬a9 v\/¬a6 v\/¬a2 v\/a7 v\/a10 v\/False
abbrev c47:=¬a18 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a9 v\/¬a6 v\/¬a2 v\/a7 v\/False
abbrev c10:=¬a6 v\/¬a1 v\/a17 v\/False
abbrev c14:=¬a19 v\/¬a10 v\/¬a2 v\/False
abbrev c16:=¬a7 v\/a10 v\/a18 v\/False
abbrev c20:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a12 v\/¬a4 v\/¬a2 v\/a10 v\/False
abbrev c24:=¬a9 v\/¬a8 v\/False
abbrev c27:=¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a5 v\/¬a4 v\/¬a2 v\/a9 v\/False
abbrev c29:=¬a10 v\/¬a5 v\/a9 v\/False
abbrev c32:=¬a8 v\/¬a5 v\/a11 v\/False
abbrev c13:=¬a9 v\/a18 v\/a19 v\/False
abbrev c17:=¬a7 v\/a10 v\/a18 v\/False
abbrev c23:=¬a18 v\/¬a9 v\/¬a4 v\/a10 v\/False
abbrev c26:=¬a9 v\/¬a7 v\/a10 v\/False
abbrev c28:=¬a7 v\/a10 v\/False
abbrev c30:=¬a10 v\/a9 v\/False
abbrev c35:=¬a7 v\/¬a3 v\/False
abbrev c37:=¬a7 v\/False
abbrev c38:=a9 v\/a10 v\/a11 v\/False
abbrev c44:=¬a18 v\/a10 v\/False
abbrev c46:=a10 v\/False
private abbrev c48 (v:Vars):Prop:=False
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
 b12:c12 v
 b18:c18 v
 b22:c22 v
 b31:c31 v
 b34:c34 v
 b36:c36 v
 b39:c39 v
 b41:c41 v
 b42:c42 v
 b45:c45 v
 b47:c47 v
private theorem aux12 (v:Vars):c12 v:=by
 classical
 by_contra bad
 simp only [c12,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.d:=by unfold a17 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=3+v.f:=by unfold a9 at h4;omega
 have r5:0<=2*v.a+(-1)*v.b:=by unfold a1 at h5;omega
 have r6:0<=(-1)*v.a:=by unfold a18 at h6;omega
 have r7:0<=1+(-1)*v.a+v.c:=by unfold a19 at h7;omega
 have impossible:(0:ℤ)<=(-144731999):=by linear_combination 74861360*r0+r1+8*r2+149722720*r3+74861364*r4+369316073*r5+257670964*r6+480961174*r7
 omega
private theorem aux18 (v:Vars):c18 v:=by
 classical
 by_contra bad
 simp only [c18,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=v.d:=by unfold a17 at h1;omega
 have r2:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h3;omega
 have r4:0<=v.b:=by unfold a7 at h4;omega
 have r5:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h5;omega
 have r6:0<=(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h7;omega
 have impossible:(0:ℤ)<=(-110120154):=by linear_combination 112292044*r0+149722720*r1+r2+149722728*r3+39602576*r4+18715342*r5+37430680*r6+240480587*r7
 omega
private theorem aux22 (v:Vars):c22 v:=by
 classical
 by_contra bad
 simp only [c22,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=v.d:=by unfold a17 at h1;omega
 have r2:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h3;omega
 have r4:0<=4*v.b+2*v.d+(-8)*v.e+v.f+4*v.g:=by unfold a13 at h4;omega
 have r5:0<=3+v.f:=by unfold a9 at h5;omega
 have r6:0<=(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h8;omega
 have impossible:(0:ℤ)<=(-14):=by linear_combination 41774476*r0+74861360*r1+r2+149722728*r3+37430680*r4+4*r5+37430680*r6+315341947*r7+53974126*r8
 omega
private theorem aux31 (v:Vars):c31 v:=by
 classical
 by_contra bad
 simp only [c31,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=v.d:=by unfold a17 at h1;omega
 have r2:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h3;omega
 have r4:0<=4*v.b+2*v.d+(-8)*v.e+v.f+4*v.g:=by unfold a13 at h4;omega
 have r5:0<=(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h5;omega
 have r6:0<=2*v.a+(-1)*v.b:=by unfold a1 at h6;omega
 have r7:0<=4+v.f:=by unfold a8 at h7;omega
 have r8:0<=1+(-1)*v.a+v.c:=by unfold a19 at h8;omega
 have impossible:(0:ℤ)<=(-261367831):=by linear_combination 41774476*r0+74861360*r1+r2+149722728*r3+37430680*r4+37430680*r5+369316073*r6+4*r7+630683894*r8
 omega
private theorem aux34 (v:Vars):c34 v:=by
 classical
 by_contra bad
 simp only [c34,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.d:=by unfold a17 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=3+v.f:=by unfold a9 at h3;omega
 have r4:0<=v.b:=by unfold a7 at h4;omega
 have r5:0<=(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=2*v.a+(-1)*v.b:=by unfold a1 at h7;omega
 have impossible:(0:ℤ)<=(-16543452):=by linear_combination 149722720*r0+r1+149722728*r2+37430684*r3+95748598*r4+37430680*r5+240480587*r6+74861364*r7
 omega
private theorem aux36 (v:Vars):c36 v:=by
 classical
 by_contra bad
 simp only [c36,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=v.d:=by unfold a17 at h1;omega
 have r2:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h3;omega
 have r4:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h4;omega
 have r5:0<=(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g:=by unfold a12 at h5;omega
 have r6:0<=(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h6;omega
 have r7:0<=2*v.a+(-1)*v.b:=by unfold a1 at h7;omega
 have r8:0<=1+(-1)*v.a+v.c:=by unfold a19 at h8;omega
 have impossible:(0:ℤ)<=(-261367855):=by linear_combination 41774492*r0+74861360*r1+r2+8*r3+149722720*r4+37430682*r5+37430682*r6+369316073*r7+630683902*r8
 omega
private theorem aux39 (v:Vars):c39 v:=by
 classical
 by_contra bad
 simp only [c39,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.d:=by unfold a17 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=(-2)+2*v.a+(-1)*v.b:=by unfold a11 at h4;omega
 have r5:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)*v.a:=by unfold a18 at h7;omega
 have impossible:(0:ℤ)<=(-49630338):=by linear_combination 74861360*r0+r1+8*r2+149722720*r3+91404804*r4+37430682*r5+240480587*r6+257670964*r7
 omega
private theorem aux41 (v:Vars):c41 v:=by
 classical
 by_contra bad
 simp only [c41,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=4*v.b+2*v.d+(-8)*v.e+v.f+4*v.g:=by unfold a13 at h3;omega
 have r4:0<=2+(-2)*v.a+v.b+4*v.d:=by unfold a6 at h4;omega
 have r5:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h5;omega
 have r6:0<=(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h7;omega
 have r8:0<=(-1)+(-1)*v.b:=by unfold a7 at h8;omega
 have impossible:(0:ℤ)<=(-126663598):=by linear_combination 187153404*r0+r1+149722728*r2+37430680*r3+18715340*r4+2*r5+37430680*r6+315341947*r7+72689464*r8
 omega
private theorem aux42 (v:Vars):c42 v:=by
 classical
 by_contra bad
 simp only [c42,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=2+(-2)*v.a+v.b+4*v.d:=by unfold a6 at h4;omega
 have r5:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h5;omega
 have r6:0<=(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h7;omega
 have impossible:(0:ℤ)<=(-311899346):=by linear_combination 548428836*r0+3*r1+440480600*r2+8687584*r3+111206092*r4+57231974*r5+110120144*r6+721441761*r7
 omega
private theorem aux45 (v:Vars):c45 v:=by
 classical
 by_contra bad
 simp only [c45,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h0;omega
 have r1:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h1;omega
 have r2:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h2;omega
 have r3:0<=3+v.f:=by unfold a9 at h3;omega
 have r4:0<=2+(-2)*v.a+v.b+4*v.d:=by unfold a6 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h5;omega
 have r6:0<=(-1)+(-1)*v.b:=by unfold a7 at h6;omega
 have r7:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h7;omega
 have impossible:(0:ℤ)<=(-14371558):=by linear_combination r0+8*r1+149722720*r2+74861364*r3+18715340*r4+240480587*r5+128835482*r6+18715344*r7
 omega
private theorem aux47 (v:Vars):c47 v:=by
 classical
 by_contra bad
 simp only [c47,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)+v.a:=by unfold a18 at h0;omega
 have r1:0<=(-850277265)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a16 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a15 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=3+v.f:=by unfold a9 at h4;omega
 have r5:0<=2+(-2)*v.a+v.b+4*v.d:=by unfold a6 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)+(-1)*v.b:=by unfold a7 at h7;omega
 have impossible:(0:ℤ)<=(-51802246):=by linear_combination 37430688*r0+r1+8*r2+149722720*r3+74861364*r4+18715340*r5+240480587*r6+147550826*r7
 omega
theorem p10 (v:Vars) (_:Base v):c10 v:=by
 unfold c10 a1 a6 a17
 omega
theorem p14 (v:Vars) (_:Base v):c14 v:=by
 unfold c14 a2 a10 a19
 omega
theorem p16 (v:Vars) (_:Base v):c16 v:=by
 unfold c16 a7 a10 a18
 omega
theorem p20 (v:Vars) (_:Base v):c20 v:=by
 unfold c20 a2 a4 a10 a12 a14 a15 a16 a17 a18
 omega
theorem p24 (v:Vars) (_:Base v):c24 v:=by
 unfold c24 a8 a9
 omega
theorem p27 (v:Vars) (_:Base v):c27 v:=by
 unfold c27 a2 a4 a5 a9 a13 a15 a16 a17 a18
 omega
theorem p29 (v:Vars) (_:Base v):c29 v:=by
 unfold c29 a5 a9 a10
 omega
theorem p32 (v:Vars) (_:Base v):c32 v:=by
 unfold c32 a5 a8 a11
 omega
theorem p13 (v:Vars) (b:Base v):c13 v:=by
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b12
 classical
 by_contra bad
 simp_all only [c13,c4,c0,c10,c9,c8,c7,c12,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p17 (v:Vars) (b:Base v):c17 v:=by
 have:=p16 v b
 classical
 by_contra bad
 simp_all only [c17,c16,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p23 (v:Vars) (b:Base v):c23 v:=by
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b1
 have:=p20 v b
 have:=b.b22
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c23,c4,c0,c10,c9,c8,c7,c1,c20,c22,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p26 (v:Vars) (b:Base v):c26 v:=by
 have:=p16 v b
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b3
 have:=b.b1
 have:=b.b18
 have:=p23 v b
 have:=b.b2
 classical
 by_contra bad
 simp_all only [c26,c16,c4,c0,c10,c9,c8,c3,c1,c18,c23,c2,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p28 (v:Vars) (b:Base v):c28 v:=by
 have:=p16 v b
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b18
 have:=b.b2
 have:=p20 v b
 have:=p26 v b
 have:=p27 v b
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c28,c16,c4,c0,c10,c9,c8,c7,c3,c1,c18,c2,c20,c26,c27,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p30 (v:Vars) (b:Base v):c30 v:=by
 have:=b.b3
 have:=p29 v b
 classical
 by_contra bad
 simp_all only [c30,c3,c29,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p35 (v:Vars) (b:Base v):c35 v:=by
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b3
 have:=b.b1
 have:=b.b18
 have:=p17 v b
 have:=b.b34
 have:=p30 v b
 classical
 by_contra bad
 simp_all only [c35,c4,c0,c10,c9,c8,c3,c1,c18,c17,c34,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p37 (v:Vars) (b:Base v):c37 v:=by
 have:=p28 v b
 have:=p30 v b
 have:=b.b1
 have:=p14 v b
 have:=p13 v b
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=p35 v b
 have:=b.b2
 have:=b.b36
 have:=p24 v b
 have:=b.b31
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c37,c28,c30,c1,c14,c13,c4,c0,c10,c9,c8,c7,c35,c2,c36,c24,c31,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p38 (v:Vars) (b:Base v):c38 v:=by
 have:=p28 v b
 have:=b.b3
 have:=p32 v b
 have:=b.b5
 classical
 by_contra bad
 simp_all only [c38,c28,c3,c32,c5,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p44 (v:Vars) (b:Base v):c44 v:=by
 have:=b.b4
 have:=b.b0
 have:=p10 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b42
 have:=b.b2
 have:=p20 v b
 have:=p28 v b
 have:=b.b41
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c44,c4,c0,c10,c9,c8,c7,c3,c1,c42,c2,c20,c28,c41,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p46 (v:Vars) (b:Base v):c46 v:=by
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b4
 have:=b.b1
 have:=p28 v b
 have:=b.b45
 have:=b.b0
 have:=p10 v b
 have:=b.b3
 have:=p44 v b
 have:=b.b39
 have:=p38 v b
 classical
 by_contra bad
 simp_all only [c46,c9,c8,c7,c4,c1,c28,c45,c0,c10,c3,c44,c39,c38,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p48 (v:Vars) (b:Base v):c48 v:=by
 have:=p46 v b
 have:=b.b3
 have:=p29 v b
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b4
 have:=b.b1
 have:=p37 v b
 have:=b.b47
 have:=p14 v b
 have:=p13 v b
 simp_all only [c48,c46,c3,c29,c9,c8,c7,c4,c1,c37,c47,c14,c13,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhalf0 zp__10 zhpr zho zhalf1 zp__6 zhe zhap:ℤ}
  (h0:(((2*zhalf0)+((-1)*zp__10))>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h2:(((((-2)*zho)+((-4)*zhalf1)+zp__6)>=0)\/((((-2)*zho)+((-4)*zhe)+(4*zhalf1)+((-4)*zhpr)+zp__6)>=0)))
  (h3:(((2*zhalf0)+((-1)*zp__10)+(2*zp__6))>=(-7)))
  (h4:((((-2)*zhalf0)+zp__10+(4*zho))>=(-2)))
  (h5:((zp__10>=0)\/(zp__6<=(-5))\/(zp__6>=(-3))\/(((2*zhalf0)+((-1)*zp__10))<=0)\/(((2*zhalf0)+((-1)*zp__10))>=2)))
  (h6:(((((-4)*zhalf0)+(2*zho)+(4*zhe)+((-4)*zhalf1)+zp__6)>=0)\/(((2*zho)+(4*zhe)+((-8)*zhalf1)+(4*zp__10)+zp__6)>=0)))
  (h7:(((2*zhap)+(4*zp__10)+((-2)*zhpr))>=(2*zhalf1)))
  (h8:((2*zhap)>=((2*zhalf0)+((-2)*zp__10)+(2*zhpr))))
  : 0<=(850277264+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-69870625)*zp__10)+((-149722720)*zhalf1)+(149722728*zhap)):=by
  by_contra! bad
  let v:Vars := ⟨zhalf0,zp__10,zhpr,zho,zhalf1,zp__6,zhe,zhap⟩
  apply p48 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3 a4
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a5
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a6
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a7 a8 a9 a10 a11
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a12 a13
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a14
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a15
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a16
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux12 v
  ·exact aux18 v
  ·exact aux22 v
  ·exact aux31 v
  ·exact aux34 v
  ·exact aux36 v
  ·exact aux39 v
  ·exact aux41 v
  ·exact aux42 v
  ·exact aux45 v
  ·exact aux47 v
end SquareAPCompactparu02c0
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactparu02c1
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
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+(-1)*v.b
abbrev a2:=0<=3+(-1)*v.b+2*v.c
abbrev a3:=0<=(-2)+(-2)*v.d+(-4)*v.e+v.f
abbrev a4:=0<=2+(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g
abbrev a5:=0<=7+2*v.a+(-1)*v.b+2*v.f
abbrev a6:=0<=2+(-2)*v.a+v.b+4*v.d
abbrev a7:=0<=v.b
abbrev a8:=0<=(-5)+(-1)*v.f
abbrev a9:=0<=3+v.f
abbrev a10:=0<=(-2)*v.a+v.b
abbrev a11:=0<=(-2)+2*v.a+(-1)*v.b
abbrev a12:=0<=(-4)+4*v.b+2*v.d+(-8)*v.e+v.f+4*v.g
abbrev a13:=0<=(-2)+(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g
abbrev a14:=0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h
abbrev a15:=0<=(-2)*v.b+v.c+v.e+(-1)*v.h
abbrev a16:=0<=(-1)*v.a+v.b+(-1)*v.c+v.h
abbrev a17:=0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h
abbrev a18:=0<=v.d
abbrev a19:=0<=1+v.b
abbrev a20:=0<=3+4*v.a+(-2)*v.d+4*v.e+(-1)*v.f+(-4)*v.g
abbrev a21:=0<=(-1)*v.a
abbrev a22:=0<=(-2)+(-1)*v.e+v.g
abbrev a23:=0<=(-1)+v.d
abbrev a24:=0<=(-2)+v.a+(-1)*v.d+v.e+(-1)*v.f+(-1)*v.g
abbrev a25:=0<=(-5)+(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g
abbrev a26:=0<=2+3*v.a+(-2)*v.d+3*v.e+(-1)*v.f+(-3)*v.g
abbrev a27:=0<=(-3)+(-5)*v.a+v.b+2*v.d+(-3)*v.e+v.f+3*v.g
abbrev a28:=0<=2+(-1)*v.b+2*v.c
abbrev a29:=0<=(-3)+4*v.a+(-2)*v.d+(-1)*v.f
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/a4 v\/False
abbrev c3:=a5 v\/False
abbrev c4:=a6 v\/False
abbrev c5:=a7 v\/a8 v\/a9 v\/a10 v\/a11 v\/False
abbrev c6:=a12 v\/a13 v\/False
abbrev c7:=a14 v\/False
abbrev c8:=a15 v\/False
abbrev c9:=a16 v\/False
abbrev c10:=a17 v\/False
abbrev c13:=¬a17 v\/¬a14 v\/¬a9 v\/¬a6 v\/¬a2 v\/¬a1 v\/a3 v\/a19 v\/False
abbrev c26:=¬a18 v\/¬a17 v\/¬a14 v\/¬a13 v\/¬a8 v\/¬a5 v\/¬a4 v\/¬a2 v\/a3 v\/False
abbrev c28:=¬a17 v\/¬a14 v\/¬a13 v\/¬a2 v\/a3 v\/a10 v\/a21 v\/a22 v\/a23 v\/False
abbrev c34:=¬a20 v\/¬a18 v\/¬a17 v\/¬a14 v\/¬a2 v\/a3 v\/a7 v\/a24 v\/False
abbrev c40:=¬a17 v\/¬a14 v\/¬a2 v\/a3 v\/a7 v\/a23 v\/a25 v\/a26 v\/False
abbrev c44:=¬a27 v\/¬a18 v\/¬a17 v\/¬a14 v\/¬a4 v\/¬a2 v\/a3 v\/a7 v\/a10 v\/False
abbrev c65:=¬a23 v\/¬a17 v\/¬a14 v\/¬a9 v\/¬a2 v\/a3 v\/a7 v\/False
abbrev c67:=¬a10 v\/¬a2 v\/¬a1 v\/a28 v\/False
abbrev c69:=¬a28 v\/¬a21 v\/¬a18 v\/¬a17 v\/¬a16 v\/¬a14 v\/¬a9 v\/¬a1 v\/False
abbrev c71:=¬a28 v\/¬a18 v\/¬a17 v\/¬a14 v\/¬a13 v\/¬a4 v\/¬a1 v\/a3 v\/a21 v\/False
abbrev c73:=¬a17 v\/¬a14 v\/¬a2 v\/a3 v\/a10 v\/a21 v\/a23 v\/a29 v\/False
abbrev c76:=¬a22 v\/¬a19 v\/¬a18 v\/¬a17 v\/¬a14 v\/¬a4 v\/¬a2 v\/a3 v\/False
abbrev c85:=¬a18 v\/¬a17 v\/¬a16 v\/¬a14 v\/¬a3 v\/¬a2 v\/a8 v\/a21 v\/False
abbrev c88:=¬a23 v\/¬a17 v\/¬a16 v\/¬a14 v\/¬a5 v\/¬a3 v\/¬a2 v\/a9 v\/False
abbrev c92:=¬a18 v\/¬a17 v\/¬a16 v\/¬a14 v\/¬a2 v\/¬a1 v\/a8 v\/a19 v\/False
abbrev c94:=¬a19 v\/¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a3 v\/¬a2 v\/a10 v\/False
abbrev c11:=¬a6 v\/¬a1 v\/a18 v\/False
abbrev c17:=¬a10 v\/¬a5 v\/a9 v\/False
abbrev c19:=¬a13 v\/¬a7 v\/¬a4 v\/¬a2 v\/a9 v\/a10 v\/False
abbrev c21:=¬a19 v\/¬a13 v\/¬a11 v\/¬a4 v\/¬a2 v\/a9 v\/False
abbrev c23:=a13 v\/a20 v\/False
abbrev c24:=¬a20 v\/¬a16 v\/¬a15 v\/¬a12 v\/False
abbrev c32:=¬a21 v\/¬a7 v\/a10 v\/False
abbrev c36:=¬a24 v\/¬a18 v\/¬a13 v\/¬a9 v\/False
abbrev c42:=¬a25 v\/¬a19 v\/¬a18 v\/¬a4 v\/¬a2 v\/a11 v\/a27 v\/False
abbrev c48:=¬a8 v\/¬a6 v\/¬a5 v\/a23 v\/False
abbrev c58:=¬a26 v\/¬a18 v\/a20 v\/a24 v\/False
abbrev c62:=¬a23 v\/¬a17 v\/¬a14 v\/¬a13 v\/¬a4 v\/¬a2 v\/a3 v\/a10 v\/a21 v\/False
abbrev c64:=¬a12 v\/a3 v\/a7 v\/a22 v\/a23 v\/False
abbrev c75:=¬a29 v\/¬a13 v\/a22 v\/False
abbrev c78:=¬a7 v\/a19 v\/False
abbrev c81:=¬a21 v\/¬a19 v\/¬a11 v\/False
abbrev c87:=¬a9 v\/¬a8 v\/False
abbrev c20:=¬a13 v\/¬a7 v\/¬a4 v\/a9 v\/False
abbrev c22:=¬a13 v\/¬a4 v\/a3 v\/a8 v\/a9 v\/False
abbrev c25:=a13 v\/False
abbrev c27:=¬a8 v\/a3 v\/False
abbrev c29:=¬a13 v\/a3 v\/a10 v\/a21 v\/a22 v\/a23 v\/False
abbrev c33:=¬a21 v\/¬a7 v\/a10 v\/False
abbrev c35:=¬a20 v\/¬a18 v\/a3 v\/a7 v\/a24 v\/False
abbrev c43:=¬a25 v\/¬a19 v\/¬a18 v\/¬a4 v\/a11 v\/a27 v\/False
abbrev c49:=¬a8 v\/a23 v\/False
abbrev c59:=¬a26 v\/¬a18 v\/a20 v\/a24 v\/False
abbrev c61:=¬a9 v\/a3 v\/a7 v\/a10 v\/a11 v\/a12 v\/False
abbrev c66:=¬a23 v\/¬a9 v\/a3 v\/a7 v\/False
abbrev c72:=¬a28 v\/¬a9 v\/a3 v\/False
abbrev c74:=a3 v\/a10 v\/a21 v\/a23 v\/a29 v\/False
abbrev c77:=¬a22 v\/¬a19 v\/a3 v\/False
abbrev c80:=¬a7 v\/a3 v\/False
abbrev c82:=a3 v\/False
abbrev c89:=¬a23 v\/a9 v\/False
abbrev c91:=a9 v\/False
abbrev c93:=a19 v\/False
abbrev c95:=a10 v\/False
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
 b13:c13 v
 b26:c26 v
 b28:c28 v
 b34:c34 v
 b40:c40 v
 b44:c44 v
 b65:c65 v
 b67:c67 v
 b69:c69 v
 b71:c71 v
 b73:c73 v
 b76:c76 v
 b85:c85 v
 b88:c88 v
 b92:c92 v
 b94:c94 v
private theorem aux13 (v:Vars):c13 v:=by
 classical
 by_contra bad
 simp only [c13,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h0;omega
 have r1:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h1;omega
 have r2:0<=3+v.f:=by unfold a9 at h2;omega
 have r3:0<=2+(-2)*v.a+v.b+4*v.d:=by unfold a6 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h4;omega
 have r5:0<=2*v.a+(-1)*v.b:=by unfold a1 at h5;omega
 have r6:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h6;omega
 have r7:0<=(-2)+(-1)*v.b:=by unfold a19 at h7;omega
 have impossible:(0:ℤ)<=(-49630354):=by linear_combination r0+149722728*r1+74861366*r2+18715339*r3+240480587*r4+18715339*r5+2*r6+128835494*r7
 omega
private theorem aux26 (v:Vars):c26 v:=by
 classical
 by_contra bad
 simp only [c26,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=v.d:=by unfold a18 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h1;omega
 have r2:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h2;omega
 have r3:0<=(-2)+(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g:=by unfold a13 at h3;omega
 have r4:0<=(-5)+(-1)*v.f:=by unfold a8 at h4;omega
 have r5:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h5;omega
 have r6:0<=2+(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h7;omega
 have r8:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h8;omega
 have impossible:(0:ℤ)<=(-3512094):=by linear_combination 149722712*r0+2*r1+299445456*r2+64417747*r3+236783750*r4+128835494*r5+64417747*r6+609796668*r7+4*r8
 omega
private theorem aux28 (v:Vars):c28 v:=by
 classical
 by_contra bad
 simp only [c28,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h0;omega
 have r1:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h1;omega
 have r2:0<=(-2)+(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g:=by unfold a13 at h2;omega
 have r3:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h3;omega
 have r4:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h4;omega
 have r5:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h5;omega
 have r6:0<=(-1)+v.a:=by unfold a21 at h6;omega
 have r7:0<=1+v.e+(-1)*v.g:=by unfold a22 at h7;omega
 have r8:0<=(-1)*v.d:=by unfold a23 at h8;omega
 have impossible:(0:ℤ)<=(-74861380):=by linear_combination r0+149722728*r1+74861366*r2+240480587*r3+2*r4+128835494*r5+41774476*r6+299445464*r7+74861376*r8
 omega
private theorem aux34 (v:Vars):c34 v:=by
 classical
 by_contra bad
 simp only [c34,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=3+4*v.a+(-2)*v.d+4*v.e+(-1)*v.f+(-4)*v.g:=by unfold a20 at h0;omega
 have r1:0<=v.d:=by unfold a18 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h4;omega
 have r5:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h5;omega
 have r6:0<=(-1)+(-1)*v.b:=by unfold a7 at h6;omega
 have r7:0<=1+(-1)*v.a+v.d+(-1)*v.e+v.f+v.g:=by unfold a24 at h7;omega
 have impossible:(0:ℤ)<=(-24399346):=by linear_combination 74861366*r0+74861336*r1+3*r2+449168184*r3+721441761*r4+6*r5+386506482*r6+299445464*r7
 omega
private theorem aux40 (v:Vars):c40 v:=by
 classical
 by_contra bad
 simp only [c40,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h0;omega
 have r1:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h1;omega
 have r2:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h2;omega
 have r3:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h3;omega
 have r4:0<=(-1)+(-1)*v.b:=by unfold a7 at h4;omega
 have r5:0<=(-1)*v.d:=by unfold a23 at h5;omega
 have r6:0<=4+4*v.a+(-2)*v.d+4*v.e+(-1)*v.f+(-4)*v.g:=by unfold a25 at h6;omega
 have r7:0<=(-3)+(-3)*v.a+2*v.d+(-3)*v.e+v.f+3*v.g:=by unfold a26 at h7;omega
 have impossible:(0:ℤ)<=(-182809636):=by linear_combination r0+149722728*r1+240480587*r2+2*r3+128835494*r4+74861376*r5+224584098*r6+299445464*r7
 omega
private theorem aux44 (v:Vars):c44 v:=by
 classical
 by_contra bad
 simp only [c44,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-3)+(-5)*v.a+v.b+2*v.d+(-3)*v.e+v.f+3*v.g:=by unfold a27 at h0;omega
 have r1:0<=v.d:=by unfold a18 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=2+(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h5;omega
 have r6:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h6;omega
 have r7:0<=(-1)+(-1)*v.b:=by unfold a7 at h7;omega
 have r8:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h8;omega
 have impossible:(0:ℤ)<=(-231608328):=by linear_combination 299445464*r0+374306760*r1+7*r2+1048059096*r3+224584098*r4+2132532305*r5+14*r6+3512066*r7+748613660*r8
 omega
private theorem aux65 (v:Vars):c65 v:=by
 classical
 by_contra bad
 simp only [c65,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,_⟩
 have r0:0<=(-1)+v.d:=by unfold a23 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h1;omega
 have r2:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h2;omega
 have r3:0<=3+v.f:=by unfold a9 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h4;omega
 have r5:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h5;omega
 have r6:0<=(-1)+(-1)*v.b:=by unfold a7 at h6;omega
 have impossible:(0:ℤ)<=(-33086894):=by linear_combination 74861356*r0+r1+149722728*r2+74861366*r3+240480587*r4+2*r5+128835494*r6
 omega
private theorem aux67 (v:Vars):c67 v:=by
 classical
 by_contra bad
 simp only [c67,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,_⟩
 have r0:0<=(-2)*v.a+v.b:=by unfold a10 at h0;omega
 have r1:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h1;omega
 have r2:0<=2*v.a+(-1)*v.b:=by unfold a1 at h2;omega
 have r3:0<=(-3)+v.b+(-2)*v.c:=by unfold a28 at h3;omega
 have raw0:0<=3+(-2)*v.a+2*v.c:=by linear_combination 1*r1+1*r0
 have round0:0<=1+(-1)*v.a+v.c:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r2+r3+2*round0
 omega
private theorem aux69 (v:Vars):c69 v:=by
 classical
 by_contra bad
 simp only [c69,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=2+(-1)*v.b+2*v.c:=by unfold a28 at h0;omega
 have r1:0<=(-1)*v.a:=by unfold a21 at h1;omega
 have r2:0<=v.d:=by unfold a18 at h2;omega
 have r3:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h3;omega
 have r4:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a16 at h4;omega
 have r5:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h5;omega
 have r6:0<=3+v.f:=by unfold a9 at h6;omega
 have r7:0<=2*v.a+(-1)*v.b:=by unfold a1 at h7;omega
 have impossible:(0:ℤ)<=(-69870639):=by linear_combination 240480587*r0+257670964*r1+74861360*r2+r3+8*r4+149722720*r5+74861364*r6+128835486*r7
 omega
private theorem aux71 (v:Vars):c71 v:=by
 classical
 by_contra bad
 simp only [c71,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=2+(-1)*v.b+2*v.c:=by unfold a28 at h0;omega
 have r1:0<=v.d:=by unfold a18 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=(-2)+(-4)*v.a+2*v.d+(-4)*v.e+v.f+4*v.g:=by unfold a13 at h4;omega
 have r5:0<=2+(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h5;omega
 have r6:0<=2*v.a+(-1)*v.b:=by unfold a1 at h6;omega
 have r7:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h7;omega
 have r8:0<=(-1)+v.a:=by unfold a21 at h8;omega
 have impossible:(0:ℤ)<=(-186506473):=by linear_combination 315341953*r0+74861356*r1+r2+149722728*r3+37430683*r4+37430683*r5+53974128*r6+2*r7+41774476*r8
 omega
private theorem aux73 (v:Vars):c73 v:=by
 classical
 by_contra bad
 simp only [c73,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h0;omega
 have r1:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h1;omega
 have r2:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h2;omega
 have r3:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h3;omega
 have r4:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h4;omega
 have r5:0<=(-1)+v.a:=by unfold a21 at h5;omega
 have r6:0<=(-1)*v.d:=by unfold a23 at h6;omega
 have r7:0<=2+(-4)*v.a+2*v.d+v.f:=by unfold a29 at h7;omega
 have impossible:(0:ℤ)<=(-74861380):=by linear_combination r0+149722728*r1+240480587*r2+2*r3+128835494*r4+41774476*r5+74861376*r6+74861366*r7
 omega
private theorem aux76 (v:Vars):c76 v:=by
 classical
 by_contra bad
 simp only [c76,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-2)+(-1)*v.e+v.g:=by unfold a22 at h0;omega
 have r1:0<=1+v.b:=by unfold a19 at h1;omega
 have r2:0<=v.d:=by unfold a18 at h2;omega
 have r3:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h3;omega
 have r4:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h4;omega
 have r5:0<=2+(-4)*v.c+(-2)*v.d+4*v.e+v.f+(-4)*v.g:=by unfold a4 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=1+2*v.d+4*v.e+(-1)*v.f:=by unfold a3 at h7;omega
 have impossible:(0:ℤ)<=(-33086904):=by linear_combination 299445464*r0+20887238*r1+224584088*r2+r3+149722728*r4+74861366*r5+390203319*r6+2*r7
 omega
private theorem aux85 (v:Vars):c85 v:=by
 classical
 by_contra bad
 simp only [c85,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.d:=by unfold a18 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a16 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=(-2)+(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h5;omega
 have r6:0<=4+v.f:=by unfold a8 at h6;omega
 have r7:0<=(-1)+v.a:=by unfold a21 at h7;omega
 have impossible:(0:ℤ)<=(-153234822):=by linear_combination 278558206*r0+2*r1+257670988*r2+41774468*r3+64417743*r4+480961174*r5+85304985*r6+257670988*r7
 omega
private theorem aux88 (v:Vars):c88 v:=by
 classical
 by_contra bad
 simp only [c88,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)+v.d:=by unfold a23 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a16 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=7+2*v.a+(-1)*v.b+2*v.f:=by unfold a5 at h4;omega
 have r5:0<=(-2)+(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-4)+(-1)*v.f:=by unfold a9 at h7;omega
 have impossible:(0:ℤ)<=(-132347566):=by linear_combination 353419562*r0+3*r1+257670988*r2+191497196*r3+128835494*r4+64417741*r5+721441761*r6+97504637*r7
 omega
private theorem aux92 (v:Vars):c92 v:=by
 classical
 by_contra bad
 simp only [c92,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=v.d:=by unfold a18 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a16 at h2;omega
 have r3:0<=2*v.b+(-1)*v.c+(-1)*v.e+v.h:=by unfold a14 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h4;omega
 have r5:0<=2*v.a+(-1)*v.b:=by unfold a1 at h5;omega
 have r6:0<=4+v.f:=by unfold a8 at h6;omega
 have r7:0<=(-2)+(-1)*v.b:=by unfold a19 at h7;omega
 have impossible:(0:ℤ)<=(-12199652):=by linear_combination 74861360*r0+r1+8*r2+149722720*r3+240480587*r4+4*r5+74861364*r6+128835482*r7
 omega
private theorem aux94 (v:Vars):c94 v:=by
 classical
 by_contra bad
 simp only [c94,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=1+v.b:=by unfold a19 at h0;omega
 have r1:0<=v.d:=by unfold a18 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.c+(-74861360)*v.d+149722720*v.e+(-74861364)*v.f+(-149722728)*v.h:=by unfold a17 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.c+v.h:=by unfold a16 at h3;omega
 have r4:0<=(-2)*v.b+v.c+v.e+(-1)*v.h:=by unfold a15 at h4;omega
 have r5:0<=(-2)+(-2)*v.d+(-4)*v.e+v.f:=by unfold a3 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.c:=by unfold a2 at h6;omega
 have r7:0<=(-1)+2*v.a+(-1)*v.b:=by unfold a10 at h7;omega
 have impossible:(0:ℤ)<=(-33086902):=by linear_combination 320332702*r0+224584088*r1+r2+299445464*r3+149722736*r4+74861364*r5+240480587*r6+149722732*r7
 omega
theorem p11 (v:Vars) (_:Base v):c11 v:=by
 unfold c11 a1 a6 a18
 omega
theorem p17 (v:Vars) (_:Base v):c17 v:=by
 unfold c17 a5 a9 a10
 omega
theorem p19 (v:Vars) (_:Base v):c19 v:=by
 unfold c19 a2 a4 a7 a9 a10 a13
 omega
theorem p21 (v:Vars) (_:Base v):c21 v:=by
 unfold c21 a2 a4 a9 a11 a13 a19
 omega
theorem p23 (v:Vars) (_:Base v):c23 v:=by
 unfold c23 a13 a20
 omega
theorem p24 (v:Vars) (_:Base v):c24 v:=by
 unfold c24 a12 a15 a16 a20
 omega
theorem p32 (v:Vars) (_:Base v):c32 v:=by
 unfold c32 a7 a10 a21
 omega
theorem p36 (v:Vars) (_:Base v):c36 v:=by
 unfold c36 a9 a13 a18 a24
 omega
theorem p42 (v:Vars) (_:Base v):c42 v:=by
 unfold c42 a2 a4 a11 a18 a19 a25 a27
 omega
theorem p48 (v:Vars) (_:Base v):c48 v:=by
 unfold c48 a5 a6 a8 a23
 omega
theorem p58 (v:Vars) (_:Base v):c58 v:=by
 unfold c58 a18 a20 a24 a26
 omega
theorem p62 (v:Vars) (_:Base v):c62 v:=by
 unfold c62 a2 a3 a4 a10 a13 a14 a17 a21 a23
 omega
theorem p64 (v:Vars) (_:Base v):c64 v:=by
 unfold c64 a3 a7 a12 a22 a23
 omega
theorem p75 (v:Vars) (_:Base v):c75 v:=by
 unfold c75 a13 a22 a29
 omega
theorem p78 (v:Vars) (_:Base v):c78 v:=by
 unfold c78 a7 a19
 omega
theorem p81 (v:Vars) (_:Base v):c81 v:=by
 unfold c81 a11 a19 a21
 omega
theorem p87 (v:Vars) (_:Base v):c87 v:=by
 unfold c87 a8 a9
 omega
theorem p20 (v:Vars) (b:Base v):c20 v:=by
 have:=b.b1
 have:=b.b3
 have:=p17 v b
 have:=p19 v b
 classical
 by_contra bad
 simp_all only [c20,c1,c3,c17,c19,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p22 (v:Vars) (b:Base v):c22 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b92
 have:=b.b3
 have:=p17 v b
 have:=p19 v b
 have:=b.b5
 have:=p21 v b
 classical
 by_contra bad
 simp_all only [c22,c4,c0,c11,c10,c9,c7,c1,c92,c3,c17,c19,c5,c21,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p25 (v:Vars) (b:Base v):c25 v:=by
 have:=p23 v b
 have:=b.b9
 have:=b.b8
 have:=b.b6
 have:=p24 v b
 classical
 by_contra bad
 simp_all only [c25,c23,c9,c8,c6,c24,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p27 (v:Vars) (b:Base v):c27 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b26
 have:=p25 v b
 classical
 by_contra bad
 simp_all only [c27,c4,c0,c11,c10,c7,c3,c2,c1,c26,c25,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p29 (v:Vars) (b:Base v):c29 v:=by
 have:=b.b10
 have:=b.b7
 have:=b.b1
 have:=b.b28
 classical
 by_contra bad
 simp_all only [c29,c10,c7,c1,c28,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p33 (v:Vars) (b:Base v):c33 v:=by
 have:=p32 v b
 classical
 by_contra bad
 simp_all only [c33,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p35 (v:Vars) (b:Base v):c35 v:=by
 have:=b.b10
 have:=b.b7
 have:=b.b1
 have:=b.b34
 classical
 by_contra bad
 simp_all only [c35,c10,c7,c1,c34,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p43 (v:Vars) (b:Base v):c43 v:=by
 have:=b.b1
 have:=p42 v b
 classical
 by_contra bad
 simp_all only [c43,c1,c42,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p49 (v:Vars) (b:Base v):c49 v:=by
 have:=b.b4
 have:=b.b3
 have:=p48 v b
 classical
 by_contra bad
 simp_all only [c49,c4,c3,c48,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p59 (v:Vars) (b:Base v):c59 v:=by
 have:=p58 v b
 classical
 by_contra bad
 simp_all only [c59,c58,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p61 (v:Vars) (b:Base v):c61 v:=by
 have:=b.b10
 have:=b.b7
 have:=b.b1
 have:=b.b65
 have:=b.b4
 have:=b.b0
 have:=b.b13
 have:=p11 v b
 have:=b.b2
 have:=b.b44
 have:=p43 v b
 have:=b.b6
 have:=p36 v b
 have:=p35 v b
 have:=p59 v b
 have:=b.b40
 classical
 by_contra bad
 simp_all only [c61,c10,c7,c1,c65,c4,c0,c13,c11,c2,c44,c43,c6,c36,c35,c59,c40,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p66 (v:Vars) (b:Base v):c66 v:=by
 have:=b.b10
 have:=b.b7
 have:=b.b1
 have:=b.b65
 classical
 by_contra bad
 simp_all only [c66,c10,c7,c1,c65,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p72 (v:Vars) (b:Base v):c72 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b7
 have:=b.b2
 have:=b.b9
 have:=b.b69
 have:=b.b71
 have:=p25 v b
 classical
 by_contra bad
 simp_all only [c72,c4,c0,c11,c10,c7,c2,c9,c69,c71,c25,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p74 (v:Vars) (b:Base v):c74 v:=by
 have:=b.b10
 have:=b.b7
 have:=b.b1
 have:=b.b73
 classical
 by_contra bad
 simp_all only [c74,c10,c7,c1,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p77 (v:Vars) (b:Base v):c77 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b76
 classical
 by_contra bad
 simp_all only [c77,c4,c0,c11,c10,c7,c2,c1,c76,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p80 (v:Vars) (b:Base v):c80 v:=by
 have:=b.b1
 have:=b.b0
 have:=p25 v b
 have:=b.b2
 have:=p20 v b
 have:=p72 v b
 have:=b.b67
 have:=p33 v b
 have:=p78 v b
 have:=p77 v b
 have:=p75 v b
 have:=p74 v b
 have:=b.b10
 have:=b.b7
 have:=p62 v b
 classical
 by_contra bad
 simp_all only [c80,c1,c0,c25,c2,c20,c72,c67,c33,c78,c77,c75,c74,c10,c7,c62,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p82 (v:Vars) (b:Base v):c82 v:=by
 have:=p25 v b
 have:=b.b1
 have:=b.b0
 have:=b.b2
 have:=p27 v b
 have:=p22 v b
 have:=p72 v b
 have:=b.b67
 have:=b.b4
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=b.b92
 have:=p77 v b
 have:=p80 v b
 have:=p66 v b
 have:=p29 v b
 have:=p64 v b
 have:=p61 v b
 have:=p81 v b
 classical
 by_contra bad
 simp_all only [c82,c25,c1,c0,c2,c27,c22,c72,c67,c4,c11,c10,c9,c7,c92,c77,c80,c66,c29,c64,c61,c81,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p89 (v:Vars) (b:Base v):c89 v:=by
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b88
 have:=p82 v b
 classical
 by_contra bad
 simp_all only [c89,c10,c9,c7,c3,c1,c88,c82,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p91 (v:Vars) (b:Base v):c91 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b3
 have:=p89 v b
 have:=p48 v b
 have:=b.b92
 have:=b.b8
 have:=p82 v b
 have:=p17 v b
 have:=b.b94
 classical
 by_contra bad
 simp_all only [c91,c4,c0,c11,c10,c9,c7,c1,c3,c89,c48,c92,c8,c82,c17,c94,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p93 (v:Vars) (b:Base v):c93 v:=by
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b92
 have:=p49 v b
 have:=p89 v b
 have:=p87 v b
 classical
 by_contra bad
 simp_all only [c93,c4,c0,c11,c10,c9,c7,c1,c92,c49,c89,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p95 (v:Vars) (b:Base v):c95 v:=by
 have:=p93 v b
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b8
 have:=p82 v b
 have:=b.b1
 have:=b.b94
 classical
 by_contra bad
 simp_all only [c95,c93,c4,c0,c11,c10,c9,c8,c82,c1,c94,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p97 (v:Vars) (b:Base v):c97 v:=by
 have:=p91 v b
 have:=b.b4
 have:=b.b0
 have:=p11 v b
 have:=b.b10
 have:=b.b9
 have:=b.b7
 have:=p82 v b
 have:=b.b1
 have:=p95 v b
 have:=b.b67
 have:=b.b69
 have:=b.b85
 have:=p87 v b
 simp_all only [c97,c91,c4,c0,c11,c10,c9,c7,c82,c1,c95,c67,c69,c85,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhalf0 zp__10 zhpr zho zhalf1 zp__6 zhe zhap:ℤ}
  (h0:(((2*zhalf0)+((-1)*zp__10))>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h2:(((((-2)*zho)+((-4)*zhalf1)+zp__6)>=2)\/((((-2)*zho)+((-4)*zhe)+(4*zhalf1)+((-4)*zhpr)+zp__6)>=(-2))))
  (h3:(((2*zhalf0)+((-1)*zp__10)+(2*zp__6))>=(-7)))
  (h4:((((-2)*zhalf0)+zp__10+(4*zho))>=(-2)))
  (h5:((zp__10>=0)\/(zp__6<=(-5))\/(zp__6>=(-3))\/(((2*zhalf0)+((-1)*zp__10))<=0)\/(((2*zhalf0)+((-1)*zp__10))>=2)))
  (h6:((((2*zho)+(4*zhe)+((-8)*zhalf1)+(4*zp__10)+zp__6)>=4)\/((((-4)*zhalf0)+(2*zho)+(4*zhe)+((-4)*zhalf1)+zp__6)>=2)))
  (h7:((((2*zhap)+(4*zp__10)+((-2)*zhpr))>=(2*zhalf1))/\(((2*zhap)+(4*zp__10)+((-2)*zhpr))=(2*zhalf1))))
  (h8:((2*zhap)>=((2*zhalf0)+((-2)*zp__10)+(2*zhpr))))
  : 0<=(775415904+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-69870625)*zp__10)+((-149722720)*zhalf1)+(149722728*zhap)):=by
  by_contra! bad
  let v:Vars := ⟨zhalf0,zp__10,zhpr,zho,zhalf1,zp__6,zhe,zhap⟩
  apply p97 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold c0 a1
    dsimp only [v]
    clear * - h0
    omega
  · unfold c1 a2
    dsimp only [v]
    clear * - h1
    omega
  · unfold c2 a3 a4
    dsimp only [v]
    clear * - h2
    omega
  · unfold c3 a5
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a6
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a7 a8 a9 a10 a11
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a12 a13
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a14
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a15
    dsimp only [v]
    clear * - h7
    omega
  · unfold c9 a16
    dsimp only [v]
    clear * - h8
    omega
  · unfold c10 a17
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux13 v
  ·exact aux26 v
  ·exact aux28 v
  ·exact aux34 v
  ·exact aux40 v
  ·exact aux44 v
  ·exact aux65 v
  ·exact aux67 v
  ·exact aux69 v
  ·exact aux71 v
  ·exact aux73 v
  ·exact aux76 v
  ·exact aux85 v
  ·exact aux88 v
  ·exact aux92 v
  ·exact aux94 v
end SquareAPCompactparu02c1
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactparu02c2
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
section
variable (v:Vars)
abbrev a1:=0<=1+2*v.a+(-1)*v.b
abbrev a2:=0<=1+(-1)*v.c
abbrev a3:=0<=3+(-1)*v.b+2*v.d
abbrev a4:=0<=1+(-1)*v.e
abbrev a5:=0<=8+2*v.a+(-1)*v.b+2*v.f
abbrev a6:=0<=1+(-2)*v.a+v.b+4*v.g
abbrev a7:=0<=(-4)*v.b+(-1)*v.f+(-2)*v.g+(-4)*v.h+8*v.i
abbrev a8:=0<=(-1)+(-1)*v.a+(-1)*v.b+v.i
abbrev a9:=0<=(-1)+(-2)*v.a+v.b+v.c+4*v.g+8*v.h
abbrev a10:=0<=(-2)+(-4)*v.a+v.f+2*v.g+4*v.h+(-4)*v.i
abbrev a11:=0<=4*v.b+v.f+2*v.g+4*v.h+(-8)*v.i
abbrev a12:=0<=v.e+(-1)*v.j
abbrev a13:=0<=v.d+(-2)*v.i
abbrev a16:=0<=v.b+(-2)*v.i+(-1)*v.j+v.l
abbrev a17:=0<=(-1)*v.g+(-2)*v.h+(-1)*v.k+v.l
abbrev a19:=0<=(-1)*v.b+2*v.i+v.j+(-1)*v.l
abbrev a20:=0<=(-1)*v.b+(-1)*v.g+(-2)*v.h+2*v.i+v.j+(-1)*v.k
abbrev a21:=0<=(-8)*v.h+v.j
abbrev a22:=0<=(-4)*v.g+(-1)*v.j+v.m
abbrev a23:=0<=4*v.g+v.j+(-1)*v.m
abbrev a24:=0<=v.n
abbrev a25:=0<=(-1)+(-2)*v.a+v.b+(-4)*v.g+(-8)*v.h+v.j+2*v.l+v.m+(-1)*v.n
abbrev a26:=0<=1+2*v.a+(-1)*v.b+(-4)*v.g+(-8)*v.h+4*v.k+(-1)*v.n
abbrev a27:=0<=2+4*v.a+(-2)*v.b+(-1)*v.j+4*v.k+(-2)*v.l+(-1)*v.m
abbrev a28:=0<=(-2)+(-4)*v.a+2*v.b+v.j+(-4)*v.k+2*v.l+v.m
abbrev a31:=0<=2*v.b+(-1)*v.d+(-1)*v.i+v.o
abbrev a32:=0<=(-1)*v.a+v.b+(-1)*v.d+v.o
abbrev a33:=0<=v.a+(-1)*v.b+v.d+(-1)*v.o
abbrev a34:=0<=(-850277265)+69870625*v.b+(-331238446)*v.d+(-74861364)*v.f+(-74861360)*v.g+149722720*v.i+(-149722728)*v.o
abbrev a35:=0<=(-1)*v.h
abbrev a36:=0<=(-1)+v.g+2*v.h
abbrev a37:=0<=4+v.f
abbrev a38:=0<=v.h
abbrev a39:=0<=1+v.d+(-2)*v.i
abbrev a40:=0<=(-1)*v.g
abbrev a41:=0<=4+2*v.a+(-1)*v.b+v.f
abbrev a42:=0<=(-1)+(-1)*v.a
abbrev a43:=0<=1+v.o
abbrev a44:=0<=(-1)+(-2)*v.a+4*v.b+v.f+5*v.g+10*v.h+(-6)*v.i
abbrev a45:=0<=(-1)+2*v.a+(-7)*v.b+(-2)*v.f+(-6)*v.g+(-12)*v.h+12*v.i
abbrev a48:=0<=(-5)+(-1)*v.b+(-2)*v.f+(-1)*v.g+(-2)*v.h+2*v.i
abbrev a49:=0<=(-7)+(-2)*v.a+v.b+(-2)*v.f
abbrev a50:=0<=214+(-6)*v.a+(-14)*v.b+84*v.d+20*v.f+20*v.g+5*v.h+(-40)*v.i+36*v.o
abbrev a52:=0<=(-8)+(-2)*v.a+v.b+(-2)*v.f
abbrev a54:=0<=2+v.d+(-2)*v.i
abbrev a55:=0<=(-2)+4*v.a+(-1)*v.f+(-2)*v.g+(-4)*v.h+4*v.i
abbrev a56:=0<=(-1)*v.a+(-1)*v.b+v.i
abbrev a57:=0<=(-1)*v.a
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/False
abbrev c6:=a7 v\/a8 v\/False
abbrev c7:=a9 v\/False
abbrev c8:=a10 v\/a11 v\/False
abbrev c9:=a12 v\/a13 v\/False
abbrev c12:=a16 v\/a17 v\/a20 v\/False
abbrev c13:=a19 v\/a20 v\/False
abbrev c14:=a16 v\/a17 v\/False
abbrev c15:=a21 v\/a22 v\/False
abbrev c16:=a21 v\/a23 v\/False
abbrev c17:=a24 v\/False
abbrev c18:=a25 v\/a28 v\/False
abbrev c19:=a26 v\/a27 v\/False
abbrev c22:=a31 v\/False
abbrev c23:=a32 v\/False
abbrev c24:=a33 v\/False
abbrev c25:=a34 v\/False
abbrev c30:=¬a34 v\/¬a32 v\/¬a13 v\/¬a7 v\/¬a6 v\/¬a5 v\/¬a3 v\/a10 v\/a35 v\/False
abbrev c33:=¬a36 v\/¬a35 v\/¬a34 v\/¬a32 v\/¬a11 v\/¬a5 v\/¬a3 v\/a10 v\/a37 v\/False
abbrev c35:=¬a37 v\/¬a35 v\/¬a34 v\/¬a33 v\/¬a31 v\/¬a13 v\/¬a9 v\/¬a7 v\/¬a5 v\/¬a2 v\/False
abbrev c39:=¬a34 v\/¬a32 v\/¬a11 v\/¬a5 v\/¬a3 v\/¬a1 v\/a38 v\/a39 v\/a40 v\/False
abbrev c47:=¬a35 v\/¬a34 v\/¬a32 v\/¬a7 v\/¬a3 v\/¬a1 v\/a39 v\/a44 v\/a45 v\/False
abbrev c49:=¬a44 v\/¬a40 v\/¬a35 v\/¬a34 v\/¬a32 v\/¬a7 v\/¬a3 v\/¬a1 v\/a13 v\/False
abbrev c61:=¬a45 v\/¬a32 v\/¬a11 v\/¬a9 v\/¬a5 v\/¬a3 v\/¬a2 v\/a43 v\/False
abbrev c66:=¬a43 v\/¬a40 v\/¬a35 v\/¬a34 v\/¬a33 v\/¬a11 v\/¬a9 v\/¬a2 v\/a13 v\/a52 v\/False
abbrev c81:=¬a43 v\/¬a40 v\/¬a35 v\/¬a34 v\/¬a33 v\/¬a11 v\/¬a9 v\/¬a5 v\/¬a2 v\/a13 v\/False
abbrev c86:=¬a35 v\/¬a34 v\/¬a32 v\/¬a11 v\/¬a3 v\/¬a1 v\/a40 v\/a49 v\/a54 v\/False
abbrev c91:=¬a35 v\/¬a34 v\/¬a32 v\/¬a11 v\/¬a5 v\/¬a3 v\/¬a1 v\/a54 v\/a55 v\/False
abbrev c93:=¬a55 v\/¬a49 v\/¬a35 v\/¬a34 v\/¬a32 v\/¬a3 v\/¬a1 v\/a48 v\/False
abbrev c104:=¬a43 v\/¬a37 v\/¬a35 v\/¬a34 v\/¬a11 v\/¬a3 v\/a13 v\/a40 v\/False
abbrev c106:=¬a28 v\/¬a27 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a16 v\/False
abbrev c108:=¬a41 v\/¬a34 v\/¬a32 v\/¬a31 v\/¬a26 v\/¬a24 v\/¬a23 v\/¬a19 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a3 v\/¬a1 v\/a27 v\/a35 v\/False
abbrev c111:=¬a41 v\/¬a34 v\/¬a32 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a19 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a3 v\/¬a1 v\/a35 v\/a57 v\/False
abbrev c115:=¬a34 v\/¬a32 v\/¬a26 v\/¬a24 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a6 v\/¬a4 v\/¬a3 v\/¬a1 v\/a35 v\/a42 v\/False
abbrev c118:=¬a34 v\/¬a32 v\/¬a27 v\/¬a22 v\/¬a20 v\/¬a16 v\/¬a11 v\/¬a6 v\/¬a3 v\/¬a1 v\/a35 v\/a42 v\/False
abbrev c124:=¬a34 v\/¬a32 v\/¬a27 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a11 v\/¬a6 v\/¬a3 v\/¬a1 v\/a35 v\/a42 v\/False
abbrev c26:=¬a33 v\/¬a31 v\/¬a10 v\/a11 v\/False
abbrev c28:=¬a33 v\/¬a31 v\/¬a8 v\/False
abbrev c29:=¬a33 v\/¬a31 v\/¬a10 v\/¬a7 v\/False
abbrev c32:=¬a9 v\/¬a5 v\/¬a2 v\/a36 v\/a37 v\/False
abbrev c37:=¬a21 v\/¬a12 v\/¬a4 v\/a35 v\/False
abbrev c41:=¬a5 v\/¬a1 v\/a41 v\/False
abbrev c43:=¬a41 v\/¬a39 v\/¬a32 v\/¬a9 v\/¬a7 v\/¬a3 v\/¬a2 v\/a42 v\/a43 v\/False
abbrev c45:=¬a42 v\/¬a11 v\/¬a3 v\/¬a1 v\/a10 v\/a13 v\/False
abbrev c59:=¬a49 v\/¬a40 v\/¬a35 v\/¬a7 v\/¬a1 v\/a45 v\/False
abbrev c79:=¬a52 v\/¬a41 v\/¬a32 v\/¬a3 v\/a43 v\/False
abbrev c88:=¬a49 v\/¬a35 v\/¬a32 v\/¬a31 v\/¬a7 v\/¬a3 v\/¬a1 v\/a48 v\/a50 v\/False
abbrev c89:=¬a48 v\/¬a38 v\/¬a32 v\/¬a11 v\/¬a3 v\/a40 v\/a43 v\/a52 v\/False
abbrev c95:=¬a54 v\/¬a50 v\/¬a49 v\/¬a38 v\/¬a32 v\/¬a7 v\/¬a1 v\/a10 v\/a43 v\/False
abbrev c97:=¬a54 v\/¬a38 v\/¬a32 v\/¬a7 v\/¬a1 v\/a40 v\/a43 v\/a49 v\/a56 v\/False
abbrev c101:=¬a56 v\/¬a54 v\/¬a32 v\/¬a3 v\/a42 v\/a43 v\/False
abbrev c110:=¬a19 v\/¬a17 v\/a20 v\/False
abbrev c113:=¬a57 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a19 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a1 v\/a10 v\/a35 v\/False
abbrev c27:=a11 v\/False
abbrev c31:=¬a13 v\/a35 v\/False
abbrev c34:=¬a35 v\/a37 v\/False
abbrev c36:=¬a13 v\/False
abbrev c46:=¬a42 v\/False
abbrev c50:=¬a44 v\/¬a40 v\/¬a35 v\/False
abbrev c60:=¬a49 v\/¬a40 v\/¬a35 v\/a45 v\/False
abbrev c67:=¬a43 v\/¬a40 v\/¬a35 v\/a52 v\/False
abbrev c78:=¬a49 v\/¬a40 v\/¬a35 v\/a52 v\/False
abbrev c82:=¬a43 v\/¬a40 v\/¬a35 v\/False
abbrev c85:=¬a40 v\/¬a35 v\/False
abbrev c90:=¬a48 v\/¬a38 v\/a40 v\/a43 v\/a52 v\/False
abbrev c94:=¬a55 v\/¬a49 v\/¬a35 v\/a48 v\/False
abbrev c96:=¬a49 v\/¬a38 v\/¬a35 v\/a43 v\/False
abbrev c102:=¬a38 v\/¬a35 v\/a43 v\/False
abbrev c103:=¬a35 v\/a43 v\/False
abbrev c105:=¬a35 v\/False
abbrev c107:=¬a28 v\/¬a27 v\/¬a19 v\/¬a16 v\/False
abbrev c109:=¬a19 v\/a27 v\/False
abbrev c114:=a20 v\/False
abbrev c116:=¬a26 v\/¬a20 v\/False
abbrev c119:=¬a27 v\/¬a20 v\/¬a16 v\/False
private abbrev c131 (v:Vars):Prop:=False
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
 b12:c12 v
 b13:c13 v
 b14:c14 v
 b15:c15 v
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b22:c22 v
 b23:c23 v
 b24:c24 v
 b25:c25 v
 b30:c30 v
 b33:c33 v
 b35:c35 v
 b39:c39 v
 b47:c47 v
 b49:c49 v
 b61:c61 v
 b66:c66 v
 b81:c81 v
 b86:c86 v
 b91:c91 v
 b93:c93 v
 b104:c104 v
 b106:c106 v
 b108:c108 v
 b111:c111 v
 b115:c115 v
 b118:c118 v
 b124:c124 v
theorem p26 (v:Vars) (_:Base v):c26 v:=by
 unfold c26 a10 a11 a31 a33
 omega
theorem p28 (v:Vars) (_:Base v):c28 v:=by
 unfold c28 a8 a31 a33
 omega
theorem p29 (v:Vars) (_:Base v):c29 v:=by
 unfold c29 a7 a10 a31 a33
 omega
theorem p32 (v:Vars) (_:Base v):c32 v:=by
 unfold c32 a2 a5 a9 a36 a37
 omega
theorem p37 (v:Vars) (_:Base v):c37 v:=by
 unfold c37 a4 a12 a21 a35
 omega
theorem p41 (v:Vars) (_:Base v):c41 v:=by
 unfold c41 a1 a5 a41
 omega
theorem p43 (v:Vars) (_:Base v):c43 v:=by
 unfold c43 a2 a3 a7 a9 a32 a39 a41 a42 a43
 omega
theorem p45 (v:Vars) (_:Base v):c45 v:=by
 unfold c45 a1 a3 a10 a11 a13 a42
 omega
theorem p59 (v:Vars) (_:Base v):c59 v:=by
 unfold c59 a1 a7 a35 a40 a45 a49
 omega
theorem p79 (v:Vars) (_:Base v):c79 v:=by
 unfold c79 a3 a32 a41 a43 a52
 omega
theorem p88 (v:Vars) (_:Base v):c88 v:=by
 unfold c88 a1 a3 a7 a31 a32 a35 a48 a49 a50
 omega
theorem p89 (v:Vars) (_:Base v):c89 v:=by
 unfold c89 a3 a11 a32 a38 a40 a43 a48 a52
 omega
theorem p95 (v:Vars) (_:Base v):c95 v:=by
 unfold c95 a1 a7 a10 a32 a38 a43 a49 a50 a54
 omega
theorem p97 (v:Vars) (_:Base v):c97 v:=by
 unfold c97 a1 a7 a32 a38 a40 a43 a49 a54 a56
 omega
theorem p101 (v:Vars) (_:Base v):c101 v:=by
 unfold c101 a3 a32 a42 a43 a54 a56
 omega
theorem p110 (v:Vars) (_:Base v):c110 v:=by
 unfold c110 a17 a19 a20
 omega
theorem p113 (v:Vars) (_:Base v):c113 v:=by
 unfold c113 a1 a4 a10 a11 a12 a19 a23 a24 a25 a35 a57
 omega
theorem p27 (v:Vars) (b:Base v):c27 v:=by
 have:=b.b24
 have:=b.b22
 have:=b.b8
 have:=p26 v b
 classical
 by_contra bad
 simp_all only [c27,c24,c22,c8,c26,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p31 (v:Vars) (b:Base v):c31 v:=by
 have:=b.b25
 have:=b.b23
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=p29 v b
 have:=b.b30
 classical
 by_contra bad
 simp_all only [c31,c25,c23,c24,c22,c28,c6,c5,c4,c2,c29,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p34 (v:Vars) (b:Base v):c34 v:=by
 have:=b.b7
 have:=b.b4
 have:=b.b1
 have:=p32 v b
 have:=b.b25
 have:=b.b23
 have:=p27 v b
 have:=b.b2
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=p29 v b
 have:=b.b33
 classical
 by_contra bad
 simp_all only [c34,c7,c4,c1,c32,c25,c23,c27,c2,c24,c22,c28,c6,c29,c33,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p36 (v:Vars) (b:Base v):c36 v:=by
 have:=p31 v b
 have:=p34 v b
 have:=b.b25
 have:=b.b24
 have:=b.b22
 have:=b.b7
 have:=p28 v b
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b35
 classical
 by_contra bad
 simp_all only [c36,c31,c34,c25,c24,c22,c7,c28,c6,c4,c1,c35,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p46 (v:Vars) (b:Base v):c46 v:=by
 have:=p27 v b
 have:=b.b2
 have:=b.b0
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=p29 v b
 have:=p36 v b
 have:=p45 v b
 classical
 by_contra bad
 simp_all only [c46,c27,c2,c0,c24,c22,c28,c6,c29,c36,c45,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p50 (v:Vars) (b:Base v):c50 v:=by
 have:=b.b25
 have:=b.b23
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=b.b2
 have:=b.b0
 have:=p36 v b
 have:=b.b49
 classical
 by_contra bad
 simp_all only [c50,c25,c23,c24,c22,c28,c6,c2,c0,c36,c49,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p60 (v:Vars) (b:Base v):c60 v:=by
 have:=b.b0
 have:=p59 v b
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c60,c0,c59,c24,c22,c28,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p67 (v:Vars) (b:Base v):c67 v:=by
 have:=b.b25
 have:=b.b24
 have:=p27 v b
 have:=b.b7
 have:=b.b1
 have:=p36 v b
 have:=b.b66
 classical
 by_contra bad
 simp_all only [c67,c25,c24,c27,c7,c1,c36,c66,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p78 (v:Vars) (b:Base v):c78 v:=by
 have:=p60 v b
 have:=b.b23
 have:=p27 v b
 have:=b.b7
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p67 v b
 have:=b.b61
 classical
 by_contra bad
 simp_all only [c78,c60,c23,c27,c7,c4,c2,c1,c67,c61,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p82 (v:Vars) (b:Base v):c82 v:=by
 have:=b.b25
 have:=b.b24
 have:=p27 v b
 have:=b.b7
 have:=b.b4
 have:=b.b1
 have:=p36 v b
 have:=b.b81
 classical
 by_contra bad
 simp_all only [c82,c25,c24,c27,c7,c4,c1,c36,c81,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p85 (v:Vars) (b:Base v):c85 v:=by
 have:=b.b25
 have:=b.b23
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=b.b2
 have:=b.b0
 have:=b.b4
 have:=p41 v b
 have:=b.b7
 have:=b.b1
 have:=p46 v b
 have:=p82 v b
 have:=p43 v b
 have:=p50 v b
 have:=b.b47
 have:=p27 v b
 have:=b.b61
 classical
 by_contra bad
 simp_all only [c85,c25,c23,c24,c22,c28,c6,c2,c0,c4,c41,c7,c1,c46,c82,c43,c50,c47,c27,c61,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p90 (v:Vars) (b:Base v):c90 v:=by
 have:=b.b23
 have:=b.b2
 have:=p89 v b
 have:=p27 v b
 classical
 by_contra bad
 simp_all only [c90,c23,c2,c89,c27,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p94 (v:Vars) (b:Base v):c94 v:=by
 have:=b.b25
 have:=b.b23
 have:=b.b2
 have:=b.b0
 have:=b.b93
 classical
 by_contra bad
 simp_all only [c94,c25,c23,c2,c0,c93,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p96 (v:Vars) (b:Base v):c96 v:=by
 have:=b.b25
 have:=b.b23
 have:=p27 v b
 have:=b.b4
 have:=b.b2
 have:=b.b0
 have:=p41 v b
 have:=p79 v b
 have:=p78 v b
 have:=p90 v b
 have:=p94 v b
 have:=b.b91
 have:=b.b22
 have:=b.b24
 have:=p28 v b
 have:=b.b6
 have:=p88 v b
 have:=p29 v b
 have:=p95 v b
 classical
 by_contra bad
 simp_all only [c96,c25,c23,c27,c4,c2,c0,c41,c79,c78,c90,c94,c91,c22,c24,c28,c6,c88,c29,c95,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p102 (v:Vars) (b:Base v):c102 v:=by
 have:=b.b25
 have:=b.b23
 have:=p27 v b
 have:=b.b2
 have:=b.b0
 have:=p85 v b
 have:=p96 v b
 have:=b.b86
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=p97 v b
 have:=p46 v b
 have:=p101 v b
 classical
 by_contra bad
 simp_all only [c102,c25,c23,c27,c2,c0,c85,c96,c86,c24,c22,c28,c6,c97,c46,c101,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p103 (v:Vars) (b:Base v):c103 v:=by
 have:=b.b4
 have:=b.b0
 have:=p41 v b
 have:=b.b25
 have:=b.b23
 have:=p27 v b
 have:=b.b2
 have:=p102 v b
 have:=p85 v b
 have:=b.b39
 have:=b.b7
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=b.b1
 have:=p46 v b
 have:=p43 v b
 classical
 by_contra bad
 simp_all only [c103,c4,c0,c41,c25,c23,c27,c2,c102,c85,c39,c7,c24,c22,c28,c6,c1,c46,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p105 (v:Vars) (b:Base v):c105 v:=by
 have:=p103 v b
 have:=p34 v b
 have:=b.b25
 have:=p27 v b
 have:=b.b2
 have:=p36 v b
 have:=p85 v b
 have:=b.b104
 classical
 by_contra bad
 simp_all only [c105,c103,c34,c25,c27,c2,c36,c85,c104,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p107 (v:Vars) (b:Base v):c107 v:=by
 have:=p36 v b
 have:=b.b9
 have:=b.b3
 have:=p105 v b
 have:=p37 v b
 have:=b.b16
 have:=b.b15
 have:=b.b106
 classical
 by_contra bad
 simp_all only [c107,c36,c9,c3,c105,c37,c16,c15,c106,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p109 (v:Vars) (b:Base v):c109 v:=by
 have:=p36 v b
 have:=b.b9
 have:=b.b3
 have:=p105 v b
 have:=p37 v b
 have:=b.b4
 have:=b.b0
 have:=p41 v b
 have:=b.b25
 have:=b.b23
 have:=b.b22
 have:=b.b19
 have:=b.b17
 have:=p27 v b
 have:=b.b2
 have:=b.b108
 have:=b.b16
 classical
 by_contra bad
 simp_all only [c109,c36,c9,c3,c105,c37,c4,c0,c41,c25,c23,c22,c19,c17,c27,c2,c108,c16,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p114 (v:Vars) (b:Base v):c114 v:=by
 have:=b.b4
 have:=b.b0
 have:=p41 v b
 have:=b.b25
 have:=b.b23
 have:=b.b13
 have:=p109 v b
 have:=p110 v b
 have:=b.b12
 have:=p107 v b
 have:=b.b18
 have:=b.b17
 have:=p36 v b
 have:=b.b9
 have:=b.b3
 have:=p105 v b
 have:=p37 v b
 have:=b.b16
 have:=p27 v b
 have:=b.b2
 have:=b.b111
 have:=b.b24
 have:=b.b22
 have:=p28 v b
 have:=b.b6
 have:=p29 v b
 have:=p113 v b
 classical
 by_contra bad
 simp_all only [c114,c4,c0,c41,c25,c23,c13,c109,c110,c12,c107,c18,c17,c36,c9,c3,c105,c37,c16,c27,c2,c111,c24,c22,c28,c6,c29,c113,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p116 (v:Vars) (b:Base v):c116 v:=by
 have:=b.b25
 have:=b.b23
 have:=b.b17
 have:=p36 v b
 have:=b.b9
 have:=p27 v b
 have:=b.b5
 have:=b.b3
 have:=b.b2
 have:=b.b0
 have:=p105 v b
 have:=p46 v b
 have:=b.b115
 classical
 by_contra bad
 simp_all only [c116,c25,c23,c17,c36,c9,c27,c5,c3,c2,c0,c105,c46,c115,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p119 (v:Vars) (b:Base v):c119 v:=by
 have:=p36 v b
 have:=b.b9
 have:=b.b3
 have:=p105 v b
 have:=p37 v b
 have:=b.b25
 have:=b.b23
 have:=p27 v b
 have:=b.b5
 have:=b.b2
 have:=b.b0
 have:=p46 v b
 have:=b.b118
 have:=b.b15
 classical
 by_contra bad
 simp_all only [c119,c36,c9,c3,c105,c37,c25,c23,c27,c5,c2,c0,c46,c118,c15,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p131 (v:Vars) (b:Base v):c131 v:=by
 have:=b.b25
 have:=b.b23
 have:=p114 v b
 have:=p116 v b
 have:=b.b19
 have:=p36 v b
 have:=b.b9
 have:=b.b3
 have:=p105 v b
 have:=p37 v b
 have:=b.b15
 have:=p119 v b
 have:=b.b14
 have:=p27 v b
 have:=b.b5
 have:=b.b2
 have:=b.b0
 have:=p46 v b
 have:=b.b124
 simp_all only [c131,c25,c23,c114,c116,c19,c36,c9,c3,c105,c37,c15,c119,c14,c27,c5,c2,c0,c46,c124,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhalf0 zp__10 zp__7 zhpr zrat zp__6 zho zhe zhalf1 zsiteM zhrd zpd zfo zg0 zhap:ℤ}
  (h0:(((2*zhalf0)+((-1)*zp__10))>=(-1)))
  (h1:(zp__7<=1))
  (h2:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h3:(zrat<=1))
  (h4:(((2*zhalf0)+((-1)*zp__10)+(2*zp__6))>=(-8)))
  (h5:((((-2)*zhalf0)+zp__10+(4*zho))>=(-1)))
  (h6:(((((-2)*zho)+((-4)*zhe)+(8*zhalf1)+((-4)*zp__10)+((-1)*zp__6))>=0)\/((((-4)*zhalf0)+((-4)*zp__10)+(4*zhalf1))>=2)))
  (h7:(((2*zhalf0)+((-1)*zp__10)+((-1)*zp__7))<=((-1)+(4*zho)+(8*zhe))))
  (h8:(((((-4)*zhalf0)+(2*zho)+(4*zhe)+((-4)*zhalf1)+zp__6)>=2)\/(((2*zho)+(4*zhe)+((-8)*zhalf1)+(4*zp__10)+zp__6)>=0)))
  (h9:((zrat=zsiteM)\/((((-2)*zhpr)+(4*zhalf1))<=0)))
  (h10:(((((2*zho)+(4*zhe)+(2*zhrd))=((4*zhalf1)+((-2)*zp__10)+(2*zsiteM)))/\(((2*zho)+(4*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zho)+(4*zhe)+(2*zhrd))<=((4*zhalf1)+((-2)*zp__10)+(2*zsiteM))))\/(((2*zpd)=((4*zhalf1)+((-2)*zp__10)+(2*zsiteM)))/\((2*zpd)<=((2*zho)+(4*zhe)+(2*zhrd)))/\((2*zpd)<=((4*zhalf1)+((-2)*zp__10)+(2*zsiteM))))\/(((2*zpd)=((2*zho)+(4*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zho)+(4*zhe)+(2*zhrd)))/\((2*zpd)<=((4*zhalf1)+((-2)*zp__10)+(2*zsiteM))))))
  (h11:(((8*zhe)<=zsiteM)\/(zfo=(zsiteM+(4*zho)))))
  (h12:(zg0>=0))
  (h13:((((zfo+zsiteM+((-2)*zhalf0)+zp__10+(2*zpd))=(1+zg0+(4*zho)+(8*zhe)))/\((zfo+zsiteM+((-4)*zhalf0)+(2*zp__10)+(2*zpd))<=(2+(4*zhrd)))/\((zfo+zsiteM+((-2)*zhalf0)+zp__10+(2*zpd))<=(1+zg0+(4*zho)+(8*zhe))))\/((((2*zhalf0)+((-1)*zp__10)+(4*zhrd))=((-1)+zg0+(4*zho)+(8*zhe)))/\(((4*zhalf0)+((-2)*zp__10)+(4*zhrd))<=((-2)+zfo+zsiteM+(2*zpd)))/\(((2*zhalf0)+((-1)*zp__10)+(4*zhrd))<=((-1)+zg0+(4*zho)+(8*zhe))))\/((((4*zhalf0)+((-2)*zp__10)+(4*zhrd))=((-2)+zfo+zsiteM+(2*zpd)))/\(((4*zhalf0)+((-2)*zp__10)+(4*zhrd))<=((-2)+zfo+zsiteM+(2*zpd)))/\(((2*zhalf0)+((-1)*zp__10)+(4*zhrd))<=((-1)+zg0+(4*zho)+(8*zhe))))))
  (h14:(((2*zhap)+(4*zp__10)+((-2)*zhpr))>=(2*zhalf1)))
  (h15:(((2*zhap)>=((2*zhalf0)+((-2)*zp__10)+(2*zhpr)))/\((2*zhap)=((2*zhalf0)+((-2)*zp__10)+(2*zhpr)))))
  : 0<=(850277264+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-69870625)*zp__10)+((-149722720)*zhalf1)+(149722728*zhap)):=by
  by_contra! bad
  let v:Vars := ⟨zhalf0,zp__10,zp__7,zhpr,zrat,zp__6,zho,zhe,zhalf1,zsiteM,zhrd,zpd,zfo,zg0,zhap⟩
  apply p131 v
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
  · unfold c4 a5
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a6
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a7 a8
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a9
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a10 a11
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a12 a13
    dsimp only [v]
    clear * - h9
    omega
  · unfold c12 a16 a17 a20
    dsimp only [v]
    clear * - h10
    omega
  · unfold c13 a19 a20
    dsimp only [v]
    clear * - h10
    omega
  · unfold c14 a16 a17
    dsimp only [v]
    clear * - h10
    omega
  · unfold c15 a21 a22
    dsimp only [v]
    clear * - h11
    omega
  · unfold c16 a21 a23
    dsimp only [v]
    clear * - h11
    omega
  · unfold c17 a24
    dsimp only [v]
    clear * - h12
    omega
  · unfold c18 a25 a28
    dsimp only [v]
    clear * - h13
    omega
  · unfold c19 a26 a27
    dsimp only [v]
    clear * - h13
    omega
  · unfold c22 a31
    dsimp only [v]
    clear * - h14
    omega
  · unfold c23 a32
    dsimp only [v]
    clear * - h15
    omega
  · unfold c24 a33
    dsimp only [v]
    clear * - h15
    omega
  · unfold c25 a34
    dsimp only [v]
    clear * - bad
    omega
  · unfold c30 a3 a5 a6 a7 a10 a13 a32 a34 a35
    dsimp only [v]
    clear * -
    omega
  · unfold c33 a3 a5 a10 a11 a32 a34 a35 a36 a37
    dsimp only [v]
    clear * -
    omega
  · unfold c35 a2 a5 a7 a9 a13 a31 a33 a34 a35 a37
    dsimp only [v]
    clear * -
    omega
  · unfold c39 a1 a3 a5 a11 a32 a34 a38 a39 a40
    dsimp only [v]
    clear * -
    omega
  · unfold c47 a1 a3 a7 a32 a34 a35 a39 a44 a45
    dsimp only [v]
    clear * -
    omega
  · unfold c49 a1 a3 a7 a13 a32 a34 a35 a40 a44
    dsimp only [v]
    clear * -
    omega
  · unfold c61 a2 a3 a5 a9 a11 a32 a43 a45
    dsimp only [v]
    clear * -
    omega
  · unfold c66 a2 a9 a11 a13 a33 a34 a35 a40 a43 a52
    dsimp only [v]
    clear * -
    omega
  · unfold c81 a2 a5 a9 a11 a13 a33 a34 a35 a40 a43
    dsimp only [v]
    clear * -
    omega
  · unfold c86 a1 a3 a11 a32 a34 a35 a40 a49 a54
    dsimp only [v]
    clear * -
    omega
  · unfold c91 a1 a3 a5 a11 a32 a34 a35 a54 a55
    dsimp only [v]
    clear * -
    omega
  · unfold c93 a1 a3 a32 a34 a35 a48 a49 a55
    dsimp only [v]
    clear * -
    omega
  · unfold c104 a3 a11 a13 a34 a35 a37 a40 a43
    dsimp only [v]
    clear * -
    omega
  · unfold c106 a16 a19 a22 a23 a27 a28
    dsimp only [v]
    clear * -
    omega
  · unfold c108 a1 a3 a4 a11 a12 a19 a23 a24 a26 a27 a31 a32 a34 a35 a41
    dsimp only [v]
    clear * -
    omega
  · unfold c111 a1 a3 a4 a11 a12 a19 a23 a24 a25 a32 a34 a35 a41 a57
    dsimp only [v]
    clear * -
    omega
  · unfold c115 a1 a3 a4 a6 a11 a12 a20 a24 a26 a32 a34 a35 a42
    dsimp only [v]
    clear * -
    omega
  · unfold c118 a1 a3 a6 a11 a16 a20 a22 a27 a32 a34 a35 a42
    dsimp only [v]
    clear * -
    omega
  · unfold c124 a1 a3 a6 a11 a17 a20 a22 a27 a32 a34 a35 a42
    dsimp only [v]
    clear * -
    omega
end SquareAPCompactparu02c2
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactparu02c3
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
section
variable (v:Vars)
abbrev a1:=0<=1+2*v.a+(-1)*v.b
abbrev a2:=0<=1+(-1)*v.c
abbrev a3:=0<=3+(-1)*v.b+2*v.d
abbrev a4:=0<=(-1)+v.d+v.e+(-2)*v.f
abbrev a5:=0<=(-2)+4*v.d+4*v.e+(-4)*v.f+2*v.g+(-1)*v.h
abbrev a6:=0<=(-2)+(-4)*v.f+(-2)*v.g+v.h
abbrev a7:=0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h
abbrev a8:=0<=1+(-1)*v.d+(-1)*v.e+2*v.f
abbrev a9:=0<=2+4*v.f+2*v.g+(-1)*v.h
abbrev a10:=0<=8+2*v.a+(-1)*v.b+2*v.h
abbrev a11:=0<=1+(-2)*v.a+v.b+4*v.g
abbrev a12:=0<=(-1)+(-2)*v.a+v.b+v.c+8*v.e+4*v.g
abbrev a13:=0<=(-4)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h
abbrev a14:=0<=(-4)+4*v.b+4*v.e+(-8)*v.f+2*v.g+v.h
abbrev a15:=0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i
abbrev a16:=0<=(-2)*v.b+v.d+v.f+(-1)*v.i
abbrev a17:=0<=(-1)*v.a+v.b+(-1)*v.d+v.i
abbrev a18:=0<=v.a+(-1)*v.b+v.d+(-1)*v.i
abbrev a19:=0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i
abbrev a20:=0<=3+(-1)*v.a+(-1)*v.b+3*v.f
abbrev a21:=0<=(-2)+(-1)*v.b
abbrev a22:=0<=(-1)+(-1)*v.a
abbrev a23:=0<=1+v.i
abbrev a24:=0<=2809383134+103604428*v.a+(-337661953)*v.b+1211738528*v.d+(-431146670)*v.f+167097944*v.g+247320048*v.h+494640096*v.i
abbrev a25:=0<=7+2*v.a+(-1)*v.b+2*v.h
abbrev a26:=0<=2+v.d
abbrev a27:=0<=(-3)+(-1)*v.f
abbrev a28:=0<=(-5)+v.h
abbrev a29:=0<=2+v.d+v.e+(-2)*v.f
abbrev a30:=0<=5+4*v.a+(-4)*v.e+4*v.f+(-2)*v.g+(-1)*v.h
abbrev a31:=0<=(-2)+v.a
abbrev a32:=0<=(-4)+(-4)*v.a+2*v.e+(-2)*v.f+2*v.g+v.h
abbrev a33:=0<=1+(-1)*v.b
abbrev a34:=0<=v.d
abbrev a35:=0<=(-1)+(-2)*v.a+v.b+2*v.g
abbrev a36:=0<=2+(-1)*v.e
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/a5 v\/False
abbrev c4:=a6 v\/a7 v\/False
abbrev c5:=a8 v\/a9 v\/False
abbrev c6:=a10 v\/False
abbrev c7:=a11 v\/False
abbrev c8:=a12 v\/False
abbrev c9:=a13 v\/a14 v\/False
abbrev c10:=a15 v\/False
abbrev c11:=a16 v\/False
abbrev c12:=a17 v\/False
abbrev c13:=a18 v\/False
abbrev c14:=a19 v\/False
abbrev c17:=¬a19 v\/¬a17 v\/¬a16 v\/¬a11 v\/¬a6 v\/¬a3 v\/a22 v\/a23 v\/False
abbrev c19:=¬a21 v\/¬a20 v\/¬a18 v\/¬a15 v\/¬a11 v\/¬a6 v\/¬a3 v\/a24 v\/False
abbrev c21:=¬a24 v\/¬a19 v\/¬a17 v\/¬a15 v\/¬a11 v\/¬a6 v\/¬a3 v\/a22 v\/False
abbrev c22:=¬a23 v\/¬a18 v\/¬a16 v\/¬a11 v\/¬a6 v\/¬a3 v\/a21 v\/a24 v\/False
abbrev c26:=¬a25 v\/¬a19 v\/¬a17 v\/¬a16 v\/¬a11 v\/¬a9 v\/¬a3 v\/a20 v\/False
abbrev c30:=¬a22 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a10 v\/¬a9 v\/¬a3 v\/¬a1 v\/False
abbrev c32:=¬a27 v\/¬a19 v\/¬a17 v\/¬a15 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a3 v\/False
abbrev c34:=¬a26 v\/¬a21 v\/¬a19 v\/¬a17 v\/¬a15 v\/¬a11 v\/¬a10 v\/¬a6 v\/False
abbrev c38:=¬a19 v\/¬a18 v\/¬a15 v\/¬a7 v\/¬a3 v\/¬a1 v\/a28 v\/a29 v\/a30 v\/False
abbrev c40:=¬a28 v\/¬a19 v\/¬a17 v\/¬a15 v\/¬a11 v\/¬a3 v\/¬a1 v\/a31 v\/False
abbrev c42:=¬a17 v\/¬a11 v\/¬a7 v\/¬a3 v\/a23 v\/a30 v\/a32 v\/False
abbrev c43:=¬a32 v\/¬a31 v\/¬a19 v\/¬a17 v\/¬a15 v\/¬a11 v\/¬a7 v\/¬a3 v\/¬a1 v\/False
abbrev c47:=¬a17 v\/¬a11 v\/¬a3 v\/a23 v\/a35 v\/False
abbrev c48:=¬a35 v\/¬a33 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a7 v\/¬a3 v\/a23 v\/a36 v\/False
abbrev c50:=¬a36 v\/¬a19 v\/¬a17 v\/¬a7 v\/¬a3 v\/a22 v\/a23 v\/a30 v\/False
abbrev c54:=¬a30 v\/¬a18 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a7 v\/¬a5 v\/False
abbrev c56:=¬a23 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a11 v\/¬a7 v\/¬a3 v\/a4 v\/a30 v\/False
abbrev c61:=¬a22 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a12 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a9 v\/False
abbrev c63:=¬a21 v\/¬a19 v\/¬a18 v\/¬a15 v\/¬a13 v\/¬a12 v\/¬a11 v\/¬a7 v\/¬a3 v\/¬a2 v\/False
abbrev c15:=¬a17 v\/¬a16 v\/a20 v\/a21 v\/a22 v\/False
abbrev c24:=¬a18 v\/¬a15 v\/¬a11 v\/¬a6 v\/¬a3 v\/a25 v\/a26 v\/a27 v\/False
abbrev c28:=¬a8 v\/a7 v\/a9 v\/False
abbrev c36:=¬a7 v\/¬a4 v\/a6 v\/False
abbrev c45:=¬a3 v\/a33 v\/a34 v\/False
abbrev c52:=¬a34 v\/¬a29 v\/¬a17 v\/¬a16 v\/¬a11 v\/¬a7 v\/¬a1 v\/a23 v\/a28 v\/False
abbrev c58:=¬a17 v\/¬a16 v\/¬a14 v\/a13 v\/False
abbrev c16:=a20 v\/a21 v\/a22 v\/False
abbrev c20:=¬a21 v\/¬a20 v\/¬a6 v\/a24 v\/False
abbrev c23:=¬a20 v\/¬a6 v\/a22 v\/False
abbrev c25:=¬a6 v\/a25 v\/a26 v\/a27 v\/False
abbrev c27:=¬a25 v\/¬a9 v\/a20 v\/False
abbrev c29:=a7 v\/a9 v\/False
abbrev c31:=¬a22 v\/¬a9 v\/False
abbrev c33:=¬a27 v\/¬a9 v\/False
abbrev c35:=a7 v\/False
abbrev c37:=¬a4 v\/a6 v\/False
abbrev c39:=a28 v\/a29 v\/a30 v\/False
abbrev c44:=¬a31 v\/a23 v\/a30 v\/False
abbrev c46:=a33 v\/a34 v\/False
abbrev c51:=¬a36 v\/a22 v\/a23 v\/a30 v\/False
abbrev c53:=a22 v\/a23 v\/a30 v\/False
abbrev c55:=¬a30 v\/¬a13 v\/¬a5 v\/False
abbrev c57:=¬a13 v\/a4 v\/a22 v\/False
abbrev c60:=a13 v\/False
abbrev c62:=¬a22 v\/False
private abbrev c64 (v:Vars):Prop:=False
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
 b22:c22 v
 b26:c26 v
 b30:c30 v
 b32:c32 v
 b34:c34 v
 b38:c38 v
 b40:c40 v
 b42:c42 v
 b43:c43 v
 b47:c47 v
 b48:c48 v
 b50:c50 v
 b54:c54 v
 b56:c56 v
 b61:c61 v
 b63:c63 v
private theorem aux17 (v:Vars):c17 v:=by
 classical
 by_contra bad
 simp only [c17,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h0;omega
 have r1:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h1;omega
 have r2:0<=(-2)*v.b+v.d+v.f+(-1)*v.i:=by unfold a16 at h2;omega
 have r3:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h3;omega
 have r4:0<=(-2)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a6 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h5;omega
 have r6:0<=v.a:=by unfold a22 at h6;omega
 have r7:0<=(-2)+(-1)*v.i:=by unfold a23 at h7;omega
 have impossible:(0:ℤ)<=(-262014798):=by linear_combination r0+528373360*r1+149722736*r2+56146022*r3+74861364*r4+354944535*r5+640665404*r6+228927896*r7
 omega
private theorem aux19 (v:Vars):c19 v:=by
 classical
 by_contra bad
 simp only [c19,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-2)+(-1)*v.b:=by unfold a21 at h0;omega
 have r1:0<=3+(-1)*v.a+(-1)*v.b+3*v.f:=by unfold a20 at h1;omega
 have r2:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=(-2)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a6 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=(-2809383135)+(-103604428)*v.a+337661953*v.b+(-1211738528)*v.d+431146670*v.f+(-167097944)*v.g+(-247320048)*v.h+(-494640096)*v.i:=by unfold a24 at h7;omega
 have impossible:(0:ℤ)<=(-495471768):=by linear_combination 1073660791*r0+743623533*r1+1178096981*r2+1672737077*r3+165434510*r4+247320048*r5+853189312*r6+r7
 omega
private theorem aux21 (v:Vars):c21 v:=by
 classical
 by_contra bad
 simp only [c21,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=2809383134+103604428*v.a+(-337661953)*v.b+1211738528*v.d+(-431146670)*v.f+167097944*v.g+247320048*v.h+494640096*v.i:=by unfold a24 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=(-2)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a6 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=v.a:=by unfold a22 at h7;omega
 have raw0:0<=3147045087+(-571719478)*v.a+1211738528*v.d+(-431146670)*v.f+1517745756*v.g+247320048*v.h+494640096*v.i:=by linear_combination 337661953*r4+1*r0
 have round0:0<=1573522543+(-285859739)*v.a+605869264*v.d+(-215573335)*v.f+758872878*v.g+123660024*v.h+247320048*v.i:=by clear * - raw0;omega
 have raw1:0<=(-565804030)+(-191497196)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by linear_combination 69870625*r6+1*r1
 have round1:0<=(-141451008)+(-47874299)*v.d+37430680*v.f+(-18715340)*v.g+(-18715341)*v.h+(-37430682)*v.i:=by clear * - raw1;omega
 have raw2:0<=966113432448862430+(-96523957754810267)*v.b+409157997889825184*v.d+(-145581826621646510)*v.f+126389165109180400*v.g+83510570423733744*v.h+167021140847467488*v.i:=by linear_combination 103604428*round0+285859739*r0
 have round2:0<=2861185347+(-285859739)*v.b+1211738528*v.d+(-431146670)*v.f+374306800*v.g+247320048*v.h+494640096*v.i:=by clear * - raw2;omega
 have raw3:0<=(-1015894178)+63493386*v.b+(-444453702)*v.d+317466930*v.f+(-126986772)*v.h+(-253973544)*v.i:=by linear_combination 1*round2+5*r1
 have round3:0<=(-17)+v.b+(-7)*v.d+5*v.f+(-2)*v.h+(-4)*v.i:=by clear * - raw3;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r0+105267952*r2+61829992*r3+83548972*r5+56700493*r6+1663524*r7+165434510*round3
 omega
private theorem aux22 (v:Vars):c22 v:=by
 classical
 by_contra bad
 simp only [c22,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=1+v.i:=by unfold a23 at h0;omega
 have r1:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h1;omega
 have r2:0<=(-2)*v.b+v.d+v.f+(-1)*v.i:=by unfold a16 at h2;omega
 have r3:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h3;omega
 have r4:0<=(-2)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a6 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h5;omega
 have r6:0<=1+v.b:=by unfold a21 at h6;omega
 have r7:0<=(-2809383135)+(-103604428)*v.a+337661953*v.b+(-1211738528)*v.d+431146670*v.f+(-167097944)*v.g+(-247320048)*v.h+(-494640096)*v.i:=by unfold a24 at h7;omega
 have impossible:(0:ℤ)<=(-165434510):=by linear_combination 1487247066*r0+434473448*r1+558133522*r2+165434510*r3+247320048*r4+109565779*r5+1157209808*r6+r7
 omega
private theorem aux26 (v:Vars):c26 v:=by
 classical
 by_contra bad
 simp only [c26,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=7+2*v.a+(-1)*v.b+2*v.h:=by unfold a25 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=(-2)*v.b+v.d+v.f+(-1)*v.i:=by unfold a16 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=2+4*v.f+2*v.g+(-1)*v.h:=by unfold a9 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=(-4)+v.a+v.b+(-3)*v.f:=by unfold a20 at h7;omega
 have impossible:(0:ℤ)<=(-53142422):=by linear_combination 148636780*r0+3*r1+531885406*r2+82717222*r3+19801286*r4+72689468*r5+721441761*r6+274214418*r7
 omega
private theorem aux30 (v:Vars):c30 v:=by
 classical
 by_contra bad
 simp only [c30,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-1)+(-1)*v.a:=by unfold a22 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=8+2*v.a+(-1)*v.b+2*v.h:=by unfold a10 at h4;omega
 have r5:0<=2+4*v.f+2*v.g+(-1)*v.h:=by unfold a9 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=1+2*v.a+(-1)*v.b:=by unfold a1 at h7;omega
 have impossible:(0:ℤ)<=(-14371548):=by linear_combination 706839124*r0+r1+149722712*r2+299445440*r3+56146022*r4+37430680*r5+240480587*r6+222412184*r7
 omega
private theorem aux32 (v:Vars):c32 v:=by
 classical
 by_contra bad
 simp only [c32,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-3)+(-1)*v.f:=by unfold a27 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=8+2*v.a+(-1)*v.b+2*v.h:=by unfold a10 at h5;omega
 have r6:0<=2+4*v.f+2*v.g+(-1)*v.h:=by unfold a9 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h7;omega
 have impossible:(0:ℤ)<=(-452934478):=by linear_combination 548428836*r0+3*r1+257670988*r2+191497196*r3+19801286*r4+148636780*r5+72689468*r6+721441761*r7
 omega
private theorem aux34 (v:Vars):c34 v:=by
 classical
 by_contra bad
 simp only [c34,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=2+v.d:=by unfold a26 at h0;omega
 have r1:0<=(-2)+(-1)*v.b:=by unfold a21 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h3;omega
 have r4:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h4;omega
 have r5:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h5;omega
 have r6:0<=8+2*v.a+(-1)*v.b+2*v.h:=by unfold a10 at h6;omega
 have r7:0<=(-2)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a6 at h7;omega
 have impossible:(0:ℤ)<=(-193415000):=by linear_combination 480961174*r0+331885393*r1+r2+24953792*r3+124768936*r4+21834563*r5+34311459*r6+6238446*r7
 omega
private theorem aux38 (v:Vars):c38 v:=by
 classical
 by_contra bad
 simp only [c38,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h0;omega
 have r1:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h1;omega
 have r2:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h2;omega
 have r3:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h4;omega
 have r5:0<=1+2*v.a+(-1)*v.b:=by unfold a1 at h5;omega
 have r6:0<=4+(-1)*v.h:=by unfold a28 at h6;omega
 have r7:0<=(-3)+(-1)*v.d+(-1)*v.e+2*v.f:=by unfold a29 at h7;omega
 have r8:0<=(-6)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a30 at h8;omega
 have impossible:(0:ℤ)<=(-83549020):=by linear_combination 2*r0+299445424*r1+598890880*r2+101848421*r3+834380736*r4+203696850*r5+128835474*r6+299445440*r7+176709781*r8
 omega
private theorem aux40 (v:Vars):c40 v:=by
 classical
 by_contra bad
 simp only [c40,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=(-5)+v.h:=by unfold a28 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h5;omega
 have r6:0<=1+2*v.a+(-1)*v.b:=by unfold a1 at h6;omega
 have r7:0<=1+(-1)*v.a:=by unfold a31 at h7;omega
 have impossible:(0:ℤ)<=(-4343834):=by linear_combination 74861364*r0+r1+8*r2+149722720*r3+18715340*r4+240480587*r5+147550826*r6+257670964*r7
 omega
private theorem aux42 (v:Vars):c42 v:=by
 classical
 by_contra bad
 simp only [c42,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,_⟩
 have r0:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h0;omega
 have r1:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h1;omega
 have r2:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h2;omega
 have r3:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h3;omega
 have r4:0<=(-2)+(-1)*v.i:=by unfold a23 at h4;omega
 have r5:0<=(-6)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a30 at h5;omega
 have r6:0<=3+4*v.a+(-2)*v.e+2*v.f+(-2)*v.g+(-1)*v.h:=by unfold a32 at h6;omega
 have raw0:0<=(-3)+2*v.e+(-2)*v.f:=by linear_combination 1*r6+1*r5
 have round0:0<=(-2)+v.e+(-1)*v.f:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 2*r0+r1+r2+3*r3+2*r4+r6+6*round0
 omega
private theorem aux43 (v:Vars):c43 v:=by
 classical
 by_contra bad
 simp only [c43,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-4)+(-4)*v.a+2*v.e+(-2)*v.f+2*v.g+v.h:=by unfold a32 at h0;omega
 have r1:0<=(-2)+v.a:=by unfold a31 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h2;omega
 have r3:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h3;omega
 have r4:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h4;omega
 have r5:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h5;omega
 have r6:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h6;omega
 have r7:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h7;omega
 have r8:0<=1+2*v.a+(-1)*v.b:=by unfold a1 at h8;omega
 have impossible:(0:ℤ)<=(-46118326):=by linear_combination 49907576*r0+41774492*r1+r2+8*r3+149722720*r4+6238446*r5+24953788*r6+290388163*r7+85166356*r8
 omega
private theorem aux47 (v:Vars):c47 v:=by
 classical
 by_contra bad
 simp only [c47,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,_⟩
 have r0:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h0;omega
 have r1:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h1;omega
 have r2:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h2;omega
 have r3:0<=(-2)+(-1)*v.i:=by unfold a23 at h3;omega
 have r4:0<=2*v.a+(-1)*v.b+(-2)*v.g:=by unfold a35 at h4;omega
 have raw0:0<=1+2*v.g:=by linear_combination 1*r4+1*r1
 have round0:0<=v.g:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 2*r0+r2+2*r3+r4+2*round0
 omega
private theorem aux48 (v:Vars):c48 v:=by
 classical
 by_contra bad
 simp only [c48,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=(-1)+(-2)*v.a+v.b+2*v.g:=by unfold a35 at h0;omega
 have r1:0<=1+(-1)*v.b:=by unfold a33 at h1;omega
 have r2:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h2;omega
 have r3:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h3;omega
 have r4:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h4;omega
 have r5:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=(-2)+(-1)*v.i:=by unfold a23 at h7;omega
 have r8:0<=(-3)+v.e:=by unfold a36 at h8;omega
 have impossible:(0:ℤ)<=(-74861386):=by linear_combination 112292044*r0+428280938*r1+r2+224584088*r3+449168176*r4+74861364*r5+427633995*r6+74861360*r7+299445456*r8
 omega
private theorem aux50 (v:Vars):c50 v:=by
 classical
 by_contra bad
 simp only [c50,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=2+(-1)*v.e:=by unfold a36 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h3;omega
 have r4:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h4;omega
 have r5:0<=v.a:=by unfold a22 at h5;omega
 have r6:0<=(-2)+(-1)*v.i:=by unfold a23 at h6;omega
 have r7:0<=(-6)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a30 at h7;omega
 have impossible:(0:ℤ)<=(-18):=by linear_combination 149722720*r0+r1+266358564*r2+18715342*r3+336229189*r4+490942652*r5+116635836*r6+56146022*r7
 omega
private theorem aux54 (v:Vars):c54 v:=by
 classical
 by_contra bad
 simp only [c54,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
 have r0:0<=5+4*v.a+(-4)*v.e+4*v.f+(-2)*v.g+(-1)*v.h:=by unfold a30 at h0;omega
 have r1:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h1;omega
 have r2:0<=(-1)*v.a+v.b+(-1)*v.d+v.i:=by unfold a17 at h2;omega
 have r3:0<=(-2)*v.b+v.d+v.f+(-1)*v.i:=by unfold a16 at h3;omega
 have r4:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h4;omega
 have r5:0<=(-4)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a13 at h5;omega
 have r6:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h6;omega
 have r7:0<=(-2)+4*v.d+4*v.e+(-4)*v.f+2*v.g+(-1)*v.h:=by unfold a5 at h7;omega
 have raw0:0<=7+4*v.a+(-4)*v.d+(-8)*v.e+8*v.f+(-4)*v.g:=by linear_combination 1*r6+1*r0
 have round0:0<=1+v.a+(-1)*v.d+(-2)*v.e+2*v.f+(-1)*v.g:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-2):=by linear_combination r5+r7+4*round0
 omega
private theorem aux56 (v:Vars):c56 v:=by
 classical
 by_contra bad
 simp only [c56,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩
 have r0:0<=1+v.i:=by unfold a23 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h4;omega
 have r5:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+2*v.f:=by unfold a4 at h7;omega
 have r8:0<=(-6)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a30 at h8;omega
 have impossible:(0:ℤ)<=(-215896592):=by linear_combination 685951926*r0+4*r1+769500878*r2+682439864*r3+64417737*r4+139279105*r5+939279087*r6+83548984*r7+160166351*r8
 omega
private theorem aux61 (v:Vars):c61 v:=by
 classical
 by_contra bad
 simp only [c61,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=(-1)+(-1)*v.a:=by unfold a22 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=(-1)+(-2)*v.a+v.b+v.c+8*v.e+4*v.g:=by unfold a12 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.f:=by unfold a8 at h5;omega
 have r6:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h6;omega
 have r7:0<=1+(-1)*v.c:=by unfold a2 at h7;omega
 have r8:0<=1+2*v.a+(-1)*v.b:=by unfold a1 at h8;omega
 have r9:0<=(-3)+(-4)*v.f+(-2)*v.g+v.h:=by unfold a9 at h9;omega
 have impossible:(0:ℤ)<=(-201524956):=by linear_combination 1605175476*r0+r1+598890888*r2+748613616*r3+56146022*r4+449168176*r5+465064675*r6+56146022*r7+559288316*r8+74861364*r9
 omega
private theorem aux63 (v:Vars):c63 v:=by
 classical
 by_contra bad
 simp only [c63,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩
 have r0:0<=(-2)+(-1)*v.b:=by unfold a21 at h0;omega
 have r1:0<=(-775415905)+69870625*v.b+(-331238446)*v.d+149722720*v.f+(-74861360)*v.g+(-74861364)*v.h+(-149722728)*v.i:=by unfold a19 at h1;omega
 have r2:0<=v.a+(-1)*v.b+v.d+(-1)*v.i:=by unfold a18 at h2;omega
 have r3:0<=2*v.b+(-1)*v.d+(-1)*v.f+v.i:=by unfold a15 at h3;omega
 have r4:0<=(-4)+(-4)*v.a+4*v.e+(-4)*v.f+2*v.g+v.h:=by unfold a13 at h4;omega
 have r5:0<=(-1)+(-2)*v.a+v.b+v.c+8*v.e+4*v.g:=by unfold a12 at h5;omega
 have r6:0<=1+(-2)*v.a+v.b+4*v.g:=by unfold a11 at h6;omega
 have r7:0<=2+(-4)*v.d+(-4)*v.e+4*v.f+(-2)*v.g+v.h:=by unfold a7 at h7;omega
 have r8:0<=3+(-1)*v.b+2*v.d:=by unfold a3 at h8;omega
 have r9:0<=1+(-1)*v.c:=by unfold a2 at h9;omega
 have impossible:(0:ℤ)<=(-341728416):=by linear_combination 1018484266*r0+5*r1+748613624*r2+1497227264*r3+93576702*r4+93576708*r5+93576700*r6+280730118*r7+1763863171*r8+93576708*r9
 omega
theorem p15 (v:Vars) (_:Base v):c15 v:=by
 unfold c15 a16 a17 a20 a21 a22
 omega
theorem p24 (v:Vars) (_:Base v):c24 v:=by
 unfold c24 a3 a6 a11 a15 a18 a25 a26 a27
 omega
theorem p28 (v:Vars) (_:Base v):c28 v:=by
 unfold c28 a7 a8 a9
 omega
theorem p36 (v:Vars) (_:Base v):c36 v:=by
 unfold c36 a4 a6 a7
 omega
theorem p45 (v:Vars) (_:Base v):c45 v:=by
 unfold c45 a3 a33 a34
 omega
theorem p52 (v:Vars) (_:Base v):c52 v:=by
 unfold c52 a1 a7 a11 a16 a17 a23 a28 a29 a34
 omega
theorem p58 (v:Vars) (_:Base v):c58 v:=by
 unfold c58 a13 a14 a16 a17
 omega
theorem p16 (v:Vars) (b:Base v):c16 v:=by
 have:=b.b12
 have:=b.b11
 have:=p15 v b
 classical
 by_contra bad
 simp_all only [c16,c12,c11,c15,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p20 (v:Vars) (b:Base v):c20 v:=by
 have:=b.b13
 have:=b.b10
 have:=b.b7
 have:=b.b2
 have:=b.b19
 classical
 by_contra bad
 simp_all only [c20,c13,c10,c7,c2,c19,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p23 (v:Vars) (b:Base v):c23 v:=by
 have:=b.b14
 have:=b.b12
 have:=b.b11
 have:=b.b7
 have:=b.b2
 have:=b.b17
 have:=b.b13
 have:=b.b10
 have:=b.b21
 have:=b.b22
 have:=p20 v b
 classical
 by_contra bad
 simp_all only [c23,c14,c12,c11,c7,c2,c17,c13,c10,c21,c22,c20,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p25 (v:Vars) (b:Base v):c25 v:=by
 have:=b.b13
 have:=b.b10
 have:=b.b7
 have:=b.b2
 have:=p24 v b
 classical
 by_contra bad
 simp_all only [c25,c13,c10,c7,c2,c24,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p27 (v:Vars) (b:Base v):c27 v:=by
 have:=b.b14
 have:=b.b12
 have:=b.b11
 have:=b.b7
 have:=b.b2
 have:=b.b26
 classical
 by_contra bad
 simp_all only [c27,c14,c12,c11,c7,c2,c26,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p29 (v:Vars) (b:Base v):c29 v:=by
 have:=b.b5
 have:=p28 v b
 classical
 by_contra bad
 simp_all only [c29,c5,c28,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p31 (v:Vars) (b:Base v):c31 v:=by
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=b.b6
 have:=b.b2
 have:=b.b0
 have:=b.b30
 classical
 by_contra bad
 simp_all only [c31,c14,c13,c10,c6,c2,c0,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p33 (v:Vars) (b:Base v):c33 v:=by
 have:=b.b14
 have:=b.b12
 have:=b.b10
 have:=b.b7
 have:=b.b6
 have:=b.b2
 have:=b.b32
 classical
 by_contra bad
 simp_all only [c33,c14,c12,c10,c7,c6,c2,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p35 (v:Vars) (b:Base v):c35 v:=by
 have:=b.b4
 have:=b.b14
 have:=b.b12
 have:=b.b11
 have:=b.b7
 have:=b.b2
 have:=p29 v b
 have:=p31 v b
 have:=b.b17
 have:=b.b13
 have:=b.b10
 have:=b.b21
 have:=b.b22
 have:=b.b6
 have:=b.b34
 have:=p33 v b
 have:=p25 v b
 have:=p20 v b
 have:=p27 v b
 classical
 by_contra bad
 simp_all only [c35,c4,c14,c12,c11,c7,c2,c29,c31,c17,c13,c10,c21,c22,c6,c34,c33,c25,c20,c27,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p37 (v:Vars) (b:Base v):c37 v:=by
 have:=b.b4
 have:=p36 v b
 classical
 by_contra bad
 simp_all only [c37,c4,c36,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p39 (v:Vars) (b:Base v):c39 v:=by
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=b.b2
 have:=b.b0
 have:=b.b38
 have:=p35 v b
 classical
 by_contra bad
 simp_all only [c39,c14,c13,c10,c2,c0,c38,c35,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p44 (v:Vars) (b:Base v):c44 v:=by
 have:=b.b12
 have:=b.b7
 have:=p35 v b
 have:=b.b2
 have:=b.b42
 have:=b.b14
 have:=b.b10
 have:=b.b0
 have:=b.b43
 classical
 by_contra bad
 simp_all only [c44,c12,c7,c35,c2,c42,c14,c10,c0,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p46 (v:Vars) (b:Base v):c46 v:=by
 have:=b.b2
 have:=p45 v b
 classical
 by_contra bad
 simp_all only [c46,c2,c45,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p51 (v:Vars) (b:Base v):c51 v:=by
 have:=b.b14
 have:=b.b12
 have:=b.b2
 have:=b.b50
 have:=p35 v b
 classical
 by_contra bad
 simp_all only [c51,c14,c12,c2,c50,c35,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p53 (v:Vars) (b:Base v):c53 v:=by
 have:=b.b12
 have:=b.b7
 have:=b.b2
 have:=b.b47
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=p35 v b
 have:=p51 v b
 have:=b.b48
 have:=p46 v b
 have:=b.b0
 have:=p44 v b
 have:=b.b40
 have:=p39 v b
 have:=b.b11
 have:=p52 v b
 classical
 by_contra bad
 simp_all only [c53,c12,c7,c2,c47,c14,c13,c10,c35,c51,c48,c46,c0,c44,c40,c39,c11,c52,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p55 (v:Vars) (b:Base v):c55 v:=by
 have:=b.b13
 have:=b.b12
 have:=b.b11
 have:=b.b10
 have:=b.b54
 have:=p35 v b
 classical
 by_contra bad
 simp_all only [c55,c13,c12,c11,c10,c54,c35,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p57 (v:Vars) (b:Base v):c57 v:=by
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=b.b7
 have:=p35 v b
 have:=b.b2
 have:=b.b3
 have:=p55 v b
 have:=b.b56
 have:=p53 v b
 classical
 by_contra bad
 simp_all only [c57,c14,c13,c10,c7,c35,c2,c3,c55,c56,c53,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p60 (v:Vars) (b:Base v):c60 v:=by
 have:=b.b12
 have:=b.b11
 have:=b.b9
 have:=p58 v b
 classical
 by_contra bad
 simp_all only [c60,c12,c11,c9,c58,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p62 (v:Vars) (b:Base v):c62 v:=by
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=b.b8
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b6
 have:=b.b30
 have:=b.b61
 have:=b.b5
 classical
 by_contra bad
 simp_all only [c62,c14,c13,c10,c8,c2,c1,c0,c6,c30,c61,c5,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p64 (v:Vars) (b:Base v):c64 v:=by
 have:=p60 v b
 have:=b.b14
 have:=b.b13
 have:=b.b10
 have:=b.b8
 have:=b.b7
 have:=p35 v b
 have:=b.b2
 have:=b.b1
 have:=b.b63
 have:=p62 v b
 have:=p16 v b
 have:=p23 v b
 have:=p37 v b
 have:=p57 v b
 simp_all only [c64,c60,c14,c13,c10,c8,c7,c35,c2,c1,c63,c62,c16,c23,c37,c57,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhalf0 zp__10 zp__7 zhpr zhe zhalf1 zho zp__6 zhap:ℤ}
  (h0:(((2*zhalf0)+((-1)*zp__10))>=(-1)))
  (h1:(zp__7<=1))
  (h2:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h3:((((4*zhe)+((-8)*zhalf1)+(4*zhpr))>=4)\/(((2*zho)+(4*zhe)+((-4)*zhalf1)+(4*zhpr)+((-1)*zp__6))>=2)))
  (h4:(((((-2)*zho)+((-4)*zhalf1)+zp__6)>=2)\/((((-2)*zho)+((-4)*zhe)+(4*zhalf1)+((-4)*zhpr)+zp__6)>=(-2))))
  (h5:(((((-4)*zhe)+(8*zhalf1)+((-4)*zhpr))>=(-4))\/(((2*zho)+(4*zhalf1)+((-1)*zp__6))>=(-2))))
  (h6:(((2*zhalf0)+((-1)*zp__10)+(2*zp__6))>=(-8)))
  (h7:((((-2)*zhalf0)+zp__10+(4*zho))>=(-1)))
  (h8:(((2*zhalf0)+((-1)*zp__10)+((-1)*zp__7))<=((-1)+(4*zho)+(8*zhe))))
  (h9:(((((-4)*zhalf0)+(2*zho)+(4*zhe)+((-4)*zhalf1)+zp__6)>=4)\/(((2*zho)+(4*zhe)+((-8)*zhalf1)+(4*zp__10)+zp__6)>=4)))
  (h10:((((2*zhap)+(4*zp__10)+((-2)*zhpr))>=(2*zhalf1))/\(((2*zhap)+(4*zp__10)+((-2)*zhpr))=(2*zhalf1))))
  (h11:(((2*zhap)>=((2*zhalf0)+((-2)*zp__10)+(2*zhpr)))/\((2*zhap)=((2*zhalf0)+((-2)*zp__10)+(2*zhpr)))))
  : 0<=(775415904+(74861360*zho)+(74861364*zp__6)+(331238446*zhpr)+((-69870625)*zp__10)+((-149722720)*zhalf1)+(149722728*zhap)):=by
  by_contra! bad
  let v:Vars := ⟨zhalf0,zp__10,zp__7,zhpr,zhe,zhalf1,zho,zp__6,zhap⟩
  apply p64 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c3 a4 a5
    dsimp only [v]
    clear * - h3
    omega
  · unfold c4 a6 a7
    dsimp only [v]
    clear * - h4
    omega
  · unfold c5 a8 a9
    dsimp only [v]
    clear * - h5
    omega
  · unfold c6 a10
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a11
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a12
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a13 a14
    dsimp only [v]
    clear * - h9
    omega
  · unfold c10 a15
    dsimp only [v]
    clear * - h10
    omega
  · unfold c11 a16
    dsimp only [v]
    clear * - h10
    omega
  · unfold c12 a17
    dsimp only [v]
    clear * - h11
    omega
  · unfold c13 a18
    dsimp only [v]
    clear * - h11
    omega
  · unfold c14 a19
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux17 v
  ·exact aux19 v
  ·exact aux21 v
  ·exact aux22 v
  ·exact aux26 v
  ·exact aux30 v
  ·exact aux32 v
  ·exact aux34 v
  ·exact aux38 v
  ·exact aux40 v
  ·exact aux42 v
  ·exact aux43 v
  ·exact aux47 v
  ·exact aux48 v
  ·exact aux50 v
  ·exact aux54 v
  ·exact aux56 v
  ·exact aux61 v
  ·exact aux63 v
end SquareAPCompactparu02c3
end

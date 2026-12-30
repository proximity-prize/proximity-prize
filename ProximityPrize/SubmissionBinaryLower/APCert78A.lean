import ProximityPrize.SubmissionBinaryLower.FlatSums70
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2both0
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
abbrev a2:=0<=2*v.c+(-1)*v.d
abbrev a3:=0<=v.e
abbrev a4:=0<=2*v.a+v.b+4*v.f
abbrev a5:=0<=v.a+(-1)*v.g
abbrev a6:=0<=2*v.f+v.g
abbrev a7:=0<=2*v.a+v.b+2*v.d+v.g
abbrev a8:=0<=(-1)*v.g
abbrev a9:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g
abbrev a10:=0<=v.h
abbrev a11:=0<=1+(-1)*v.b
abbrev a12:=0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i
abbrev a13:=0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h
abbrev a14:=0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h
abbrev a15:=0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i
abbrev a16:=0<=(-2)*v.e+v.f+v.h
abbrev a17:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h
abbrev a18:=0<=2*v.e+(-1)*v.f+(-1)*v.h
abbrev a19:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e
abbrev a20:=0<=1+(-1)*v.j
abbrev a21:=0<=v.j+(-1)*v.k
abbrev a22:=0<=v.c+(-1)*v.d+(-1)*v.e
abbrev a24:=0<=v.l
abbrev a25:=0<=v.k+(-1)*v.l
abbrev a26:=0<=v.m
abbrev a27:=0<=1+4*v.i+(-1)*v.m
abbrev a28:=0<=(-2)+v.k
abbrev a29:=0<=(-1)*v.k
abbrev a30:=0<=(-2)*v.a+(-1)*v.b+v.m
abbrev a31:=0<=v.n
abbrev a34:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+2*v.h+(-1)*v.k+v.p
abbrev a35:=0<=2*v.a+v.b+2*v.d+(-2)*v.h+v.k+(-1)*v.p
abbrev a36:=0<=2*v.a+v.b+2*v.d+v.k+(-1)*v.o
abbrev a37:=0<=2*v.h+(-1)*v.o+v.p
abbrev a38:=0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q
abbrev a39:=0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q
abbrev a40:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.m+(-1)*v.n+2*v.o
abbrev a41:=0<=2*v.a+v.b+4*v.h+(-1)*v.k+(-1)*v.m+v.n+(-2)*v.o
abbrev a43:=0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q
abbrev a44:=0<=(-1)*v.h+v.o+(-1)*v.q
abbrev a45:=0<=(-1)*v.e+(-1)*v.k+v.o
abbrev a47:=0<=v.e+(-1)*v.h+v.k+(-1)*v.q
abbrev a48:=0<=v.e+v.k+(-1)*v.o
abbrev a50:=0<=v.r
abbrev a51:=0<=v.b+v.p+(-2)*v.t
abbrev a52:=0<=1+(-1)*v.b+(-1)*v.p+2*v.t
abbrev a54:=0<=(-1)*v.b+(-1)*v.p+2*v.t
abbrev a57:=0<=(-1)+2*v.a+v.b+v.p+(-2)*v.r
abbrev a58:=0<=(-1)*v.c+v.d+v.u+(-1)*v.v
abbrev a59:=0<=v.c+(-1)*v.d+(-1)*v.u+v.v
abbrev a61:=0<=1+(-1)*v.b+(-1)*v.d+2*v.w
abbrev a62:=0<=(-1)*v.a+v.v+(-1)*v.w
abbrev a63:=0<=(-1)*v.b+(-1)*v.d+2*v.w
abbrev a64:=0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v
abbrev a65:=0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v
abbrev a67:=0<=1+(-1)*v.d+(-1)*v.e+2*v.y
abbrev a68:=0<=v.x+(-1)*v.y
abbrev a69:=0<=(-1)*v.d+(-1)*v.e+2*v.y
abbrev a71:=0<=(-1)+v.d+v.e+(-2)*v.x
abbrev a72:=0<=v.h+(-1)*v.i+(-1)*v.A
abbrev a73:=0<=(-1)*v.h+v.i+v.A
abbrev a75:=0<=1+(-1)*v.A+2*v.B
abbrev a76:=0<=v.z+(-1)*v.B
abbrev a77:=0<=(-1)*v.A+2*v.B
abbrev a79:=0<=(-1)+(-2)*v.z+v.A
abbrev a80:=0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C
abbrev a81:=0<=v.e+(-1)*v.f+v.i+v.C
abbrev a83:=0<=1+(-1)*v.d+(-1)*v.C+2*v.D
abbrev a84:=0<=v.c+(-1)*v.e+v.z+(-1)*v.D
abbrev a85:=0<=(-1)*v.d+(-1)*v.C+2*v.D
abbrev a87:=0<=(-1)+(-2)*v.c+v.d+2*v.e+(-2)*v.z+v.C
abbrev a88:=0<=v.c+(-2)*v.d+(-1)*v.u+v.x
abbrev a89:=0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z
abbrev a90:=0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z
abbrev a91:=0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z
abbrev a92:=0<=v.d+v.i+(-1)*v.x+v.z
abbrev a93:=0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x
abbrev a94:=0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z
abbrev a95:=0<=v.i
abbrev a96:=0<=(-1)+v.i
abbrev a97:=0<=v.z
abbrev a98:=0<=(-1)+(-1)*v.C
abbrev a99:=0<=(-1)+2*v.c+(-1)*v.d
abbrev a100:=0<=(-1)*v.u
abbrev a101:=0<=(-3)+(-1)*v.D
abbrev a102:=0<=(-6)+2*v.a+v.b+(-6)*v.c+5*v.d+v.e+3*v.f+v.i+2*v.u+(-2)*v.v+(-2)*v.B+2*v.C+(-3)*v.D
abbrev a103:=0<=(-1)+(-1)*v.f
abbrev a104:=0<=1+v.b
abbrev a105:=0<=2*v.a+v.b+(-1)*v.m
abbrev a106:=0<=(-1)+v.m
abbrev a107:=0<=(-2)+(-1)*v.c
abbrev a108:=0<=(-6)+2*v.a+v.b+4*v.f
abbrev a109:=0<=(-1)+2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i
abbrev a110:=0<=(-5)+2*v.a+v.b+4*v.f
abbrev a111:=0<=v.x
abbrev a112:=0<=(-1)*v.c
abbrev a113:=0<=(-1)+(-2)*v.a+(-1)*v.b+(-1)*v.d+v.f+2*v.i
abbrev a114:=0<=(-3)+v.d+v.i+(-1)*v.x+v.z
abbrev a115:=0<=(-4)+(-1)*v.c+2*v.d+v.u+(-1)*v.x
abbrev a116:=0<=(-4)+v.k
abbrev a117:=0<=(-5)+(-1)*v.e+v.h+(-1)*v.k+v.q
abbrev a118:=0<=(-1)+(-1)*v.d
abbrev a120:=0<=1+(-1)*v.z
abbrev a121:=0<=(-3)*v.a+(-2)*v.b+2*v.c+(-1)*v.d+(-1)*v.f+v.h+v.o+(-2)*v.q+v.t
abbrev a122:=0<=(-2)+2*v.a+v.b+(-2)*v.c+v.e+v.f+v.h+(-2)*v.o+2*v.q+(-2)*v.B
abbrev a123:=0<=1+(-2)*v.a+(-1)*v.b+2*v.c+(-1)*v.e+(-3)*v.f+(-1)*v.h+(-1)*v.k+2*v.o+(-2)*v.q+2*v.B
abbrev a124:=0<=(-1)+(-2)*v.a+(-1)*v.b+v.c+(-1)*v.d+v.f+v.h+v.k+v.m+(-1)*v.q+(-1)*v.B
abbrev a125:=0<=(-1)*v.a+(-1)*v.b+v.c+(-2)*v.d+v.h+(-1)*v.k+v.t
abbrev a126:=0<=(-1)+(-2)*v.c+v.f
abbrev a127:=0<=1+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z
abbrev a128:=0<=(-1)+v.z
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/False
abbrev c6:=a7 v\/False
abbrev c7:=a8 v\/a9 v\/False
abbrev c8:=a10 v\/False
abbrev c9:=a11 v\/False
abbrev c10:=a12 v\/a13 v\/False
abbrev c11:=a14 v\/a15 v\/False
abbrev c12:=a16 v\/a17 v\/False
abbrev c13:=a18 v\/a19 v\/False
abbrev c14:=a20 v\/False
abbrev c15:=a21 v\/a22 v\/False
abbrev c16:=a24 v\/False
abbrev c17:=a25 v\/False
abbrev c18:=a26 v\/False
abbrev c19:=a27 v\/False
abbrev c21:=a31 v\/False
abbrev c22:=a34 v\/a37 v\/False
abbrev c23:=a34 v\/a36 v\/False
abbrev c24:=a35 v\/a36 v\/False
abbrev c26:=a38 v\/a39 v\/False
abbrev c27:=a40 v\/a43 v\/False
abbrev c29:=a44 v\/a45 v\/False
abbrev c30:=a44 v\/a48 v\/False
abbrev c32:=a47 v\/a48 v\/False
abbrev c33:=a50 v\/False
abbrev c34:=a51 v\/False
abbrev c35:=a52 v\/False
abbrev c38:=¬a52 v\/a54 v\/a57 v\/False
abbrev c39:=a58 v\/False
abbrev c40:=a59 v\/False
abbrev c41:=a61 v\/False
abbrev c42:=a62 v\/False
abbrev c44:=¬a61 v\/a63 v\/a65 v\/False
abbrev c46:=a67 v\/False
abbrev c47:=a68 v\/False
abbrev c48:=¬a67 v\/a69 v\/a71 v\/False
abbrev c49:=a72 v\/False
abbrev c50:=a73 v\/False
abbrev c51:=a75 v\/False
abbrev c52:=a76 v\/False
abbrev c53:=¬a75 v\/a77 v\/a79 v\/False
abbrev c54:=a80 v\/False
abbrev c55:=a81 v\/False
abbrev c56:=a83 v\/False
abbrev c57:=a84 v\/False
abbrev c58:=¬a83 v\/a85 v\/a87 v\/False
abbrev c59:=a88 v\/a89 v\/False
abbrev c61:=a91 v\/a93 v\/False
abbrev c62:=a89 v\/a92 v\/False
abbrev c63:=a90 v\/a92 v\/False
abbrev c65:=a94 v\/False
abbrev c71:=¬a94 v\/¬a92 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a10 v\/¬a2 v\/¬a1 v\/a14 v\/a16 v\/False
abbrev c76:=¬a95 v\/¬a94 v\/¬a91 v\/¬a85 v\/¬a84 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a13 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a6 v\/¬a4 v\/¬a2 v\/a93 v\/False
abbrev c79:=¬a95 v\/¬a94 v\/¬a91 v\/¬a80 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a14 v\/¬a10 v\/¬a7 v\/¬a5 v\/¬a2 v\/¬a1 v\/a93 v\/a98 v\/False
abbrev c81:=¬a95 v\/¬a94 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a15 v\/¬a7 v\/¬a5 v\/¬a3 v\/¬a2 v\/a14 v\/a22 v\/False
abbrev c93:=¬a101 v\/¬a95 v\/¬a91 v\/¬a81 v\/¬a76 v\/¬a72 v\/¬a65 v\/¬a58 v\/¬a22 v\/¬a13 v\/¬a4 v\/a77 v\/a85 v\/a99 v\/a102 v\/False
abbrev c94:=¬a102 v\/¬a101 v\/¬a94 v\/¬a90 v\/¬a83 v\/¬a80 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a59 v\/¬a24 v\/¬a22 v\/¬a14 v\/¬a11 v\/¬a2 v\/a96 v\/False
abbrev c96:=¬a96 v\/¬a94 v\/¬a91 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a65 v\/¬a59 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a6 v\/¬a2 v\/a93 v\/False
abbrev c102:=¬a101 v\/¬a95 v\/¬a94 v\/¬a90 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a58 v\/¬a24 v\/¬a22 v\/¬a14 v\/¬a7 v\/¬a5 v\/¬a4 v\/¬a2 v\/a65 v\/False
abbrev c105:=¬a99 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a22 v\/¬a13 v\/¬a10 v\/¬a7 v\/¬a5 v\/a93 v\/False
abbrev c107:=¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a10 v\/¬a7 v\/¬a5 v\/¬a2 v\/a14 v\/a93 v\/False
abbrev c109:=¬a98 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a2 v\/¬a1 v\/a9 v\/a93 v\/False
abbrev c111:=¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a6 v\/¬a5 v\/¬a3 v\/a93 v\/a99 v\/a103 v\/False
abbrev c113:=¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a63 v\/¬a62 v\/¬a58 v\/¬a24 v\/¬a8 v\/¬a6 v\/¬a3 v\/¬a1 v\/a93 v\/a101 v\/a104 v\/False
abbrev c115:=¬a95 v\/¬a94 v\/¬a90 v\/¬a84 v\/¬a80 v\/¬a63 v\/¬a62 v\/¬a58 v\/¬a24 v\/¬a13 v\/¬a10 v\/¬a1 v\/a85 v\/a93 v\/a100 v\/a101 v\/a104 v\/False
abbrev c117:=¬a100 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a9 v\/¬a6 v\/¬a4 v\/a12 v\/a22 v\/a93 v\/a104 v\/False
abbrev c119:=¬a99 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a12 v\/¬a7 v\/¬a5 v\/a22 v\/a93 v\/False
abbrev c120:=¬a99 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a65 v\/¬a59 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a7 v\/¬a5 v\/a22 v\/a93 v\/False
abbrev c121:=¬a101 v\/¬a94 v\/¬a91 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a27 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a4 v\/a93 v\/a96 v\/a104 v\/a105 v\/False
abbrev c123:=¬a99 v\/¬a96 v\/¬a94 v\/¬a91 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a4 v\/a22 v\/a93 v\/a104 v\/False
abbrev c125:=¬a101 v\/¬a99 v\/¬a95 v\/¬a94 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a7 v\/¬a5 v\/¬a4 v\/a30 v\/False
abbrev c127:=¬a104 v\/¬a101 v\/¬a99 v\/¬a94 v\/¬a91 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a30 v\/¬a27 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a7 v\/¬a5 v\/a93 v\/False
abbrev c129:=¬a101 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a30 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a4 v\/a93 v\/a104 v\/a106 v\/False
abbrev c131:=¬a106 v\/¬a105 v\/¬a101 v\/¬a99 v\/¬a95 v\/¬a94 v\/¬a83 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a4 v\/a104 v\/False
abbrev c133:=¬a104 v\/¬a99 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a7 v\/¬a5 v\/a22 v\/a93 v\/a101 v\/False
abbrev c138:=¬a101 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a65 v\/¬a59 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/a22 v\/False
abbrev c142:=¬a107 v\/¬a95 v\/¬a94 v\/¬a90 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a58 v\/¬a24 v\/¬a14 v\/¬a9 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/a65 v\/False
abbrev c146:=¬a99 v\/¬a95 v\/¬a94 v\/¬a91 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a58 v\/¬a24 v\/¬a12 v\/¬a6 v\/¬a5 v\/¬a4 v\/a13 v\/a93 v\/False
abbrev c148:=¬a107 v\/¬a95 v\/¬a94 v\/¬a90 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a58 v\/¬a24 v\/¬a12 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/a13 v\/False
abbrev c150:=¬a95 v\/¬a94 v\/¬a88 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a11 v\/¬a10 v\/¬a2 v\/a17 v\/a89 v\/False
abbrev c153:=¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a24 v\/¬a16 v\/¬a15 v\/¬a11 v\/¬a2 v\/a14 v\/a17 v\/a108 v\/False
abbrev c159:=¬a111 v\/¬a95 v\/¬a94 v\/¬a92 v\/¬a24 v\/¬a18 v\/¬a15 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a3 v\/¬a2 v\/a14 v\/False
abbrev c161:=¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a2 v\/¬a1 v\/a18 v\/a107 v\/False
abbrev c163:=¬a94 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a10 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/a14 v\/a89 v\/False
abbrev c165:=¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a10 v\/¬a5 v\/¬a2 v\/a8 v\/a14 v\/False
abbrev c167:=¬a107 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a16 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a2 v\/a14 v\/False
abbrev c169:=¬a110 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a18 v\/¬a17 v\/¬a11 v\/¬a2 v\/False
abbrev c171:=¬a109 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a2 v\/a107 v\/False
abbrev c174:=¬a94 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a15 v\/¬a12 v\/¬a11 v\/¬a10 v\/¬a3 v\/¬a2 v\/¬a1 v\/a97 v\/False
abbrev c179:=¬a95 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a12 v\/¬a11 v\/¬a3 v\/¬a2 v\/¬a1 v\/a13 v\/a22 v\/False
abbrev c181:=¬a99 v\/¬a95 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a4 v\/¬a1 v\/a8 v\/a13 v\/False
abbrev c183:=¬a99 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a8 v\/¬a7 v\/a13 v\/a103 v\/False
abbrev c185:=¬a96 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a10 v\/¬a8 v\/¬a7 v\/¬a1 v\/a13 v\/a103 v\/False
abbrev c187:=¬a99 v\/¬a95 v\/¬a94 v\/¬a93 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a58 v\/¬a24 v\/¬a17 v\/¬a11 v\/¬a6 v\/¬a5 v\/¬a1 v\/a91 v\/False
abbrev c191:=¬a94 v\/¬a88 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a1 v\/a13 v\/a17 v\/a89 v\/a103 v\/False
abbrev c194:=¬a99 v\/¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a1 v\/a89 v\/False
abbrev c196:=¬a99 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a11 v\/¬a1 v\/False
abbrev c202:=¬a99 v\/¬a95 v\/¬a94 v\/¬a92 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a3 v\/a113 v\/False
abbrev c206:=¬a113 v\/¬a99 v\/¬a94 v\/¬a92 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a1 v\/a16 v\/False
abbrev c209:=¬a95 v\/¬a93 v\/¬a88 v\/¬a75 v\/¬a73 v\/¬a72 v\/¬a67 v\/¬a65 v\/¬a64 v\/¬a59 v\/¬a58 v\/¬a48 v\/¬a45 v\/¬a18 v\/¬a16 v\/¬a14 v\/¬a13 v\/¬a2 v\/a28 v\/a29 v\/a69 v\/a77 v\/a96 v\/a99 v\/False
abbrev c212:=¬a95 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a69 v\/¬a68 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a112 v\/a115 v\/False
abbrev c215:=¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a64 v\/¬a58 v\/¬a47 v\/¬a44 v\/¬a38 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a1 v\/a99 v\/a112 v\/a116 v\/False
abbrev c218:=¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a64 v\/¬a58 v\/¬a47 v\/¬a39 v\/¬a31 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a1 v\/a99 v\/a112 v\/a116 v\/False
abbrev c219:=¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a48 v\/¬a39 v\/¬a31 v\/¬a27 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a1 v\/a38 v\/a99 v\/a112 v\/a116 v\/False
abbrev c221:=¬a96 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a112 v\/a115 v\/False
abbrev c225:=¬a117 v\/¬a95 v\/¬a94 v\/¬a93 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a65 v\/¬a59 v\/¬a48 v\/¬a43 v\/¬a27 v\/¬a25 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a114 v\/False
abbrev c228:=¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a18 v\/a112 v\/a114 v\/False
abbrev c230:=¬a94 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a13 v\/¬a10 v\/¬a9 v\/¬a6 v\/¬a5 v\/¬a2 v\/¬a1 v\/a8 v\/a89 v\/False
abbrev c240:=¬a111 v\/¬a94 v\/¬a24 v\/¬a22 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a3 v\/a89 v\/a99 v\/a103 v\/False
abbrev c252:=¬a94 v\/¬a88 v\/¬a64 v\/¬a58 v\/¬a48 v\/¬a40 v\/¬a31 v\/¬a27 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a1 v\/a28 v\/a96 v\/a99 v\/a103 v\/a112 v\/a120 v\/False
abbrev c254:=¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a58 v\/¬a54 v\/¬a43 v\/¬a34 v\/¬a27 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a65 v\/a96 v\/a112 v\/a121 v\/False
abbrev c258:=¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a58 v\/¬a45 v\/¬a36 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a65 v\/a120 v\/False
abbrev c260:=¬a120 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a1 v\/a99 v\/a112 v\/False
abbrev c261:=¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a64 v\/¬a58 v\/¬a45 v\/¬a37 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a34 v\/a112 v\/False
abbrev c263:=¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a12 v\/¬a11 v\/¬a1 v\/a99 v\/a112 v\/False
abbrev c266:=¬a117 v\/¬a105 v\/¬a100 v\/¬a95 v\/¬a94 v\/¬a93 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a48 v\/¬a43 v\/¬a26 v\/¬a25 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/a114 v\/False
abbrev c268:=¬a105 v\/¬a95 v\/¬a72 v\/¬a48 v\/¬a38 v\/¬a29 v\/¬a26 v\/¬a17 v\/¬a13 v\/a77 v\/a99 v\/a122 v\/False
abbrev c269:=¬a122 v\/¬a105 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a45 v\/¬a43 v\/¬a25 v\/¬a24 v\/¬a14 v\/¬a11 v\/a96 v\/a99 v\/a100 v\/a106 v\/a112 v\/a114 v\/a115 v\/False
abbrev c271:=¬a105 v\/¬a95 v\/¬a83 v\/¬a81 v\/¬a80 v\/¬a48 v\/¬a45 v\/¬a43 v\/¬a38 v\/¬a30 v\/¬a26 v\/¬a14 v\/¬a13 v\/¬a2 v\/a28 v\/a29 v\/a85 v\/a96 v\/a99 v\/a106 v\/False
abbrev c274:=¬a111 v\/¬a105 v\/¬a95 v\/¬a94 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/a99 v\/a112 v\/a114 v\/False
abbrev c276:=¬a114 v\/¬a105 v\/¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a58 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/a65 v\/False
abbrev c279:=¬a95 v\/¬a94 v\/¬a88 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/a30 v\/a112 v\/False
abbrev c281:=¬a105 v\/¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a58 v\/¬a45 v\/¬a38 v\/¬a29 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/a65 v\/a99 v\/a112 v\/a117 v\/False
abbrev c284:=¬a105 v\/¬a93 v\/¬a88 v\/¬a65 v\/¬a64 v\/¬a59 v\/¬a58 v\/¬a30 v\/¬a26 v\/¬a2 v\/a99 v\/a106 v\/False
abbrev c290:=¬a114 v\/¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a64 v\/¬a58 v\/¬a45 v\/¬a36 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/False
abbrev c292:=¬a97 v\/¬a96 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a14 v\/¬a6 v\/¬a5 v\/a99 v\/a103 v\/False
abbrev c298:=¬a107 v\/¬a94 v\/¬a92 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a6 v\/¬a5 v\/¬a2 v\/¬a1 v\/a22 v\/False
abbrev c303:=¬a111 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a79 v\/¬a72 v\/¬a24 v\/¬a22 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/False
abbrev c305:=¬a111 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a24 v\/¬a22 v\/¬a17 v\/¬a14 v\/¬a6 v\/¬a5 v\/¬a2 v\/¬a1 v\/False
abbrev c312:=¬a112 v\/¬a97 v\/¬a94 v\/¬a92 v\/¬a54 v\/¬a43 v\/¬a34 v\/¬a27 v\/¬a24 v\/¬a11 v\/¬a2 v\/¬a1 v\/a71 v\/a96 v\/a121 v\/False
abbrev c314:=¬a112 v\/¬a111 v\/¬a94 v\/¬a92 v\/¬a47 v\/¬a38 v\/¬a30 v\/¬a29 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a2 v\/a48 v\/a103 v\/a106 v\/False
abbrev c316:=¬a112 v\/¬a94 v\/¬a92 v\/¬a69 v\/¬a68 v\/¬a45 v\/¬a43 v\/¬a30 v\/¬a25 v\/¬a24 v\/¬a13 v\/¬a7 v\/¬a5 v\/¬a2 v\/a44 v\/a103 v\/a106 v\/False
abbrev c324:=¬a118 v\/¬a111 v\/¬a94 v\/¬a92 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a11 v\/¬a7 v\/¬a5 v\/¬a2 v\/a103 v\/False
abbrev c341:=¬a111 v\/¬a94 v\/¬a92 v\/¬a44 v\/¬a38 v\/¬a26 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/a22 v\/a28 v\/a45 v\/a99 v\/a103 v\/False
abbrev c346:=¬a95 v\/¬a94 v\/¬a89 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a12 v\/¬a11 v\/¬a2 v\/¬a1 v\/a22 v\/a98 v\/False
abbrev c350:=¬a112 v\/¬a98 v\/¬a94 v\/¬a89 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a45 v\/¬a36 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a2 v\/a96 v\/False
abbrev c354:=¬a126 v\/¬a98 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a26 v\/¬a24 v\/¬a14 v\/¬a11 v\/¬a2 v\/a30 v\/a118 v\/False
abbrev c369:=¬a111 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a1 v\/a99 v\/a112 v\/False
abbrev c371:=¬a95 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a17 v\/a127 v\/False
abbrev c375:=¬a127 v\/¬a96 v\/¬a94 v\/¬a88 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a112 v\/False
abbrev c377:=¬a112 v\/¬a94 v\/¬a88 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a2 v\/¬a1 v\/a17 v\/a89 v\/False
abbrev c379:=¬a127 v\/¬a95 v\/¬a94 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/a120 v\/False
abbrev c383:=¬a128 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a11 v\/¬a2 v\/¬a1 v\/False
abbrev c391:=¬a128 v\/¬a112 v\/¬a95 v\/¬a94 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a12 v\/¬a6 v\/¬a5 v\/¬a2 v\/a89 v\/False
abbrev c393:=¬a94 v\/¬a88 v\/¬a68 v\/¬a67 v\/¬a64 v\/¬a58 v\/¬a24 v\/¬a12 v\/¬a11 v\/¬a6 v\/¬a5 v\/¬a2 v\/¬a1 v\/a89 v\/a97 v\/False
abbrev c400:=¬a112 v\/¬a97 v\/¬a96 v\/¬a94 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a12 v\/¬a6 v\/¬a5 v\/¬a2 v\/a89 v\/False
abbrev c402:=¬a94 v\/¬a92 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a22 v\/¬a17 v\/¬a11 v\/¬a4 v\/¬a2 v\/a13 v\/a16 v\/False
abbrev c66:=¬a27 v\/¬a26 v\/a95 v\/False
abbrev c68:=¬a76 v\/¬a75 v\/¬a73 v\/¬a10 v\/a96 v\/a97 v\/False
abbrev c70:=¬a84 v\/¬a83 v\/¬a81 v\/¬a79 v\/¬a72 v\/a14 v\/False
abbrev c73:=¬a93 v\/¬a90 v\/a92 v\/False
abbrev c75:=¬a92 v\/¬a91 v\/a93 v\/False
abbrev c78:=¬a62 v\/¬a61 v\/a64 v\/False
abbrev c100:=¬a87 v\/¬a80 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a14 v\/False
abbrev c135:=¬a103 v\/¬a8 v\/¬a6 v\/False
abbrev c136:=¬a103 v\/¬a9 v\/¬a6 v\/¬a4 v\/a99 v\/a107 v\/False
abbrev c144:=¬a107 v\/¬a103 v\/¬a95 v\/¬a80 v\/¬a3 v\/¬a2 v\/a85 v\/a101 v\/False
abbrev c152:=a13 v\/a14 v\/False
abbrev c155:=¬a108 v\/¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a11 v\/¬a2 v\/False
abbrev c157:=¬a97 v\/¬a95 v\/¬a89 v\/¬a16 v\/¬a8 v\/¬a7 v\/¬a2 v\/a109 v\/a110 v\/a111 v\/False
abbrev c173:=¬a15 v\/¬a13 v\/a12 v\/False
abbrev c176:=¬a96 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/False
abbrev c178:=¬a22 v\/¬a3 v\/a99 v\/a112 v\/False
abbrev c189:=¬a91 v\/¬a88 v\/a89 v\/False
abbrev c208:=¬a19 v\/¬a16 v\/a17 v\/False
abbrev c211:=¬a95 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a71 v\/¬a17 v\/¬a14 v\/¬a1 v\/a99 v\/a112 v\/a114 v\/False
abbrev c214:=¬a115 v\/¬a88 v\/False
abbrev c217:=¬a116 v\/a28 v\/False
abbrev c223:=¬a106 v\/¬a88 v\/¬a71 v\/¬a64 v\/¬a58 v\/¬a45 v\/¬a38 v\/¬a29 v\/¬a17 v\/¬a14 v\/¬a1 v\/a99 v\/a112 v\/a117 v\/False
abbrev c227:=¬a93 v\/¬a68 v\/¬a67 v\/¬a65 v\/¬a59 v\/¬a17 v\/a16 v\/False
abbrev c242:=¬a112 v\/¬a94 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a6 v\/¬a5 v\/¬a2 v\/¬a1 v\/a22 v\/a89 v\/False
abbrev c244:=¬a48 v\/¬a44 v\/¬a38 v\/¬a26 v\/¬a17 v\/¬a14 v\/¬a3 v\/a99 v\/a112 v\/a116 v\/False
abbrev c246:=a45 v\/a48 v\/False
abbrev c250:=¬a28 v\/¬a21 v\/¬a20 v\/False
abbrev c251:=¬a57 v\/¬a50 v\/¬a35 v\/¬a17 v\/a12 v\/a28 v\/a96 v\/False
abbrev c256:=¬a121 v\/¬a106 v\/¬a51 v\/¬a38 v\/¬a35 v\/¬a17 v\/¬a13 v\/¬a1 v\/a99 v\/False
abbrev c265:=¬a1 v\/a105 v\/a106 v\/False
abbrev c273:=¬a85 v\/¬a84 v\/¬a81 v\/¬a79 v\/¬a72 v\/¬a13 v\/False
abbrev c289:=¬a93 v\/¬a68 v\/¬a67 v\/¬a65 v\/¬a59 v\/¬a48 v\/a36 v\/False
abbrev c294:=¬a94 v\/¬a92 v\/¬a68 v\/¬a67 v\/¬a24 v\/¬a13 v\/¬a10 v\/¬a6 v\/¬a5 v\/¬a3 v\/¬a2 v\/a111 v\/False
abbrev c296:=¬a111 v\/¬a94 v\/¬a84 v\/¬a83 v\/¬a81 v\/¬a24 v\/¬a17 v\/¬a13 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/¬a1 v\/a97 v\/False
abbrev c307:=¬a47 v\/¬a39 v\/¬a31 v\/¬a29 v\/¬a17 v\/¬a14 v\/a22 v\/a99 v\/a103 v\/False
abbrev c308:=¬a40 v\/¬a38 v\/a39 v\/False
abbrev c310:=¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a71 v\/¬a54 v\/¬a43 v\/¬a34 v\/¬a27 v\/¬a14 v\/a96 v\/a118 v\/a121 v\/False
abbrev c318:=¬a95 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a71 v\/¬a45 v\/¬a43 v\/¬a29 v\/¬a14 v\/a99 v\/a106 v\/a118 v\/a123 v\/False
abbrev c319:=¬a112 v\/¬a95 v\/¬a72 v\/¬a48 v\/¬a43 v\/¬a30 v\/¬a26 v\/¬a25 v\/¬a24 v\/¬a14 v\/¬a2 v\/a77 v\/a103 v\/a124 v\/False
abbrev c321:=¬a95 v\/¬a89 v\/¬a77 v\/¬a76 v\/¬a73 v\/¬a71 v\/¬a14 v\/a99 v\/a103 v\/a118 v\/False
abbrev c322:=¬a124 v\/¬a123 v\/¬a105 v\/¬a38 v\/¬a13 v\/a99 v\/False
abbrev c326:=¬a112 v\/¬a48 v\/¬a44 v\/¬a38 v\/¬a30 v\/¬a29 v\/¬a14 v\/a22 v\/a99 v\/a103 v\/a106 v\/False
abbrev c328:=¬a112 v\/¬a105 v\/¬a48 v\/¬a40 v\/¬a31 v\/¬a29 v\/¬a14 v\/a22 v\/a99 v\/a103 v\/False
abbrev c330:=¬a112 v\/¬a54 v\/¬a34 v\/¬a2 v\/a28 v\/a125 v\/False
abbrev c332:=¬a125 v\/¬a51 v\/¬a35 v\/a29 v\/a99 v\/a118 v\/False
abbrev c335:=¬a44 v\/¬a39 v\/¬a31 v\/¬a17 v\/¬a14 v\/a22 v\/a28 v\/a45 v\/a99 v\/a103 v\/False
abbrev c337:=¬a41 v\/¬a39 v\/a38 v\/False
abbrev c345:=¬a112 v\/¬a80 v\/¬a2 v\/a12 v\/a98 v\/False
abbrev c348:=¬a98 v\/¬a81 v\/¬a12 v\/a118 v\/False
abbrev c352:=¬a26 v\/¬a17 v\/¬a13 v\/a30 v\/a99 v\/a126 v\/False
abbrev c358:=¬a48 v\/¬a44 v\/a47 v\/False
abbrev c360:=¬a43 v\/¬a31 v\/¬a27 v\/¬a1 v\/a28 v\/a41 v\/a44 v\/a96 v\/False
abbrev c361:=a38 v\/a43 v\/False
abbrev c367:=¬a112 v\/¬a48 v\/¬a40 v\/¬a31 v\/¬a29 v\/¬a27 v\/¬a14 v\/¬a1 v\/a22 v\/a96 v\/a99 v\/a103 v\/False
abbrev c373:=¬a120 v\/¬a88 v\/¬a62 v\/¬a61 v\/¬a58 v\/¬a1 v\/a89 v\/a96 v\/a99 v\/a112 v\/False
abbrev c381:=¬a98 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a16 v\/¬a13 v\/¬a2 v\/a96 v\/a128 v\/False
abbrev c385:=¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a73 v\/¬a24 v\/¬a16 v\/¬a14 v\/¬a6 v\/¬a5 v\/¬a2 v\/a79 v\/False
abbrev c387:=¬a97 v\/¬a95 v\/¬a80 v\/¬a79 v\/¬a72 v\/¬a18 v\/¬a14 v\/a98 v\/a99 v\/False
abbrev c389:=¬a112 v\/¬a68 v\/¬a67 v\/¬a3 v\/¬a2 v\/a89 v\/a96 v\/a128 v\/False
abbrev c404:=¬a97 v\/¬a95 v\/¬a94 v\/¬a89 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a24 v\/¬a6 v\/¬a5 v\/¬a2 v\/a13 v\/a18 v\/False
abbrev c406:=¬a16 v\/¬a9 v\/¬a3 v\/a8 v\/a17 v\/False
abbrev c408:=¬a76 v\/¬a75 v\/¬a73 v\/¬a18 v\/a13 v\/a96 v\/a99 v\/a103 v\/a128 v\/False
abbrev c410:=¬a98 v\/¬a92 v\/¬a81 v\/¬a76 v\/¬a75 v\/¬a73 v\/¬a68 v\/¬a67 v\/¬a17 v\/¬a16 v\/¬a4 v\/a96 v\/a128 v\/False
abbrev c412:=¬a95 v\/¬a80 v\/¬a18 v\/¬a3 v\/a13 v\/a98 v\/a99 v\/False
abbrev c69:=a96 v\/a97 v\/False
abbrev c72:=¬a92 v\/¬a22 v\/a14 v\/a16 v\/False
abbrev c74:=¬a93 v\/a92 v\/False
abbrev c80:=¬a14 v\/a93 v\/a98 v\/False
abbrev c82:=¬a17 v\/a14 v\/a22 v\/False
abbrev c99:=¬a22 v\/¬a13 v\/a9 v\/a93 v\/False
abbrev c101:=¬a101 v\/¬a65 v\/¬a22 v\/¬a14 v\/¬a13 v\/a85 v\/a93 v\/a99 v\/False
abbrev c103:=¬a101 v\/¬a22 v\/¬a14 v\/¬a13 v\/a85 v\/a93 v\/a99 v\/False
abbrev c104:=¬a22 v\/¬a14 v\/¬a13 v\/a85 v\/a93 v\/a99 v\/False
abbrev c108:=¬a22 v\/¬a13 v\/a93 v\/False
abbrev c110:=¬a17 v\/¬a13 v\/a9 v\/a93 v\/False
abbrev c116:=¬a63 v\/¬a13 v\/a93 v\/a100 v\/a101 v\/a104 v\/False
abbrev c118:=¬a63 v\/¬a13 v\/a12 v\/a93 v\/a101 v\/a104 v\/False
abbrev c122:=¬a101 v\/¬a17 v\/¬a14 v\/a93 v\/a96 v\/a104 v\/a105 v\/False
abbrev c126:=¬a101 v\/¬a99 v\/¬a17 v\/¬a14 v\/a30 v\/False
abbrev c128:=¬a104 v\/¬a101 v\/¬a99 v\/¬a17 v\/¬a14 v\/a93 v\/False
abbrev c130:=¬a101 v\/¬a30 v\/¬a17 v\/¬a14 v\/a93 v\/a104 v\/a106 v\/False
abbrev c132:=¬a101 v\/¬a99 v\/¬a17 v\/a22 v\/a93 v\/False
abbrev c134:=¬a99 v\/¬a17 v\/¬a13 v\/a93 v\/False
abbrev c137:=¬a103 v\/a99 v\/a107 v\/False
abbrev c139:=¬a101 v\/¬a91 v\/¬a65 v\/¬a17 v\/¬a13 v\/a22 v\/False
abbrev c143:=¬a101 v\/¬a17 v\/¬a13 v\/a93 v\/False
abbrev c145:=¬a17 v\/¬a13 v\/a93 v\/False
abbrev c147:=¬a99 v\/a13 v\/a93 v\/False
abbrev c149:=¬a17 v\/a93 v\/False
abbrev c151:=¬a15 v\/¬a13 v\/a17 v\/a89 v\/False
abbrev c154:=¬a97 v\/a14 v\/a17 v\/a108 v\/False
abbrev c156:=¬a97 v\/a14 v\/a17 v\/False
abbrev c160:=¬a111 v\/¬a92 v\/¬a18 v\/¬a8 v\/a14 v\/False
abbrev c162:=¬a97 v\/¬a89 v\/¬a77 v\/¬a22 v\/a18 v\/a107 v\/False
abbrev c166:=¬a97 v\/a8 v\/a14 v\/False
abbrev c168:=¬a107 v\/¬a97 v\/a14 v\/False
abbrev c170:=¬a110 v\/¬a97 v\/¬a89 v\/¬a22 v\/¬a18 v\/¬a17 v\/False
abbrev c172:=¬a97 v\/a14 v\/False
abbrev c175:=a14 v\/False
abbrev c180:=a13 v\/a22 v\/False
abbrev c186:=¬a99 v\/¬a89 v\/¬a8 v\/a13 v\/False
abbrev c188:=¬a99 v\/¬a17 v\/a91 v\/False
abbrev c190:=¬a91 v\/a89 v\/False
abbrev c192:=¬a99 v\/¬a8 v\/a13 v\/False
abbrev c193:=¬a99 v\/a13 v\/False
abbrev c195:=¬a99 v\/a89 v\/False
abbrev c197:=¬a99 v\/¬a97 v\/¬a16 v\/¬a14 v\/False
abbrev c199:=¬a99 v\/¬a16 v\/¬a14 v\/False
abbrev c201:=¬a99 v\/a17 v\/False
abbrev c203:=¬a99 v\/a113 v\/False
abbrev c207:=¬a99 v\/False
abbrev c213:=¬a69 v\/¬a17 v\/a112 v\/a115 v\/False
abbrev c216:=¬a88 v\/¬a38 v\/¬a17 v\/a48 v\/a112 v\/a116 v\/False
abbrev c220:=¬a88 v\/¬a17 v\/¬a13 v\/a38 v\/a112 v\/a116 v\/False
abbrev c222:=¬a96 v\/¬a17 v\/a112 v\/a115 v\/False
abbrev c226:=¬a117 v\/¬a65 v\/¬a48 v\/¬a43 v\/¬a17 v\/¬a13 v\/a114 v\/False
abbrev c229:=¬a106 v\/¬a88 v\/¬a65 v\/¬a45 v\/¬a43 v\/¬a17 v\/¬a13 v\/a28 v\/a112 v\/a114 v\/False
abbrev c231:=¬a13 v\/a8 v\/a89 v\/False
abbrev c241:=¬a22 v\/¬a17 v\/¬a13 v\/a89 v\/False
abbrev c243:=¬a112 v\/¬a17 v\/¬a13 v\/a89 v\/False
abbrev c245:=¬a48 v\/¬a44 v\/¬a38 v\/¬a17 v\/a112 v\/a116 v\/False
abbrev c249:=¬a88 v\/¬a17 v\/¬a13 v\/a45 v\/a103 v\/a112 v\/a116 v\/False
abbrev c253:=¬a88 v\/¬a48 v\/¬a40 v\/a28 v\/a96 v\/a103 v\/a112 v\/a120 v\/False
abbrev c255:=¬a88 v\/¬a48 v\/¬a35 v\/¬a34 v\/¬a17 v\/a12 v\/a28 v\/a65 v\/a96 v\/a103 v\/a112 v\/a120 v\/a121 v\/False
abbrev c259:=¬a88 v\/¬a45 v\/¬a36 v\/¬a17 v\/¬a13 v\/a65 v\/a120 v\/False
abbrev c262:=¬a88 v\/¬a45 v\/¬a17 v\/¬a13 v\/a34 v\/a112 v\/False
abbrev c264:=¬a106 v\/¬a88 v\/¬a17 v\/¬a13 v\/a28 v\/a65 v\/a103 v\/a112 v\/False
abbrev c267:=¬a117 v\/¬a105 v\/¬a100 v\/¬a48 v\/¬a43 v\/¬a17 v\/¬a13 v\/a114 v\/False
abbrev c270:=¬a48 v\/¬a45 v\/¬a43 v\/¬a38 v\/¬a29 v\/¬a17 v\/¬a13 v\/a77 v\/a96 v\/a100 v\/a106 v\/a112 v\/a114 v\/a115 v\/False
abbrev c275:=¬a111 v\/¬a105 v\/¬a77 v\/¬a17 v\/a112 v\/a114 v\/False
abbrev c283:=¬a111 v\/¬a88 v\/¬a45 v\/¬a17 v\/¬a13 v\/a28 v\/a65 v\/a96 v\/a106 v\/a112 v\/False
abbrev c285:=¬a93 v\/¬a88 v\/¬a65 v\/¬a30 v\/a106 v\/False
abbrev c287:=¬a111 v\/¬a88 v\/¬a45 v\/¬a17 v\/¬a13 v\/a28 v\/a106 v\/a112 v\/False
abbrev c291:=¬a17 v\/¬a13 v\/a89 v\/False
abbrev c293:=¬a97 v\/¬a96 v\/¬a89 v\/a103 v\/False
abbrev c295:=¬a92 v\/¬a13 v\/a111 v\/False
abbrev c297:=¬a17 v\/¬a13 v\/a97 v\/False
abbrev c304:=¬a97 v\/¬a92 v\/¬a89 v\/¬a79 v\/¬a22 v\/¬a13 v\/False
abbrev c306:=¬a97 v\/¬a22 v\/¬a17 v\/¬a13 v\/False
abbrev c311:=¬a89 v\/¬a71 v\/¬a54 v\/¬a43 v\/¬a34 v\/a96 v\/a118 v\/a121 v\/False
abbrev c313:=¬a112 v\/¬a97 v\/¬a92 v\/¬a89 v\/¬a54 v\/¬a43 v\/¬a34 v\/a96 v\/a118 v\/a121 v\/False
abbrev c315:=¬a112 v\/¬a111 v\/¬a92 v\/¬a38 v\/¬a30 v\/¬a29 v\/a48 v\/a103 v\/a106 v\/False
abbrev c320:=¬a112 v\/¬a48 v\/¬a43 v\/¬a30 v\/a77 v\/a103 v\/a124 v\/False
abbrev c323:=¬a112 v\/¬a89 v\/¬a71 v\/¬a48 v\/¬a45 v\/¬a43 v\/¬a38 v\/¬a30 v\/¬a29 v\/¬a13 v\/a103 v\/a106 v\/a118 v\/False
abbrev c325:=¬a118 v\/¬a111 v\/¬a92 v\/a103 v\/False
abbrev c327:=¬a112 v\/¬a92 v\/¬a89 v\/¬a48 v\/¬a45 v\/¬a43 v\/¬a38 v\/¬a30 v\/¬a29 v\/¬a13 v\/a22 v\/a103 v\/a106 v\/False
abbrev c329:=¬a112 v\/¬a92 v\/¬a89 v\/¬a45 v\/¬a38 v\/¬a30 v\/¬a29 v\/¬a13 v\/a22 v\/a103 v\/a106 v\/False
abbrev c333:=¬a125 v\/¬a35 v\/a29 v\/a118 v\/False
abbrev c334:=¬a112 v\/¬a17 v\/a12 v\/a28 v\/a29 v\/a36 v\/a96 v\/a118 v\/False
abbrev c336:=¬a39 v\/¬a17 v\/a22 v\/a45 v\/a103 v\/False
abbrev c344:=¬a17 v\/¬a13 v\/a45 v\/False
abbrev c349:=¬a89 v\/¬a12 v\/a22 v\/a118 v\/False
abbrev c351:=¬a112 v\/¬a36 v\/¬a17 v\/¬a13 v\/False
abbrev c353:=¬a17 v\/¬a13 v\/a30 v\/a126 v\/False
abbrev c355:=¬a98 v\/¬a17 v\/¬a13 v\/a30 v\/False
abbrev c359:=¬a44 v\/a47 v\/False
abbrev c366:=¬a112 v\/¬a111 v\/¬a89 v\/¬a17 v\/a22 v\/a38 v\/a96 v\/a103 v\/False
abbrev c368:=¬a112 v\/¬a17 v\/¬a13 v\/False
abbrev c370:=¬a17 v\/¬a13 v\/False
abbrev c372:=¬a88 v\/¬a13 v\/a127 v\/False
abbrev c374:=¬a120 v\/a89 v\/a96 v\/a112 v\/False
abbrev c378:=¬a112 v\/¬a13 v\/a89 v\/False
abbrev c380:=¬a13 v\/a89 v\/False
abbrev c382:=¬a98 v\/¬a13 v\/a96 v\/a128 v\/False
abbrev c386:=¬a97 v\/¬a89 v\/¬a16 v\/a79 v\/False
abbrev c388:=¬a13 v\/False
abbrev c390:=a89 v\/a96 v\/a128 v\/False
abbrev c392:=¬a128 v\/a89 v\/False
abbrev c399:=a89 v\/a97 v\/False
abbrev c401:=a89 v\/False
abbrev c403:=a16 v\/False
abbrev c405:=a18 v\/False
abbrev c407:=a8 v\/a17 v\/False
abbrev c409:=a17 v\/False
abbrev c411:=¬a98 v\/False
private abbrev c413 (v:Vars):Prop:=False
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
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b21:c21 v
 b22:c22 v
 b23:c23 v
 b24:c24 v
 b26:c26 v
 b27:c27 v
 b29:c29 v
 b30:c30 v
 b32:c32 v
 b33:c33 v
 b34:c34 v
 b35:c35 v
 b38:c38 v
 b39:c39 v
 b40:c40 v
 b41:c41 v
 b42:c42 v
 b44:c44 v
 b46:c46 v
 b47:c47 v
 b48:c48 v
 b49:c49 v
 b50:c50 v
 b51:c51 v
 b52:c52 v
 b53:c53 v
 b54:c54 v
 b55:c55 v
 b56:c56 v
 b57:c57 v
 b58:c58 v
 b59:c59 v
 b61:c61 v
 b62:c62 v
 b63:c63 v
 b65:c65 v
 b71:c71 v
 b76:c76 v
 b79:c79 v
 b81:c81 v
 b93:c93 v
 b94:c94 v
 b96:c96 v
 b102:c102 v
 b105:c105 v
 b107:c107 v
 b109:c109 v
 b111:c111 v
 b113:c113 v
 b115:c115 v
 b117:c117 v
 b119:c119 v
 b120:c120 v
 b121:c121 v
 b123:c123 v
 b125:c125 v
 b127:c127 v
 b129:c129 v
 b131:c131 v
 b133:c133 v
 b138:c138 v
 b142:c142 v
 b146:c146 v
 b148:c148 v
 b150:c150 v
 b153:c153 v
 b159:c159 v
 b161:c161 v
 b163:c163 v
 b165:c165 v
 b167:c167 v
 b169:c169 v
 b171:c171 v
 b174:c174 v
 b179:c179 v
 b181:c181 v
 b183:c183 v
 b185:c185 v
 b187:c187 v
 b191:c191 v
 b194:c194 v
 b196:c196 v
 b202:c202 v
 b206:c206 v
 b209:c209 v
 b212:c212 v
 b215:c215 v
 b218:c218 v
 b219:c219 v
 b221:c221 v
 b225:c225 v
 b228:c228 v
 b230:c230 v
 b240:c240 v
 b252:c252 v
 b254:c254 v
 b258:c258 v
 b260:c260 v
 b261:c261 v
 b263:c263 v
 b266:c266 v
 b268:c268 v
 b269:c269 v
 b271:c271 v
 b274:c274 v
 b276:c276 v
 b279:c279 v
 b281:c281 v
 b284:c284 v
 b290:c290 v
 b292:c292 v
 b298:c298 v
 b303:c303 v
 b305:c305 v
 b312:c312 v
 b314:c314 v
 b316:c316 v
 b324:c324 v
 b341:c341 v
 b346:c346 v
 b350:c350 v
 b354:c354 v
 b369:c369 v
 b371:c371 v
 b375:c375 v
 b377:c377 v
 b379:c379 v
 b383:c383 v
 b391:c391 v
 b393:c393 v
 b400:c400 v
 b402:c402 v
private theorem aux71 (v:Vars):c71 v:=by
 classical
 by_contra bad
 simp only [c71,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h1;omega
 have r2:0<=v.x+(-1)*v.y:=by unfold a68 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h3;omega
 have r4:0<=v.l:=by unfold a24 at h4;omega
 have r5:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h5;omega
 have r6:0<=1+(-1)*v.b:=by unfold a11 at h6;omega
 have r7:0<=v.h:=by unfold a10 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d:=by unfold a2 at h8;omega
 have r9:0<=2*v.a+v.b:=by unfold a1 at h9;omega
 have r10:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h10;omega
 have r11:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h11;omega
 have impossible:(0:ℤ)<=(-340734346):=by linear_combination 3*r0+811319292*r1+1622638596*r2+811319298*r3+28374*r4+1622638596*r5+35215905*r6+1187269546*r7+728251505*r8+35215905*r9+751900490*r10+435369056*r11
 omega
private theorem aux76 (v:Vars):c76 v:=by
 classical
 by_contra bad
 simp only [c76,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a85 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=v.h:=by unfold a10 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h12;omega
 have r13:0<=2*v.f+v.g:=by unfold a6 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h16;omega
 have impossible:(0:ℤ)<=(-47817430):=by linear_combination 752763362*r0+4*r1+423767668*r2+752763362*r3+1505526724*r4+752763362*r5+657991404*r6+328995702*r7+37832*r8+8*r9+46954540*r10+8*r11+164497851*r12+164497851*r13+211452391*r14+297463730*r15+423767668*r16
 omega
private theorem aux79 (v:Vars):c79 v:=by
 classical
 by_contra bad
 simp only [c79,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C:=by unfold a80 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=v.h:=by unfold a10 at h11;omega
 have r12:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h12;omega
 have r13:0<=v.a+(-1)*v.g:=by unfold a5 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h16;omega
 have r17:0<=v.C:=by unfold a98 at h17;omega
 have impossible:(0:ℤ)<=(-3):=by linear_combination 411460347*r0+r1+176530688*r2+187975121*r3+446970452*r4+223485226*r5+223485226*r6+46954540*r7+93909080*r8+9458*r9+82464643*r10+141020583*r11+23477270*r12+23477270*r13+180092128*r14+23477270*r15+270439768*r16+187975121*r17
 omega
private theorem aux81 (v:Vars):c81 v:=by
 classical
 by_contra bad
 simp only [c81,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h8;omega
 have r9:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a15 at h9;omega
 have r10:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h10;omega
 have r11:0<=v.a+(-1)*v.g:=by unfold a5 at h11;omega
 have r12:0<=v.e:=by unfold a3 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h14;omega
 have r15:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h15;omega
 have impossible:(0:ℤ)<=(-63925197):=by linear_combination 328995702*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439768*r5+135219884*r6+9458*r7+23477270*r8+193775820*r9+23477270*r10+23477270*r11+76663950*r12+209370095*r13+217253090*r14+117111872*r15
 omega
private theorem aux93 (v:Vars):c93 v:=by
 classical
 by_contra bad
 simp only [c93,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a72 at h5;omega
 have r6:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=(-1)+v.A+(-2)*v.B:=by unfold a77 at h11;omega
 have r12:0<=(-1)+v.d+v.C+(-2)*v.D:=by unfold a85 at h12;omega
 have r13:0<=(-2)*v.c+v.d:=by unfold a99 at h13;omega
 have r14:0<=5+(-2)*v.a+(-1)*v.b+6*v.c+(-5)*v.d+(-1)*v.e+(-3)*v.f+(-1)*v.i+(-2)*v.u+2*v.v+2*v.B+(-2)*v.C+3*v.D:=by unfold a102 at h14;omega
 have raw0:0<=(-1)+4*v.a+2*v.b+(-2)*v.c+2*v.d+4*v.f+(-2)*v.v:=by linear_combination r13+r10+r6
 have round0:0<=(-1)+2*v.a+v.b+(-1)*v.c+v.d+2*v.f+(-1)*v.v:=by clear * - raw0;omega
 have raw1:0<=1+4*v.c+(-4)*v.d+2*v.f+(-2)*v.i+(-2)*v.u+2*v.v+(-2)*v.C+2*v.D:=by linear_combination r14+r10+r9+r5+r11+r0
 have round1:0<=2*v.c+(-2)*v.d+v.f+(-1)*v.i+(-1)*v.u+v.v+(-1)*v.C+v.D:=by clear * - raw1;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 6*r1+2*r2+4*r3+2*r4+r6+7*r7+3*r8+5*r12+7*r13+r14+7*round1
 omega
private theorem aux94 (v:Vars):c94 v:=by
 classical
 by_contra bad
 simp only [c94,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-6)+2*v.a+v.b+(-6)*v.c+5*v.d+v.e+3*v.f+v.i+2*v.u+(-2)*v.v+(-2)*v.B+2*v.C+(-3)*v.D:=by unfold a102 at h0;omega
 have r1:0<=(-3)+(-1)*v.D:=by unfold a101 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a90 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C:=by unfold a80 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.x+(-1)*v.y:=by unfold a68 at h9;omega
 have r10:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h10;omega
 have r11:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h11;omega
 have r12:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h12;omega
 have r13:0<=v.l:=by unfold a24 at h13;omega
 have r14:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d:=by unfold a2 at h17;omega
 have r18:0<=(-1)*v.i:=by unfold a96 at h18;omega
 have impossible:(0:ℤ)<=(-350494305):=by linear_combination 531531330*r0+186153380*r1+7*r2+898721770*r3+890373685*r4+172688975*r5+994356578*r6+1028709619*r7+1028709619*r8+1893078376*r9+946539188*r10+449360885*r11+164340890*r12+66206*r13+276671896*r14+1028709619*r15+82170445*r16+1733914490*r17+393195396*r18
 omega
private theorem aux96 (v:Vars):c96 v:=by
 classical
 by_contra bad
 simp only [c96,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+v.i:=by unfold a96 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h7;omega
 have r8:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h9;omega
 have r10:0<=v.l:=by unfold a24 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=v.h:=by unfold a10 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h14;omega
 have r15:0<=2*v.f+v.g:=by unfold a6 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d:=by unfold a2 at h16;omega
 have r17:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h17;omega
 have impossible:(0:ℤ)<=(-141589268):=by linear_combination 881751108*r0+3*r1+952182924*r2+1763502216*r3+881751108*r4+881751108*r5+704945944*r6+352472972*r7+422904782*r8+845809564*r9+28374*r10+458846320*r11+35215905*r12+422904788*r13+387688877*r14+387688877*r15+328823993*r16+106373360*r17
 omega
private theorem aux102 (v:Vars):c102 v:=by
 classical
 by_contra bad
 simp only [c102,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a90 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.x+(-1)*v.y:=by unfold a68 at h9;omega
 have r10:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=2*v.c+(-1)*v.d:=by unfold a2 at h18;omega
 have r19:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h19;omega
 have impossible:(0:ℤ)<=(-294740525):=by linear_combination 817825930*r0+123932388*r1+9*r2+1368267170*r3+408912965*r4+408912965*r5+1065690706*r6+532845353*r7+532845353*r8+2433957912*r9+1216978956*r10+1368267170*r11+85122*r12+1093046532*r13+532845353*r14+211295430*r15+211295430*r16+472838155*r17+1283642320*r18+684133585*r19
 omega
private theorem aux105 (v:Vars):c105 v:=by
 classical
 by_contra bad
 simp only [c105,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=v.h:=by unfold a10 at h14;omega
 have r15:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h17;omega
 have impossible:(0:ℤ)<=(-15594280):=by linear_combination 234924745*r0+137297262*r1+r2+4154760*r3+274594524*r4+137297262*r5+137297262*r6+219330468*r7+109665234*r8+23477270*r9+46954540*r10+9458*r11+266285008*r12+242807740*r13+242807740*r14+23477270*r15+23477270*r16+51109300*r17
 omega
private theorem aux107 (v:Vars):c107 v:=by
 classical
 by_contra bad
 simp only [c107,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=v.h:=by unfold a10 at h11;omega
 have r12:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h12;omega
 have r13:0<=v.a+(-1)*v.g:=by unfold a5 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h15;omega
 have r16:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h16;omega
 have impossible:(0:ℤ)<=(-211295475):=by linear_combination 1400016248*r0+9*r1+366074620*r2+2800032496*r3+1400016248*r4+1400016248*r5+2067883292*r6+1033941646*r7+85122*r8+2349610532*r9+70431810*r10+2349610550*r11+70431810*r12+70431810*r13+2137799975*r14+2349610550*r15+366074620*r16
 omega
private theorem aux109 (v:Vars):c109 v:=by
 classical
 by_contra bad
 simp only [c109,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+(-1)*v.C:=by unfold a98 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=(-1)*v.g:=by unfold a8 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+2*v.d+v.g:=by unfold a9 at h14;omega
 have r15:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h15;omega
 have impossible:(0:ℤ)<=(-176236493):=by linear_combination 2*r0+270439764*r1+r2+270439768*r3+540879532*r4+270439766*r5+270439768*r6+9458*r7+187975123*r8+187975123*r9+11738635*r10+187975123*r11+180092128*r12+11738635*r13+187975123*r14+270439768*r15
 omega
private theorem aux111 (v:Vars):c111 v:=by
 classical
 by_contra bad
 simp only [c111,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=2*v.f+v.g:=by unfold a6 at h7;omega
 have r8:0<=v.a+(-1)*v.g:=by unfold a5 at h8;omega
 have r9:0<=v.e:=by unfold a3 at h9;omega
 have r10:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h10;omega
 have r11:0<=(-2)*v.c+v.d:=by unfold a99 at h11;omega
 have r12:0<=v.f:=by unfold a103 at h12;omega
 have impossible:(0:ℤ)<=(-3):=by linear_combination 270439766*r0+r1+270439768*r2+540879532*r3+270439766*r4+270439766*r5+9458*r6+23477270*r7+23477270*r8+2*r9+270439768*r10+7882995*r11+328995704*r12
 omega
private theorem aux113 (v:Vars):c113 v:=by
 classical
 by_contra bad
 simp only [c113,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a63 at h6;omega
 have r7:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a62 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-1)*v.g:=by unfold a8 at h10;omega
 have r11:0<=2*v.f+v.g:=by unfold a6 at h11;omega
 have r12:0<=v.e:=by unfold a3 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h14;omega
 have r15:0<=2+v.D:=by unfold a101 at h15;omega
 have r16:0<=(-2)+(-1)*v.b:=by unfold a104 at h16;omega
 have impossible:(0:ℤ)<=(-7711283):=by linear_combination 270439766*r0+r1+254673778*r2+525113542*r3+254673776*r4+254673776*r5+7882995*r6+15765990*r7+15765990*r8+9458*r9+180092127*r10+180092127*r11+2*r12+19621630*r13+270439768*r14+15765990*r15+11738635*r16
 omega
private theorem aux115 (v:Vars):c115 v:=by
 classical
 by_contra bad
 simp only [c115,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a90 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C:=by unfold a80 at h4;omega
 have r5:0<=(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a63 at h5;omega
 have r6:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a62 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=v.h:=by unfold a10 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+v.d+v.C+(-2)*v.D:=by unfold a85 at h12;omega
 have r13:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h13;omega
 have r14:0<=(-1)+v.u:=by unfold a100 at h14;omega
 have r15:0<=2+v.D:=by unfold a101 at h15;omega
 have r16:0<=(-2)+(-1)*v.b:=by unfold a104 at h16;omega
 have impossible:(0:ℤ)<=(-7711287):=by linear_combination 270439766*r0+r1+105510474*r2+164929290*r3+105510476*r4+7882993*r5+15765986*r6+15765986*r7+9458*r8+2*r9+2*r10+19621628*r11+105510476*r12+270439768*r13+360184256*r14+375950242*r15+11738635*r16
 omega
private theorem aux117 (v:Vars):c117 v:=by
 classical
 by_contra bad
 simp only [c117,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)*v.u:=by unfold a100 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h8;omega
 have r9:0<=2*v.f+v.g:=by unfold a6 at h9;omega
 have r10:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=(-1)+v.d+v.e+(-1)*v.f+v.i:=by unfold a12 at h11;omega
 have r12:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h12;omega
 have r13:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h13;omega
 have r14:0<=(-2)+(-1)*v.b:=by unfold a104 at h14;omega
 have impossible:(0:ℤ)<=(-93909100):=by linear_combination 673757390*r0+1144823016*r1+4*r2+1755516462*r3+2837275518*r4+1418637759*r5+1418637759*r6+37832*r7+321112709*r8+321112709*r9+368067249*r10+273814743*r11+63063960*r12+1081759072*r13+46954540*r14
 omega
private theorem aux119 (v:Vars):c119 v:=by
 classical
 by_contra bad
 simp only [c119,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h11;omega
 have r12:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h12;omega
 have r13:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h13;omega
 have r14:0<=v.a+(-1)*v.g:=by unfold a5 at h14;omega
 have r15:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h15;omega
 have r16:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h16;omega
 have impossible:(0:ℤ)<=(-234924752):=by linear_combination 234924745*r0+380105002*r1+r2+51109300*r3+321549064*r4+160774532*r5+160774532*r6+219330468*r7+109665234*r8+9458*r9+23477270*r10+23477270*r11+219330470*r12+23477270*r13+23477270*r14+219330472*r15+51109300*r16
 omega
private theorem aux120 (v:Vars):c120 v:=by
 classical
 by_contra bad
 simp only [c120,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h9;omega
 have r10:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h14;omega
 have r15:0<=v.a+(-1)*v.g:=by unfold a5 at h15;omega
 have r16:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h16;omega
 have r17:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h17;omega
 have impossible:(0:ℤ)<=(-234924752):=by linear_combination 234924745*r0+380105002*r1+r2+489770240*r3+760210004*r4+380105002*r5+380105002*r6+219330468*r7+109665234*r8+219330470*r9+438660940*r10+9458*r11+242807740*r12+242807740*r13+23477270*r14+23477270*r15+219330472*r16+51109300*r17
 omega
private theorem aux121 (v:Vars):c121 v:=by
 classical
 by_contra bad
 simp only [c121,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=v.x+(-1)*v.y:=by unfold a68 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h9;omega
 have r10:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h15;omega
 have r16:0<=(-1)*v.i:=by unfold a96 at h16;omega
 have r17:0<=(-2)+(-1)*v.b:=by unfold a104 at h17;omega
 have r18:0<=(-1)+(-2)*v.a+(-1)*v.b+v.m:=by unfold a105 at h18;omega
 have impossible:(0:ℤ)<=(-38899865):=by linear_combination 12*r0+3*r1+779787320*r2+6*r3+6*r4+1591106612*r5+795553306*r6+795553306*r7+31531984*r8+15765992*r9+230980792*r10+28374*r11+7882993*r12+787670313*r13+274079690*r14+779787320*r15+128369868*r16+35215905*r17+230980792*r18
 omega
private theorem aux123 (v:Vars):c123 v:=by
 classical
 by_contra bad
 simp only [c123,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=(-1)+v.i:=by unfold a96 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h13;omega
 have r14:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h14;omega
 have r15:0<=(-2)+(-1)*v.b:=by unfold a104 at h15;omega
 have impossible:(0:ℤ)<=(-1301285277):=by linear_combination 923923155*r0+1505526726*r1+8*r2+847535340*r3+3011053452*r4+1505526726*r5+1505526726*r6+1315982804*r7+657991402*r8+75664*r9+328995705*r10+1176531021*r11+422904785*r12+16*r13+847535340*r14+93909080*r15
 omega
private theorem aux125 (v:Vars):c125 v:=by
 classical
 by_contra bad
 simp only [c125,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.x+(-1)*v.y:=by unfold a68 at h9;omega
 have r10:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h10;omega
 have r11:0<=v.m:=by unfold a26 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=(-1)+2*v.a+v.b+(-1)*v.m:=by unfold a30 at h18;omega
 have impossible:(0:ℤ)<=(-955301):=by linear_combination 4*r0+218424100*r1+135219880*r2+r3+2*r4+2*r5+270439764*r6+135219882*r7+135219882*r8+270439768*r9+135219884*r10+52970956*r11+9458*r12+91087211*r13+44132671*r14+23477270*r15+23477270*r16+14638985*r17+52970956*r18
 omega
private theorem aux127 (v:Vars):c127 v:=by
 classical
 by_contra bad
 simp only [c127,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=1+v.b:=by unfold a104 at h0;omega
 have r1:0<=(-3)+(-1)*v.D:=by unfold a101 at h1;omega
 have r2:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.z+(-1)*v.B:=by unfold a76 at h7;omega
 have r8:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h8;omega
 have r9:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h9;omega
 have r10:0<=v.x+(-1)*v.y:=by unfold a68 at h10;omega
 have r11:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h12;omega
 have r13:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h13;omega
 have r14:0<=v.l:=by unfold a24 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h16;omega
 have r17:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h17;omega
 have r18:0<=v.a+(-1)*v.g:=by unfold a5 at h18;omega
 have r19:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h19;omega
 have impossible:(0:ℤ)<=(-46782858):=by linear_combination 217468807*r0+12*r1+569554358*r2+3*r3+694207408*r4+6*r5+6*r6+1505526700*r7+752763350*r8+752763350*r9+117111896*r10+58555948*r11+188190836*r12+188190836*r13+28374*r14+534647395*r15+218115955*r16+505369424*r17+505369424*r18+694207408*r19
 omega
private theorem aux129 (v:Vars):c129 v:=by
 classical
 by_contra bad
 simp only [c129,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.x+(-1)*v.y:=by unfold a68 at h9;omega
 have r10:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h15;omega
 have r16:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h16;omega
 have r17:0<=(-2)+(-1)*v.b:=by unfold a104 at h17;omega
 have r18:0<=(-1)*v.m:=by unfold a106 at h18;omega
 have impossible:(0:ℤ)<=(-38899865):=by linear_combination 12*r0+795553300*r1+3*r2+779787320*r3+6*r4+6*r5+1591106612*r6+795553306*r7+795553306*r8+31531984*r9+15765992*r10+230980792*r11+28374*r12+7882993*r13+787670313*r14+274079690*r15+779787320*r16+35215905*r17+230980792*r18
 omega
private theorem aux131 (v:Vars):c131 v:=by
 classical
 by_contra bad
 simp only [c131,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+v.m:=by unfold a106 at h0;omega
 have r1:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h1;omega
 have r2:0<=(-3)+(-1)*v.D:=by unfold a101 at h2;omega
 have r3:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h3;omega
 have r4:0<=v.i:=by unfold a95 at h4;omega
 have r5:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h6;omega
 have r7:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h7;omega
 have r8:0<=v.z+(-1)*v.B:=by unfold a76 at h8;omega
 have r9:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h9;omega
 have r10:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h10;omega
 have r11:0<=v.x+(-1)*v.y:=by unfold a68 at h11;omega
 have r12:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h12;omega
 have r13:0<=v.l:=by unfold a24 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h15;omega
 have r16:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h16;omega
 have r17:0<=(-2)+(-1)*v.b:=by unfold a104 at h17;omega
 have impossible:(0:ℤ)<=(-955301):=by linear_combination 52970956*r0+52970956*r1+4*r2+194946830*r3+135219880*r4+r5+2*r6+2*r7+270439764*r8+135219882*r9+135219882*r10+270439768*r11+135219884*r12+9458*r13+67609941*r14+67609941*r15+26377620*r16+11738635*r17
 omega
private theorem aux133 (v:Vars):c133 v:=by
 classical
 by_contra bad
 simp only [c133,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=1+v.b:=by unfold a104 at h0;omega
 have r1:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h4;omega
 have r5:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h6;omega
 have r7:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h11;omega
 have r12:0<=v.a+(-1)*v.g:=by unfold a5 at h12;omega
 have r13:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h13;omega
 have r14:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h14;omega
 have r15:0<=2+v.D:=by unfold a101 at h15;omega
 have impossible:(0:ℤ)<=(-171537102):=by linear_combination 493493557*r0+1981013408*r1+3632828828*r2+11*r3+2974837448*r4+5949674852*r5+2316846024*r6+2316846024*r7+104038*r8+1738730641*r9+1738730641*r10+1245237084*r11+1245237084*r12+657991424*r13+2974837448*r14+1315982804*r15
 omega
private theorem aux138 (v:Vars):c138 v:=by
 classical
 by_contra bad
 simp only [c138,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-3)+(-1)*v.D:=by unfold a101 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h9;omega
 have r10:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h16;omega
 have impossible:(0:ℤ)<=(-48512582):=by linear_combination 26593340*r0+399427512*r1+r2+555008600*r3+825448364*r4+426020852*r5+426020852*r6+270439768*r7+135219884*r8+277504300*r9+555008600*r10+9458*r11+265765665*r12+265765665*r13+11738635*r14+247702070*r15+264207632*r16
 omega
private theorem aux142 (v:Vars):c142 v:=by
 classical
 by_contra bad
 simp only [c142,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-2)+(-1)*v.c:=by unfold a107 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a90 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h9;omega
 have r10:0<=v.l:=by unfold a24 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h12;omega
 have r13:0<=2*v.f+v.g:=by unfold a6 at h13;omega
 have r14:0<=v.a+(-1)*v.g:=by unfold a5 at h14;omega
 have r15:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d:=by unfold a2 at h16;omega
 have r17:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h17;omega
 have impossible:(0:ℤ)<=(-36216055):=by linear_combination 423767672*r0+405659640*r1+3*r2+12*r3+811319280*r4+405659640*r5+405659640*r6+811319304*r7+405659652*r8+12*r9+28374*r10+405659640*r11+96887905*r12+167319715*r13+70431810*r14+96887911*r15+593894509*r16+6*r17
 omega
private theorem aux146 (v:Vars):c146 v:=by
 classical
 by_contra bad
 simp only [c146,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+v.d+(-1)*v.i+v.u+(-1)*v.z:=by unfold a91 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a62 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a61 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h13;omega
 have r14:0<=2*v.f+v.g:=by unfold a6 at h14;omega
 have r15:0<=v.a+(-1)*v.g:=by unfold a5 at h15;omega
 have r16:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h16;omega
 have r17:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h17;omega
 have r18:0<=(-1)+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a93 at h18;omega
 have impossible:(0:ℤ)<=(-196117848):=by linear_combination 230980787*r0+376381678*r1+2*r2+47385982*r3+588265510*r4+294132755*r5+294132755*r6+328995700*r7+164497850*r8+164497854*r9+82248927*r10+164497854*r11+18916*r12+82248923*r13+46954540*r14+46954540*r15+82248927*r16+294132755*r17+211883836*r18
 omega
private theorem aux148 (v:Vars):c148 v:=by
 classical
 by_contra bad
 simp only [c148,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-2)+(-1)*v.c:=by unfold a107 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a90 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a62 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a61 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h13;omega
 have r14:0<=2*v.f+v.g:=by unfold a6 at h14;omega
 have r15:0<=v.a+(-1)*v.g:=by unfold a5 at h15;omega
 have r16:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d:=by unfold a2 at h17;omega
 have r18:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h18;omega
 have impossible:(0:ℤ)<=(-344987784):=by linear_combination 423767672*r0+405659640*r1+3*r2+193775822*r3+617543470*r4+308771735*r5+308771735*r6+811319304*r7+405659652*r8+193775822*r9+96887911*r10+193775822*r11+28374*r12+96887905*r13+70431810*r14+70431810*r15+96887911*r16+690782414*r17+308771735*r18
 omega
private theorem aux150 (v:Vars):c150 v:=by
 classical
 by_contra bad
 simp only [c150,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h3;omega
 have r4:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h4;omega
 have r5:0<=v.l:=by unfold a24 at h5;omega
 have r6:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h6;omega
 have r7:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a15 at h7;omega
 have r8:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a10 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h12;omega
 have r13:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h13;omega
 have impossible:(0:ℤ)<=(-811319295):=by linear_combination 881751108*r0+3*r1+1622638596*r2+811319298*r3+1622638596*r4+28374*r5+352472972*r6+881751108*r7+810593665*r8+35215905*r9+422904788*r10+716512870*r11+846535203*r12+811319292*r13
 omega
private theorem aux153 (v:Vars):c153 v:=by
 classical
 by_contra bad
 simp only [c153,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=v.z:=by unfold a97 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.l:=by unfold a24 at h4;omega
 have r5:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h5;omega
 have r6:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a15 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a11 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d:=by unfold a2 at h8;omega
 have r9:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h9;omega
 have r10:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h10;omega
 have r11:0<=5+(-2)*v.a+(-1)*v.b+(-4)*v.f:=by unfold a108 at h11;omega
 have impossible:(0:ℤ)<=(-63768245):=by linear_combination 2163518128*r0+2645841718*r1+4*r2+1081759072*r3+37832*r4+599435466*r5+482323590*r6+46954540*r7+1408500755*r8+840597261*r9+241161795*r10+194207255*r11
 omega
private theorem aux159 (v:Vars):c159 v:=by
 classical
 by_contra bad
 simp only [c159,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=v.l:=by unfold a24 at h4;omega
 have r5:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a18 at h5;omega
 have r6:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a15 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a11 at h7;omega
 have r8:0<=(-1)*v.g:=by unfold a8 at h8;omega
 have r9:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h9;omega
 have r10:0<=v.e:=by unfold a3 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h12;omega
 have impossible:(0:ℤ)<=(-323195006):=by linear_combination 540879532*r0+564356802*r1+r2+270439764*r3+9458*r4+229423162*r5+564356802*r6+11738635*r7+11738635*r8+11738635*r9+64493876*r10+33133609*r11+334933640*r12
 omega
private theorem aux161 (v:Vars):c161 v:=by
 classical
 by_contra bad
 simp only [c161,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.z:=by unfold a97 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=(-1)*v.A+2*v.B:=by unfold a77 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+(-2)*v.e+v.f+v.h:=by unfold a18 at h12;omega
 have r13:0<=1+v.c:=by unfold a107 at h13;omega
 have impossible:(0:ℤ)<=(-34353036):=by linear_combination 329858576*r0+435369054*r1+r2+270439768*r3+105510478*r4+211020956*r5+105510478*r6+9458*r7+59418808*r8+11738635*r9+203137963*r10+11738635*r11+105510478*r12+59418808*r13
 omega
private theorem aux163 (v:Vars):c163 v:=by
 classical
 by_contra bad
 simp only [c163,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.x+(-1)*v.y:=by unfold a68 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h2;omega
 have r3:0<=v.l:=by unfold a24 at h3;omega
 have r4:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h4;omega
 have r5:0<=v.h:=by unfold a10 at h5;omega
 have r6:0<=2*v.f+v.g:=by unfold a6 at h6;omega
 have r7:0<=v.a+(-1)*v.g:=by unfold a5 at h7;omega
 have r8:0<=v.e:=by unfold a3 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h11;omega
 have impossible:(0:ℤ)<=(-58555937):=by linear_combination r0+540879532*r1+270439766*r2+9458*r3+540879532*r4+58555938*r5+23477270*r6+23477270*r7+482323596*r8+50672943*r9+58555938*r10+270439764*r11
 omega
private theorem aux165 (v:Vars):c165 v:=by
 classical
 by_contra bad
 simp only [c165,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.z:=by unfold a97 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h7;omega
 have r8:0<=v.h:=by unfold a10 at h8;omega
 have r9:0<=v.a+(-1)*v.g:=by unfold a5 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=(-1)+v.g:=by unfold a8 at h11;omega
 have r12:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h12;omega
 have impossible:(0:ℤ)<=(-11013005):=by linear_combination 870738112*r0+870738112*r1+3*r2+59418820*r3+751900484*r4+375950242*r5+28374*r6+751900484*r7+316531434*r8+70431810*r9+728251505*r10+70431810*r11+316531434*r12
 omega
private theorem aux167 (v:Vars):c167 v:=by
 classical
 by_contra bad
 simp only [c167,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-2)+(-1)*v.c:=by unfold a107 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h6;omega
 have r7:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=(-1)*v.g:=by unfold a8 at h11;omega
 have r12:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a14 at h14;omega
 have impossible:(0:ℤ)<=(-187092530):=by linear_combination 140863620*r0+751900496*r1+1187269546*r2+3*r3+811319304*r4+870738100*r5+435369050*r6+435369050*r7+28374*r8+375950242*r9+35215905*r10+35215905*r11+35215905*r12+798683315*r13+375950242*r14
 omega
private theorem aux169 (v:Vars):c169 v:=by
 classical
 by_contra bad
 simp only [c169,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-5)+2*v.a+v.b+4*v.f:=by unfold a110 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h8;omega
 have r9:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a18 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have impossible:(0:ℤ)<=(-11209136):=by linear_combination 52755239*r0+623579482*r1+623579482*r2+2*r3+82699954*r4+458179582*r5+229089791*r6+18916*r7+341067706*r8+29277969*r9+29277969*r10+23477270*r11+354579689*r12
 omega
private theorem aux171 (v:Vars):c171 v:=by
 classical
 by_contra bad
 simp only [c171,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a109 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=(-1)*v.A+2*v.B:=by unfold a77 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=(-1)*v.g:=by unfold a8 at h11;omega
 have r12:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=1+v.c:=by unfold a107 at h14;omega
 have impossible:(0:ℤ)<=(-5506502):=by linear_combination 29709404*r0+270439768*r1+435369054*r2+r3+270439768*r4+135219882*r5+270439764*r6+135219882*r7+9458*r8+105510478*r9+11738635*r10+11738635*r11+11738635*r12+226615233*r13+12464268*r14
 omega
private theorem aux174 (v:Vars):c174 v:=by
 classical
 by_contra bad
 simp only [c174,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=(-1)*v.A+2*v.B:=by unfold a77 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a76 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a15 at h7;omega
 have r8:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a10 at h10;omega
 have r11:0<=v.e:=by unfold a3 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+(-1)*v.z:=by unfold a97 at h14;omega
 have impossible:(0:ℤ)<=(-393921014):=by linear_combination r0+405659648*r1+811319296*r2+405659648*r3+270439768*r4+135219884*r5+9458*r6+29709406*r7+105510478*r8+11738635*r9+375950242*r10+29709410*r11+232847365*r12+11738635*r13+540879532*r14
 omega
private theorem aux179 (v:Vars):c179 v:=by
 classical
 by_contra bad
 simp only [c179,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a76 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.e:=by unfold a3 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h13;omega
 have r14:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h14;omega
 have impossible:(0:ℤ)<=(-64062434):=by linear_combination 375950242*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439768*r5+135219884*r6+9458*r7+240730360*r8+11738635*r9+29709410*r10+232847365*r11+11738635*r12+135219882*r13+211020952*r14
 omega
private theorem aux181 (v:Vars):c181 v:=by
 classical
 by_contra bad
 simp only [c181,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a10 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h11;omega
 have r12:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+v.g:=by unfold a8 at h14;omega
 have r15:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h15;omega
 have impossible:(0:ℤ)<=(-95976626):=by linear_combination 254673782*r0+270439764*r1+2*r2+540879528*r3+270439764*r4+270439764*r5+540879536*r6+270439768*r7+18916*r8+23477270*r9+4*r10+135219884*r11+120365179*r12+38331975*r13+135219884*r14+270439760*r15
 omega
private theorem aux183 (v:Vars):c183 v:=by
 classical
 by_contra bad
 simp only [c183,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=(-1)*v.g:=by unfold a8 at h11;omega
 have r12:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h12;omega
 have r13:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h13;omega
 have r14:0<=v.f:=by unfold a103 at h14;omega
 have impossible:(0:ℤ)<=(-3855643):=by linear_combination 15594277*r0+93909084*r1+317394308*r2+r3+270439768*r4+446970448*r5+223485224*r6+223485224*r7+9458*r8+46954540*r9+11738635*r10+11738635*r11+11738635*r12+223485224*r13+328995702*r14
 omega
private theorem aux185 (v:Vars):c185 v:=by
 classical
 by_contra bad
 simp only [c185,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+v.i:=by unfold a96 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.h:=by unfold a10 at h9;omega
 have r10:0<=(-1)*v.g:=by unfold a8 at h10;omega
 have r11:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h13;omega
 have r14:0<=v.f:=by unfold a103 at h14;omega
 have impossible:(0:ℤ)<=(-485870288):=by linear_combination 540879532*r0+2*r1+540879536*r2+1081759064*r3+540879532*r4+540879532*r5+18916*r6+31531972*r7+23477270*r8+31531976*r9+7882993*r10+7882993*r11+15594277*r12+509347556*r13+720368512*r14
 omega
private theorem aux187 (v:Vars):c187 v:=by
 classical
 by_contra bad
 simp only [c187,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x:=by unfold a93 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a62 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a61 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.f+v.g:=by unfold a6 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=2*v.a+v.b:=by unfold a1 at h17;omega
 have r18:0<=(-1)+v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a91 at h18;omega
 have impossible:(0:ℤ)<=(-223097799):=by linear_combination 787670313*r0+270439762*r1+3*r2+270439756*r3+540879524*r4+270439762*r5+270439762*r6+1081759060*r7+540879530*r8+12*r9+6*r10+12*r11+28374*r12+270439762*r13+23692987*r14+23045836*r15+23045836*r16+294132755*r17+270439768*r18
 omega
private theorem aux191 (v:Vars):c191 v:=by
 classical
 by_contra bad
 simp only [c191,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h1;omega
 have r2:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h2;omega
 have r3:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h3;omega
 have r4:0<=v.l:=by unfold a24 at h4;omega
 have r5:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h5;omega
 have r6:0<=1+(-1)*v.b:=by unfold a11 at h6;omega
 have r7:0<=(-1)*v.g:=by unfold a8 at h7;omega
 have r8:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h8;omega
 have r9:0<=2*v.a+v.b:=by unfold a1 at h9;omega
 have r10:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h11;omega
 have r12:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h12;omega
 have r13:0<=v.f:=by unfold a103 at h13;omega
 have impossible:(0:ℤ)<=(-242935142):=by linear_combination r0+540879532*r1+270439766*r2+540879532*r3+9458*r4+270439764*r5+11738635*r6+75492935*r7+75492935*r8+79348577*r9+127336889*r10+127336889*r11+270439764*r12+360184256*r13
 omega
private theorem aux194 (v:Vars):c194 v:=by
 classical
 by_contra bad
 simp only [c194,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h3;omega
 have r4:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h16;omega
 have impossible:(0:ℤ)<=(-97411769):=by linear_combination 274079689*r0+82464642*r1+r2+187975124*r3+164929284*r4+82464642*r5+82464642*r6+187975124*r7+93987562*r8+93987562*r9+187975124*r10+9458*r11+93987560*r12+93987560*r13+11738635*r14+105726197*r15+105510480*r16
 omega
private theorem aux196 (v:Vars):c196 v:=by
 classical
 by_contra bad
 simp only [c196,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have impossible:(0:ℤ)<=(-257666553):=by linear_combination 728251505*r0+751900496*r1+1187269546*r2+3*r3+811319304*r4+870738100*r5+435369050*r6+435369050*r7+28374*r8+375950242*r9+59418808*r10+35215905*r11+35215905*r12
 omega
private theorem aux202 (v:Vars):c202 v:=by
 classical
 by_contra bad
 simp only [c202,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=v.e:=by unfold a3 at h13;omega
 have r14:0<=2*v.a+v.b+v.d+(-1)*v.f+(-2)*v.i:=by unfold a113 at h14;omega
 have impossible:(0:ℤ)<=(-97627484):=by linear_combination 379805884*r0+505369428*r1+r2+105510476*r3+164929288*r4+82464644*r5+82464644*r6+375950244*r7+187975122*r8+9458*r9+199713757*r10+117249113*r11+11738635*r12+2*r13+211452392*r14
 omega
private theorem aux206 (v:Vars):c206 v:=by
 classical
 by_contra bad
 simp only [c206,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-2)*v.a+(-1)*v.b+(-1)*v.d+v.f+2*v.i:=by unfold a113 at h0;omega
 have r1:0<=(-1)+2*v.c+(-1)*v.d:=by unfold a99 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.x+(-1)*v.y:=by unfold a68 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h14;omega
 have impossible:(0:ℤ)<=(-25034903):=by linear_combination 82464642*r0+506927057*r1+2*r2+211020960*r3+329858568*r4+164929284*r5+164929284*r6+751900496*r7+375950248*r8+18916*r9+146742803*r10+18186485*r11+23477270*r12+252684715*r13+4*r14
 omega
private theorem aux209 (v:Vars):c209 v:=by
 classical
 by_contra bad
 simp only [c209,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x:=by unfold a93 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h4;omega
 have r5:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a72 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h7;omega
 have r8:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h10;omega
 have r11:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h11;omega
 have r12:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h12;omega
 have r13:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a18 at h13;omega
 have r14:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h15;omega
 have r16:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d:=by unfold a2 at h17;omega
 have r18:0<=1+(-1)*v.k:=by unfold a28 at h18;omega
 have r19:0<=(-1)+v.k:=by unfold a29 at h19;omega
 have r20:0<=(-1)+v.d+v.e+(-2)*v.y:=by unfold a69 at h20;omega
 have r21:0<=(-1)+v.A+(-2)*v.B:=by unfold a77 at h21;omega
 have r22:0<=(-1)*v.i:=by unfold a96 at h22;omega
 have r23:0<=(-2)*v.c+v.d:=by unfold a99 at h23;omega
 have raw0:0<=1+2*v.c+(-2)*v.d+(-2)*v.f+2*v.y:=by linear_combination r15+r6+r13
 have round0:0<=v.c+(-1)*v.d+(-1)*v.f+v.y:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r14+r16+r20+2*round0
 omega
private theorem aux212 (v:Vars):c212 v:=by
 classical
 by_contra bad
 simp only [c212,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a76 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h4;omega
 have r5:0<=(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a69 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=(-1)+v.c:=by unfold a112 at h15;omega
 have r16:0<=3+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a115 at h16;omega
 have impossible:(0:ℤ)<=(-64062430):=by linear_combination 135219882*r0+r1+270439764*r2+135219882*r3+135219882*r4+135219882*r5+270439764*r6+2*r7+4*r8+9458*r9+120365180*r10+14854702*r11+11738635*r12+142191589*r13+132103817*r14+211020960*r15+4*r16
 omega
private theorem aux215 (v:Vars):c215 v:=by
 classical
 by_contra bad
 simp only [c215,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a47 at h8;omega
 have r9:0<=(-1)*v.h+v.o+(-1)*v.q:=by unfold a44 at h9;omega
 have r10:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h10;omega
 have r11:0<=v.m:=by unfold a26 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=2*v.a+v.b:=by unfold a1 at h16;omega
 have r17:0<=(-2)*v.c+v.d:=by unfold a99 at h17;omega
 have r18:0<=(-1)+v.c:=by unfold a112 at h18;omega
 have r19:0<=3+(-1)*v.k:=by unfold a116 at h19;omega
 have impossible:(0:ℤ)<=(-807771793):=by linear_combination 135219882*r0+r1+270439768*r2+270439764*r3+135219882*r4+135219882*r5+135219884*r6+270439768*r7+135219882*r8+135219882*r9+67609941*r10+67609941*r11+9458*r12+255585062*r13+14854702*r14+11738635*r15+267323699*r16+533907821*r17+1292780016*r18+67609941*r19
 omega
private theorem aux218 (v:Vars):c218 v:=by
 classical
 by_contra bad
 simp only [c218,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a47 at h8;omega
 have r9:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q:=by unfold a39 at h9;omega
 have r10:0<=v.n:=by unfold a31 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-2)*v.c+v.d:=by unfold a99 at h16;omega
 have r17:0<=(-1)+v.c:=by unfold a112 at h17;omega
 have r18:0<=3+(-1)*v.k:=by unfold a116 at h18;omega
 have impossible:(0:ℤ)<=(-1209883940):=by linear_combination 270439764*r0+2*r1+540879536*r2+540879528*r3+270439764*r4+270439764*r5+270439768*r6+540879536*r7+270439764*r8+67609941*r9+67609941*r10+18916*r11+511170124*r12+29709404*r13+23477270*r14+737477221*r15+1067815642*r16+2585560032*r17+270439764*r18
 omega
private theorem aux219 (v:Vars):c219 v:=by
 classical
 by_contra bad
 simp only [c219,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h9;omega
 have r10:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q:=by unfold a39 at h10;omega
 have r11:0<=v.n:=by unfold a31 at h11;omega
 have r12:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h12;omega
 have r13:0<=v.l:=by unfold a24 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h14;omega
 have r15:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=2*v.a+v.b:=by unfold a1 at h17;omega
 have r18:0<=(-1)+(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a38 at h18;omega
 have r19:0<=(-2)*v.c+v.d:=by unfold a99 at h19;omega
 have r20:0<=(-1)+v.c:=by unfold a112 at h20;omega
 have r21:0<=3+(-1)*v.k:=by unfold a116 at h21;omega
 have impossible:(0:ℤ)<=(-330954707):=by linear_combination 2*r0+270439772*r1+540879528*r2+270439764*r3+270439764*r4+270439764*r5+135219882*r6+135219886*r7+270439772*r8+135219882*r9+67609941*r10+67609941*r11+67609941*r12+18916*r13+375950242*r14+105510478*r15+23477270*r16+602257339*r17+67609941*r18+391716232*r19+1503800976*r20+202829823*r21
 omega
private theorem aux221 (v:Vars):c221 v:=by
 classical
 by_contra bad
 simp only [c221,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+v.i:=by unfold a96 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a76 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=(-1)+v.c:=by unfold a112 at h15;omega
 have r16:0<=3+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a115 at h16;omega
 have impossible:(0:ℤ)<=(-64062430):=by linear_combination 135219882*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439764*r5+135219882*r6+2*r7+4*r8+9458*r9+120365180*r10+14854702*r11+11738635*r12+142191589*r13+132103817*r14+211020960*r15+4*r16
 omega
private theorem aux225 (v:Vars):c225 v:=by
 classical
 by_contra bad
 simp only [c225,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=(-5)+(-1)*v.e+v.h+(-1)*v.k+v.q:=by unfold a117 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x:=by unfold a93 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h8;omega
 have r9:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h9;omega
 have r10:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h10;omega
 have r11:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h11;omega
 have r12:0<=v.k+(-1)*v.l:=by unfold a25 at h12;omega
 have r13:0<=v.l:=by unfold a24 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h14;omega
 have r15:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d:=by unfold a2 at h17;omega
 have r18:0<=2*v.a+v.b:=by unfold a1 at h18;omega
 have r19:0<=2+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a114 at h19;omega
 have impossible:(0:ℤ)<=(-210805243):=by linear_combination 375950244*r0+82464642*r1+r2+375950240*r3+916829772*r4+458414886*r5+458414886*r6+187975120*r7+375950240*r8+187975122*r9+93987561*r10+93987561*r11+93987561*r12+93997019*r13+93987560*r14+11522918*r15+11738635*r16+274079689*r17+105726197*r18+646390008*r19
 omega
private theorem aux228 (v:Vars):c228 v:=by
 classical
 by_contra bad
 simp only [c228,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+(-2)*v.e+v.f+v.h:=by unfold a18 at h13;omega
 have r14:0<=(-1)+v.c:=by unfold a112 at h14;omega
 have r15:0<=2+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a114 at h15;omega
 have impossible:(0:ℤ)<=(-162477922):=by linear_combination 435369050*r0+3*r1+751900496*r2+870738100*r3+435369050*r4+435369050*r5+375950248*r6+751900496*r7+28374*r8+59418808*r9+35215905*r10+352301257*r11+411166153*r12+375950242*r13+751900496*r14+59418808*r15
 omega
private theorem aux230 (v:Vars):c230 v:=by
 classical
 by_contra bad
 simp only [c230,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.x+(-1)*v.y:=by unfold a68 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h2;omega
 have r3:0<=v.l:=by unfold a24 at h3;omega
 have r4:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h4;omega
 have r5:0<=v.h:=by unfold a10 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h6;omega
 have r7:0<=2*v.f+v.g:=by unfold a6 at h7;omega
 have r8:0<=v.a+(-1)*v.g:=by unfold a5 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=2*v.a+v.b:=by unfold a1 at h10;omega
 have r11:0<=(-1)+v.g:=by unfold a8 at h11;omega
 have r12:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h12;omega
 have impossible:(0:ℤ)<=(-105941914):=by linear_combination r0+540879532*r1+270439766*r2+9458*r3+2*r4+2*r5+135219883*r6+52755238*r7+23477270*r8+262556773*r9+135219883*r10+105941915*r11+270439764*r12
 omega
private theorem aux240 (v:Vars):c240 v:=by
 classical
 by_contra bad
 simp only [c240,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.l:=by unfold a24 at h2;omega
 have r3:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h3;omega
 have r4:0<=1+(-1)*v.b:=by unfold a11 at h4;omega
 have r5:0<=(-1)*v.g:=by unfold a8 at h5;omega
 have r6:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h6;omega
 have r7:0<=v.e:=by unfold a3 at h7;omega
 have r8:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h8;omega
 have r9:0<=(-2)*v.c+v.d:=by unfold a99 at h9;omega
 have r10:0<=v.f:=by unfold a103 at h10;omega
 have impossible:(0:ℤ)<=(-258701130):=by linear_combination 540879532*r0+r1+9458*r2+1128713604*r3+11738635*r4+11738635*r5+11738635*r6+858273840*r7+270439764*r8+301800031*r9+105510478*r10
 omega
private theorem aux252 (v:Vars):c252 v:=by
 classical
 by_contra bad
 simp only [c252,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h1;omega
 have r2:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h2;omega
 have r3:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h3;omega
 have r4:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.m+(-1)*v.n+2*v.o:=by unfold a40 at h5;omega
 have r6:0<=v.n:=by unfold a31 at h6;omega
 have r7:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=1+(-1)*v.k:=by unfold a28 at h12;omega
 have r13:0<=(-1)*v.i:=by unfold a96 at h13;omega
 have r14:0<=(-2)*v.c+v.d:=by unfold a99 at h14;omega
 have r15:0<=v.f:=by unfold a103 at h15;omega
 have r16:0<=(-1)+v.c:=by unfold a112 at h16;omega
 have r17:0<=(-2)+v.z:=by unfold a120 at h17;omega
 have impossible:(0:ℤ)<=(-123481250):=by linear_combination r0+270439768*r1+135219884*r2+270439768*r3+270439764*r4+135219882*r5+135219882*r6+135219882*r7+9458*r8+540879528*r9+11738635*r10+282178401*r11+405659646*r12+270439764*r13+413542641*r14+646390006*r15+270439768*r16+270439764*r17
 omega
private theorem aux254 (v:Vars):c254 v:=by
 classical
 by_contra bad
 simp only [c254,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a76 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a68 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=(-1)*v.b+(-1)*v.p+2*v.t:=by unfold a54 at h8;omega
 have r9:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+2*v.h+(-1)*v.k+v.p:=by unfold a34 at h10;omega
 have r11:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=2*v.a+v.b:=by unfold a1 at h16;omega
 have r17:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h17;omega
 have r18:0<=(-1)*v.i:=by unfold a96 at h18;omega
 have r19:0<=(-1)+v.c:=by unfold a112 at h19;omega
 have r20:0<=(-1)+3*v.a+2*v.b+(-2)*v.c+v.d+v.f+(-1)*v.h+(-1)*v.o+2*v.q+(-1)*v.t:=by unfold a121 at h20;omega
 have impossible:(0:ℤ)<=(-49207742):=by linear_combination r0+4*r1+270439764*r2+135219882*r3+135219882*r4+270439764*r5+135219882*r6+4*r7+120365180*r8+120365180*r9+120365180*r10+120365180*r11+9458*r12+135219882*r13+11738635*r14+262556769*r15+11738637*r16+2*r17+346240838*r18+211020960*r19+240730360*r20
 omega
private theorem aux258 (v:Vars):c258 v:=by
 classical
 by_contra bad
 simp only [c258,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h6;omega
 have r7:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h7;omega
 have r8:0<=2*v.a+v.b+2*v.d+v.k+(-1)*v.o:=by unfold a36 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h15;omega
 have r16:0<=(-2)+v.z:=by unfold a120 at h16;omega
 have impossible:(0:ℤ)<=(-28892284):=by linear_combination 170390042*r0+r1+270439768*r2+200099444*r3+100049722*r4+100049722*r5+270439768*r6+170390042*r7+170390042*r8+9458*r9+102780100*r10+2730378*r11+11738635*r12+265287149*r13+79348577*r14+135219884*r15+70340320*r16
 omega
private theorem aux260 (v:Vars):c260 v:=by
 classical
 by_contra bad
 simp only [c260,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=1+(-1)*v.z:=by unfold a120 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-2)*v.c+v.d:=by unfold a99 at h13;omega
 have r14:0<=(-1)+v.c:=by unfold a112 at h14;omega
 have impossible:(0:ℤ)<=(-334502206):=by linear_combination 270439764*r0+r1+270439768*r2+540879528*r3+270439764*r4+270439764*r5+135219884*r6+270439768*r7+9458*r8+187975121*r9+187975121*r10+11738635*r11+334933640*r12+331077998*r13+1022340252*r14
 omega
private theorem aux261 (v:Vars):c261 v:=by
 classical
 by_contra bad
 simp only [c261,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h8;omega
 have r9:0<=2*v.h+(-1)*v.o+v.p:=by unfold a37 at h9;omega
 have r10:0<=v.l:=by unfold a24 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h11;omega
 have r12:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+2*v.a+v.b+2*v.d+(-2)*v.h+v.k+(-1)*v.p:=by unfold a34 at h16;omega
 have r17:0<=(-1)+v.c:=by unfold a112 at h17;omega
 have impossible:(0:ℤ)<=(-64062442):=by linear_combination 135219882*r0+r1+270439768*r2+270439764*r3+135219882*r4+135219882*r5+135219884*r6+270439768*r7+135219882*r8+135219882*r9+9458*r10+120365180*r11+120365180*r12+11738635*r13+142191589*r14+132103817*r15+135219882*r16+211020960*r17
 omega
private theorem aux263 (v:Vars):c263 v:=by
 classical
 by_contra bad
 simp only [c263,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-2)*v.c+v.d:=by unfold a99 at h14;omega
 have r15:0<=(-1)+v.c:=by unfold a112 at h15;omega
 have impossible:(0:ℤ)<=(-469722088):=by linear_combination 270439764*r0+r1+270439768*r2+270439764*r3+135219882*r4+135219882*r5+135219884*r6+270439768*r7+9458*r8+52755239*r9+52755239*r10+135219882*r11+11738635*r12+199713758*r13+195858116*r14+751900488*r15
 omega
private theorem aux266 (v:Vars):c266 v:=by
 classical
 by_contra bad
 simp only [c266,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-5)+(-1)*v.e+v.h+(-1)*v.k+v.q:=by unfold a117 at h0;omega
 have r1:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h1;omega
 have r2:0<=(-1)*v.u:=by unfold a100 at h2;omega
 have r3:0<=v.i:=by unfold a95 at h3;omega
 have r4:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h4;omega
 have r5:0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x:=by unfold a93 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h9;omega
 have r10:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h10;omega
 have r11:0<=v.m:=by unfold a26 at h11;omega
 have r12:0<=v.k+(-1)*v.l:=by unfold a25 at h12;omega
 have r13:0<=v.l:=by unfold a24 at h13;omega
 have r14:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h14;omega
 have r15:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h15;omega
 have r16:0<=1+(-1)*v.b:=by unfold a11 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d:=by unfold a2 at h17;omega
 have r18:0<=2+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a114 at h18;omega
 have impossible:(0:ℤ)<=(-116817684):=by linear_combination 375950244*r0+293701317*r1+375950240*r2+458414886*r3+r4+375950240*r5+916829772*r6+458414886*r7+458414886*r8+187975122*r9+93987561*r10+199713756*r11+93987561*r12+93997019*r13+93987560*r14+11522918*r15+11738635*r16+462054809*r17+646390008*r18
 omega
private theorem aux268 (v:Vars):c268 v:=by
 classical
 by_contra bad
 simp only [c268,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a72 at h2;omega
 have r3:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h3;omega
 have r4:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h4;omega
 have r5:0<=(-1)*v.k:=by unfold a29 at h5;omega
 have r6:0<=v.m:=by unfold a26 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h7;omega
 have r8:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=(-1)+v.A+(-2)*v.B:=by unfold a77 at h9;omega
 have r10:0<=(-2)*v.c+v.d:=by unfold a99 at h10;omega
 have r11:0<=1+(-2)*v.a+(-1)*v.b+2*v.c+(-1)*v.e+(-1)*v.f+(-1)*v.h+2*v.o+(-2)*v.q+2*v.B:=by unfold a122 at h11;omega
 have raw0:0<=1+(-4)*v.a+(-2)*v.b+2*v.c+(-2)*v.d+(-2)*v.e+2*v.o+(-2)*v.q+2*v.B:=by linear_combination 1*r11+1*r7
 have round0:0<=(-2)*v.a+(-1)*v.b+v.c+(-1)*v.d+(-1)*v.e+v.o+(-1)*v.q+v.B:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r0+2*r1+2*r2+2*r3+r4+r5+2*r6+r8+2*r9+r10+r11+2*round0
 omega
private theorem aux269 (v:Vars):c269 v:=by
 classical
 by_contra bad
 simp only [c269,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-2)+2*v.a+v.b+(-2)*v.c+v.e+v.f+v.h+(-2)*v.o+2*v.q+(-2)*v.B:=by unfold a122 at h0;omega
 have r1:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h6;omega
 have r7:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h7;omega
 have r8:0<=v.k+(-1)*v.l:=by unfold a25 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=(-1)*v.i:=by unfold a96 at h12;omega
 have r13:0<=(-2)*v.c+v.d:=by unfold a99 at h13;omega
 have r14:0<=(-1)+v.u:=by unfold a100 at h14;omega
 have r15:0<=(-1)*v.m:=by unfold a106 at h15;omega
 have r16:0<=(-1)+v.c:=by unfold a112 at h16;omega
 have r17:0<=2+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a114 at h17;omega
 have r18:0<=3+v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a115 at h18;omega
 have impossible:(0:ℤ)<=(-304792796):=by linear_combination 375950242*r0+11738635*r1+r2+540879528*r3+646390006*r4+646390006*r5+375950242*r6+187975121*r7+187975121*r8+187984579*r9+270439764*r10+11738635*r11+105510478*r12+7882997*r13+4*r14+176236486*r15+751900488*r16+270439764*r17+4*r18
 omega
private theorem aux271 (v:Vars):c271 v:=by
 classical
 by_contra bad
 simp only [c271,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h3;omega
 have r4:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.C:=by unfold a80 at h4;omega
 have r5:0<=v.e+v.k+(-1)*v.o:=by unfold a48 at h5;omega
 have r6:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h6;omega
 have r7:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h7;omega
 have r8:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h9;omega
 have r10:0<=v.m:=by unfold a26 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=1+(-1)*v.k:=by unfold a28 at h14;omega
 have r15:0<=(-1)+v.k:=by unfold a29 at h15;omega
 have r16:0<=(-1)+v.d+v.C+(-2)*v.D:=by unfold a85 at h16;omega
 have r17:0<=(-1)*v.i:=by unfold a96 at h17;omega
 have r18:0<=(-2)*v.c+v.d:=by unfold a99 at h18;omega
 have r19:0<=(-1)*v.m:=by unfold a106 at h19;omega
 have raw0:0<=1+(-4)*v.a+(-2)*v.b+2*v.m+2*v.o+(-4)*v.q:=by linear_combination r14+r7+r10
 have round0:0<=(-2)*v.a+(-1)*v.b+v.m+v.o+(-2)*v.q:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r8+r15+r19+2*round0
 omega
private theorem aux274 (v:Vars):c274 v:=by
 classical
 by_contra bad
 simp only [c274,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.A+2*v.B:=by unfold a77 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.m:=by unfold a26 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=(-2)*v.c+v.d:=by unfold a99 at h12;omega
 have r13:0<=(-1)+v.c:=by unfold a112 at h13;omega
 have r14:0<=2+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a114 at h14;omega
 have impossible:(0:ℤ)<=(-199282314):=by linear_combination 4*r0+199713756*r1+270439764*r2+r3+270439764*r4+540879528*r5+270439764*r6+199713756*r7+9458*r8+187975121*r9+82464643*r10+11738635*r11+195858110*r12+751900476*r13+270439764*r14
 omega
private theorem aux276 (v:Vars):c276 v:=by
 classical
 by_contra bad
 simp only [c276,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-3)+v.d+v.i+(-1)*v.x+v.z:=by unfold a114 at h0;omega
 have r1:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=v.x+(-1)*v.y:=by unfold a68 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h10;omega
 have r11:0<=v.m:=by unfold a26 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d:=by unfold a2 at h16;omega
 have r17:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h17;omega
 have impossible:(0:ℤ)<=(-34353042):=by linear_combination 105510480*r0+105726197*r1+82464642*r2+r3+4*r4+164929284*r5+82464642*r6+82464642*r7+375950244*r8+187975122*r9+4*r10+105726197*r11+9458*r12+93987560*r13+11522918*r14+11738635*r15+274079689*r16+2*r17
 omega
private theorem aux279 (v:Vars):c279 v:=by
 classical
 by_contra bad
 simp only [c279,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a68 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h7;omega
 have r8:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h9;omega
 have r10:0<=v.m:=by unfold a26 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=(-1)+2*v.a+v.b+(-1)*v.m:=by unfold a30 at h16;omega
 have r17:0<=(-1)+v.c:=by unfold a112 at h17;omega
 have impossible:(0:ℤ)<=(-60946377):=by linear_combination 135219882*r0+r1+4*r2+270439764*r3+135219882*r4+135219882*r5+270439764*r6+135219882*r7+2*r8+4*r9+132103817*r10+9458*r11+120365180*r12+120365180*r13+11738635*r14+142191589*r15+132103817*r16+211020960*r17
 omega
private theorem aux281 (v:Vars):c281 v:=by
 classical
 by_contra bad
 simp only [c281,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h8;omega
 have r9:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h9;omega
 have r10:0<=(-1)*v.k:=by unfold a29 at h10;omega
 have r11:0<=v.m:=by unfold a26 at h11;omega
 have r12:0<=v.l:=by unfold a24 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a65 at h16;omega
 have r17:0<=(-2)*v.c+v.d:=by unfold a99 at h17;omega
 have r18:0<=(-1)+v.c:=by unfold a112 at h18;omega
 have r19:0<=4+v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a117 at h19;omega
 have impossible:(0:ℤ)<=(-64062444):=by linear_combination 267323699*r0+135219882*r1+r2+270439768*r3+270439764*r4+135219882*r5+135219882*r6+270439768*r7+135219882*r8+67609941*r9+67609941*r10+334933640*r11+9458*r12+255585062*r13+150074584*r14+11738635*r15+135219884*r16+533907821*r17+1292780016*r18+270439764*r19
 omega
private theorem aux284 (v:Vars):c284 v:=by
 classical
 by_contra bad
 simp only [c284,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=2*v.a+v.b+(-1)*v.m:=by unfold a105 at h0;omega
 have r1:0<=(-1)*v.c+2*v.d+v.u+(-1)*v.x:=by unfold a93 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=(-1)+2*v.a+v.b+v.d+(-2)*v.v:=by unfold a65 at h3;omega
 have r4:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h4;omega
 have r5:0<=v.c+(-1)*v.d+(-1)*v.u+v.v:=by unfold a59 at h5;omega
 have r6:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h7;omega
 have r8:0<=v.m:=by unfold a26 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=(-2)*v.c+v.d:=by unfold a99 at h10;omega
 have r11:0<=(-1)*v.m:=by unfold a106 at h11;omega
 have raw0:0<=(-1)+4*v.a+2*v.b+2*v.c+(-2)*v.v:=by linear_combination r9+r3+r0+r8
 have round0:0<=(-1)+2*v.a+v.b+v.c+(-1)*v.v:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination r4+r7+r10+r11+2*round0
 omega
private theorem aux290 (v:Vars):c290 v:=by
 classical
 by_contra bad
 simp only [c290,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-3)+v.d+v.i+(-1)*v.x+v.z:=by unfold a114 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h9;omega
 have r10:0<=2*v.a+v.b+2*v.d+v.k+(-1)*v.o:=by unfold a36 at h10;omega
 have r11:0<=v.l:=by unfold a24 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=2*v.a+v.b:=by unfold a1 at h16;omega
 have impossible:(0:ℤ)<=(-34353040):=by linear_combination 105510480*r0+82464642*r1+r2+375950248*r3+164929284*r4+82464642*r5+82464642*r6+187975124*r7+375950248*r8+187975122*r9+187975122*r10+9458*r11+93987560*r12+11522918*r13+11738635*r14+274079689*r15+105726197*r16
 omega
private theorem aux292 (v:Vars):c292 v:=by
 classical
 by_contra bad
 simp only [c292,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.z:=by unfold a97 at h0;omega
 have r1:0<=(-1)+v.i:=by unfold a96 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h8;omega
 have r9:0<=2*v.f+v.g:=by unfold a6 at h9;omega
 have r10:0<=v.a+(-1)*v.g:=by unfold a5 at h10;omega
 have r11:0<=(-2)*v.c+v.d:=by unfold a99 at h11;omega
 have r12:0<=v.f:=by unfold a103 at h12;omega
 have impossible:(0:ℤ)<=(-5):=by linear_combination 4*r0+270439768*r1+r2+270439768*r3+540879528*r4+270439764*r5+270439764*r6+9458*r7+270439764*r8+23477270*r9+23477270*r10+7882993*r11+328995702*r12
 omega
private theorem aux298 (v:Vars):c298 v:=by
 classical
 by_contra bad
 simp only [c298,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-2)+(-1)*v.c:=by unfold a107 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h2;omega
 have r3:0<=v.x+(-1)*v.y:=by unfold a68 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h4;omega
 have r5:0<=v.l:=by unfold a24 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h6;omega
 have r7:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h7;omega
 have r8:0<=2*v.f+v.g:=by unfold a6 at h8;omega
 have r9:0<=v.a+(-1)*v.g:=by unfold a5 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h12;omega
 have impossible:(0:ℤ)<=(-577095553):=by linear_combination 423767658*r0+r1+270439764*r2+540879532*r3+270439766*r4+9458*r5+29277969*r6+29277969*r7+23477270*r8+23477270*r9+503718570*r10+29277969*r11+2*r12
 omega
private theorem aux303 (v:Vars):c303 v:=by
 classical
 by_contra bad
 simp only [c303,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=(-1)+(-2)*v.z+v.A:=by unfold a79 at h5;omega
 have r6:0<=v.h+(-1)*v.i+(-1)*v.A:=by unfold a72 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have impossible:(0:ℤ)<=(-93771844):=by linear_combination 187975121*r0+563925367*r1+458414889*r2+r3+82464647*r4+105510478*r5+105510478*r6+9458*r7+375950242*r8+105510478*r9+11738635*r10+180092128*r11+11738635*r12
 omega
private theorem aux305 (v:Vars):c305 v:=by
 classical
 by_contra bad
 simp only [c305,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=(-1)*v.A+2*v.B:=by unfold a77 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=2*v.f+v.g:=by unfold a6 at h11;omega
 have r12:0<=v.a+(-1)*v.g:=by unfold a5 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have impossible:(0:ℤ)<=(-5):=by linear_combination 1315982812*r0+694207424*r1+5*r2+36216028*r3+694207424*r4+1388414848*r5+694207424*r6+47290*r7+657991396*r8+493493557*r9+200713867*r10+117386350*r11+117386350*r12+783074290*r13+493493557*r14
 omega
private theorem aux312 (v:Vars):c312 v:=by
 classical
 by_contra bad
 simp only [c312,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=(-1)*v.b+(-1)*v.p+2*v.t:=by unfold a54 at h4;omega
 have r5:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+2*v.h+(-1)*v.k+v.p:=by unfold a34 at h6;omega
 have r7:0<=1+4*v.i+(-1)*v.m:=by unfold a27 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)*v.d+(-1)*v.e+2*v.x:=by unfold a71 at h12;omega
 have r13:0<=(-1)*v.i:=by unfold a96 at h13;omega
 have r14:0<=(-1)+3*v.a+2*v.b+(-2)*v.c+v.d+v.f+(-1)*v.h+(-1)*v.o+2*v.q+(-1)*v.t:=by unfold a121 at h14;omega
 have impossible:(0:ℤ)<=(-41016605):=by linear_combination 329858572*r0+4*r1+r2+270439760*r3+52755239*r4+52755239*r5+52755239*r6+52755239*r7+9458*r8+11738635*r9+532996535*r10+11738635*r11+270439764*r12+211020952*r13+105510478*r14
 omega
private theorem aux314 (v:Vars):c314 v:=by
 classical
 by_contra bad
 simp only [c314,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=v.x:=by unfold a111 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a47 at h4;omega
 have r5:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h6;omega
 have r7:0<=(-1)*v.k:=by unfold a29 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=(-1)+(-1)*v.e+(-1)*v.k+v.o:=by unfold a48 at h12;omega
 have r13:0<=v.f:=by unfold a103 at h13;omega
 have r14:0<=(-1)*v.m:=by unfold a106 at h14;omega
 have impossible:(0:ℤ)<=(-258701130):=by linear_combination 1081759064*r0+540879532*r1+r2+270439764*r3+540879528*r4+135219882*r5+258701129*r6+135219882*r7+9458*r8+540879528*r9+11738635*r10+262556775*r11+270439764*r12+646390006*r13+123481247*r14
 omega
private theorem aux316 (v:Vars):c316 v:=by
 classical
 by_contra bad
 simp only [c316,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a69 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h5;omega
 have r6:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a43 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+v.m:=by unfold a30 at h7;omega
 have r8:0<=v.k+(-1)*v.l:=by unfold a25 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h11;omega
 have r12:0<=v.a+(-1)*v.g:=by unfold a5 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+v.h+(-1)*v.o+v.q:=by unfold a44 at h14;omega
 have r15:0<=v.f:=by unfold a103 at h15;omega
 have r16:0<=(-1)*v.m:=by unfold a106 at h16;omega
 have impossible:(0:ℤ)<=(-5):=by linear_combination 634788612*r0+r1+270439764*r2+270439766*r3+540879532*r4+2*r5+r6+23477268*r7+r8+9459*r9+4*r10+23477270*r11+23477270*r12+579951081*r13+4*r14+105510474*r15+23477269*r16
 omega
private theorem aux324 (v:Vars):c324 v:=by
 classical
 by_contra bad
 simp only [c324,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)+(-1)*v.d:=by unfold a118 at h0;omega
 have r1:0<=v.x:=by unfold a111 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a11 at h7;omega
 have r8:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h8;omega
 have r9:0<=v.a+(-1)*v.g:=by unfold a5 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=v.f:=by unfold a103 at h11;omega
 have impossible:(0:ℤ)<=(-23477285):=by linear_combination 858273844*r0+12*r1+3*r2+811319292*r3+1622638584*r4+811319292*r5+28374*r6+23477270*r7+23477270*r8+23477270*r9+787670313*r10+316531434*r11
 omega
private theorem aux341 (v:Vars):c341 v:=by
 classical
 by_contra bad
 simp only [c341,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h2;omega
 have r3:0<=(-1)*v.h+v.o+(-1)*v.q:=by unfold a44 at h3;omega
 have r4:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a38 at h4;omega
 have r5:0<=v.m:=by unfold a26 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a28 at h11;omega
 have r12:0<=(-1)+v.e+v.k+(-1)*v.o:=by unfold a45 at h12;omega
 have r13:0<=(-2)*v.c+v.d:=by unfold a99 at h13;omega
 have r14:0<=v.f:=by unfold a103 at h14;omega
 have impossible:(0:ℤ)<=(-146958522):=by linear_combination 540879532*r0+r1+270439764*r2+572182560*r3+143045640*r4+143045640*r5+9458*r6+274352645*r7+297829915*r8+11738635*r9+15651516*r10+143045640*r11+286091280*r12+27447386*r13+128987748*r14
 omega
private theorem aux346 (v:Vars):c346 v:=by
 classical
 by_contra bad
 simp only [c346,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a84 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a83 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=2*v.a+v.b:=by unfold a1 at h10;omega
 have r11:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a22 at h11;omega
 have r12:0<=v.C:=by unfold a98 at h12;omega
 have impossible:(0:ℤ)<=(-93771846):=by linear_combination 646390010*r0+r1+270439768*r2+540879532*r3+270439766*r4+82464645*r5+9458*r6+187975123*r7+11738635*r8+180092128*r9+11738635*r10+375950246*r11+187975121*r12
 omega
private theorem aux350 (v:Vars):c350 v:=by
 classical
 by_contra bad
 simp only [c350,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-1)*v.C:=by unfold a98 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a76 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h7;omega
 have r8:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a45 at h8;omega
 have r9:0<=2*v.a+v.b+2*v.d+v.k+(-1)*v.o:=by unfold a36 at h9;omega
 have r10:0<=v.l:=by unfold a24 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h11;omega
 have r12:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=(-1)*v.i:=by unfold a96 at h15;omega
 have impossible:(0:ℤ)<=(-117249118):=by linear_combination 46954540*r0+399427518*r1+r2+270439768*r3+399427518*r4+540879532*r5+270439766*r6+270439766*r7+399427516*r8+399427516*r9+9458*r10+387688881*r11+117249115*r12+11738635*r13+403283156*r14+128987752*r15
 omega
private theorem aux354 (v:Vars):c354 v:=by
 classical
 by_contra bad
 simp only [c354,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+(-2)*v.c+v.f:=by unfold a126 at h0;omega
 have r1:0<=(-1)+(-1)*v.C:=by unfold a98 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a81 at h5;omega
 have r6:0<=v.z+(-1)*v.B:=by unfold a76 at h6;omega
 have r7:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h8;omega
 have r9:0<=v.m:=by unfold a26 at h9;omega
 have r10:0<=v.l:=by unfold a24 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+(-1)*v.m:=by unfold a30 at h14;omega
 have r15:0<=v.d:=by unfold a118 at h15;omega
 have impossible:(0:ℤ)<=(-105510483):=by linear_combination 375950246*r0+2*r1+270439764*r2+r3+270439768*r4+2*r5+540879532*r6+270439766*r7+270439766*r8+11738635*r9+9458*r10+270439766*r11+11738635*r12+368067251*r13+11738635*r14+375950246*r15
 omega
private theorem aux369 (v:Vars):c369 v:=by
 classical
 by_contra bad
 simp only [c369,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.x:=by unfold a111 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-2)*v.c+v.d:=by unfold a99 at h12;omega
 have r13:0<=(-1)+v.c:=by unfold a112 at h13;omega
 have impossible:(0:ℤ)<=(-469722078):=by linear_combination 4*r0+270439764*r1+r2+270439764*r3+540879528*r4+270439764*r5+270439764*r6+9458*r7+187975121*r8+82464643*r9+11738635*r10+199713756*r11+195858110*r12+751900476*r13
 omega
private theorem aux371 (v:Vars):c371 v:=by
 classical
 by_contra bad
 simp only [c371,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.i:=by unfold a95 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h7;omega
 have r8:0<=v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h14;omega
 have r15:0<=(-2)+v.d+v.i+(-1)*v.x+v.z:=by unfold a127 at h15;omega
 have impossible:(0:ℤ)<=(-22830122):=by linear_combination 82464642*r0+r1+375950248*r2+164929284*r3+82464642*r4+82464642*r5+187975124*r6+375950248*r7+9458*r8+187975122*r9+11522918*r10+11738635*r11+274079689*r12+105726197*r13+93987562*r14+105510480*r15
 omega
private theorem aux375 (v:Vars):c375 v:=by
 classical
 by_contra bad
 simp only [c375,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=1+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a127 at h0;omega
 have r1:0<=(-1)+v.i:=by unfold a96 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h8;omega
 have r9:0<=v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=(-1)+v.c:=by unfold a112 at h15;omega
 have impossible:(0:ℤ)<=(-281315538):=by linear_combination 59418808*r0+435369050*r1+3*r2+751900496*r3+870738100*r4+435369050*r5+435369050*r6+375950248*r7+751900496*r8+28374*r9+375950242*r10+59418808*r11+35215905*r12+352301257*r13+411166153*r14+751900496*r15
 omega
private theorem aux377 (v:Vars):c377 v:=by
 classical
 by_contra bad
 simp only [c377,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h2;omega
 have r3:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h3;omega
 have r4:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h4;omega
 have r5:0<=v.l:=by unfold a24 at h5;omega
 have r6:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h6;omega
 have r7:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a13 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=2*v.a+v.b:=by unfold a1 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h11;omega
 have r12:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h12;omega
 have impossible:(0:ℤ)<=(-205945889):=by linear_combination 329858568*r0+r1+540879532*r2+270439766*r3+540879532*r4+9458*r5+270439764*r6+52755239*r7+11738635*r8+480241294*r9+64493876*r10+217684525*r11+270439764*r12
 omega
private theorem aux379 (v:Vars):c379 v:=by
 classical
 by_contra bad
 simp only [c379,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=1+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a127 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=v.z+(-1)*v.B:=by unfold a76 at h3;omega
 have r4:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-2)+v.z:=by unfold a120 at h12;omega
 have impossible:(0:ℤ)<=(-221896736):=by linear_combination 811319304*r0+1187269546*r1+3*r2+870738100*r3+435369050*r4+435369050*r5+28374*r6+375950242*r7+59418808*r8+35215905*r9+728251505*r10+35215905*r11+751900496*r12
 omega
private theorem aux383 (v:Vars):c383 v:=by
 classical
 by_contra bad
 simp only [c383,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)+v.z:=by unfold a128 at h0;omega
 have r1:0<=v.i:=by unfold a95 at h1;omega
 have r2:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h3;omega
 have r4:0<=v.z+(-1)*v.B:=by unfold a76 at h4;omega
 have r5:0<=1+(-1)*v.A+2*v.B:=by unfold a75 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.A:=by unfold a73 at h6;omega
 have r7:0<=v.l:=by unfold a24 at h7;omega
 have r8:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have impossible:(0:ℤ)<=(-281315544):=by linear_combination 751900496*r0+1187269546*r1+3*r2+811319304*r3+870738100*r4+435369050*r5+435369050*r6+28374*r7+375950242*r8+59418808*r9+35215905*r10+728251505*r11+35215905*r12
 omega
private theorem aux391 (v:Vars):c391 v:=by
 classical
 by_contra bad
 simp only [c391,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)+v.z:=by unfold a128 at h0;omega
 have r1:0<=(-1)*v.c:=by unfold a112 at h1;omega
 have r2:0<=v.i:=by unfold a95 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=2*v.f+v.g:=by unfold a6 at h8;omega
 have r9:0<=v.a+(-1)*v.g:=by unfold a5 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h11;omega
 have impossible:(0:ℤ)<=(-58555939):=by linear_combination 117111880*r0+306655776*r1+175667818*r2+r3+423767652*r4+211883826*r5+9458*r6+58555938*r7+23477270*r8+23477270*r9+415884659*r10+153327884*r11
 omega
private theorem aux393 (v:Vars):c393 v:=by
 classical
 by_contra bad
 simp only [c393,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a88 at h1;omega
 have r2:0<=v.x+(-1)*v.y:=by unfold a68 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h3;omega
 have r4:0<=1+(-2)*v.a+(-1)*v.b+(-1)*v.d+2*v.v:=by unfold a64 at h4;omega
 have r5:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a58 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=2*v.f+v.g:=by unfold a6 at h9;omega
 have r10:0<=v.a+(-1)*v.g:=by unfold a5 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h13;omega
 have r14:0<=(-1)+(-1)*v.z:=by unfold a97 at h14;omega
 have impossible:(0:ℤ)<=(-1557144579):=by linear_combination 14*r0+3245277200*r1+5408795296*r2+2704397648*r3+1622638600*r4+3245277200*r5+132412*r6+1081759048*r7+65493979*r8+197693822*r9+197693822*r10+3675794794*r11+1688132579*r12+4867915744*r13+1081759048*r14
 omega
private theorem aux400 (v:Vars):c400 v:=by
 classical
 by_contra bad
 simp only [c400,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)*v.c:=by unfold a112 at h0;omega
 have r1:0<=v.z:=by unfold a97 at h1;omega
 have r2:0<=(-1)+v.i:=by unfold a96 at h2;omega
 have r3:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a68 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a24 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=2*v.f+v.g:=by unfold a6 at h8;omega
 have r9:0<=v.a+(-1)*v.g:=by unfold a5 at h9;omega
 have r10:0<=2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h11;omega
 have impossible:(0:ℤ)<=(-117111877):=by linear_combination 306655776*r0+117111880*r1+175667818*r2+r3+423767652*r4+211883826*r5+9458*r6+58555938*r7+23477270*r8+23477270*r9+415884659*r10+153327884*r11
 omega
private theorem aux402 (v:Vars):c402 v:=by
 classical
 by_contra bad
 simp only [c402,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-1)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a94 at h0;omega
 have r1:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a92 at h1;omega
 have r2:0<=v.x+(-1)*v.y:=by unfold a68 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a67 at h3;omega
 have r4:0<=v.l:=by unfold a24 at h4;omega
 have r5:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a22 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a17 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a11 at h7;omega
 have r8:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a13 at h10;omega
 have r11:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h11;omega
 have impossible:(0:ℤ)<=(-465647149):=by linear_combination 7*r0+1893078348*r1+3786156724*r2+1893078362*r3+66206*r4+1505526712*r5+570157503*r6+82170445*r7+652327948*r8+149764818*r9+935369223*r10+1505526726*r11
 omega
theorem p66 (v:Vars) (_:Base v):c66 v:=by
 unfold c66 a26 a27 a95
 omega
theorem p68 (v:Vars) (_:Base v):c68 v:=by
 unfold c68 a10 a73 a75 a76 a96 a97
 omega
theorem p70 (v:Vars) (_:Base v):c70 v:=by
 unfold c70 a14 a72 a79 a81 a83 a84
 omega
theorem p73 (v:Vars) (_:Base v):c73 v:=by
 unfold c73 a90 a92 a93
 omega
theorem p75 (v:Vars) (_:Base v):c75 v:=by
 unfold c75 a91 a92 a93
 omega
theorem p78 (v:Vars) (_:Base v):c78 v:=by
 unfold c78 a61 a62 a64
 omega
theorem p100 (v:Vars) (_:Base v):c100 v:=by
 unfold c100 a14 a73 a76 a77 a80 a87
 omega
theorem p135 (v:Vars) (_:Base v):c135 v:=by
 unfold c135 a6 a8 a103
 omega
theorem p136 (v:Vars) (_:Base v):c136 v:=by
 unfold c136 a4 a6 a9 a99 a103 a107
 omega
theorem p144 (v:Vars) (_:Base v):c144 v:=by
 unfold c144 a2 a3 a80 a85 a95 a101 a103 a107
 omega
theorem p152 (v:Vars) (_:Base v):c152 v:=by
 unfold c152 a13 a14
 omega
theorem p155 (v:Vars) (_:Base v):c155 v:=by
 unfold c155 a2 a11 a16 a24 a73 a76 a77 a81 a83 a84 a89 a94 a95 a97 a108
 omega
theorem p157 (v:Vars) (_:Base v):c157 v:=by
 unfold c157 a2 a7 a8 a16 a89 a95 a97 a109 a110 a111
 omega
theorem p173 (v:Vars) (_:Base v):c173 v:=by
 unfold c173 a12 a13 a15
 omega
theorem p176 (v:Vars) (_:Base v):c176 v:=by
 unfold c176 a2 a3 a5 a6 a14 a16 a24 a73 a75 a76 a89 a94 a96
 omega
theorem p178 (v:Vars) (_:Base v):c178 v:=by
 unfold c178 a3 a22 a99 a112
 omega
theorem p189 (v:Vars) (_:Base v):c189 v:=by
 unfold c189 a88 a89 a91
 omega
theorem p208 (v:Vars) (_:Base v):c208 v:=by
 unfold c208 a16 a17 a19
 omega
theorem p211 (v:Vars) (_:Base v):c211 v:=by
 unfold c211 a1 a14 a17 a71 a73 a76 a77 a95 a99 a112 a114
 omega
theorem p214 (v:Vars) (_:Base v):c214 v:=by
 unfold c214 a88 a115
 omega
theorem p217 (v:Vars) (_:Base v):c217 v:=by
 unfold c217 a28 a116
 omega
theorem p223 (v:Vars) (_:Base v):c223 v:=by
 unfold c223 a1 a14 a17 a29 a38 a45 a58 a64 a71 a88 a99 a106 a112 a117
 omega
theorem p227 (v:Vars) (_:Base v):c227 v:=by
 unfold c227 a16 a17 a59 a65 a67 a68 a93
 omega
theorem p242 (v:Vars) (_:Base v):c242 v:=by
 unfold c242 a1 a2 a5 a6 a13 a17 a22 a24 a67 a68 a89 a94 a112
 omega
theorem p244 (v:Vars) (_:Base v):c244 v:=by
 unfold c244 a3 a14 a17 a26 a38 a44 a48 a99 a112 a116
 omega
theorem p246 (v:Vars) (_:Base v):c246 v:=by
 unfold c246 a45 a48
 omega
theorem p250 (v:Vars) (_:Base v):c250 v:=by
 unfold c250 a20 a21 a28
 omega
theorem p251 (v:Vars) (_:Base v):c251 v:=by
 unfold c251 a12 a17 a28 a35 a50 a57 a96
 omega
theorem p256 (v:Vars) (_:Base v):c256 v:=by
 unfold c256 a1 a13 a17 a35 a38 a51 a99 a106 a121
 omega
theorem p265 (v:Vars) (_:Base v):c265 v:=by
 unfold c265 a1 a105 a106
 omega
theorem p273 (v:Vars) (_:Base v):c273 v:=by
 unfold c273 a13 a72 a79 a81 a84 a85
 omega
theorem p289 (v:Vars) (_:Base v):c289 v:=by
 unfold c289 a36 a48 a59 a65 a67 a68 a93
 omega
theorem p294 (v:Vars) (_:Base v):c294 v:=by
 unfold c294 a2 a3 a5 a6 a10 a13 a24 a67 a68 a92 a94 a111
 omega
theorem p296 (v:Vars) (_:Base v):c296 v:=by
 unfold c296 a1 a2 a4 a5 a6 a13 a17 a24 a81 a83 a84 a94 a97 a111
 omega
theorem p307 (v:Vars) (_:Base v):c307 v:=by
 unfold c307 a14 a17 a22 a29 a31 a39 a47 a99 a103
 omega
theorem p308 (v:Vars) (_:Base v):c308 v:=by
 unfold c308 a38 a39 a40
 omega
theorem p310 (v:Vars) (_:Base v):c310 v:=by
 unfold c310 a14 a27 a34 a43 a54 a71 a73 a75 a76 a89 a96 a118 a121
 omega
theorem p318 (v:Vars) (_:Base v):c318 v:=by
 unfold c318 a14 a29 a43 a45 a71 a73 a75 a76 a89 a95 a99 a106 a118 a123
 omega
theorem p319 (v:Vars) (_:Base v):c319 v:=by
 unfold c319 a2 a14 a24 a25 a26 a30 a43 a48 a72 a77 a95 a103 a112 a124
 omega
theorem p321 (v:Vars) (_:Base v):c321 v:=by
 unfold c321 a14 a71 a73 a76 a77 a89 a95 a99 a103 a118
 omega
theorem p322 (v:Vars) (_:Base v):c322 v:=by
 unfold c322 a13 a38 a99 a105 a123 a124
 omega
theorem p326 (v:Vars) (_:Base v):c326 v:=by
 unfold c326 a14 a22 a29 a30 a38 a44 a48 a99 a103 a106 a112
 omega
theorem p328 (v:Vars) (_:Base v):c328 v:=by
 unfold c328 a14 a22 a29 a31 a40 a48 a99 a103 a105 a112
 omega
theorem p330 (v:Vars) (_:Base v):c330 v:=by
 unfold c330 a2 a28 a34 a54 a112 a125
 omega
theorem p332 (v:Vars) (_:Base v):c332 v:=by
 unfold c332 a29 a35 a51 a99 a118 a125
 omega
theorem p335 (v:Vars) (_:Base v):c335 v:=by
 unfold c335 a14 a17 a22 a28 a31 a39 a44 a45 a99 a103
 omega
theorem p337 (v:Vars) (_:Base v):c337 v:=by
 unfold c337 a38 a39 a41
 omega
theorem p345 (v:Vars) (_:Base v):c345 v:=by
 unfold c345 a2 a12 a80 a98 a112
 omega
theorem p348 (v:Vars) (_:Base v):c348 v:=by
 unfold c348 a12 a81 a98 a118
 omega
theorem p352 (v:Vars) (_:Base v):c352 v:=by
 unfold c352 a13 a17 a26 a30 a99 a126
 omega
theorem p358 (v:Vars) (_:Base v):c358 v:=by
 unfold c358 a44 a47 a48
 omega
theorem p360 (v:Vars) (_:Base v):c360 v:=by
 unfold c360 a1 a27 a28 a31 a41 a43 a44 a96
 omega
theorem p361 (v:Vars) (_:Base v):c361 v:=by
 unfold c361 a38 a43
 omega
theorem p367 (v:Vars) (_:Base v):c367 v:=by
 unfold c367 a1 a14 a22 a27 a29 a31 a40 a48 a96 a99 a103 a112
 omega
theorem p373 (v:Vars) (_:Base v):c373 v:=by
 unfold c373 a1 a58 a61 a62 a88 a89 a96 a99 a112 a120
 omega
theorem p381 (v:Vars) (_:Base v):c381 v:=by
 unfold c381 a2 a13 a16 a73 a75 a76 a81 a96 a98 a128
 omega
theorem p385 (v:Vars) (_:Base v):c385 v:=by
 unfold c385 a2 a5 a6 a14 a16 a24 a73 a79 a89 a94 a95 a97
 omega
theorem p387 (v:Vars) (_:Base v):c387 v:=by
 unfold c387 a14 a18 a72 a79 a80 a95 a97 a98 a99
 omega
theorem p389 (v:Vars) (_:Base v):c389 v:=by
 unfold c389 a2 a3 a67 a68 a89 a96 a112 a128
 omega
theorem p404 (v:Vars) (_:Base v):c404 v:=by
 unfold c404 a2 a5 a6 a13 a18 a24 a73 a75 a76 a89 a94 a95 a97
 omega
theorem p406 (v:Vars) (_:Base v):c406 v:=by
 unfold c406 a3 a8 a9 a16 a17
 omega
theorem p408 (v:Vars) (_:Base v):c408 v:=by
 unfold c408 a13 a18 a73 a75 a76 a96 a99 a103 a128
 omega
theorem p410 (v:Vars) (_:Base v):c410 v:=by
 unfold c410 a4 a16 a17 a67 a68 a73 a75 a76 a81 a92 a96 a98 a128
 omega
theorem p412 (v:Vars) (_:Base v):c412 v:=by
 unfold c412 a3 a13 a18 a80 a95 a98 a99
 omega
theorem p69 (v:Vars) (b:Base v):c69 v:=by
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b8
 have:=p68 v b
 classical
 by_contra bad
 simp_all only [c69,c52,c51,c50,c8,c68,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p72 (v:Vars) (b:Base v):c72 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b8
 have:=b.b1
 have:=b.b0
 have:=b.b71
 classical
 by_contra bad
 simp_all only [c72,c65,c47,c46,c16,c9,c8,c1,c0,c71,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p74 (v:Vars) (b:Base v):c74 v:=by
 have:=b.b63
 have:=p73 v b
 classical
 by_contra bad
 simp_all only [c74,c63,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p80 (v:Vars) (b:Base v):c80 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b54
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b8
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b79
 classical
 by_contra bad
 simp_all only [c80,c19,c18,c66,c65,c61,c54,c52,c51,c50,c42,c41,c78,c39,c16,c8,c6,c4,c1,c0,c79,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p82 (v:Vars) (b:Base v):c82 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b11
 have:=b.b6
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=b.b81
 classical
 by_contra bad
 simp_all only [c82,c19,c18,c66,c65,c57,c56,c55,c47,c46,c16,c11,c6,c4,c2,c1,c81,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p99 (v:Vars) (b:Base v):c99 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b8
 have:=b.b6
 have:=b.b105
 have:=b.b111
 have:=b.b7
 have:=p135 v b
 classical
 by_contra bad
 simp_all only [c99,c19,c18,c66,c65,c61,c57,c56,c55,c16,c5,c4,c2,c47,c46,c42,c41,c78,c39,c8,c6,c105,c111,c7,c135,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p101 (v:Vars) (b:Base v):c101 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b61
 have:=b.b55
 have:=b.b52
 have:=b.b49
 have:=b.b39
 have:=b.b3
 have:=b.b56
 have:=b.b58
 have:=b.b54
 have:=b.b50
 have:=p100 v b
 have:=b.b93
 have:=b.b65
 have:=p75 v b
 have:=b.b63
 have:=b.b51
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b40
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b94
 have:=b.b8
 have:=p99 v b
 have:=b.b5
 have:=b.b96
 classical
 by_contra bad
 simp_all only [c101,c19,c18,c66,c61,c55,c52,c49,c39,c3,c56,c58,c54,c50,c100,c93,c65,c75,c63,c51,c47,c46,c42,c41,c78,c40,c16,c9,c1,c94,c8,c99,c5,c96,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p103 (v:Vars) (b:Base v):c103 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=p75 v b
 have:=b.b63
 have:=b.b56
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b39
 have:=b.b16
 have:=b.b6
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=p101 v b
 have:=b.b102
 classical
 by_contra bad
 simp_all only [c103,c19,c18,c66,c65,c61,c75,c63,c56,c55,c52,c51,c50,c47,c46,c39,c16,c6,c4,c3,c1,c101,c102,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p104 (v:Vars) (b:Base v):c104 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b111
 have:=p99 v b
 have:=b.b3
 have:=p136 v b
 have:=b.b54
 have:=b.b1
 have:=p103 v b
 have:=p144 v b
 classical
 by_contra bad
 simp_all only [c104,c19,c18,c66,c65,c61,c57,c56,c55,c16,c5,c4,c2,c111,c99,c3,c136,c54,c1,c103,c144,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p108 (v:Vars) (b:Base v):c108 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b8
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b107
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b105
 have:=p104 v b
 have:=p99 v b
 have:=b.b5
 have:=b.b3
 have:=b.b76
 classical
 by_contra bad
 simp_all only [c108,c19,c18,c66,c65,c61,c57,c56,c55,c47,c46,c16,c9,c8,c6,c4,c1,c107,c42,c41,c78,c39,c105,c104,c99,c5,c3,c76,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p110 (v:Vars) (b:Base v):c110 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b0
 have:=b.b109
 have:=p80 v b
 have:=p82 v b
 have:=p99 v b
 classical
 by_contra bad
 simp_all only [c110,c19,c18,c66,c65,c61,c57,c56,c55,c16,c9,c7,c1,c0,c109,c80,c82,c99,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p116 (v:Vars) (b:Base v):c116 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=p75 v b
 have:=b.b63
 have:=b.b57
 have:=b.b54
 have:=b.b42
 have:=b.b39
 have:=b.b16
 have:=b.b8
 have:=b.b0
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b9
 have:=b.b56
 have:=b.b5
 have:=b.b2
 have:=b.b113
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b76
 have:=b.b115
 classical
 by_contra bad
 simp_all only [c116,c19,c18,c66,c65,c61,c75,c63,c57,c54,c42,c39,c16,c8,c0,c55,c47,c46,c9,c56,c5,c2,c113,c7,c3,c1,c76,c115,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p118 (v:Vars) (b:Base v):c118 v:=by
 have:=p116 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b42
 have:=b.b39
 have:=b.b5
 have:=b.b2
 have:=b.b0
 have:=b.b113
 have:=b.b7
 have:=b.b3
 have:=p108 v b
 have:=b.b117
 classical
 by_contra bad
 simp_all only [c118,c116,c19,c18,c66,c65,c61,c57,c56,c55,c16,c42,c39,c5,c2,c0,c113,c7,c3,c108,c117,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p122 (v:Vars) (b:Base v):c122 v:=by
 have:=b.b65
 have:=b.b61
 have:=b.b56
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b19
 have:=b.b16
 have:=b.b3
 have:=b.b121
 classical
 by_contra bad
 simp_all only [c122,c65,c61,c56,c55,c52,c51,c50,c47,c46,c19,c16,c3,c121,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p126 (v:Vars) (b:Base v):c126 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b56
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b6
 have:=b.b4
 have:=b.b3
 have:=b.b125
 classical
 by_contra bad
 simp_all only [c126,c19,c18,c66,c65,c56,c55,c52,c51,c50,c47,c46,c16,c6,c4,c3,c125,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p128 (v:Vars) (b:Base v):c128 v:=by
 have:=b.b65
 have:=b.b61
 have:=b.b56
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b16
 have:=b.b6
 have:=b.b4
 have:=b.b3
 have:=b.b125
 have:=b.b127
 classical
 by_contra bad
 simp_all only [c128,c65,c61,c56,c55,c52,c51,c50,c47,c46,c19,c18,c66,c16,c6,c4,c3,c125,c127,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p130 (v:Vars) (b:Base v):c130 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b56
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b3
 have:=b.b129
 classical
 by_contra bad
 simp_all only [c130,c19,c18,c66,c65,c61,c56,c55,c52,c51,c50,c47,c46,c16,c3,c129,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p132 (v:Vars) (b:Base v):c132 v:=by
 have:=p82 v b
 have:=b.b65
 have:=b.b61
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b3
 have:=p128 v b
 have:=b.b123
 have:=p126 v b
 have:=p130 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b56
 have:=b.b55
 have:=b.b131
 have:=p122 v b
 classical
 by_contra bad
 simp_all only [c132,c82,c65,c61,c52,c51,c50,c47,c46,c16,c3,c128,c123,c126,c130,c19,c18,c66,c56,c55,c131,c122,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p134 (v:Vars) (b:Base v):c134 v:=by
 have:=b.b41
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b40
 have:=b.b16
 have:=b.b6
 have:=b.b4
 have:=b.b42
 have:=p78 v b
 have:=b.b39
 have:=b.b8
 have:=b.b105
 have:=b.b120
 have:=b.b44
 have:=b.b119
 have:=p132 v b
 have:=b.b133
 have:=p118 v b
 classical
 by_contra bad
 simp_all only [c134,c41,c19,c18,c66,c65,c61,c57,c56,c55,c47,c46,c40,c16,c6,c4,c42,c78,c39,c8,c105,c120,c44,c119,c132,c133,c118,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p137 (v:Vars) (b:Base v):c137 v:=by
 have:=b.b5
 have:=p135 v b
 have:=b.b3
 have:=p136 v b
 have:=b.b7
 classical
 by_contra bad
 simp_all only [c137,c5,c135,c3,c136,c7,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p139 (v:Vars) (b:Base v):c139 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b40
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b138
 classical
 by_contra bad
 simp_all only [c139,c19,c18,c66,c65,c57,c56,c55,c47,c46,c40,c16,c9,c1,c138,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p143 (v:Vars) (b:Base v):c143 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=p108 v b
 have:=p132 v b
 have:=b.b111
 have:=p110 v b
 have:=b.b3
 have:=p136 v b
 have:=p75 v b
 have:=b.b63
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b39
 have:=b.b1
 have:=p139 v b
 have:=b.b142
 have:=p82 v b
 classical
 by_contra bad
 simp_all only [c143,c19,c18,c66,c65,c61,c57,c56,c55,c16,c5,c4,c2,c108,c132,c111,c110,c3,c136,c75,c63,c52,c51,c50,c47,c46,c39,c1,c139,c142,c82,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p145 (v:Vars) (b:Base v):c145 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=p134 v b
 have:=b.b111
 have:=p110 v b
 have:=b.b3
 have:=p136 v b
 have:=b.b54
 have:=b.b1
 have:=b.b47
 have:=b.b46
 have:=b.b9
 have:=b.b8
 have:=b.b76
 have:=p143 v b
 have:=p144 v b
 classical
 by_contra bad
 simp_all only [c145,c19,c18,c66,c65,c61,c57,c56,c55,c16,c5,c4,c2,c134,c111,c110,c3,c136,c54,c1,c47,c46,c9,c8,c76,c143,c144,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p147 (v:Vars) (b:Base v):c147 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=b.b39
 have:=b.b16
 have:=b.b10
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b146
 classical
 by_contra bad
 simp_all only [c147,c19,c18,c66,c65,c61,c52,c51,c50,c47,c46,c42,c41,c39,c16,c10,c5,c4,c3,c146,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p149 (v:Vars) (b:Base v):c149 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=p145 v b
 have:=p147 v b
 have:=b.b111
 have:=p75 v b
 have:=b.b63
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=b.b39
 have:=b.b10
 have:=b.b3
 have:=b.b1
 have:=b.b148
 have:=p137 v b
 classical
 by_contra bad
 simp_all only [c149,c19,c18,c66,c65,c61,c57,c56,c55,c16,c5,c4,c2,c145,c147,c111,c75,c63,c52,c51,c50,c47,c46,c42,c41,c39,c10,c3,c1,c148,c137,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p151 (v:Vars) (b:Base v):c151 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b59
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b12
 have:=b.b9
 have:=b.b8
 have:=b.b1
 have:=b.b150
 classical
 by_contra bad
 simp_all only [c151,c19,c18,c66,c65,c59,c42,c41,c78,c39,c16,c12,c9,c8,c1,c150,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p154 (v:Vars) (b:Base v):c154 v:=by
 have:=b.b11
 have:=p152 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b16
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=b.b153
 have:=p151 v b
 classical
 by_contra bad
 simp_all only [c154,c11,c152,c19,c18,c66,c65,c16,c12,c9,c1,c153,c151,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p156 (v:Vars) (b:Base v):c156 v:=by
 have:=p154 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b11
 have:=p152 v b
 have:=p151 v b
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b51
 have:=b.b49
 have:=p70 v b
 have:=b.b53
 have:=b.b52
 have:=b.b50
 have:=b.b16
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=p155 v b
 classical
 by_contra bad
 simp_all only [c156,c154,c19,c18,c66,c65,c11,c152,c151,c57,c56,c55,c51,c49,c70,c53,c52,c50,c16,c12,c9,c1,c155,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p160 (v:Vars) (b:Base v):c160 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b16
 have:=b.b11
 have:=b.b9
 have:=b.b6
 have:=b.b2
 have:=b.b1
 have:=b.b159
 classical
 by_contra bad
 simp_all only [c160,c19,c18,c66,c65,c16,c11,c9,c6,c2,c1,c159,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p162 (v:Vars) (b:Base v):c162 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b50
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b161
 classical
 by_contra bad
 simp_all only [c162,c19,c18,c66,c65,c52,c50,c16,c9,c1,c0,c161,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p166 (v:Vars) (b:Base v):c166 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p152 v b
 have:=b.b8
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b230
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=p156 v b
 have:=b.b11
 have:=b.b6
 have:=b.b2
 have:=b.b81
 have:=b.b165
 classical
 by_contra bad
 simp_all only [c166,c19,c18,c66,c65,c47,c46,c16,c152,c8,c7,c5,c4,c1,c0,c230,c57,c56,c55,c156,c11,c6,c2,c81,c165,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p168 (v:Vars) (b:Base v):c168 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p156 v b
 have:=b.b11
 have:=b.b6
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=b.b81
 have:=p152 v b
 have:=b.b8
 have:=b.b5
 have:=b.b163
 have:=b.b9
 have:=p166 v b
 have:=b.b167
 have:=p72 v b
 have:=p74 v b
 have:=p108 v b
 classical
 by_contra bad
 simp_all only [c168,c19,c18,c66,c65,c57,c56,c55,c47,c46,c16,c156,c11,c6,c4,c2,c1,c81,c152,c8,c5,c163,c9,c166,c167,c72,c74,c108,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p170 (v:Vars) (b:Base v):c170 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b169
 classical
 by_contra bad
 simp_all only [c170,c19,c18,c66,c65,c47,c46,c16,c9,c1,c169,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p172 (v:Vars) (b:Base v):c172 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=p156 v b
 have:=b.b11
 have:=b.b6
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=b.b81
 have:=b.b8
 have:=b.b5
 have:=b.b163
 have:=p152 v b
 have:=p108 v b
 have:=p74 v b
 have:=b.b9
 have:=b.b0
 have:=b.b71
 have:=p166 v b
 have:=b.b51
 have:=b.b49
 have:=p70 v b
 have:=b.b53
 have:=p168 v b
 have:=p162 v b
 have:=p170 v b
 have:=p160 v b
 have:=p157 v b
 have:=b.b52
 have:=b.b50
 have:=b.b171
 classical
 by_contra bad
 simp_all only [c172,c19,c18,c66,c65,c47,c46,c16,c57,c56,c55,c156,c11,c6,c4,c2,c1,c81,c8,c5,c163,c152,c108,c74,c9,c0,c71,c166,c51,c49,c70,c53,c168,c162,c170,c160,c157,c52,c50,c171,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p175 (v:Vars) (b:Base v):c175 v:=by
 have:=b.b65
 have:=b.b51
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b49
 have:=p70 v b
 have:=b.b53
 have:=b.b52
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b11
 have:=p152 v b
 have:=p173 v b
 have:=b.b9
 have:=b.b8
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=p172 v b
 have:=b.b174
 classical
 by_contra bad
 simp_all only [c175,c65,c51,c57,c56,c55,c49,c70,c53,c52,c50,c47,c46,c16,c11,c152,c173,c9,c8,c2,c1,c0,c172,c174,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p180 (v:Vars) (b:Base v):c180 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 classical
 by_contra bad
 simp_all only [c180,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c10,c9,c2,c1,c0,c179,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p186 (v:Vars) (b:Base v):c186 v:=by
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b47
 have:=b.b46
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 have:=b.b8
 have:=b.b6
 have:=b.b5
 have:=p135 v b
 have:=b.b185
 have:=b.b183
 have:=p69 v b
 classical
 by_contra bad
 simp_all only [c186,c65,c52,c51,c50,c16,c19,c18,c66,c47,c46,c10,c9,c2,c1,c0,c179,c8,c6,c5,c135,c185,c183,c69,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p188 (v:Vars) (b:Base v):c188 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b61
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b5
 have:=b.b4
 have:=b.b0
 have:=b.b187
 classical
 by_contra bad
 simp_all only [c188,c19,c18,c66,c65,c61,c52,c51,c50,c47,c46,c42,c41,c39,c16,c9,c5,c4,c0,c187,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p190 (v:Vars) (b:Base v):c190 v:=by
 have:=b.b59
 have:=p189 v b
 classical
 by_contra bad
 simp_all only [c190,c59,c189,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p192 (v:Vars) (b:Base v):c192 v:=by
 have:=b.b65
 have:=p186 v b
 have:=b.b59
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 have:=b.b6
 have:=p147 v b
 have:=b.b5
 have:=b.b4
 have:=p190 v b
 have:=b.b187
 have:=p135 v b
 have:=b.b191
 classical
 by_contra bad
 simp_all only [c192,c65,c186,c59,c42,c41,c78,c39,c16,c19,c18,c66,c52,c51,c50,c47,c46,c10,c9,c2,c1,c0,c179,c6,c147,c5,c4,c190,c187,c135,c191,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p193 (v:Vars) (b:Base v):c193 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b8
 have:=p192 v b
 have:=b.b7
 have:=b.b3
 have:=b.b0
 have:=b.b181
 classical
 by_contra bad
 simp_all only [c193,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c9,c8,c192,c7,c3,c0,c181,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p195 (v:Vars) (b:Base v):c195 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b59
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=p189 v b
 have:=p188 v b
 have:=b.b12
 have:=p193 v b
 have:=b.b9
 have:=b.b0
 have:=b.b194
 classical
 by_contra bad
 simp_all only [c195,c19,c18,c66,c65,c59,c57,c56,c55,c47,c46,c42,c41,c78,c39,c16,c189,c188,c12,c193,c9,c0,c194,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p197 (v:Vars) (b:Base v):c197 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=b.b9
 have:=b.b0
 have:=b.b196
 have:=p195 v b
 classical
 by_contra bad
 simp_all only [c197,c19,c18,c66,c65,c52,c51,c50,c16,c9,c0,c196,c195,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p199 (v:Vars) (b:Base v):c199 v:=by
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b8
 have:=p197 v b
 have:=p68 v b
 have:=b.b65
 have:=p195 v b
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p176 v b
 classical
 by_contra bad
 simp_all only [c199,c52,c51,c50,c8,c197,c68,c65,c195,c16,c5,c4,c2,c1,c176,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p201 (v:Vars) (b:Base v):c201 v:=by
 have:=b.b12
 have:=p175 v b
 have:=p199 v b
 classical
 by_contra bad
 simp_all only [c201,c12,c175,c199,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p203 (v:Vars) (b:Base v):c203 v:=by
 have:=p201 v b
 have:=p193 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b2
 have:=b.b202
 have:=p74 v b
 have:=p134 v b
 classical
 by_contra bad
 simp_all only [c203,c201,c193,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c9,c2,c202,c74,c134,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p207 (v:Vars) (b:Base v):c207 v:=by
 have:=p201 v b
 have:=p193 v b
 have:=p203 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b0
 have:=p199 v b
 have:=b.b206
 have:=p74 v b
 have:=p134 v b
 classical
 by_contra bad
 simp_all only [c207,c201,c193,c203,c65,c52,c51,c50,c47,c46,c16,c175,c9,c0,c199,c206,c74,c134,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p213 (v:Vars) (b:Base v):c213 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b212
 have:=p175 v b
 classical
 by_contra bad
 simp_all only [c213,c19,c18,c66,c65,c52,c51,c50,c47,c42,c41,c78,c39,c16,c9,c1,c0,c212,c175,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p216 (v:Vars) (b:Base v):c216 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b32
 have:=b.b30
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=b.b215
 classical
 by_contra bad
 simp_all only [c216,c19,c18,c66,c65,c57,c56,c55,c42,c41,c78,c39,c32,c30,c16,c175,c9,c0,c207,c215,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p220 (v:Vars) (b:Base v):c220 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b26
 have:=b.b21
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=b.b218
 have:=b.b47
 have:=b.b46
 have:=b.b219
 have:=b.b32
 classical
 by_contra bad
 simp_all only [c220,c19,c18,c66,c65,c57,c56,c55,c42,c41,c78,c39,c26,c21,c16,c175,c9,c0,c207,c218,c47,c46,c219,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p222 (v:Vars) (b:Base v):c222 v:=by
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b221
 have:=p175 v b
 classical
 by_contra bad
 simp_all only [c222,c65,c52,c51,c50,c47,c46,c42,c41,c78,c39,c16,c9,c1,c0,c221,c175,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p226 (v:Vars) (b:Base v):c226 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b40
 have:=b.b17
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b225
 have:=p145 v b
 classical
 by_contra bad
 simp_all only [c226,c19,c18,c66,c65,c52,c51,c50,c40,c17,c16,c9,c1,c0,c225,c145,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p229 (v:Vars) (b:Base v):c229 v:=by
 have:=b.b46
 have:=p214 v b
 have:=p213 v b
 have:=b.b48
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=p217 v b
 have:=p220 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=p145 v b
 have:=b.b51
 have:=b.b50
 have:=b.b49
 have:=b.b40
 have:=p216 v b
 have:=b.b65
 have:=b.b52
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b228
 have:=b.b47
 have:=p227 v b
 have:=p207 v b
 have:=p211 v b
 have:=p222 v b
 have:=b.b209
 have:=p226 v b
 have:=p223 v b
 classical
 by_contra bad
 simp_all only [c229,c46,c214,c213,c48,c42,c41,c78,c39,c217,c220,c19,c18,c66,c145,c51,c50,c49,c40,c216,c65,c52,c16,c175,c9,c1,c0,c228,c47,c227,c207,c211,c222,c209,c226,c223,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p231 (v:Vars) (b:Base v):c231 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b230
 classical
 by_contra bad
 simp_all only [c231,c65,c47,c46,c16,c8,c7,c5,c4,c1,c0,c230,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p241 (v:Vars) (b:Base v):c241 v:=by
 have:=b.b65
 have:=b.b62
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 have:=b.b9
 have:=p231 v b
 have:=b.b6
 have:=b.b59
 have:=p189 v b
 have:=p188 v b
 have:=p135 v b
 have:=b.b240
 classical
 by_contra bad
 simp_all only [c241,c65,c62,c47,c46,c16,c8,c5,c4,c2,c1,c294,c9,c231,c6,c59,c189,c188,c135,c240,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p243 (v:Vars) (b:Base v):c243 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=p242 v b
 have:=p241 v b
 classical
 by_contra bad
 simp_all only [c243,c65,c47,c46,c16,c5,c4,c1,c0,c242,c241,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p245 (v:Vars) (b:Base v):c245 v:=by
 have:=b.b18
 have:=p175 v b
 have:=b.b2
 have:=p207 v b
 have:=p244 v b
 classical
 by_contra bad
 simp_all only [c245,c18,c175,c2,c207,c244,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p249 (v:Vars) (b:Base v):c249 v:=by
 have:=p246 v b
 have:=b.b29
 have:=p220 v b
 have:=p245 v b
 classical
 by_contra bad
 simp_all only [c249,c246,c29,c220,c245,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p253 (v:Vars) (b:Base v):c253 v:=by
 have:=b.b65
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b21
 have:=b.b19
 have:=b.b16
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b8
 have:=p68 v b
 have:=p172 v b
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=b.b252
 classical
 by_contra bad
 simp_all only [c253,c65,c42,c41,c78,c39,c21,c19,c16,c52,c51,c50,c8,c68,c172,c9,c0,c207,c252,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p255 (v:Vars) (b:Base v):c255 v:=by
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b39
 have:=b.b35
 have:=b.b33
 have:=p251 v b
 have:=b.b38
 have:=p253 v b
 have:=b.b27
 have:=b.b19
 have:=b.b16
 have:=b.b8
 have:=p68 v b
 have:=p172 v b
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b254
 classical
 by_contra bad
 simp_all only [c255,c65,c52,c51,c50,c47,c46,c39,c35,c33,c251,c38,c253,c27,c19,c16,c8,c68,c172,c9,c1,c0,c254,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p259 (v:Vars) (b:Base v):c259 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b258
 classical
 by_contra bad
 simp_all only [c259,c19,c18,c66,c65,c52,c51,c50,c39,c16,c9,c1,c0,c258,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p262 (v:Vars) (b:Base v):c262 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b22
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b261
 classical
 by_contra bad
 simp_all only [c262,c19,c18,c66,c65,c57,c56,c55,c42,c41,c78,c39,c22,c16,c9,c1,c0,c261,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p264 (v:Vars) (b:Base v):c264 v:=by
 have:=p217 v b
 have:=p220 v b
 have:=p216 v b
 have:=p249 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=b.b260
 have:=p259 v b
 have:=b.b24
 have:=p262 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b263
 have:=p214 v b
 have:=p222 v b
 have:=b.b34
 have:=p256 v b
 have:=p255 v b
 classical
 by_contra bad
 simp_all only [c264,c217,c220,c216,c249,c65,c57,c56,c55,c42,c41,c78,c39,c16,c9,c0,c207,c260,c259,c24,c262,c19,c18,c66,c263,c214,c222,c34,c256,c255,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p267 (v:Vars) (b:Base v):c267 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b17
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b266
 have:=p145 v b
 classical
 by_contra bad
 simp_all only [c267,c19,c18,c66,c65,c52,c51,c50,c17,c16,c9,c1,c266,c145,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p270 (v:Vars) (b:Base v):c270 v:=by
 have:=b.b0
 have:=p265 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b49
 have:=p207 v b
 have:=b.b268
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b17
 have:=b.b16
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b53
 have:=p70 v b
 have:=b.b9
 have:=b.b269
 classical
 by_contra bad
 simp_all only [c270,c0,c265,c19,c18,c66,c49,c207,c268,c65,c52,c51,c50,c17,c16,c57,c56,c55,c53,c70,c9,c269,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p275 (v:Vars) (b:Base v):c275 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b50
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=p207 v b
 have:=b.b274
 classical
 by_contra bad
 simp_all only [c275,c19,c18,c66,c65,c52,c50,c16,c175,c9,c207,c274,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p283 (v:Vars) (b:Base v):c283 v:=by
 have:=p217 v b
 have:=p220 v b
 have:=p216 v b
 have:=b.b65
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b21
 have:=b.b19
 have:=b.b16
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b8
 have:=p68 v b
 have:=p172 v b
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=b.b18
 have:=p66 v b
 have:=b.b369
 have:=p231 v b
 have:=b.b5
 have:=p135 v b
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b260
 have:=b.b252
 have:=b.b27
 have:=p265 v b
 have:=b.b54
 have:=b.b47
 have:=b.b46
 have:=b.b1
 have:=b.b279
 have:=b.b276
 have:=p275 v b
 have:=b.b53
 have:=b.b49
 have:=p273 v b
 have:=b.b271
 have:=b.b281
 have:=p267 v b
 have:=p214 v b
 have:=p270 v b
 classical
 by_contra bad
 simp_all only [c283,c217,c220,c216,c65,c42,c41,c78,c39,c21,c19,c16,c52,c51,c50,c8,c68,c172,c9,c0,c207,c18,c66,c369,c231,c5,c135,c57,c56,c55,c260,c252,c27,c265,c54,c47,c46,c1,c279,c276,c275,c53,c49,c273,c271,c281,c267,c214,c270,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p285 (v:Vars) (b:Base v):c285 v:=by
 have:=b.b0
 have:=p265 v b
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b40
 have:=b.b39
 have:=b.b18
 have:=b.b1
 have:=b.b284
 have:=p207 v b
 classical
 by_contra bad
 simp_all only [c285,c0,c265,c42,c41,c78,c40,c39,c18,c1,c284,c207,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p287 (v:Vars) (b:Base v):c287 v:=by
 have:=p145 v b
 have:=p214 v b
 have:=p222 v b
 have:=p283 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b279
 have:=p285 v b
 classical
 by_contra bad
 simp_all only [c287,c145,c214,c222,c283,c19,c18,c66,c65,c57,c56,c55,c47,c46,c42,c41,c78,c39,c16,c9,c1,c279,c285,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p291 (v:Vars) (b:Base v):c291 v:=by
 have:=b.b65
 have:=b.b62
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 have:=b.b59
 have:=p231 v b
 have:=p135 v b
 have:=p243 v b
 have:=p241 v b
 have:=b.b15
 have:=b.b14
 have:=p250 v b
 have:=p217 v b
 have:=p249 v b
 have:=p287 v b
 have:=p264 v b
 have:=p220 v b
 have:=p216 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b3
 have:=b.b0
 have:=p296 v b
 have:=p172 v b
 have:=b.b9
 have:=p214 v b
 have:=b.b221
 have:=p189 v b
 have:=p188 v b
 have:=b.b260
 have:=p253 v b
 have:=b.b27
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=p145 v b
 have:=b.b40
 have:=p289 v b
 have:=b.b290
 have:=p229 v b
 classical
 by_contra bad
 simp_all only [c291,c65,c62,c47,c46,c16,c8,c5,c4,c2,c1,c294,c59,c231,c135,c243,c241,c15,c14,c250,c217,c249,c287,c264,c220,c216,c52,c51,c50,c42,c41,c78,c39,c57,c56,c55,c3,c0,c296,c172,c9,c214,c221,c189,c188,c260,c253,c27,c19,c18,c66,c145,c40,c289,c290,c229,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p293 (v:Vars) (b:Base v):c293 v:=by
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p172 v b
 have:=b.b5
 have:=b.b4
 have:=p207 v b
 have:=b.b292
 classical
 by_contra bad
 simp_all only [c293,c65,c52,c51,c50,c16,c172,c5,c4,c207,c292,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p295 (v:Vars) (b:Base v):c295 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 classical
 by_contra bad
 simp_all only [c295,c65,c47,c46,c16,c8,c5,c4,c2,c1,c294,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p297 (v:Vars) (b:Base v):c297 v:=by
 have:=p145 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b0
 have:=p296 v b
 have:=p295 v b
 have:=b.b63
 have:=p73 v b
 classical
 by_contra bad
 simp_all only [c297,c145,c65,c57,c56,c55,c16,c5,c4,c3,c1,c0,c296,c295,c63,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p304 (v:Vars) (b:Base v):c304 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b49
 have:=b.b9
 have:=b.b0
 have:=b.b303
 classical
 by_contra bad
 simp_all only [c304,c65,c47,c46,c16,c8,c5,c4,c2,c1,c294,c19,c18,c66,c49,c9,c0,c303,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p306 (v:Vars) (b:Base v):c306 v:=by
 have:=p108 v b
 have:=p74 v b
 have:=p295 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=p241 v b
 have:=b.b51
 have:=p304 v b
 have:=b.b53
 have:=b.b52
 have:=b.b50
 have:=b.b16
 have:=p172 v b
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b305
 classical
 by_contra bad
 simp_all only [c306,c108,c74,c295,c19,c18,c66,c65,c241,c51,c304,c53,c52,c50,c16,c172,c5,c4,c1,c0,c305,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p311 (v:Vars) (b:Base v):c311 v:=by
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b8
 have:=p68 v b
 have:=b.b19
 have:=p310 v b
 have:=p172 v b
 classical
 by_contra bad
 simp_all only [c311,c52,c51,c50,c8,c68,c19,c310,c172,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p313 (v:Vars) (b:Base v):c313 v:=by
 have:=b.b65
 have:=b.b19
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b312
 have:=p311 v b
 classical
 by_contra bad
 simp_all only [c313,c65,c19,c16,c9,c1,c0,c312,c311,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p315 (v:Vars) (b:Base v):c315 v:=by
 have:=b.b65
 have:=b.b32
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b314
 have:=p175 v b
 classical
 by_contra bad
 simp_all only [c315,c65,c32,c16,c9,c1,c314,c175,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p320 (v:Vars) (b:Base v):c320 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b49
 have:=b.b17
 have:=b.b16
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b51
 have:=b.b53
 have:=p70 v b
 have:=b.b1
 have:=p319 v b
 classical
 by_contra bad
 simp_all only [c320,c19,c18,c66,c49,c17,c16,c57,c56,c55,c51,c53,c70,c1,c319,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p323 (v:Vars) (b:Base v):c323 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b52
 have:=b.b50
 have:=p175 v b
 have:=p207 v b
 have:=p321 v b
 have:=b.b51
 have:=p318 v b
 have:=b.b0
 have:=p265 v b
 have:=p322 v b
 have:=p320 v b
 classical
 by_contra bad
 simp_all only [c323,c19,c18,c66,c52,c50,c175,c207,c321,c51,c318,c0,c265,c322,c320,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p325 (v:Vars) (b:Base v):c325 v:=by
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b324
 classical
 by_contra bad
 simp_all only [c325,c65,c47,c46,c16,c9,c6,c4,c1,c324,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p327 (v:Vars) (b:Base v):c327 v:=by
 have:=b.b65
 have:=b.b46
 have:=b.b47
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 have:=b.b9
 have:=b.b6
 have:=b.b324
 have:=p323 v b
 have:=b.b48
 have:=b.b17
 have:=b.b316
 have:=p175 v b
 have:=p207 v b
 have:=p326 v b
 classical
 by_contra bad
 simp_all only [c327,c65,c46,c47,c16,c8,c5,c4,c2,c1,c294,c9,c6,c324,c323,c48,c17,c316,c175,c207,c326,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p329 (v:Vars) (b:Base v):c329 v:=by
 have:=b.b0
 have:=p265 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b8
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p294 v b
 have:=p315 v b
 have:=p327 v b
 have:=b.b27
 have:=b.b21
 have:=p175 v b
 have:=p207 v b
 have:=p328 v b
 classical
 by_contra bad
 simp_all only [c329,c0,c265,c65,c47,c46,c16,c8,c5,c4,c2,c1,c294,c315,c327,c27,c21,c175,c207,c328,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p333 (v:Vars) (b:Base v):c333 v:=by
 have:=b.b34
 have:=p332 v b
 have:=p207 v b
 classical
 by_contra bad
 simp_all only [c333,c34,c332,c207,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p334 (v:Vars) (b:Base v):c334 v:=by
 have:=b.b35
 have:=b.b33
 have:=b.b24
 have:=p251 v b
 have:=b.b38
 have:=b.b23
 have:=b.b1
 have:=p333 v b
 have:=p330 v b
 classical
 by_contra bad
 simp_all only [c334,c35,c33,c24,c251,c38,c23,c1,c333,c330,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p336 (v:Vars) (b:Base v):c336 v:=by
 have:=b.b29
 have:=b.b21
 have:=p82 v b
 have:=b.b15
 have:=b.b14
 have:=p250 v b
 have:=p207 v b
 have:=p335 v b
 classical
 by_contra bad
 simp_all only [c336,c29,c21,c82,c15,c14,c250,c207,c335,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p344 (v:Vars) (b:Base v):c344 v:=by
 have:=p145 v b
 have:=p74 v b
 have:=p295 v b
 have:=b.b65
 have:=b.b29
 have:=p297 v b
 have:=p306 v b
 have:=p207 v b
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b298
 have:=p137 v b
 have:=p336 v b
 have:=b.b26
 have:=b.b18
 have:=p175 v b
 have:=b.b9
 have:=b.b15
 have:=b.b14
 have:=p250 v b
 have:=b.b341
 classical
 by_contra bad
 simp_all only [c344,c145,c74,c295,c65,c29,c297,c306,c207,c47,c46,c16,c5,c4,c1,c0,c298,c137,c336,c26,c18,c175,c9,c15,c14,c250,c341,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p349 (v:Vars) (b:Base v):c349 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b57
 have:=b.b56
 have:=b.b55
 have:=b.b16
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b346
 have:=p348 v b
 classical
 by_contra bad
 simp_all only [c349,c19,c18,c66,c65,c57,c56,c55,c16,c9,c1,c0,c346,c348,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p351 (v:Vars) (b:Base v):c351 v:=by
 have:=b.b54
 have:=b.b1
 have:=p243 v b
 have:=p297 v b
 have:=p306 v b
 have:=p145 v b
 have:=p74 v b
 have:=p295 v b
 have:=p207 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b0
 have:=b.b298
 have:=p137 v b
 have:=p325 v b
 have:=p349 v b
 have:=p345 v b
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=p344 v b
 have:=b.b9
 have:=p293 v b
 have:=b.b350
 classical
 by_contra bad
 simp_all only [c351,c54,c1,c243,c297,c306,c145,c74,c295,c207,c65,c47,c46,c16,c5,c4,c0,c298,c137,c325,c349,c345,c55,c52,c51,c50,c344,c9,c293,c350,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p353 (v:Vars) (b:Base v):c353 v:=by
 have:=b.b18
 have:=p352 v b
 have:=p207 v b
 classical
 by_contra bad
 simp_all only [c353,c18,c352,c207,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p355 (v:Vars) (b:Base v):c355 v:=by
 have:=p353 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=p291 v b
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b1
 have:=b.b354
 have:=p145 v b
 have:=p74 v b
 have:=p295 v b
 have:=p325 v b
 have:=p207 v b
 have:=b.b47
 have:=b.b46
 have:=b.b5
 have:=b.b4
 have:=b.b0
 have:=p297 v b
 have:=p306 v b
 have:=b.b298
 have:=p137 v b
 classical
 by_contra bad
 simp_all only [c355,c353,c19,c18,c66,c65,c291,c55,c52,c51,c50,c16,c175,c9,c1,c354,c145,c74,c295,c325,c207,c47,c46,c5,c4,c0,c297,c306,c298,c137,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p359 (v:Vars) (b:Base v):c359 v:=by
 have:=b.b32
 have:=p358 v b
 classical
 by_contra bad
 simp_all only [c359,c32,c358,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p366 (v:Vars) (b:Base v):c366 v:=by
 have:=p149 v b
 have:=p74 v b
 have:=p325 v b
 have:=p349 v b
 have:=b.b15
 have:=b.b14
 have:=p250 v b
 have:=p361 v b
 have:=b.b21
 have:=b.b19
 have:=b.b0
 have:=b.b26
 have:=p337 v b
 have:=p360 v b
 have:=p359 v b
 have:=p82 v b
 have:=p207 v b
 have:=p307 v b
 have:=p180 v b
 have:=p351 v b
 have:=p334 v b
 classical
 by_contra bad
 simp_all only [c366,c149,c74,c325,c349,c15,c14,c250,c361,c21,c19,c0,c26,c337,c360,c359,c82,c207,c307,c180,c351,c334,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p368 (v:Vars) (b:Base v):c368 v:=by
 have:=p297 v b
 have:=p145 v b
 have:=p74 v b
 have:=p243 v b
 have:=b.b35
 have:=b.b33
 have:=p351 v b
 have:=b.b24
 have:=p306 v b
 have:=p295 v b
 have:=p207 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b298
 have:=p137 v b
 have:=p325 v b
 have:=p349 v b
 have:=b.b15
 have:=b.b14
 have:=p250 v b
 have:=p293 v b
 have:=p251 v b
 have:=b.b38
 have:=b.b23
 have:=p344 v b
 have:=p366 v b
 have:=b.b54
 have:=p345 v b
 have:=p355 v b
 have:=p334 v b
 have:=p329 v b
 have:=b.b34
 have:=p256 v b
 have:=p313 v b
 have:=b.b27
 have:=b.b21
 have:=b.b19
 have:=p175 v b
 have:=p367 v b
 have:=b.b32
 have:=p308 v b
 have:=p307 v b
 classical
 by_contra bad
 simp_all only [c368,c297,c145,c74,c243,c35,c33,c351,c24,c306,c295,c207,c65,c47,c46,c16,c5,c4,c1,c0,c298,c137,c325,c349,c15,c14,c250,c293,c251,c38,c23,c344,c366,c54,c345,c355,c334,c329,c34,c256,c313,c27,c21,c19,c175,c367,c32,c308,c307,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p370 (v:Vars) (b:Base v):c370 v:=by
 have:=p145 v b
 have:=p74 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=p291 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p175 v b
 have:=b.b9
 have:=b.b0
 have:=p207 v b
 have:=p368 v b
 have:=b.b369
 have:=p295 v b
 classical
 by_contra bad
 simp_all only [c370,c145,c74,c19,c18,c66,c65,c291,c52,c51,c50,c16,c175,c9,c0,c207,c368,c369,c295,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p372 (v:Vars) (b:Base v):c372 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=p370 v b
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b371
 classical
 by_contra bad
 simp_all only [c372,c19,c18,c66,c65,c52,c51,c50,c42,c41,c78,c39,c16,c370,c12,c9,c1,c0,c371,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p374 (v:Vars) (b:Base v):c374 v:=by
 have:=b.b59
 have:=b.b42
 have:=b.b41
 have:=b.b39
 have:=b.b0
 have:=p373 v b
 have:=p195 v b
 classical
 by_contra bad
 simp_all only [c374,c59,c42,c41,c39,c0,c373,c195,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p378 (v:Vars) (b:Base v):c378 v:=by
 have:=b.b65
 have:=b.b59
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=p243 v b
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b377
 classical
 by_contra bad
 simp_all only [c378,c65,c59,c42,c41,c78,c39,c16,c243,c12,c9,c1,c0,c377,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p380 (v:Vars) (b:Base v):c380 v:=by
 have:=b.b59
 have:=p372 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p291 v b
 have:=b.b12
 have:=p175 v b
 have:=b.b9
 have:=b.b1
 have:=b.b0
 have:=b.b379
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=p378 v b
 have:=b.b375
 have:=p374 v b
 classical
 by_contra bad
 simp_all only [c380,c59,c372,c19,c18,c66,c65,c52,c51,c50,c16,c291,c12,c175,c9,c1,c0,c379,c42,c41,c78,c39,c378,c375,c374,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p382 (v:Vars) (b:Base v):c382 v:=by
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b1
 have:=p381 v b
 have:=p370 v b
 have:=b.b12
 classical
 by_contra bad
 simp_all only [c382,c55,c52,c51,c50,c1,c381,c370,c12,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p386 (v:Vars) (b:Base v):c386 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b50
 have:=b.b16
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=p385 v b
 have:=p172 v b
 classical
 by_contra bad
 simp_all only [c386,c19,c18,c66,c65,c50,c16,c5,c4,c1,c385,c172,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p388 (v:Vars) (b:Base v):c388 v:=by
 have:=b.b65
 have:=p380 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p370 v b
 have:=b.b12
 have:=p175 v b
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p176 v b
 have:=p69 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b54
 have:=p386 v b
 have:=b.b49
 have:=p208 v b
 have:=b.b13
 have:=b.b9
 have:=b.b0
 have:=b.b383
 have:=p382 v b
 have:=p207 v b
 have:=p387 v b
 classical
 by_contra bad
 simp_all only [c388,c65,c380,c52,c51,c50,c16,c370,c12,c175,c5,c4,c2,c1,c176,c69,c19,c18,c66,c54,c386,c49,c208,c13,c9,c0,c383,c382,c207,c387,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p390 (v:Vars) (b:Base v):c390 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p380 v b
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=p195 v b
 have:=p389 v b
 have:=p178 v b
 have:=b.b179
 classical
 by_contra bad
 simp_all only [c390,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c380,c10,c9,c2,c1,c0,c195,c389,c178,c179,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p392 (v:Vars) (b:Base v):c392 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p380 v b
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 have:=p195 v b
 have:=b.b5
 have:=b.b4
 have:=b.b391
 have:=p178 v b
 classical
 by_contra bad
 simp_all only [c392,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c380,c10,c9,c2,c1,c0,c179,c195,c5,c4,c391,c178,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p399 (v:Vars) (b:Base v):c399 v:=by
 have:=b.b65
 have:=b.b59
 have:=b.b47
 have:=b.b46
 have:=b.b42
 have:=b.b41
 have:=p78 v b
 have:=b.b39
 have:=b.b16
 have:=b.b9
 have:=b.b5
 have:=b.b4
 have:=b.b1
 have:=b.b0
 have:=b.b393
 have:=p380 v b
 have:=b.b10
 classical
 by_contra bad
 simp_all only [c399,c65,c59,c47,c46,c42,c41,c78,c39,c16,c9,c5,c4,c1,c0,c393,c380,c10,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p401 (v:Vars) (b:Base v):c401 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b65
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=p380 v b
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 have:=p195 v b
 have:=p178 v b
 have:=p399 v b
 have:=p392 v b
 have:=p390 v b
 have:=b.b5
 have:=b.b4
 have:=b.b400
 classical
 by_contra bad
 simp_all only [c401,c19,c18,c66,c65,c52,c51,c50,c47,c46,c16,c380,c10,c9,c2,c1,c0,c179,c195,c178,c399,c392,c390,c5,c4,c400,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p403 (v:Vars) (b:Base v):c403 v:=by
 have:=b.b12
 have:=p149 v b
 have:=b.b65
 have:=b.b47
 have:=b.b46
 have:=b.b16
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=p370 v b
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b179
 have:=b.b3
 have:=b.b402
 have:=p74 v b
 classical
 by_contra bad
 simp_all only [c403,c12,c149,c65,c47,c46,c16,c19,c18,c66,c52,c51,c50,c370,c10,c9,c2,c1,c0,c179,c3,c402,c74,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p405 (v:Vars) (b:Base v):c405 v:=by
 have:=b.b65
 have:=p401 v b
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b16
 have:=p403 v b
 have:=p175 v b
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p176 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=p388 v b
 have:=p404 v b
 have:=p69 v b
 classical
 by_contra bad
 simp_all only [c405,c65,c401,c52,c51,c50,c16,c403,c175,c5,c4,c2,c1,c176,c19,c18,c66,c388,c404,c69,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p407 (v:Vars) (b:Base v):c407 v:=by
 have:=b.b12
 have:=b.b7
 have:=b.b2
 have:=p406 v b
 classical
 by_contra bad
 simp_all only [c407,c12,c7,c2,c406,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p409 (v:Vars) (b:Base v):c409 v:=by
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=p405 v b
 have:=p388 v b
 have:=b.b65
 have:=p401 v b
 have:=b.b16
 have:=b.b12
 have:=p175 v b
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p176 v b
 have:=p199 v b
 have:=p407 v b
 have:=p135 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b9
 have:=b.b0
 have:=b.b383
 have:=p408 v b
 classical
 by_contra bad
 simp_all only [c409,c52,c51,c50,c405,c388,c65,c401,c16,c12,c175,c5,c4,c2,c1,c176,c199,c407,c135,c19,c18,c66,c9,c0,c383,c408,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p411 (v:Vars) (b:Base v):c411 v:=by
 have:=p409 v b
 have:=b.b55
 have:=b.b52
 have:=b.b51
 have:=b.b50
 have:=b.b47
 have:=b.b46
 have:=p403 v b
 have:=b.b3
 have:=b.b65
 have:=p401 v b
 have:=b.b16
 have:=p175 v b
 have:=b.b5
 have:=b.b4
 have:=b.b2
 have:=b.b1
 have:=p176 v b
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b9
 have:=b.b0
 have:=b.b383
 have:=p410 v b
 have:=p74 v b
 have:=p149 v b
 classical
 by_contra bad
 simp_all only [c411,c409,c55,c52,c51,c50,c47,c46,c403,c3,c65,c401,c16,c175,c5,c4,c2,c1,c176,c19,c18,c66,c9,c0,c383,c410,c74,c149,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p413 (v:Vars) (b:Base v):c413 v:=by
 have:=b.b19
 have:=b.b18
 have:=p66 v b
 have:=b.b54
 have:=p405 v b
 have:=b.b2
 have:=p388 v b
 have:=p411 v b
 have:=p207 v b
 have:=p412 v b
 simp_all only [c413,c19,c18,c66,c54,c405,c2,c388,c411,c207,c412,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zp__10 zhk zhV zp__8 zhe zho zrat zsiteM zes zfo zg0 zpd zctr zhrd zhAc zbool_eat zhap zhcr zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=0))
  (h2:(zhk>=0))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=0))
  (h4:(((2*zhA)+((-2)*zp__8))>=0))
  (h5:(((2*zhV)+zp__8)>=0))
  (h6:(((2*zhA)+zp__7+(2*zp__10)+zp__8)>=0))
  (h7:((zp__8<=0)\/((((-2)*zhA)+((-1)*zp__7)+((-2)*zp__10)+((-1)*zp__8))>=0)))
  (h8:(zhe>=0))
  (h9:(zp__7<=1))
  (h10:(((((-2)*zho)+((-2)*zhk)+(2*zhV)+((-2)*zp__10))>=0)\/((((-2)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+(2*zhV))>=0)))
  (h11:((((2*zhe)+((-2)*zhk)+(4*zhpr)+((-2)*zp__10)+((-2)*zhV))>=0)\/(((2*zhe)+((-2)*zho)+((-4)*zhk)+(4*zhpr)+((-4)*zp__10))>=0)))
  (h12:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+((-2)*zhk)+(2*zhV)+((-4)*zp__10))>=0)))
  (h13:(((((-2)*zhe)+(4*zhk)+((-2)*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhk)+((-4)*zp__10))>=0)))
  (h14:(zrat<=1))
  (h15:((zrat=zsiteM)\/(((2*zp__10)+((-2)*zhpr)+(2*zhk))<=0)))
  (h16:(zes>=0))
  (h17:(zes<=zsiteM))
  (h18:(zfo>=0))
  (h19:(zfo<=(1+(4*zho))))
  (h21:(zg0>=0))
  (h22:(((zpd=((2*zhe)+zctr))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(2*zp__10))))\/((zpd=((2*zhA)+zp__7+zsiteM+(2*zp__10)))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(2*zp__10))))\/((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(2*zp__10)))/\(((2*zhe)+zctr)<=zpd)/\(((2*zhe)+zctr)<=((2*zhA)+zp__7+zsiteM+(2*zp__10))))))
  (h23:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))/\((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))<=(4*zhrd))/\((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))<=(zg0+(4*zhe))))))
  (h24:((((2*zpd)=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/(((2*zpd)=((2*zhk)+(2*zsiteM)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))/\(((2*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zhe)+(2*zhrd))<=((2*zhk)+(2*zsiteM))))))
  (h25:(zhAc>=0))
  (h26:(((zbool_eat<=0)/\((2*zhAc)>=((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))/\((¬(((zp__7+zctr)%2)=1))\/((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))\/((¬(zbool_eat<=0))/\(((zp__7+zctr)%2)=0))))
  (h27:(((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))>=((2*zhA)+zp__7+zp__10+((-1)*((zp__7+zp__10)%2))))/\((¬(((zp__7+zp__10)%2)=1))\/((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))=((-1)+(2*zhA)+zp__7+zp__10)))))
  (h28:(((2*zhcr)>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*zhcr)=((-1)+zhk+zp__10)))))
  (h29:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h30:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk)+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk))))))
  (h31:((((2*zhcr)=((2*zhap)+(4*zp__10)+((-2)*zhpr)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/(((2*zhcr)=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/((((2*zho)+(2*zhgd)+((-2)*zp__10))=((2*zhap)+((-2)*zhpr)))/\(((2*zho)+(2*zhgd)+(2*zp__10))<=(2*zhcr))/\(((2*zho)+(2*zhgd)+((-2)*zp__10))<=((2*zhap)+((-2)*zhpr))))))
  : 0<=((23477270*zhA)+(270439764*zho)+(105510478*zhV)+(525113542*zhpr)+((-532996539)*zp__10)+((-270439764)*zhk)+(270439764*zhgd)+(9458*zes)+(270439768*zhcr)):=by
  by_contra! bad
  let zd0:ℤ:=((zp__7+zctr)/2)
  let zd1:ℤ:=(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2)
  let zd2:ℤ:=((zp__7+zp__10)/2)
  let zd3:ℤ:=((zhk+zp__10)/2)
  let zd4:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd5:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd6:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd7:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zp__10,zhk,zhV,zp__8,zhe,zho,zrat,zsiteM,zes,zfo,zg0,zpd,zctr,zhrd,zhAc,zbool_eat,zd0,zhap,zd1,zd2,zhcr,zd3,zhgd,zd4,zd5,zd6,zd7⟩
  apply p413 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c7 a8 a9
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a10
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a11
    dsimp only [v]
    clear * - h9
    omega
  · unfold c10 a12 a13
    dsimp only [v]
    clear * - h10
    omega
  · unfold c11 a14 a15
    dsimp only [v]
    clear * - h11
    omega
  · unfold c12 a16 a17
    dsimp only [v]
    clear * - h12
    omega
  · unfold c13 a18 a19
    dsimp only [v]
    clear * - h13
    omega
  · unfold c14 a20
    dsimp only [v]
    clear * - h14
    omega
  · unfold c15 a21 a22
    dsimp only [v]
    clear * - h15
    omega
  · unfold c16 a24
    dsimp only [v]
    clear * - h16
    omega
  · unfold c17 a25
    dsimp only [v]
    clear * - h17
    omega
  · unfold c18 a26
    dsimp only [v]
    clear * - h18
    omega
  · unfold c19 a27
    dsimp only [v]
    clear * - h19
    omega
  · unfold c21 a31
    dsimp only [v]
    clear * - h21
    omega
  · unfold c22 a34 a37
    dsimp only [v]
    clear * - h22
    omega
  · unfold c23 a34 a36
    dsimp only [v]
    clear * - h22
    omega
  · unfold c24 a35 a36
    dsimp only [v]
    clear * - h22
    omega
  · unfold c26 a38 a39
    dsimp only [v]
    clear * - h23
    omega
  · unfold c27 a40 a43
    dsimp only [v]
    clear * - h23
    omega
  · unfold c29 a44 a45
    dsimp only [v]
    clear * - h24
    omega
  · unfold c30 a44 a48
    dsimp only [v]
    clear * - h24
    omega
  · unfold c32 a47 a48
    dsimp only [v]
    clear * - h24
    omega
  · unfold c33 a50
    dsimp only [v]
    clear * - h25
    omega
  · unfold c34 a51
    dsimp only [v]
    clear * -
    omega
  · unfold c35 a52
    dsimp only [v]
    clear * -
    omega
  · unfold c38 a52 a54 a57
    dsimp only [v]
    clear * - h26
    omega
  · unfold c39 a58
    dsimp only [v]
    clear * -
    omega
  · unfold c40 a59
    dsimp only [v]
    clear * -
    omega
  · unfold c41 a61
    dsimp only [v]
    clear * -
    omega
  · unfold c42 a62
    dsimp only [v]
    clear * - h27
    omega
  · unfold c44 a61 a63 a65
    dsimp only [v]
    clear * - h27
    omega
  · unfold c46 a67
    dsimp only [v]
    clear * -
    omega
  · unfold c47 a68
    dsimp only [v]
    clear * - h28
    omega
  · unfold c48 a67 a69 a71
    dsimp only [v]
    clear * - h28
    omega
  · unfold c49 a72
    dsimp only [v]
    clear * -
    omega
  · unfold c50 a73
    dsimp only [v]
    clear * -
    omega
  · unfold c51 a75
    dsimp only [v]
    clear * -
    omega
  · unfold c52 a76
    dsimp only [v]
    clear * - h29
    omega
  · unfold c53 a75 a77 a79
    dsimp only [v]
    clear * - h29
    omega
  · unfold c54 a80
    dsimp only [v]
    clear * -
    omega
  · unfold c55 a81
    dsimp only [v]
    clear * -
    omega
  · unfold c56 a83
    dsimp only [v]
    clear * -
    omega
  · unfold c57 a84
    dsimp only [v]
    clear * - h30
    omega
  · unfold c58 a83 a85 a87
    dsimp only [v]
    clear * - h30
    omega
  · unfold c59 a88 a89
    dsimp only [v]
    clear * - h31
    omega
  · unfold c61 a91 a93
    dsimp only [v]
    clear * - h31
    omega
  · unfold c62 a89 a92
    dsimp only [v]
    clear * - h31
    omega
  · unfold c63 a90 a92
    dsimp only [v]
    clear * - h31
    omega
  · unfold c65 a94
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux71 v
  ·exact aux76 v
  ·exact aux79 v
  ·exact aux81 v
  ·exact aux93 v
  ·exact aux94 v
  ·exact aux96 v
  ·exact aux102 v
  ·exact aux105 v
  ·exact aux107 v
  ·exact aux109 v
  ·exact aux111 v
  ·exact aux113 v
  ·exact aux115 v
  ·exact aux117 v
  ·exact aux119 v
  ·exact aux120 v
  ·exact aux121 v
  ·exact aux123 v
  ·exact aux125 v
  ·exact aux127 v
  ·exact aux129 v
  ·exact aux131 v
  ·exact aux133 v
  ·exact aux138 v
  ·exact aux142 v
  ·exact aux146 v
  ·exact aux148 v
  ·exact aux150 v
  ·exact aux153 v
  ·exact aux159 v
  ·exact aux161 v
  ·exact aux163 v
  ·exact aux165 v
  ·exact aux167 v
  ·exact aux169 v
  ·exact aux171 v
  ·exact aux174 v
  ·exact aux179 v
  ·exact aux181 v
  ·exact aux183 v
  ·exact aux185 v
  ·exact aux187 v
  ·exact aux191 v
  ·exact aux194 v
  ·exact aux196 v
  ·exact aux202 v
  ·exact aux206 v
  ·exact aux209 v
  ·exact aux212 v
  ·exact aux215 v
  ·exact aux218 v
  ·exact aux219 v
  ·exact aux221 v
  ·exact aux225 v
  ·exact aux228 v
  ·exact aux230 v
  ·exact aux240 v
  ·exact aux252 v
  ·exact aux254 v
  ·exact aux258 v
  ·exact aux260 v
  ·exact aux261 v
  ·exact aux263 v
  ·exact aux266 v
  ·exact aux268 v
  ·exact aux269 v
  ·exact aux271 v
  ·exact aux274 v
  ·exact aux276 v
  ·exact aux279 v
  ·exact aux281 v
  ·exact aux284 v
  ·exact aux290 v
  ·exact aux292 v
  ·exact aux298 v
  ·exact aux303 v
  ·exact aux305 v
  ·exact aux312 v
  ·exact aux314 v
  ·exact aux316 v
  ·exact aux324 v
  ·exact aux341 v
  ·exact aux346 v
  ·exact aux350 v
  ·exact aux354 v
  ·exact aux369 v
  ·exact aux371 v
  ·exact aux375 v
  ·exact aux377 v
  ·exact aux379 v
  ·exact aux383 v
  ·exact aux391 v
  ·exact aux393 v
  ·exact aux400 v
  ·exact aux402 v
end SquareAPCompactx2both0
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2both1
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
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a2:=0<=3+2*v.c+(-1)*v.d
abbrev a3:=0<=1+v.e
abbrev a4:=0<=8+2*v.a+v.b+4*v.f
abbrev a5:=0<=1+(-1)*v.b
abbrev a6:=0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.g
abbrev a7:=0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h
abbrev a8:=0<=(-2)*v.e+v.f+v.h
abbrev a9:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h
abbrev a10:=0<=v.i
abbrev a11:=0<=v.j
abbrev a12:=0<=1+4*v.g+(-1)*v.j
abbrev a13:=0<=(-1)*v.c+v.d+v.k+(-1)*v.l
abbrev a15:=0<=v.b+v.d+(-2)*v.m
abbrev a16:=0<=1+(-1)*v.b+(-1)*v.d+2*v.m
abbrev a17:=0<=(-1)*v.a+v.l+(-1)*v.m
abbrev a22:=0<=1+(-1)*v.d+(-1)*v.e+2*v.o
abbrev a23:=0<=v.n+(-1)*v.o
abbrev a28:=0<=v.g+(-1)*v.h+v.q
abbrev a30:=0<=1+(-1)*v.q+2*v.r
abbrev a31:=0<=v.p+(-1)*v.r
abbrev a36:=0<=v.e+(-1)*v.f+v.g+v.s
abbrev a38:=0<=1+(-1)*v.d+(-1)*v.s+2*v.t
abbrev a39:=0<=v.c+(-1)*v.e+v.p+(-1)*v.t
abbrev a43:=0<=v.c+(-2)*v.d+(-1)*v.k+v.n
abbrev a44:=0<=(-1)*v.d+(-1)*v.g+v.n+(-1)*v.p
abbrev a49:=0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p
abbrev a50:=0<=v.g
abbrev a51:=0<=2+v.c+(-3)*v.d+(-1)*v.e+2*v.g+v.o+v.p+v.r+v.t
abbrev a52:=0<=2+v.f
abbrev a53:=0<=v.o
abbrev a54:=0<=v.m
abbrev a55:=0<=(-1)+(-1)*v.a
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/a7 v\/False
abbrev c6:=a8 v\/a9 v\/False
abbrev c7:=a10 v\/False
abbrev c8:=a11 v\/False
abbrev c9:=a12 v\/False
abbrev c10:=a13 v\/False
abbrev c11:=a15 v\/False
abbrev c12:=a16 v\/False
abbrev c13:=a17 v\/False
abbrev c14:=a22 v\/False
abbrev c15:=a23 v\/False
abbrev c16:=a28 v\/False
abbrev c17:=a30 v\/False
abbrev c18:=a31 v\/False
abbrev c19:=a36 v\/False
abbrev c20:=a38 v\/False
abbrev c21:=a39 v\/False
abbrev c22:=a43 v\/a44 v\/False
abbrev c23:=a49 v\/False
abbrev c28:=¬a49 v\/¬a31 v\/¬a30 v\/¬a28 v\/¬a23 v\/¬a22 v\/¬a12 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a3 v\/¬a2 v\/a7 v\/False
abbrev c30:=¬a49 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a23 v\/¬a22 v\/¬a12 v\/¬a11 v\/¬a10 v\/¬a9 v\/¬a7 v\/¬a5 v\/¬a4 v\/¬a2 v\/a6 v\/a52 v\/False
abbrev c38:=¬a53 v\/¬a52 v\/¬a51 v\/¬a50 v\/¬a49 v\/¬a44 v\/¬a39 v\/¬a31 v\/¬a23 v\/¬a22 v\/¬a10 v\/¬a2 v\/a55 v\/False
abbrev c40:=¬a50 v\/¬a49 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a23 v\/¬a22 v\/¬a10 v\/¬a9 v\/¬a7 v\/¬a4 v\/¬a2 v\/a8 v\/a52 v\/a55 v\/False
abbrev c42:=¬a52 v\/¬a50 v\/¬a49 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a23 v\/¬a22 v\/¬a10 v\/¬a9 v\/¬a6 v\/¬a4 v\/¬a2 v\/a8 v\/a55 v\/False
abbrev c48:=¬a50 v\/¬a49 v\/¬a44 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a31 v\/¬a30 v\/¬a28 v\/¬a10 v\/¬a8 v\/¬a3 v\/¬a2 v\/a55 v\/False
abbrev c50:=¬a50 v\/¬a49 v\/¬a43 v\/¬a31 v\/¬a30 v\/¬a28 v\/¬a17 v\/¬a16 v\/¬a13 v\/¬a10 v\/¬a8 v\/¬a7 v\/¬a2 v\/¬a1 v\/a9 v\/a44 v\/a55 v\/False
abbrev c52:=¬a50 v\/¬a49 v\/¬a43 v\/¬a23 v\/¬a22 v\/¬a17 v\/¬a16 v\/¬a13 v\/¬a10 v\/¬a6 v\/¬a3 v\/¬a2 v\/¬a1 v\/a44 v\/a55 v\/False
abbrev c24:=¬a12 v\/¬a11 v\/a50 v\/False
abbrev c26:=¬a39 v\/¬a38 v\/¬a36 v\/¬a31 v\/¬a30 v\/¬a28 v\/¬a22 v\/¬a12 v\/¬a11 v\/¬a9 v\/¬a2 v\/¬a1 v\/a51 v\/False
abbrev c32:=¬a52 v\/¬a49 v\/¬a44 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a23 v\/¬a22 v\/¬a16 v\/¬a10 v\/¬a2 v\/¬a1 v\/a6 v\/a53 v\/a54 v\/False
abbrev c34:=¬a54 v\/¬a52 v\/¬a49 v\/¬a44 v\/¬a39 v\/¬a38 v\/¬a36 v\/¬a22 v\/¬a15 v\/¬a10 v\/¬a9 v\/¬a7 v\/¬a5 v\/a6 v\/a53 v\/a55 v\/False
abbrev c36:=¬a55 v\/¬a5 v\/¬a1 v\/False
abbrev c44:=¬a51 v\/¬a50 v\/¬a49 v\/¬a39 v\/¬a31 v\/¬a23 v\/¬a22 v\/¬a10 v\/¬a8 v\/¬a7 v\/¬a6 v\/¬a3 v\/¬a2 v\/a55 v\/False
abbrev c46:=¬a52 v\/¬a51 v\/¬a50 v\/¬a49 v\/¬a43 v\/¬a39 v\/¬a31 v\/¬a23 v\/¬a22 v\/¬a17 v\/¬a16 v\/¬a13 v\/¬a10 v\/¬a4 v\/¬a2 v\/a6 v\/a55 v\/False
abbrev c29:=¬a9 v\/a7 v\/False
abbrev c35:=¬a44 v\/¬a9 v\/a6 v\/a53 v\/a55 v\/False
abbrev c39:=¬a44 v\/¬a9 v\/a6 v\/False
abbrev c43:=¬a9 v\/¬a6 v\/a8 v\/False
abbrev c45:=¬a9 v\/¬a6 v\/False
abbrev c47:=¬a9 v\/False
abbrev c49:=¬a44 v\/False
abbrev c51:=¬a7 v\/a44 v\/False
private abbrev c53 (v:Vars):Prop:=False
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
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b20:c20 v
 b21:c21 v
 b22:c22 v
 b23:c23 v
 b28:c28 v
 b30:c30 v
 b38:c38 v
 b40:c40 v
 b42:c42 v
 b48:c48 v
 b50:c50 v
 b52:c52 v
private theorem aux28 (v:Vars):c28 v:=by
 classical
 by_contra bad
 simp only [c28,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h0;omega
 have r1:0<=v.p+(-1)*v.r:=by unfold a31 at h1;omega
 have r2:0<=1+(-1)*v.q+2*v.r:=by unfold a30 at h2;omega
 have r3:0<=v.g+(-1)*v.h+v.q:=by unfold a28 at h3;omega
 have r4:0<=v.n+(-1)*v.o:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h5;omega
 have r6:0<=1+4*v.g+(-1)*v.j:=by unfold a12 at h6;omega
 have r7:0<=v.j:=by unfold a11 at h7;omega
 have r8:0<=v.i:=by unfold a10 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a9 at h9;omega
 have r10:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.g:=by unfold a6 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a5 at h11;omega
 have r12:0<=8+2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=1+v.e:=by unfold a3 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a7 at h15;omega
 have impossible:(0:ℤ)<=(-70443111):=by linear_combination 2*r0+540879528*r1+270439764*r2+270439764*r3+540879536*r4+270439768*r5+120580899*r6+120580899*r7+18916*r8+29277968*r9+211883832*r10+23477270*r11+52755238*r12+211883836*r13+283951746*r14+241161796*r15
 omega
private theorem aux30 (v:Vars):c30 v:=by
 classical
 by_contra bad
 simp only [c30,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h0;omega
 have r1:0<=v.c+(-1)*v.e+v.p+(-1)*v.t:=by unfold a39 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.s+2*v.t:=by unfold a38 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.g+v.s:=by unfold a36 at h3;omega
 have r4:0<=v.n+(-1)*v.o:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h5;omega
 have r6:0<=1+4*v.g+(-1)*v.j:=by unfold a12 at h6;omega
 have r7:0<=v.j:=by unfold a11 at h7;omega
 have r8:0<=v.i:=by unfold a10 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a9 at h9;omega
 have r10:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a7 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a5 at h11;omega
 have r12:0<=8+2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+v.d+v.e+(-1)*v.f+v.g:=by unfold a6 at h14;omega
 have r15:0<=(-3)+(-1)*v.f:=by unfold a52 at h15;omega
 have impossible:(0:ℤ)<=(-100039016):=by linear_combination r0+270439764*r1+135219882*r2+135219882*r3+270439768*r4+135219884*r5+33804970*r6+33804970*r7+9458*r8+67609943*r9+67609943*r10+11738635*r11+79348578*r12+194946832*r13+2*r14+211883836*r15
 omega
private theorem aux38 (v:Vars):c38 v:=by
 classical
 by_contra bad
 simp only [c38,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.o:=by unfold a53 at h0;omega
 have r1:0<=2+v.f:=by unfold a52 at h1;omega
 have r2:0<=2+v.c+(-3)*v.d+(-1)*v.e+2*v.g+v.o+v.p+v.r+v.t:=by unfold a51 at h2;omega
 have r3:0<=v.g:=by unfold a50 at h3;omega
 have r4:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h4;omega
 have r5:0<=(-1)*v.d+(-1)*v.g+v.n+(-1)*v.p:=by unfold a44 at h5;omega
 have r6:0<=v.c+(-1)*v.e+v.p+(-1)*v.t:=by unfold a39 at h6;omega
 have r7:0<=v.p+(-1)*v.r:=by unfold a31 at h7;omega
 have r8:0<=v.n+(-1)*v.o:=by unfold a23 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h9;omega
 have r10:0<=v.i:=by unfold a10 at h10;omega
 have r11:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=v.a:=by unfold a55 at h12;omega
 have impossible:(0:ℤ)<=(-3926196):=by linear_combination 12*r0+316531434*r1+270439768*r2+270439768*r3+3*r4+12*r5+270439768*r6+270439768*r7+811319292*r8+270439756*r9+28374*r10+517230545*r11+70431810*r12
 omega
private theorem aux40 (v:Vars):c40 v:=by
 classical
 by_contra bad
 simp only [c40,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.g:=by unfold a50 at h0;omega
 have r1:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.p+(-1)*v.t:=by unfold a39 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.s+2*v.t:=by unfold a38 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.g+v.s:=by unfold a36 at h4;omega
 have r5:0<=v.n+(-1)*v.o:=by unfold a23 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h6;omega
 have r7:0<=v.i:=by unfold a10 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a9 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a7 at h9;omega
 have r10:0<=8+2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a8 at h12;omega
 have r13:0<=(-3)+(-1)*v.f:=by unfold a52 at h13;omega
 have r14:0<=v.a:=by unfold a55 at h14;omega
 have impossible:(0:ℤ)<=(-98628074):=by linear_combination 135219882*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439768*r5+135219884*r6+9458*r7+67609942*r8+67609940*r9+67609942*r10+194946829*r11+2*r12+164929288*r13+23477270*r14
 omega
private theorem aux42 (v:Vars):c42 v:=by
 classical
 by_contra bad
 simp only [c42,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=2+v.f:=by unfold a52 at h0;omega
 have r1:0<=v.g:=by unfold a50 at h1;omega
 have r2:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.p+(-1)*v.t:=by unfold a39 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.s+2*v.t:=by unfold a38 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.g+v.s:=by unfold a36 at h5;omega
 have r6:0<=v.n+(-1)*v.o:=by unfold a23 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h7;omega
 have r8:0<=v.i:=by unfold a10 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a9 at h9;omega
 have r10:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.g:=by unfold a6 at h10;omega
 have r11:0<=8+2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a8 at h13;omega
 have r14:0<=v.a:=by unfold a55 at h14;omega
 have impossible:(0:ℤ)<=(-3926178):=by linear_combination 46091656*r0+540879526*r1+3*r2+811319292*r3+405659646*r4+405659646*r5+811319304*r6+405659652*r7+28374*r8+135219886*r9+135219880*r10+135219886*r11+382010667*r12+135219886*r13+70431810*r14
 omega
private theorem aux48 (v:Vars):c48 v:=by
 classical
 by_contra bad
 simp only [c48,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.g:=by unfold a50 at h0;omega
 have r1:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.g+v.n+(-1)*v.p:=by unfold a44 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.p+(-1)*v.t:=by unfold a39 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.s+2*v.t:=by unfold a38 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.g+v.s:=by unfold a36 at h5;omega
 have r6:0<=v.p+(-1)*v.r:=by unfold a31 at h6;omega
 have r7:0<=1+(-1)*v.q+2*v.r:=by unfold a30 at h7;omega
 have r8:0<=v.g+(-1)*v.h+v.q:=by unfold a28 at h8;omega
 have r9:0<=v.i:=by unfold a10 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a8 at h10;omega
 have r11:0<=1+v.e:=by unfold a3 at h11;omega
 have r12:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=v.a:=by unfold a55 at h13;omega
 have impossible:(0:ℤ)<=(-1308726):=by linear_combination 270439766*r0+r1+270439768*r2+164929288*r3+82464644*r4+82464644*r5+375950244*r6+187975122*r7+187975122*r8+9458*r9+187975122*r10+187975124*r11+180092127*r12+23477270*r13
 omega
private theorem aux50 (v:Vars):c50 v:=by
 classical
 by_contra bad
 simp only [c50,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.g:=by unfold a50 at h0;omega
 have r1:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.k+v.n:=by unfold a43 at h2;omega
 have r3:0<=v.p+(-1)*v.r:=by unfold a31 at h3;omega
 have r4:0<=1+(-1)*v.q+2*v.r:=by unfold a30 at h4;omega
 have r5:0<=v.g+(-1)*v.h+v.q:=by unfold a28 at h5;omega
 have r6:0<=(-1)*v.a+v.l+(-1)*v.m:=by unfold a17 at h6;omega
 have r7:0<=1+(-1)*v.b+(-1)*v.d+2*v.m:=by unfold a16 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.k+(-1)*v.l:=by unfold a13 at h8;omega
 have r9:0<=v.i:=by unfold a10 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a8 at h10;omega
 have r11:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a7 at h11;omega
 have r12:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a9 at h14;omega
 have r15:0<=(-1)+v.d+v.g+(-1)*v.n+v.p:=by unfold a44 at h15;omega
 have r16:0<=v.a:=by unfold a55 at h16;omega
 have impossible:(0:ℤ)<=(-106819206):=by linear_combination 82464642*r0+r1+375950248*r2+164929284*r3+82464642*r4+82464642*r5+375950248*r6+187975124*r7+375950248*r8+9458*r9+187975122*r10+11522918*r11+274079689*r12+93987562*r13+93987562*r14+105510480*r15+23477270*r16
 omega
private theorem aux52 (v:Vars):c52 v:=by
 classical
 by_contra bad
 simp only [c52,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.g:=by unfold a50 at h0;omega
 have r1:0<=(-999999997)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.g+(-9458)*v.i+(-270439768)*v.n+(-270439764)*v.p:=by unfold a49 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.k+v.n:=by unfold a43 at h2;omega
 have r3:0<=v.n+(-1)*v.o:=by unfold a23 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.e+2*v.o:=by unfold a22 at h4;omega
 have r5:0<=(-1)*v.a+v.l+(-1)*v.m:=by unfold a17 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.d+2*v.m:=by unfold a16 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.k+(-1)*v.l:=by unfold a13 at h7;omega
 have r8:0<=v.i:=by unfold a10 at h8;omega
 have r9:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.g:=by unfold a6 at h9;omega
 have r10:0<=1+v.e:=by unfold a3 at h10;omega
 have r11:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+v.d+v.g+(-1)*v.n+v.p:=by unfold a44 at h13;omega
 have r14:0<=v.a:=by unfold a55 at h14;omega
 have impossible:(0:ℤ)<=(-189283846):=by linear_combination 105510478*r0+r1+164929288*r2+375950244*r3+187975122*r4+164929288*r5+82464644*r6+164929288*r7+9458*r8+105510478*r9+23045836*r10+262556771*r11+82464644*r12+270439764*r13+23477270*r14
 omega
theorem p24 (v:Vars) (_:Base v):c24 v:=by
 unfold c24 a11 a12 a50
 omega
theorem p26 (v:Vars) (_:Base v):c26 v:=by
 unfold c26 a1 a2 a9 a11 a12 a22 a28 a30 a31 a36 a38 a39 a51
 omega
theorem p32 (v:Vars) (_:Base v):c32 v:=by
 unfold c32 a1 a2 a6 a10 a16 a22 a23 a36 a38 a39 a44 a49 a52 a53 a54
 omega
theorem p34 (v:Vars) (_:Base v):c34 v:=by
 unfold c34 a5 a6 a7 a9 a10 a15 a22 a36 a38 a39 a44 a49 a52 a53 a54 a55
 omega
theorem p36 (v:Vars) (_:Base v):c36 v:=by
 unfold c36 a1 a5 a55
 omega
theorem p44 (v:Vars) (_:Base v):c44 v:=by
 unfold c44 a2 a3 a6 a7 a8 a10 a22 a23 a31 a39 a49 a50 a51 a55
 omega
theorem p46 (v:Vars) (_:Base v):c46 v:=by
 unfold c46 a2 a4 a6 a10 a13 a16 a17 a22 a23 a31 a39 a43 a49 a50 a51 a52 a55
 omega
theorem p29 (v:Vars) (b:Base v):c29 v:=by
 have:=b.b23
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b14
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b28
 classical
 by_contra bad
 simp_all only [c29,c23,c18,c17,c16,c15,c14,c9,c8,c7,c5,c4,c3,c2,c1,c28,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p35 (v:Vars) (b:Base v):c35 v:=by
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b15
 have:=b.b14
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b30
 have:=b.b12
 have:=b.b0
 have:=p32 v b
 have:=b.b11
 have:=p34 v b
 classical
 by_contra bad
 simp_all only [c35,c23,c21,c20,c19,c15,c14,c9,c8,c7,c5,c4,c3,c1,c30,c12,c0,c32,c11,c34,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p39 (v:Vars) (b:Base v):c39 v:=by
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b15
 have:=b.b14
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b30
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b0
 have:=p26 v b
 have:=p24 v b
 have:=p36 v b
 have:=b.b38
 have:=p35 v b
 classical
 by_contra bad
 simp_all only [c39,c23,c21,c20,c19,c15,c14,c9,c8,c7,c5,c4,c3,c1,c30,c18,c17,c16,c0,c26,c24,c36,c38,c35,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p43 (v:Vars) (b:Base v):c43 v:=by
 have:=b.b9
 have:=b.b8
 have:=p24 v b
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b15
 have:=b.b14
 have:=b.b7
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b4
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b28
 have:=b.b0
 have:=p36 v b
 have:=b.b40
 have:=b.b42
 classical
 by_contra bad
 simp_all only [c43,c9,c8,c24,c23,c21,c20,c19,c15,c14,c7,c18,c17,c16,c4,c3,c2,c1,c28,c0,c36,c40,c42,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p45 (v:Vars) (b:Base v):c45 v:=by
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b14
 have:=b.b9
 have:=b.b8
 have:=b.b1
 have:=b.b0
 have:=p26 v b
 have:=p24 v b
 have:=b.b23
 have:=b.b15
 have:=b.b7
 have:=b.b4
 have:=b.b3
 have:=b.b2
 have:=b.b28
 have:=p36 v b
 have:=p44 v b
 have:=p43 v b
 classical
 by_contra bad
 simp_all only [c45,c21,c20,c19,c18,c17,c16,c14,c9,c8,c1,c0,c26,c24,c23,c15,c7,c4,c3,c2,c28,c36,c44,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p47 (v:Vars) (b:Base v):c47 v:=by
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b15
 have:=b.b14
 have:=b.b9
 have:=b.b8
 have:=b.b7
 have:=p29 v b
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=p45 v b
 have:=b.b30
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b0
 have:=p26 v b
 have:=p24 v b
 have:=b.b13
 have:=b.b12
 have:=b.b10
 have:=p36 v b
 have:=p46 v b
 have:=p39 v b
 have:=b.b22
 classical
 by_contra bad
 simp_all only [c47,c23,c21,c20,c19,c15,c14,c9,c8,c7,c29,c4,c3,c1,c45,c30,c18,c17,c16,c0,c26,c24,c13,c12,c10,c36,c46,c39,c22,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p49 (v:Vars) (b:Base v):c49 v:=by
 have:=b.b9
 have:=b.b8
 have:=p24 v b
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b4
 have:=b.b0
 have:=p36 v b
 have:=b.b48
 have:=p47 v b
 have:=b.b6
 classical
 by_contra bad
 simp_all only [c49,c9,c8,c24,c23,c21,c20,c19,c18,c17,c16,c7,c2,c1,c4,c0,c36,c48,c47,c6,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p51 (v:Vars) (b:Base v):c51 v:=by
 have:=b.b9
 have:=b.b8
 have:=p24 v b
 have:=b.b23
 have:=b.b22
 have:=b.b18
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=b.b12
 have:=b.b10
 have:=b.b7
 have:=p47 v b
 have:=b.b6
 have:=b.b1
 have:=b.b0
 have:=b.b4
 have:=p36 v b
 have:=b.b50
 classical
 by_contra bad
 simp_all only [c51,c9,c8,c24,c23,c22,c18,c17,c16,c13,c12,c10,c7,c47,c6,c1,c0,c4,c36,c50,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p53 (v:Vars) (b:Base v):c53 v:=by
 have:=b.b9
 have:=b.b8
 have:=p24 v b
 have:=b.b23
 have:=p49 v b
 have:=b.b22
 have:=b.b15
 have:=b.b14
 have:=b.b13
 have:=b.b12
 have:=b.b10
 have:=b.b7
 have:=p51 v b
 have:=b.b5
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b4
 have:=p36 v b
 have:=b.b52
 simp_all only [c53,c9,c8,c24,c23,c49,c22,c15,c14,c13,c12,c10,c7,c51,c5,c2,c1,c0,c4,c36,c52,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zp__10 zhk zhV zho zhe zes zfo zhap zhcr zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h2:(zhk>=(-1)))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=(-8)))
  (h4:(zp__7<=1))
  (h5:(((((-2)*zho)+((-2)*zhk)+(2*zhV)+((-2)*zp__10))>=0)\/((((-2)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+(2*zhV))>=0)))
  (h6:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+((-2)*zhk)+(2*zhV)+((-4)*zp__10))>=0)))
  (h7:(zes>=0))
  (h8:(zfo>=0))
  (h9:(zfo<=(1+(4*zho))))
  (h10:(((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))>=((2*zhA)+zp__7+zp__10+((-1)*((zp__7+zp__10)%2))))/\((¬(((zp__7+zp__10)%2)=1))\/((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))=((-1)+(2*zhA)+zp__7+zp__10)))))
  (h11:(((2*zhcr)>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*zhcr)=((-1)+zhk+zp__10)))))
  (h12:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h13:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk)+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk))))))
  (h14:((((2*zhcr)=((2*zhap)+(4*zp__10)+((-2)*zhpr)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/(((2*zhcr)=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/((((2*zho)+(2*zhgd)+((-2)*zp__10))=((2*zhap)+((-2)*zhpr)))/\(((2*zho)+(2*zhgd)+(2*zp__10))<=(2*zhcr))/\(((2*zho)+(2*zhgd)+((-2)*zp__10))<=((2*zhap)+((-2)*zhpr))))))
  : 0<=(999999996+(23477270*zhA)+(270439764*zho)+(105510478*zhV)+(525113542*zhpr)+((-532996539)*zp__10)+((-270439764)*zhk)+(270439764*zhgd)+(9458*zes)+(270439768*zhcr)):=by
  by_contra! bad
  let zd0:ℤ:=(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2)
  let zd1:ℤ:=((zp__7+zp__10)/2)
  let zd2:ℤ:=((zhk+zp__10)/2)
  let zd3:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd4:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd5:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd6:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zp__10,zhk,zhV,zho,zhe,zes,zfo,zhap,zd0,zd1,zhcr,zd2,zhgd,zd3,zd4,zd5,zd6⟩
  apply p53 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
    clear * - h8
    omega
  · unfold c9 a12
    dsimp only [v]
    clear * - h9
    omega
  · unfold c10 a13
    dsimp only [v]
    clear * -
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
    clear * - h10
    omega
  · unfold c14 a22
    dsimp only [v]
    clear * -
    omega
  · unfold c15 a23
    dsimp only [v]
    clear * - h11
    omega
  · unfold c16 a28
    dsimp only [v]
    clear * -
    omega
  · unfold c17 a30
    dsimp only [v]
    clear * -
    omega
  · unfold c18 a31
    dsimp only [v]
    clear * - h12
    omega
  · unfold c19 a36
    dsimp only [v]
    clear * -
    omega
  · unfold c20 a38
    dsimp only [v]
    clear * -
    omega
  · unfold c21 a39
    dsimp only [v]
    clear * - h13
    omega
  · unfold c22 a43 a44
    dsimp only [v]
    clear * - h14
    omega
  · unfold c23 a49
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux28 v
  ·exact aux30 v
  ·exact aux38 v
  ·exact aux40 v
  ·exact aux42 v
  ·exact aux48 v
  ·exact aux50 v
  ·exact aux52 v
end SquareAPCompactx2both1
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2both2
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
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a2:=0<=3+2*v.c+(-1)*v.d
abbrev a3:=0<=1+v.e
abbrev a4:=0<=7+2*v.a+v.b+4*v.f
abbrev a5:=0<=1+v.a+(-1)*v.g
abbrev a6:=0<=4+2*v.f+v.g
abbrev a7:=0<=2*v.a+v.b+2*v.d+v.g
abbrev a8:=0<=(-1)*v.g
abbrev a9:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g
abbrev a10:=0<=v.d
abbrev a11:=0<=(-2)*v.a+(-1)*v.b
abbrev a12:=0<=(-2)+2*v.a+v.b
abbrev a13:=0<=(-3)+(-1)*v.f
abbrev a14:=0<=1+v.f
abbrev a15:=0<=v.h
abbrev a16:=0<=1+(-1)*v.b
abbrev a17:=0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i
abbrev a18:=0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h
abbrev a19:=0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h
abbrev a20:=0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i
abbrev a21:=0<=(-2)*v.e+v.f+v.h
abbrev a22:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h
abbrev a23:=0<=2*v.e+(-1)*v.f+(-1)*v.h
abbrev a24:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e
abbrev a25:=0<=1+(-1)*v.j
abbrev a26:=0<=v.j+(-1)*v.k
abbrev a27:=0<=v.c+(-1)*v.d+(-1)*v.e
abbrev a29:=0<=v.l
abbrev a30:=0<=(-1)+v.k+(-1)*v.l
abbrev a31:=0<=v.m
abbrev a32:=0<=1+4*v.i+(-1)*v.m
abbrev a33:=0<=v.n
abbrev a35:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.k+v.o
abbrev a40:=0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q
abbrev a41:=0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q
abbrev a42:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.m+(-1)*v.n+2*v.o
abbrev a45:=0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q
abbrev a46:=0<=(-1)*v.h+v.o+(-1)*v.q
abbrev a47:=0<=(-1)*v.e+(-1)*v.k+v.o
abbrev a49:=0<=v.e+(-1)*v.h+v.k+(-1)*v.q
abbrev a50:=0<=v.e+v.k+(-1)*v.o
abbrev a52:=0<=(-1)*v.c+v.d+v.r+(-1)*v.s
abbrev a55:=0<=1+(-1)*v.b+(-1)*v.d+2*v.t
abbrev a56:=0<=(-1)*v.a+v.s+(-1)*v.t
abbrev a61:=0<=1+(-1)*v.d+(-1)*v.e+2*v.v
abbrev a62:=0<=v.u+(-1)*v.v
abbrev a63:=0<=(-1)*v.d+(-1)*v.e+2*v.v
abbrev a65:=0<=(-1)+v.d+v.e+(-2)*v.u
abbrev a66:=0<=v.h+(-1)*v.i+(-1)*v.x
abbrev a67:=0<=(-1)*v.h+v.i+v.x
abbrev a69:=0<=1+(-1)*v.x+2*v.y
abbrev a70:=0<=v.w+(-1)*v.y
abbrev a71:=0<=(-1)*v.x+2*v.y
abbrev a72:=0<=1+2*v.w+(-1)*v.x
abbrev a73:=0<=(-1)+(-2)*v.w+v.x
abbrev a74:=0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z
abbrev a75:=0<=v.e+(-1)*v.f+v.i+v.z
abbrev a76:=0<=v.d+v.z+(-2)*v.A
abbrev a77:=0<=1+(-1)*v.d+(-1)*v.z+2*v.A
abbrev a78:=0<=v.c+(-1)*v.e+v.w+(-1)*v.A
abbrev a79:=0<=(-1)*v.d+(-1)*v.z+2*v.A
abbrev a81:=0<=(-1)+(-2)*v.c+v.d+2*v.e+(-2)*v.w+v.z
abbrev a82:=0<=v.c+(-2)*v.d+(-1)*v.r+v.u
abbrev a83:=0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w
abbrev a86:=0<=v.d+v.i+(-1)*v.u+v.w
abbrev a88:=0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w
abbrev a89:=0<=v.i
abbrev a90:=0<=v.a
abbrev a91:=0<=(-2)+(-1)*v.d+(-1)*v.e+v.x+(-1)*v.y+(-1)*v.z+v.A
abbrev a92:=0<=(-2)+(-1)*v.A
abbrev a93:=0<=(-3)+v.u
abbrev a94:=0<=3+(-1)*v.h+v.o+(-1)*v.q
abbrev a95:=0<=(-1)+(-1)*v.h+v.x+(-1)*v.y
abbrev a96:=0<=2*v.a+v.b+v.c+v.d+v.g
abbrev a97:=0<=6+4*v.a+2*v.b+2*v.e+2*v.f+(-2)*v.h+2*v.i+v.k+(-1)*v.m+(-2)*v.o+2*v.q
abbrev a98:=0<=2+(-1)*v.h+v.o+(-1)*v.q
abbrev a99:=0<=2*v.a+v.b+v.f+v.k+(-1)*v.o+v.q
abbrev a100:=0<=(-1)+v.m
abbrev a101:=0<=2+2*v.c+(-1)*v.d
abbrev a102:=0<=(-2)+(-2)*v.c+v.f
abbrev a103:=0<=(-2)+(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.k+v.o
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/False
abbrev c6:=a7 v\/False
abbrev c7:=a8 v\/a9 v\/False
abbrev c8:=a10 v\/a11 v\/a12 v\/a13 v\/a14 v\/False
abbrev c9:=a15 v\/False
abbrev c10:=a16 v\/False
abbrev c11:=a17 v\/a18 v\/False
abbrev c12:=a19 v\/a20 v\/False
abbrev c13:=a21 v\/a22 v\/False
abbrev c14:=a23 v\/a24 v\/False
abbrev c15:=a25 v\/False
abbrev c16:=a26 v\/a27 v\/False
abbrev c17:=a29 v\/False
abbrev c18:=a30 v\/False
abbrev c19:=a31 v\/False
abbrev c20:=a32 v\/False
abbrev c21:=a33 v\/False
abbrev c25:=a40 v\/a41 v\/False
abbrev c26:=a42 v\/a45 v\/False
abbrev c27:=a46 v\/a47 v\/False
abbrev c28:=a49 v\/a50 v\/False
abbrev c29:=a52 v\/False
abbrev c30:=a55 v\/False
abbrev c31:=a56 v\/False
abbrev c33:=a61 v\/False
abbrev c34:=a62 v\/False
abbrev c35:=¬a61 v\/a63 v\/a65 v\/False
abbrev c36:=a66 v\/False
abbrev c37:=a67 v\/False
abbrev c38:=a69 v\/False
abbrev c39:=a70 v\/False
abbrev c40:=¬a69 v\/a71 v\/a72 v\/False
abbrev c41:=¬a69 v\/a71 v\/a73 v\/False
abbrev c42:=a74 v\/False
abbrev c43:=a75 v\/False
abbrev c44:=a76 v\/False
abbrev c45:=a77 v\/False
abbrev c46:=a78 v\/False
abbrev c47:=¬a77 v\/a79 v\/a81 v\/False
abbrev c49:=a82 v\/a83 v\/False
abbrev c53:=a88 v\/False
abbrev c56:=¬a89 v\/¬a88 v\/¬a78 v\/¬a77 v\/¬a75 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a20 v\/¬a16 v\/¬a10 v\/¬a3 v\/¬a2 v\/¬a1 v\/a19 v\/False
abbrev c71:=¬a89 v\/¬a88 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a19 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a7 v\/¬a5 v\/¬a2 v\/a10 v\/False
abbrev c76:=¬a90 v\/¬a89 v\/¬a88 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a24 v\/¬a19 v\/¬a14 v\/¬a2 v\/¬a1 v\/a23 v\/a73 v\/False
abbrev c82:=¬a92 v\/¬a90 v\/¬a88 v\/¬a82 v\/¬a77 v\/¬a75 v\/¬a72 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a2 v\/¬a1 v\/a13 v\/False
abbrev c87:=¬a89 v\/¬a88 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a22 v\/¬a19 v\/¬a16 v\/¬a15 v\/¬a13 v\/¬a4 v\/¬a2 v\/False
abbrev c90:=¬a89 v\/¬a88 v\/¬a83 v\/¬a71 v\/¬a70 v\/¬a67 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a15 v\/a11 v\/a13 v\/False
abbrev c93:=¬a88 v\/¬a83 v\/¬a72 v\/¬a67 v\/¬a29 v\/¬a21 v\/¬a18 v\/¬a16 v\/¬a2 v\/a11 v\/a14 v\/a71 v\/a95 v\/False
abbrev c98:=¬a88 v\/¬a82 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a21 v\/¬a18 v\/¬a16 v\/¬a10 v\/¬a2 v\/a11 v\/a14 v\/a83 v\/False
abbrev c100:=¬a88 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a27 v\/¬a23 v\/¬a18 v\/¬a16 v\/¬a15 v\/¬a1 v\/a13 v\/a83 v\/False
abbrev c105:=¬a89 v\/¬a88 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a22 v\/¬a19 v\/¬a16 v\/¬a15 v\/¬a1 v\/a13 v\/a86 v\/False
abbrev c107:=¬a96 v\/¬a90 v\/¬a88 v\/¬a86 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a18 v\/¬a15 v\/¬a9 v\/a10 v\/a13 v\/False
abbrev c109:=¬a93 v\/¬a90 v\/¬a89 v\/¬a88 v\/¬a82 v\/¬a72 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a2 v\/¬a1 v\/False
abbrev c113:=¬a89 v\/¬a88 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a17 v\/¬a16 v\/¬a3 v\/¬a2 v\/a11 v\/a14 v\/a83 v\/False
abbrev c116:=¬a89 v\/¬a88 v\/¬a83 v\/¬a72 v\/¬a70 v\/¬a67 v\/¬a29 v\/¬a16 v\/¬a4 v\/¬a2 v\/a14 v\/a23 v\/a95 v\/False
abbrev c118:=¬a89 v\/¬a88 v\/¬a83 v\/¬a72 v\/¬a70 v\/¬a67 v\/¬a29 v\/¬a21 v\/¬a16 v\/¬a13 v\/¬a4 v\/¬a2 v\/a95 v\/False
abbrev c120:=¬a88 v\/¬a82 v\/¬a78 v\/¬a77 v\/¬a75 v\/¬a62 v\/¬a61 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a50 v\/¬a41 v\/¬a33 v\/¬a32 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a14 v\/¬a10 v\/¬a1 v\/a40 v\/False
abbrev c122:=¬a89 v\/¬a88 v\/¬a78 v\/¬a77 v\/¬a75 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a27 v\/¬a18 v\/¬a16 v\/¬a15 v\/¬a10 v\/¬a3 v\/¬a1 v\/False
abbrev c124:=¬a94 v\/¬a89 v\/¬a50 v\/¬a40 v\/¬a32 v\/¬a30 v\/¬a29 v\/¬a21 v\/¬a18 v\/¬a2 v\/¬a1 v\/a97 v\/False
abbrev c125:=¬a97 v\/¬a90 v\/¬a88 v\/¬a82 v\/¬a74 v\/¬a72 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a47 v\/¬a45 v\/¬a29 v\/¬a23 v\/¬a19 v\/¬a1 v\/a79 v\/a92 v\/a93 v\/a98 v\/False
abbrev c128:=¬a99 v\/¬a90 v\/¬a89 v\/¬a88 v\/¬a82 v\/¬a72 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a47 v\/¬a45 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a19 v\/a12 v\/a83 v\/a100 v\/False
abbrev c131:=¬a100 v\/¬a98 v\/¬a90 v\/¬a88 v\/¬a82 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a50 v\/¬a40 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a21 v\/¬a19 v\/¬a14 v\/¬a8 v\/¬a7 v\/a83 v\/False
abbrev c133:=¬a90 v\/¬a89 v\/¬a88 v\/¬a83 v\/¬a72 v\/¬a67 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a15 v\/¬a14 v\/False
abbrev c135:=¬a90 v\/¬a89 v\/¬a88 v\/¬a82 v\/¬a72 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a50 v\/¬a42 v\/¬a33 v\/¬a32 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a21 v\/¬a19 v\/¬a14 v\/¬a1 v\/False
abbrev c140:=¬a88 v\/¬a82 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a49 v\/¬a46 v\/¬a40 v\/¬a31 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a10 v\/¬a1 v\/a13 v\/a83 v\/False
abbrev c142:=¬a88 v\/¬a82 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a49 v\/¬a41 v\/¬a33 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a10 v\/¬a1 v\/a13 v\/a83 v\/False
abbrev c146:=¬a88 v\/¬a82 v\/¬a62 v\/¬a61 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a18 v\/¬a16 v\/¬a2 v\/a10 v\/a11 v\/a23 v\/a83 v\/False
abbrev c152:=¬a89 v\/¬a88 v\/¬a82 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a20 v\/¬a16 v\/¬a14 v\/¬a2 v\/¬a1 v\/a18 v\/False
abbrev c154:=¬a89 v\/¬a88 v\/¬a82 v\/¬a74 v\/¬a72 v\/¬a67 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a23 v\/¬a19 v\/¬a16 v\/¬a2 v\/a11 v\/a79 v\/a83 v\/a92 v\/False
abbrev c156:=¬a88 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a23 v\/¬a16 v\/¬a15 v\/¬a14 v\/¬a2 v\/a10 v\/a11 v\/a83 v\/False
abbrev c164:=¬a89 v\/¬a88 v\/¬a82 v\/¬a76 v\/¬a74 v\/¬a67 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a16 v\/¬a10 v\/¬a2 v\/a11 v\/a73 v\/a92 v\/False
abbrev c169:=¬a90 v\/¬a89 v\/¬a88 v\/¬a82 v\/¬a67 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a21 v\/¬a19 v\/¬a14 v\/¬a2 v\/¬a1 v\/a73 v\/False
abbrev c172:=¬a92 v\/¬a90 v\/¬a88 v\/¬a77 v\/¬a75 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a22 v\/¬a21 v\/¬a19 v\/¬a14 v\/¬a2 v\/¬a1 v\/False
abbrev c178:=¬a90 v\/¬a89 v\/¬a88 v\/¬a83 v\/¬a72 v\/¬a67 v\/¬a29 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a14 v\/¬a10 v\/¬a1 v\/False
abbrev c182:=¬a102 v\/¬a90 v\/¬a89 v\/¬a88 v\/¬a77 v\/¬a74 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a50 v\/¬a35 v\/¬a29 v\/¬a19 v\/¬a2 v\/¬a1 v\/a71 v\/a91 v\/False
abbrev c187:=¬a90 v\/¬a89 v\/¬a88 v\/¬a70 v\/¬a69 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a50 v\/¬a46 v\/¬a40 v\/¬a31 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a10 v\/¬a8 v\/¬a7 v\/False
abbrev c198:=¬a90 v\/¬a88 v\/¬a62 v\/¬a61 v\/¬a49 v\/¬a47 v\/¬a40 v\/¬a31 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a10 v\/¬a8 v\/¬a7 v\/a83 v\/False
abbrev c200:=¬a90 v\/¬a89 v\/¬a88 v\/¬a70 v\/¬a69 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a49 v\/¬a41 v\/¬a33 v\/¬a29 v\/¬a26 v\/¬a25 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a15 v\/¬a8 v\/¬a7 v\/False
abbrev c204:=¬a92 v\/¬a90 v\/¬a88 v\/¬a77 v\/¬a75 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a47 v\/¬a29 v\/¬a22 v\/¬a18 v\/¬a10 v\/¬a1 v\/a102 v\/a103 v\/False
abbrev c209:=¬a103 v\/¬a101 v\/¬a90 v\/¬a89 v\/¬a88 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a50 v\/¬a29 v\/¬a22 v\/¬a18 v\/¬a1 v\/a83 v\/False
abbrev c219:=¬a90 v\/¬a89 v\/¬a88 v\/¬a79 v\/¬a74 v\/¬a70 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a2 v\/¬a1 v\/a81 v\/a91 v\/False
abbrev c222:=¬a90 v\/¬a89 v\/¬a88 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a23 v\/¬a22 v\/¬a20 v\/¬a19 v\/¬a14 v\/¬a1 v\/False
abbrev c223:=¬a89 v\/¬a88 v\/¬a83 v\/¬a72 v\/¬a67 v\/¬a29 v\/¬a23 v\/¬a17 v\/¬a16 v\/¬a15 v\/¬a7 v\/¬a5 v\/a13 v\/a18 v\/False
abbrev c225:=¬a89 v\/¬a88 v\/¬a78 v\/¬a77 v\/¬a75 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a20 v\/¬a16 v\/¬a15 v\/¬a7 v\/¬a5 v\/¬a2 v\/a10 v\/a19 v\/False
abbrev c54:=¬a32 v\/¬a31 v\/a89 v\/False
abbrev c58:=¬a21 v\/¬a18 v\/¬a13 v\/¬a3 v\/¬a2 v\/False
abbrev c59:=a21 v\/a23 v\/False
abbrev c60:=¬a16 v\/¬a1 v\/a90 v\/False
abbrev c62:=¬a24 v\/¬a21 v\/a22 v\/False
abbrev c63:=¬a70 v\/¬a69 v\/a72 v\/False
abbrev c64:=¬a73 v\/¬a71 v\/¬a70 v\/False
abbrev c65:=¬a81 v\/¬a74 v\/¬a67 v\/¬a19 v\/a73 v\/False
abbrev c67:=¬a90 v\/¬a89 v\/¬a88 v\/¬a74 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a24 v\/¬a19 v\/¬a2 v\/¬a1 v\/a71 v\/a79 v\/a91 v\/a92 v\/False
abbrev c69:=¬a91 v\/¬a75 v\/¬a69 v\/¬a66 v\/¬a18 v\/¬a10 v\/¬a2 v\/a79 v\/False
abbrev c73:=¬a18 v\/¬a15 v\/¬a2 v\/a14 v\/a23 v\/False
abbrev c74:=¬a81 v\/¬a79 v\/¬a78 v\/False
abbrev c75:=¬a75 v\/¬a73 v\/¬a66 v\/¬a18 v\/a81 v\/False
abbrev c80:=¬a82 v\/¬a74 v\/¬a63 v\/¬a62 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a47 v\/¬a45 v\/¬a32 v\/¬a30 v\/¬a29 v\/¬a23 v\/¬a1 v\/a79 v\/a92 v\/a93 v\/a94 v\/False
abbrev c84:=¬a13 v\/¬a8 v\/¬a6 v\/False
abbrev c85:=¬a10 v\/¬a9 v\/¬a1 v\/a8 v\/False
abbrev c89:=¬a11 v\/¬a4 v\/a14 v\/False
abbrev c92:=¬a21 v\/¬a15 v\/¬a2 v\/a14 v\/a19 v\/False
abbrev c95:=¬a95 v\/¬a89 v\/¬a69 v\/¬a66 v\/¬a15 v\/False
abbrev c97:=¬a21 v\/¬a18 v\/¬a2 v\/a10 v\/a14 v\/a27 v\/False
abbrev c102:=¬a22 v\/¬a18 v\/¬a8 v\/¬a7 v\/¬a2 v\/a14 v\/False
abbrev c103:=¬a12 v\/¬a7 v\/¬a2 v\/a8 v\/a96 v\/False
abbrev c127:=¬a50 v\/¬a40 v\/¬a31 v\/¬a30 v\/¬a29 v\/¬a21 v\/¬a18 v\/¬a2 v\/¬a1 v\/a99 v\/False
abbrev c138:=¬a49 v\/¬a47 v\/a46 v\/False
abbrev c144:=¬a82 v\/¬a65 v\/¬a56 v\/¬a55 v\/¬a52 v\/a24 v\/False
abbrev c145:=¬a12 v\/¬a11 v\/False
abbrev c148:=¬a89 v\/¬a88 v\/¬a82 v\/¬a72 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a56 v\/¬a55 v\/¬a52 v\/¬a29 v\/¬a16 v\/¬a10 v\/¬a2 v\/a11 v\/a23 v\/a83 v\/False
abbrev c150:=¬a19 v\/¬a17 v\/a20 v\/False
abbrev c151:=a18 v\/a19 v\/False
abbrev c161:=¬a50 v\/¬a46 v\/a49 v\/False
abbrev c180:=¬a22 v\/¬a18 v\/¬a1 v\/a101 v\/a102 v\/False
abbrev c186:=¬a47 v\/¬a23 v\/¬a22 v\/a35 v\/False
abbrev c189:=a47 v\/a50 v\/False
abbrev c202:=¬a102 v\/¬a47 v\/¬a19 v\/¬a11 v\/¬a2 v\/a21 v\/a103 v\/False
abbrev c206:=¬a23 v\/¬a22 v\/a24 v\/False
abbrev c207:=¬a92 v\/¬a90 v\/¬a89 v\/¬a88 v\/¬a77 v\/¬a74 v\/¬a70 v\/¬a69 v\/¬a67 v\/¬a62 v\/¬a61 v\/¬a29 v\/¬a22 v\/¬a19 v\/¬a2 v\/a11 v\/a91 v\/False
abbrev c217:=¬a91 v\/¬a76 v\/¬a75 v\/¬a71 v\/¬a66 v\/¬a18 v\/¬a10 v\/¬a2 v\/False
abbrev c68:=¬a24 v\/¬a19 v\/a79 v\/a91 v\/a92 v\/False
abbrev c70:=¬a24 v\/¬a19 v\/¬a18 v\/¬a10 v\/a79 v\/a92 v\/False
abbrev c72:=¬a19 v\/¬a14 v\/a10 v\/False
abbrev c79:=¬a19 v\/¬a18 v\/a23 v\/False
abbrev c81:=¬a82 v\/¬a63 v\/¬a47 v\/¬a45 v\/¬a23 v\/a79 v\/a92 v\/a93 v\/a94 v\/False
abbrev c86:=¬a10 v\/a8 v\/False
abbrev c91:=¬a83 v\/¬a71 v\/¬a21 v\/¬a19 v\/a11 v\/a13 v\/False
abbrev c94:=¬a83 v\/¬a21 v\/¬a18 v\/a14 v\/a95 v\/False
abbrev c99:=¬a21 v\/¬a18 v\/¬a10 v\/a11 v\/a14 v\/a83 v\/False
abbrev c101:=¬a21 v\/¬a18 v\/a14 v\/False
abbrev c108:=¬a19 v\/¬a18 v\/a10 v\/False
abbrev c114:=¬a17 v\/a14 v\/a83 v\/False
abbrev c119:=¬a21 v\/a14 v\/False
abbrev c121:=¬a82 v\/¬a50 v\/¬a26 v\/¬a21 v\/¬a19 v\/¬a10 v\/a40 v\/False
abbrev c123:=¬a27 v\/¬a18 v\/¬a10 v\/False
abbrev c126:=¬a82 v\/¬a63 v\/¬a50 v\/¬a47 v\/¬a45 v\/¬a21 v\/¬a19 v\/¬a18 v\/a79 v\/a98 v\/False
abbrev c130:=¬a18 v\/¬a8 v\/a14 v\/False
abbrev c134:=¬a83 v\/¬a21 v\/¬a19 v\/¬a14 v\/False
abbrev c139:=¬a49 v\/a46 v\/False
abbrev c141:=¬a49 v\/¬a40 v\/¬a26 v\/¬a21 v\/¬a19 v\/¬a10 v\/a83 v\/False
abbrev c143:=¬a49 v\/¬a26 v\/¬a21 v\/¬a19 v\/¬a10 v\/a83 v\/False
abbrev c147:=¬a18 v\/a10 v\/a11 v\/a23 v\/a83 v\/False
abbrev c153:=¬a82 v\/¬a14 v\/a18 v\/False
abbrev c157:=¬a14 v\/a10 v\/a11 v\/a83 v\/False
abbrev c163:=¬a92 v\/¬a21 v\/¬a19 v\/a11 v\/a83 v\/False
abbrev c165:=¬a21 v\/¬a19 v\/a11 v\/a83 v\/False
abbrev c171:=¬a19 v\/¬a18 v\/a22 v\/False
abbrev c173:=¬a92 v\/¬a22 v\/¬a21 v\/¬a19 v\/¬a14 v\/False
abbrev c179:=¬a83 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a14 v\/¬a10 v\/False
abbrev c181:=¬a22 v\/¬a18 v\/a101 v\/a102 v\/False
abbrev c183:=¬a102 v\/¬a50 v\/¬a35 v\/¬a19 v\/a71 v\/a91 v\/False
abbrev c185:=¬a91 v\/¬a18 v\/¬a10 v\/a79 v\/False
abbrev c188:=¬a50 v\/¬a46 v\/¬a40 v\/¬a26 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a10 v\/False
abbrev c197:=¬a26 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a14 v\/¬a10 v\/a47 v\/False
abbrev c199:=¬a49 v\/¬a47 v\/¬a40 v\/¬a26 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a10 v\/a83 v\/False
abbrev c201:=¬a49 v\/¬a47 v\/¬a26 v\/¬a23 v\/¬a22 v\/¬a19 v\/¬a10 v\/a83 v\/False
abbrev c203:=¬a102 v\/¬a47 v\/¬a19 v\/¬a11 v\/a21 v\/a103 v\/False
abbrev c205:=¬a92 v\/¬a19 v\/¬a18 v\/¬a11 v\/a21 v\/a103 v\/False
abbrev c210:=¬a19 v\/¬a18 v\/a21 v\/a79 v\/False
abbrev c216:=¬a19 v\/¬a18 v\/a21 v\/False
abbrev c218:=¬a91 v\/¬a71 v\/¬a18 v\/¬a10 v\/False
abbrev c220:=¬a19 v\/¬a18 v\/False
abbrev c221:=¬a21 v\/¬a19 v\/False
abbrev c224:=¬a19 v\/False
private abbrev c226 (v:Vars):Prop:=False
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
 b16:c16 v
 b17:c17 v
 b18:c18 v
 b19:c19 v
 b20:c20 v
 b21:c21 v
 b25:c25 v
 b26:c26 v
 b27:c27 v
 b28:c28 v
 b29:c29 v
 b30:c30 v
 b31:c31 v
 b33:c33 v
 b34:c34 v
 b35:c35 v
 b36:c36 v
 b37:c37 v
 b38:c38 v
 b39:c39 v
 b40:c40 v
 b41:c41 v
 b42:c42 v
 b43:c43 v
 b44:c44 v
 b45:c45 v
 b46:c46 v
 b47:c47 v
 b49:c49 v
 b53:c53 v
 b56:c56 v
 b71:c71 v
 b76:c76 v
 b82:c82 v
 b87:c87 v
 b90:c90 v
 b93:c93 v
 b98:c98 v
 b100:c100 v
 b105:c105 v
 b107:c107 v
 b109:c109 v
 b113:c113 v
 b116:c116 v
 b118:c118 v
 b120:c120 v
 b122:c122 v
 b124:c124 v
 b125:c125 v
 b128:c128 v
 b131:c131 v
 b133:c133 v
 b135:c135 v
 b140:c140 v
 b142:c142 v
 b146:c146 v
 b152:c152 v
 b154:c154 v
 b156:c156 v
 b164:c164 v
 b169:c169 v
 b172:c172 v
 b178:c178 v
 b182:c182 v
 b187:c187 v
 b198:c198 v
 b200:c200 v
 b204:c204 v
 b209:c209 v
 b219:c219 v
 b222:c222 v
 b223:c223 v
 b225:c225 v
private theorem aux56 (v:Vars):c56 v:=by
 classical
 by_contra bad
 simp only [c56,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.w+(-1)*v.A:=by unfold a78 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=v.l:=by unfold a29 at h7;omega
 have r8:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a20 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=v.d:=by unfold a10 at h10;omega
 have r11:0<=1+v.e:=by unfold a3 at h11;omega
 have r12:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a19 at h14;omega
 have impossible:(0:ℤ)<=(-123481256):=by linear_combination 375950242*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439768*r5+135219884*r6+9458*r7+240730360*r8+11738635*r9+105510476*r10+240730362*r11+127336889*r12+11738635*r13+240730360*r14
 omega
private theorem aux71 (v:Vars):c71 v:=by
 classical
 by_contra bad
 simp only [c71,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h3;omega
 have r4:0<=v.u+(-1)*v.v:=by unfold a62 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a16 at h8;omega
 have r9:0<=v.h:=by unfold a15 at h9;omega
 have r10:0<=1+v.f:=by unfold a14 at h10;omega
 have r11:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h11;omega
 have r12:0<=1+v.a+(-1)*v.g:=by unfold a5 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+(-1)*v.d:=by unfold a10 at h14;omega
 have impossible:(0:ℤ)<=(-89128239):=by linear_combination 405659646*r0+3*r1+405659646*r2+405659646*r3+811319304*r4+405659652*r5+28374*r6+405659640*r7+23477270*r8+6*r9+722191074*r10+23477270*r11+23477270*r12+382010673*r13+452614192*r14
 omega
private theorem aux76 (v:Vars):c76 v:=by
 classical
 by_contra bad
 simp only [c76,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h3;omega
 have r4:0<=v.u+(-1)*v.v:=by unfold a62 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+v.e:=by unfold a24 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h8;omega
 have r9:0<=1+v.f:=by unfold a14 at h9;omega
 have r10:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+(-2)*v.e+v.f+v.h:=by unfold a23 at h12;omega
 have r13:0<=2*v.w+(-1)*v.x:=by unfold a73 at h13;omega
 have impossible:(0:ℤ)<=(-29709415):=by linear_combination 23477270*r0+135219882*r1+r2+135219882*r3+270439768*r4+135219884*r5+9458*r6+67609942*r7+67609942*r8+105510480*r9+194946829*r10+67609942*r11+67609940*r12+135219882*r13
 omega
private theorem aux82 (v:Vars):c82 v:=by
 classical
 by_contra bad
 simp only [c82,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-2)+(-1)*v.A:=by unfold a92 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h5;omega
 have r6:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h7;omega
 have r8:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h8;omega
 have r9:0<=v.u+(-1)*v.v:=by unfold a62 at h9;omega
 have r10:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h10;omega
 have r11:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h11;omega
 have r12:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h12;omega
 have r13:0<=v.l:=by unfold a29 at h13;omega
 have r14:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h15;omega
 have r16:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h16;omega
 have r17:0<=2*v.a+v.b:=by unfold a1 at h17;omega
 have r18:0<=2+v.f:=by unfold a13 at h18;omega
 have impossible:(0:ℤ)<=(-59418819):=by linear_combination 270439764*r0+23477270*r1+r2+2*r3+135219882*r4+135219882*r5+135219882*r6+135219882*r7+135219883*r8+270439766*r9+2*r10+r11+2*r12+9458*r13+135219881*r14+r15+262556770*r16+r17+105510480*r18
 omega
private theorem aux87 (v:Vars):c87 v:=by
 classical
 by_contra bad
 simp only [c87,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h3;omega
 have r4:0<=v.u+(-1)*v.v:=by unfold a62 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=v.h:=by unfold a15 at h10;omega
 have r11:0<=(-3)+(-1)*v.f:=by unfold a13 at h11;omega
 have r12:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have impossible:(0:ℤ)<=(-862889):=by linear_combination 135219882*r0+r1+135219882*r2+135219882*r3+270439768*r4+135219884*r5+9458*r6+67609942*r7+67609938*r8+11738635*r9+2*r10+211883834*r11+79348577*r12+194946833*r13
 omega
private theorem aux90 (v:Vars):c90 v:=by
 classical
 by_contra bad
 simp only [c90,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h2;omega
 have r3:0<=(-1)*v.x+2*v.y:=by unfold a71 at h3;omega
 have r4:0<=v.w+(-1)*v.y:=by unfold a70 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=v.h:=by unfold a15 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b:=by unfold a11 at h11;omega
 have r12:0<=2+v.f:=by unfold a13 at h12;omega
 have impossible:(0:ℤ)<=(-118837642):=by linear_combination 540879532*r0+2*r1+540879536*r2+540879532*r3+1081759064*r4+540879532*r5+18916*r6+7882993*r7+525113542*r8+23477270*r9+7882997*r10+23477270*r11+728251505*r12
 omega
private theorem aux93 (v:Vars):c93 v:=by
 classical
 by_contra bad
 simp only [c93,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h1;omega
 have r2:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h3;omega
 have r4:0<=v.l:=by unfold a29 at h4;omega
 have r5:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h5;omega
 have r6:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a16 at h7;omega
 have r8:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h8;omega
 have r9:0<=(-1)+2*v.a+v.b:=by unfold a11 at h9;omega
 have r10:0<=(-2)+(-1)*v.f:=by unfold a14 at h10;omega
 have r11:0<=(-1)+v.x+(-2)*v.y:=by unfold a71 at h11;omega
 have r12:0<=v.h+(-1)*v.x+v.y:=by unfold a95 at h12;omega
 have impossible:(0:ℤ)<=(-59418821):=by linear_combination r0+270439768*r1+270439766*r2+540879532*r3+9458*r4+270439764*r5+270439764*r6+11738635*r7+532996535*r8+11738635*r9+435369050*r10+270439766*r11+540879532*r12
 omega
private theorem aux98 (v:Vars):c98 v:=by
 classical
 by_contra bad
 simp only [c98,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h1;omega
 have r2:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h2;omega
 have r3:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h3;omega
 have r4:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h4;omega
 have r5:0<=v.l:=by unfold a29 at h5;omega
 have r6:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h6;omega
 have r7:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a16 at h8;omega
 have r9:0<=v.d:=by unfold a10 at h9;omega
 have r10:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b:=by unfold a11 at h11;omega
 have r12:0<=(-2)+(-1)*v.f:=by unfold a14 at h12;omega
 have r13:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h13;omega
 have impossible:(0:ℤ)<=(-329858585):=by linear_combination r0+540879532*r1+540879532*r2+270439766*r3+540879532*r4+9458*r5+270439764*r6+270439764*r7+11738635*r8+270439766*r9+532996535*r10+282178401*r11+435369050*r12+270439764*r13
 omega
private theorem aux100 (v:Vars):c100 v:=by
 classical
 by_contra bad
 simp only [c100,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.u+(-1)*v.v:=by unfold a62 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h2;omega
 have r3:0<=v.l:=by unfold a29 at h3;omega
 have r4:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a27 at h4;omega
 have r5:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h5;omega
 have r6:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a16 at h7;omega
 have r8:0<=v.h:=by unfold a15 at h8;omega
 have r9:0<=2*v.a+v.b:=by unfold a1 at h9;omega
 have r10:0<=2+v.f:=by unfold a13 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h11;omega
 have impossible:(0:ℤ)<=(-95360368):=by linear_combination 2*r0+1081759064*r1+540879532*r2+18916*r3+1081759064*r4+532996539*r5+15765990*r6+23477270*r7+548762529*r8+23477270*r9+728251505*r10+540879528*r11
 omega
private theorem aux105 (v:Vars):c105 v:=by
 classical
 by_contra bad
 simp only [c105,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h3;omega
 have r4:0<=v.u+(-1)*v.v:=by unfold a62 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=v.h:=by unfold a15 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=2+v.f:=by unfold a13 at h12;omega
 have r13:0<=(-1)+(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a86 at h13;omega
 have impossible:(0:ℤ)<=(-103625599):=by linear_combination 795553312*r0+3*r1+795553312*r2+795553312*r3+31531972*r4+15765986*r5+28374*r6+7882993*r7+787670313*r8+35215905*r9+6*r10+43098898*r11+1096318754*r12+779787332*r13
 omega
private theorem aux107 (v:Vars):c107 v:=by
 classical
 by_contra bad
 simp only [c107,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=2*v.a+v.b+v.c+v.d+v.g:=by unfold a96 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.d+v.i+(-1)*v.u+v.w:=by unfold a86 at h3;omega
 have r4:0<=v.u+(-1)*v.v:=by unfold a62 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h7;omega
 have r8:0<=v.h:=by unfold a15 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.g:=by unfold a9 at h9;omega
 have r10:0<=(-1)+(-1)*v.d:=by unfold a10 at h10;omega
 have r11:0<=2+v.f:=by unfold a13 at h11;omega
 have impossible:(0:ℤ)<=(-314092601):=by linear_combination 525113546*r0+23477270*r1+r2+270439764*r3+540879532*r4+270439766*r5+9458*r6+2*r7+2*r8+525113546*r9+7882993*r10+105510476*r11
 omega
private theorem aux109 (v:Vars):c109 v:=by
 classical
 by_contra bad
 simp only [c109,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-3)+v.u:=by unfold a93 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=v.i:=by unfold a89 at h2;omega
 have r3:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h3;omega
 have r4:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h7;omega
 have r8:0<=v.u+(-1)*v.v:=by unfold a62 at h8;omega
 have r9:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h11;omega
 have r12:0<=v.l:=by unfold a29 at h12;omega
 have r13:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h13;omega
 have r14:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h14;omega
 have r15:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h15;omega
 have r16:0<=2*v.a+v.b:=by unfold a1 at h16;omega
 have impossible:(0:ℤ)<=(-35170175):=by linear_combination 70340320*r0+23477270*r1+135219882*r2+r3+170390044*r4+135219882*r5+135219882*r6+14854702*r7+29709404*r8+170390044*r9+85195022*r10+170390044*r11+9458*r12+120365180*r13+14854702*r14+247702069*r15+85195022*r16
 omega
private theorem aux113 (v:Vars):c113 v:=by
 classical
 by_contra bad
 simp only [c113,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.u+(-1)*v.v:=by unfold a62 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h3;omega
 have r4:0<=v.l:=by unfold a29 at h4;omega
 have r5:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a17 at h5;omega
 have r6:0<=1+(-1)*v.b:=by unfold a16 at h6;omega
 have r7:0<=1+v.e:=by unfold a3 at h7;omega
 have r8:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h8;omega
 have r9:0<=(-1)+2*v.a+v.b:=by unfold a11 at h9;omega
 have r10:0<=(-2)+(-1)*v.f:=by unfold a14 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h11;omega
 have impossible:(0:ℤ)<=(-59418819):=by linear_combination 270439766*r0+r1+540879532*r2+270439766*r3+9458*r4+270439766*r5+11738635*r6+270439768*r7+262556771*r8+11738635*r9+164929288*r10+270439764*r11
 omega
private theorem aux116 (v:Vars):c116 v:=by
 classical
 by_contra bad
 simp only [c116,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h2;omega
 have r3:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h3;omega
 have r4:0<=v.w+(-1)*v.y:=by unfold a70 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=1+(-1)*v.b:=by unfold a16 at h7;omega
 have r8:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h8;omega
 have r9:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=(-2)+(-1)*v.f:=by unfold a14 at h10;omega
 have r11:0<=(-1)+(-2)*v.e+v.f+v.h:=by unfold a23 at h11;omega
 have r12:0<=v.h+(-1)*v.x+v.y:=by unfold a95 at h12;omega
 have impossible:(0:ℤ)<=(-59418821):=by linear_combination 135219882*r0+r1+270439768*r2+135219882*r3+270439768*r4+405659650*r5+9458*r6+11738635*r7+11738635*r8+262556771*r9+76663944*r10+135219882*r11+270439768*r12
 omega
private theorem aux118 (v:Vars):c118 v:=by
 classical
 by_contra bad
 simp only [c118,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h2;omega
 have r3:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h3;omega
 have r4:0<=v.w+(-1)*v.y:=by unfold a70 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a16 at h8;omega
 have r9:0<=(-3)+(-1)*v.f:=by unfold a13 at h9;omega
 have r10:0<=7+2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h11;omega
 have r12:0<=v.h+(-1)*v.x+v.y:=by unfold a95 at h12;omega
 have impossible:(0:ℤ)<=(-862883):=by linear_combination 135219882*r0+r1+270439768*r2+135219882*r3+270439768*r4+405659650*r5+9458*r6+135219882*r7+11738635*r8+76663944*r9+11738635*r10+262556771*r11+270439768*r12
 omega
private theorem aux120 (v:Vars):c120 v:=by
 classical
 by_contra bad
 simp only [c120,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.w+(-1)*v.A:=by unfold a78 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h7;omega
 have r8:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h9;omega
 have r10:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h10;omega
 have r11:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q:=by unfold a41 at h11;omega
 have r12:0<=v.n:=by unfold a33 at h12;omega
 have r13:0<=1+4*v.i+(-1)*v.m:=by unfold a32 at h13;omega
 have r14:0<=v.l:=by unfold a29 at h14;omega
 have r15:0<=v.j+(-1)*v.k:=by unfold a26 at h15;omega
 have r16:0<=1+(-1)*v.j:=by unfold a25 at h16;omega
 have r17:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h17;omega
 have r18:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h18;omega
 have r19:0<=1+(-1)*v.b:=by unfold a16 at h19;omega
 have r20:0<=1+v.f:=by unfold a14 at h20;omega
 have r21:0<=v.d:=by unfold a10 at h21;omega
 have r22:0<=2*v.a+v.b:=by unfold a1 at h22;omega
 have r23:0<=(-1)+(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a40 at h23;omega
 have impossible:(0:ℤ)<=(-87785515):=by linear_combination 2*r0+301971744*r1+540879528*r2+270439764*r3+270439764*r4+238907792*r5+119453896*r6+301971744*r7+150985872*r8+301971744*r9+135219882*r10+67609941*r11+67609941*r12+67609941*r13+18916*r14+202829823*r15+202829823*r16+15765986*r17+254673778*r18+23477270*r19+720368512*r20+31531976*r21+242073083*r22+67609941*r23
 omega
private theorem aux122 (v:Vars):c122 v:=by
 classical
 by_contra bad
 simp only [c122,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.w+(-1)*v.A:=by unfold a78 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=v.l:=by unfold a29 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a27 at h8;omega
 have r9:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a16 at h10;omega
 have r11:0<=v.h:=by unfold a15 at h11;omega
 have r12:0<=v.d:=by unfold a10 at h12;omega
 have r13:0<=1+v.e:=by unfold a3 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have impossible:(0:ℤ)<=(-10087785):=by linear_combination 135219882*r0+r1+270439764*r2+135219882*r3+135219882*r4+270439768*r5+135219884*r6+9458*r7+736134498*r8+240730360*r9+11738635*r10+240730360*r11+232847365*r12+495404140*r13+11738635*r14
 omega
private theorem aux124 (v:Vars):c124 v:=by
 classical
 by_contra bad
 simp only [c124,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=3+(-1)*v.h+v.o+(-1)*v.q:=by unfold a94 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h2;omega
 have r3:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a40 at h3;omega
 have r4:0<=1+4*v.i+(-1)*v.m:=by unfold a32 at h4;omega
 have r5:0<=(-1)+v.k+(-1)*v.l:=by unfold a30 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h7;omega
 have r8:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h8;omega
 have r9:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h9;omega
 have r10:0<=2*v.a+v.b:=by unfold a1 at h10;omega
 have r11:0<=(-7)+(-4)*v.a+(-2)*v.b+(-2)*v.e+(-2)*v.f+2*v.h+(-2)*v.i+(-1)*v.k+v.m+2*v.o+(-2)*v.q:=by unfold a97 at h11;omega
 have raw0:0<=(-7)+(-2)*v.e+(-2)*v.f+2*v.h+(-2)*v.i+(-2)*v.k+2*v.q:=by linear_combination 1*r11+1*r3
 have round0:0<=(-4)+(-1)*v.e+(-1)*v.f+v.h+(-1)*v.i+(-1)*v.k+v.q:=by clear * - raw0;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 4*r0+4*r1+6*r2+r4+r5+r6+2*r7+6*r8+6*r9+2*r10+r11+6*round0
 omega
private theorem aux125 (v:Vars):c125 v:=by
 classical
 by_contra bad
 simp only [c125,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=6+4*v.a+2*v.b+2*v.e+2*v.f+(-2)*v.h+2*v.i+v.k+(-1)*v.m+(-2)*v.o+2*v.q:=by unfold a97 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h3;omega
 have r4:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z:=by unfold a74 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h7;omega
 have r8:0<=v.u+(-1)*v.v:=by unfold a62 at h8;omega
 have r9:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h11;omega
 have r12:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a47 at h12;omega
 have r13:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a45 at h13;omega
 have r14:0<=v.l:=by unfold a29 at h14;omega
 have r15:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h16;omega
 have r17:0<=2*v.a+v.b:=by unfold a1 at h17;omega
 have r18:0<=(-1)+v.d+v.z+(-2)*v.A:=by unfold a79 at h18;omega
 have r19:0<=1+v.A:=by unfold a92 at h19;omega
 have r20:0<=2+(-1)*v.u:=by unfold a93 at h20;omega
 have r21:0<=(-3)+v.h+(-1)*v.o+v.q:=by unfold a98 at h21;omega
 have impossible:(0:ℤ)<=(-209801575):=by linear_combination 472968015*r0+70431810*r1+3*r2+736134506*r3+540276384*r4+405659646*r5+405659646*r6+247393929*r7+494787858*r8+736134506*r9+368067253*r10+736134506*r11+945936030*r12+472968015*r13+28374*r14+382010667*r15+787670313*r16+368067253*r17+540276384*r18+1080552768*r19+419603060*r20+945936030*r21
 omega
private theorem aux128 (v:Vars):c128 v:=by
 classical
 by_contra bad
 simp only [c128,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=2*v.a+v.b+v.f+v.k+(-1)*v.o+v.q:=by unfold a99 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=v.i:=by unfold a89 at h2;omega
 have r3:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h3;omega
 have r4:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h7;omega
 have r8:0<=v.u+(-1)*v.v:=by unfold a62 at h8;omega
 have r9:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h10;omega
 have r11:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h11;omega
 have r12:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a47 at h12;omega
 have r13:0<=(-4)*v.a+(-2)*v.b+v.k+v.m+2*v.o+(-4)*v.q:=by unfold a45 at h13;omega
 have r14:0<=v.l:=by unfold a29 at h14;omega
 have r15:0<=v.j+(-1)*v.k:=by unfold a26 at h15;omega
 have r16:0<=1+(-1)*v.j:=by unfold a25 at h16;omega
 have r17:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h17;omega
 have r18:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h18;omega
 have r19:0<=1+(-2)*v.a+(-1)*v.b:=by unfold a12 at h19;omega
 have r20:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h20;omega
 have r21:0<=(-1)*v.m:=by unfold a100 at h21;omega
 have impossible:(0:ℤ)<=(-251033883):=by linear_combination 1096318756*r0+46954540*r1+164929284*r2+2*r3+375950248*r4+164929284*r5+164929284*r6+187975124*r7+375950248*r8+375950248*r9+187975124*r10+375950248*r11+548159378*r12+274079689*r13+18916*r14+822239067*r15+822239067*r16+360184258*r17+525113542*r18+360184254*r19+211020960*r20+274079689*r21
 omega
private theorem aux131 (v:Vars):c131 v:=by
 classical
 by_contra bad
 simp only [c131,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,_⟩
 have r0:0<=(-1)+v.m:=by unfold a100 at h0;omega
 have r1:0<=2+(-1)*v.h+v.o+(-1)*v.q:=by unfold a98 at h1;omega
 have r2:0<=v.a:=by unfold a90 at h2;omega
 have r3:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h3;omega
 have r4:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h4;omega
 have r5:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h5;omega
 have r6:0<=v.u+(-1)*v.v:=by unfold a62 at h6;omega
 have r7:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h7;omega
 have r8:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h9;omega
 have r10:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h10;omega
 have r11:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a40 at h11;omega
 have r12:0<=v.l:=by unfold a29 at h12;omega
 have r13:0<=v.j+(-1)*v.k:=by unfold a26 at h13;omega
 have r14:0<=1+(-1)*v.j:=by unfold a25 at h14;omega
 have r15:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h16;omega
 have r17:0<=1+v.f:=by unfold a14 at h17;omega
 have r18:0<=(-1)*v.g:=by unfold a8 at h18;omega
 have r19:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h19;omega
 have r20:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h20;omega
 have impossible:(0:ℤ)<=(-27886848):=by linear_combination 135219883*r0+540879532*r1+46954540*r2+2*r3+572411520*r4+254673772*r5+509347544*r6+572411520*r7+286205760*r8+572411520*r9+270439766*r10+135219883*r11+18916*r12+135219883*r13+135219883*r14+15765990*r15+525113542*r16+720368508*r17+15765994*r18+15765994*r19+540879528*r20
 omega
private theorem aux133 (v:Vars):c133 v:=by
 classical
 by_contra bad
 simp only [c133,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h3;omega
 have r4:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h7;omega
 have r8:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h8;omega
 have r9:0<=v.h:=by unfold a15 at h9;omega
 have r10:0<=1+v.f:=by unfold a14 at h10;omega
 have impossible:(0:ℤ)<=(-306209615):=by linear_combination 46954540*r0+540879532*r1+2*r2+540879536*r3+540879532*r4+540879532*r5+18916*r6+7882993*r7+525113542*r8+7882997*r9+728251505*r10
 omega
private theorem aux135 (v:Vars):c135 v:=by
 classical
 by_contra bad
 simp only [c135,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h3;omega
 have r4:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h6;omega
 have r7:0<=v.u+(-1)*v.v:=by unfold a62 at h7;omega
 have r8:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h8;omega
 have r9:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h10;omega
 have r11:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.m+(-1)*v.n+2*v.o:=by unfold a42 at h12;omega
 have r13:0<=v.n:=by unfold a33 at h13;omega
 have r14:0<=1+4*v.i+(-1)*v.m:=by unfold a32 at h14;omega
 have r15:0<=v.l:=by unfold a29 at h15;omega
 have r16:0<=v.j+(-1)*v.k:=by unfold a26 at h16;omega
 have r17:0<=1+(-1)*v.j:=by unfold a25 at h17;omega
 have r18:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h18;omega
 have r19:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h19;omega
 have r20:0<=1+v.f:=by unfold a14 at h20;omega
 have r21:0<=2*v.a+v.b:=by unfold a1 at h21;omega
 have impossible:(0:ℤ)<=(-536618184):=by linear_combination 140863620*r0+31531976*r1+6*r2+811319304*r3+811319292*r4+811319292*r5+405659652*r6+811319304*r7+811319304*r8+405659652*r9+811319304*r10+389893658*r11+194946829*r12+194946829*r13+194946829*r14+56748*r15+584840487*r16+584840487*r17+15765982*r18+1575340626*r19+2192637512*r20+600606481*r21
 omega
private theorem aux140 (v:Vars):c140 v:=by
 classical
 by_contra bad
 simp only [c140,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h1;omega
 have r2:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h2;omega
 have r3:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h3;omega
 have r4:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h4;omega
 have r5:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a49 at h5;omega
 have r6:0<=(-1)*v.h+v.o+(-1)*v.q:=by unfold a46 at h6;omega
 have r7:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a40 at h7;omega
 have r8:0<=v.m:=by unfold a31 at h8;omega
 have r9:0<=v.l:=by unfold a29 at h9;omega
 have r10:0<=v.j+(-1)*v.k:=by unfold a26 at h10;omega
 have r11:0<=1+(-1)*v.j:=by unfold a25 at h11;omega
 have r12:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a16 at h14;omega
 have r15:0<=v.d:=by unfold a10 at h15;omega
 have r16:0<=2*v.a+v.b:=by unfold a1 at h16;omega
 have r17:0<=2+v.f:=by unfold a13 at h17;omega
 have r18:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h18;omega
 have impossible:(0:ℤ)<=(-819077639):=by linear_combination 6*r0+3245277192*r1+3245277192*r2+1622638596*r3+3245277192*r4+1065993070*r5+1065993070*r6+532996535*r7+532996535*r8+56748*r9+532996535*r10+532996535*r11+556645514*r12+1575340626*r13+70431810*r14+1622638596*r15+627077336*r16+1651757980*r17+1622638584*r18
 omega
private theorem aux142 (v:Vars):c142 v:=by
 classical
 by_contra bad
 simp only [c142,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h1;omega
 have r2:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h2;omega
 have r3:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h3;omega
 have r4:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h4;omega
 have r5:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a49 at h5;omega
 have r6:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q:=by unfold a41 at h6;omega
 have r7:0<=v.n:=by unfold a33 at h7;omega
 have r8:0<=v.l:=by unfold a29 at h8;omega
 have r9:0<=v.j+(-1)*v.k:=by unfold a26 at h9;omega
 have r10:0<=1+(-1)*v.j:=by unfold a25 at h10;omega
 have r11:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a16 at h13;omega
 have r14:0<=v.d:=by unfold a10 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=2+v.f:=by unfold a13 at h16;omega
 have r17:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h17;omega
 have impossible:(0:ℤ)<=(-572162208):=by linear_combination 12*r0+6490554384*r1+6490554384*r2+3245277192*r3+6490554384*r4+2131986140*r5+532996535*r6+532996535*r7+113496*r8+2131986140*r9+2131986140*r10+1113291028*r11+3150681252*r12+140863620*r13+3245277192*r14+2853144277*r15+3303515960*r16+3245277168*r17
 omega
private theorem aux146 (v:Vars):c146 v:=by
 classical
 by_contra bad
 simp only [c146,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h1;omega
 have r2:0<=v.u+(-1)*v.v:=by unfold a62 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h3;omega
 have r4:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h4;omega
 have r5:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h5;omega
 have r6:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h6;omega
 have r7:0<=v.l:=by unfold a29 at h7;omega
 have r8:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=(-1)+(-1)*v.d:=by unfold a10 at h11;omega
 have r12:0<=(-1)+2*v.a+v.b:=by unfold a11 at h12;omega
 have r13:0<=(-1)+(-2)*v.e+v.f+v.h:=by unfold a23 at h13;omega
 have r14:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h14;omega
 have impossible:(0:ℤ)<=(-112174058):=by linear_combination r0+105510482*r1+435369050*r2+217684525*r3+105510482*r4+52755241*r5+105510482*r6+9458*r7+52755239*r8+11738635*r9+315312010*r10+164929284*r11+64493876*r12+52755239*r13+270439764*r14
 omega
private theorem aux152 (v:Vars):c152 v:=by
 classical
 by_contra bad
 simp only [c152,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h2;omega
 have r3:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h7;omega
 have r8:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h9;omega
 have r10:0<=v.l:=by unfold a29 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a20 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a16 at h12;omega
 have r13:0<=1+v.f:=by unfold a14 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a18 at h16;omega
 have impossible:(0:ℤ)<=(-53912340):=by linear_combination 540879526*r0+3*r1+270439772*r2+405659646*r3+405659646*r4+540879532*r5+270439766*r6+270439772*r7+135219886*r8+270439772*r9+28374*r10+135219880*r11+35215905*r12+586971200*r13+382010667*r14+170435791*r15+270439766*r16
 omega
private theorem aux154 (v:Vars):c154 v:=by
 classical
 by_contra bad
 simp only [c154,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h2;omega
 have r3:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z:=by unfold a74 at h3;omega
 have r4:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h6;omega
 have r7:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h8;omega
 have r9:0<=v.l:=by unfold a29 at h9;omega
 have r10:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a16 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b:=by unfold a11 at h14;omega
 have r15:0<=(-1)+v.d+v.z+(-2)*v.A:=by unfold a79 at h15;omega
 have r16:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h16;omega
 have r17:0<=1+v.A:=by unfold a92 at h17;omega
 have impossible:(0:ℤ)<=(-82464659):=by linear_combination 270439766*r0+r1+375950248*r2+187975124*r3+82464642*r4+82464642*r5+375950248*r6+187975124*r7+375950248*r8+9458*r9+2*r10+82464644*r11+11738635*r12+180092127*r13+199713759*r14+187975124*r15+105510480*r16+375950248*r17
 omega
private theorem aux156 (v:Vars):c156 v:=by
 classical
 by_contra bad
 simp only [c156,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h0;omega
 have r1:0<=v.u+(-1)*v.v:=by unfold a62 at h1;omega
 have r2:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h2;omega
 have r3:0<=v.l:=by unfold a29 at h3;omega
 have r4:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h4;omega
 have r5:0<=1+(-1)*v.b:=by unfold a16 at h5;omega
 have r6:0<=v.h:=by unfold a15 at h6;omega
 have r7:0<=1+v.f:=by unfold a14 at h7;omega
 have r8:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h8;omega
 have r9:0<=(-1)+(-1)*v.d:=by unfold a10 at h9;omega
 have r10:0<=(-1)+2*v.a+v.b:=by unfold a11 at h10;omega
 have r11:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h11;omega
 have impossible:(0:ℤ)<=(-164929298):=by linear_combination r0+540879532*r1+270439766*r2+9458*r3+r4+11738635*r5+r6+105510479*r7+262556771*r8+270439766*r9+11738635*r10+270439764*r11
 omega
private theorem aux164 (v:Vars):c164 v:=by
 classical
 by_contra bad
 simp only [c164,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h2;omega
 have r3:0<=v.d+v.z+(-2)*v.A:=by unfold a76 at h3;omega
 have r4:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z:=by unfold a74 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h6;omega
 have r7:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h7;omega
 have r8:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h8;omega
 have r9:0<=v.l:=by unfold a29 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a16 at h12;omega
 have r13:0<=v.d:=by unfold a10 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=(-1)+2*v.a+v.b:=by unfold a11 at h15;omega
 have r16:0<=2*v.w+(-1)*v.x:=by unfold a73 at h16;omega
 have r17:0<=1+v.A:=by unfold a92 at h17;omega
 have impossible:(0:ℤ)<=(-29709417):=by linear_combination 164929286*r0+r1+270439768*r2+29709404*r3+29709404*r4+135219882*r5+270439768*r6+135219884*r7+270439768*r8+9458*r9+105510478*r10+29709404*r11+11738635*r12+105510480*r13+232847367*r14+146958519*r15+135219882*r16+59418808*r17
 omega
private theorem aux169 (v:Vars):c169 v:=by
 classical
 by_contra bad
 simp only [c169,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.c+(-2)*v.d+(-1)*v.r+v.u:=by unfold a82 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h4;omega
 have r5:0<=(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a63 at h5;omega
 have r6:0<=v.u+(-1)*v.v:=by unfold a62 at h6;omega
 have r7:0<=(-1)*v.a+v.s+(-1)*v.t:=by unfold a56 at h7;omega
 have r8:0<=1+(-1)*v.b+(-1)*v.d+2*v.t:=by unfold a55 at h8;omega
 have r9:0<=(-1)*v.c+v.d+v.r+(-1)*v.s:=by unfold a52 at h9;omega
 have r10:0<=v.l:=by unfold a29 at h10;omega
 have r11:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h12;omega
 have r13:0<=1+v.f:=by unfold a14 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=2*v.w+(-1)*v.x:=by unfold a73 at h16;omega
 have impossible:(0:ℤ)<=(-29709417):=by linear_combination 23477270*r0+135219882*r1+r2+135219884*r3+135219882*r4+67609942*r5+135219884*r6+135219884*r7+67609942*r8+135219884*r9+9458*r10+67609940*r11+67609942*r12+105510480*r13+194946829*r14+67609942*r15+135219882*r16
 omega
private theorem aux172 (v:Vars):c172 v:=by
 classical
 by_contra bad
 simp only [c172,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-2)+(-1)*v.A:=by unfold a92 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=v.u+(-1)*v.v:=by unfold a62 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h8;omega
 have r9:0<=v.l:=by unfold a29 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h10;omega
 have r11:0<=(-2)*v.e+v.f+v.h:=by unfold a21 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h12;omega
 have r13:0<=1+v.f:=by unfold a14 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have impossible:(0:ℤ)<=(-29709416):=by linear_combination 270439764*r0+23477270*r1+r2+135219882*r3+135219882*r4+135219882*r5+135219882*r6+270439768*r7+135219884*r8+9458*r9+r10+135219880*r11+r12+105510480*r13+262556770*r14+r15
 omega
private theorem aux178 (v:Vars):c178 v:=by
 classical
 by_contra bad
 simp only [c178,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h3;omega
 have r4:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.l:=by unfold a29 at h6;omega
 have r7:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h8;omega
 have r9:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h9;omega
 have r10:0<=1+v.f:=by unfold a14 at h10;omega
 have r11:0<=v.d:=by unfold a10 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have impossible:(0:ℤ)<=(-157046306):=by linear_combination 23477270*r0+270439766*r1+r2+270439768*r3+270439766*r4+270439766*r5+9458*r6+2*r7+7882997*r8+262556771*r9+360184254*r10+15765994*r11+7882997*r12
 omega
private theorem aux182 (v:Vars):c182 v:=by
 classical
 by_contra bad
 simp only [c182,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-2)+(-2)*v.c+v.f:=by unfold a102 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=v.i:=by unfold a89 at h2;omega
 have r3:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h4;omega
 have r5:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z:=by unfold a74 at h5;omega
 have r6:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h7;omega
 have r8:0<=v.u+(-1)*v.v:=by unfold a62 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h9;omega
 have r10:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.k+v.o:=by unfold a35 at h11;omega
 have r12:0<=v.l:=by unfold a29 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h13;omega
 have r14:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+v.x+(-2)*v.y:=by unfold a71 at h16;omega
 have r17:0<=1+v.d+v.e+(-1)*v.x+v.y+v.z+(-1)*v.A:=by unfold a91 at h17;omega
 have impossible:(0:ℤ)<=(-13):=by linear_combination 240730360*r0+23477270*r1+135219882*r2+r3+105510480*r4+105510480*r5+135219882*r6+240730362*r7+270439768*r8+135219884*r9+2*r10+2*r11+9458*r12+240730362*r13+262556769*r14+2*r15+105510480*r16+211020960*r17
 omega
private theorem aux187 (v:Vars):c187 v:=by
 classical
 by_contra bad
 simp only [c187,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.w+(-1)*v.y:=by unfold a70 at h3;omega
 have r4:0<=1+(-1)*v.x+2*v.y:=by unfold a69 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.u+(-1)*v.v:=by unfold a62 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h7;omega
 have r8:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h8;omega
 have r9:0<=(-1)*v.h+v.o+(-1)*v.q:=by unfold a46 at h9;omega
 have r10:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a40 at h10;omega
 have r11:0<=v.m:=by unfold a31 at h11;omega
 have r12:0<=v.l:=by unfold a29 at h12;omega
 have r13:0<=v.j+(-1)*v.k:=by unfold a26 at h13;omega
 have r14:0<=1+(-1)*v.j:=by unfold a25 at h14;omega
 have r15:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h15;omega
 have r16:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h16;omega
 have r17:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h17;omega
 have r18:0<=v.d:=by unfold a10 at h18;omega
 have r19:0<=(-1)*v.g:=by unfold a8 at h19;omega
 have r20:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h20;omega
 have impossible:(0:ℤ)<=(-786759051):=by linear_combination 46954540*r0+270439764*r1+2*r2+540879528*r3+270439764*r4+270439764*r5+540879536*r6+270439768*r7+495404138*r8+990808276*r9+247702069*r10+247702069*r11+18916*r12+247702069*r13+247702069*r14+495404142*r15+1231538640*r16+525113542*r17+720368508*r18+736134502*r19+736134502*r20
 omega
private theorem aux198 (v:Vars):c198 v:=by
 classical
 by_contra bad
 simp only [c198,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.u+(-1)*v.v:=by unfold a62 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h3;omega
 have r4:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a49 at h4;omega
 have r5:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a47 at h5;omega
 have r6:0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.m+(-2)*v.o+4*v.q:=by unfold a40 at h6;omega
 have r7:0<=v.m:=by unfold a31 at h7;omega
 have r8:0<=v.l:=by unfold a29 at h8;omega
 have r9:0<=v.j+(-1)*v.k:=by unfold a26 at h9;omega
 have r10:0<=1+(-1)*v.j:=by unfold a25 at h10;omega
 have r11:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h12;omega
 have r13:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h13;omega
 have r14:0<=v.d:=by unfold a10 at h14;omega
 have r15:0<=(-1)*v.g:=by unfold a8 at h15;omega
 have r16:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h16;omega
 have r17:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h17;omega
 have impossible:(0:ℤ)<=(-630014319):=by linear_combination 23477270*r0+r1+540879532*r2+270439766*r3+630624020*r4+315312010*r5+157656005*r6+157656005*r7+9458*r8+157656005*r9+157656005*r10+315312012*r11+683379261*r12+262556771*r13+360184254*r14+368067251*r15+368067251*r16+270439764*r17
 omega
private theorem aux200 (v:Vars):c200 v:=by
 classical
 by_contra bad
 simp only [c200,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=v.w+(-1)*v.y:=by unfold a70 at h3;omega
 have r4:0<=1+(-1)*v.x+2*v.y:=by unfold a69 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h5;omega
 have r6:0<=v.u+(-1)*v.v:=by unfold a62 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h7;omega
 have r8:0<=v.e+(-1)*v.h+v.k+(-1)*v.q:=by unfold a49 at h8;omega
 have r9:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.n+4*v.q:=by unfold a41 at h9;omega
 have r10:0<=v.n:=by unfold a33 at h10;omega
 have r11:0<=v.l:=by unfold a29 at h11;omega
 have r12:0<=v.j+(-1)*v.k:=by unfold a26 at h12;omega
 have r13:0<=1+(-1)*v.j:=by unfold a25 at h13;omega
 have r14:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h15;omega
 have r16:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h16;omega
 have r17:0<=v.h:=by unfold a15 at h17;omega
 have r18:0<=(-1)*v.g:=by unfold a8 at h18;omega
 have r19:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h19;omega
 have impossible:(0:ℤ)<=(-246790792):=by linear_combination 23477270*r0+135219882*r1+r2+270439764*r3+135219882*r4+135219882*r5+270439768*r6+135219884*r7+270439768*r8+67609942*r9+67609942*r10+9458*r11+270439768*r12+270439768*r13+224964372*r14+593031621*r15+262556771*r16+45475398*r17+525421679*r18+525421679*r19
 omega
private theorem aux204 (v:Vars):c204 v:=by
 classical
 by_contra bad
 simp only [c204,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-2)+(-1)*v.A:=by unfold a92 at h0;omega
 have r1:0<=v.a:=by unfold a90 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=v.u+(-1)*v.v:=by unfold a62 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h8;omega
 have r9:0<=(-1)*v.e+(-1)*v.k+v.o:=by unfold a47 at h9;omega
 have r10:0<=v.l:=by unfold a29 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h11;omega
 have r12:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h12;omega
 have r13:0<=v.d:=by unfold a10 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=1+2*v.c+(-1)*v.f:=by unfold a102 at h15;omega
 have r16:0<=1+2*v.a+v.b+2*v.d+v.k+(-1)*v.o:=by unfold a103 at h16;omega
 have impossible:(0:ℤ)<=(-157046306):=by linear_combination 270439764*r0+23477270*r1+r2+135219882*r3+135219882*r4+135219882*r5+135219882*r6+270439768*r7+135219884*r8+135219880*r9+9458*r10+503287131*r11+368067249*r12+105510480*r13+368067251*r14+630624020*r15+135219880*r16
 omega
private theorem aux209 (v:Vars):c209 v:=by
 classical
 by_contra bad
 simp only [c209,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-2)+(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.k+v.o:=by unfold a103 at h0;omega
 have r1:0<=2+2*v.c+(-1)*v.d:=by unfold a101 at h1;omega
 have r2:0<=v.a:=by unfold a90 at h2;omega
 have r3:0<=v.i:=by unfold a89 at h3;omega
 have r4:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h4;omega
 have r5:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=v.u+(-1)*v.v:=by unfold a62 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h8;omega
 have r9:0<=v.e+v.k+(-1)*v.o:=by unfold a50 at h9;omega
 have r10:0<=v.l:=by unfold a29 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h11;omega
 have r12:0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a18 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+v.d+v.i+(-1)*v.u+v.w:=by unfold a83 at h14;omega
 have impossible:(0:ℤ)<=(-74581666):=by linear_combination 2*r0+274079689*r1+23477270*r2+82464642*r3+r4+82464642*r5+82464642*r6+375950248*r7+187975124*r8+2*r9+9458*r10+93987560*r11+11522918*r12+93987562*r13+105510480*r14
 omega
private theorem aux219 (v:Vars):c219 v:=by
 classical
 by_contra bad
 simp only [c219,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a79 at h3;omega
 have r4:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.z:=by unfold a74 at h4;omega
 have r5:0<=v.w+(-1)*v.y:=by unfold a70 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h6;omega
 have r7:0<=v.u+(-1)*v.v:=by unfold a62 at h7;omega
 have r8:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h8;omega
 have r9:0<=v.l:=by unfold a29 at h9;omega
 have r10:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h11;omega
 have r12:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=2*v.c+(-1)*v.d+(-2)*v.e+2*v.w+(-1)*v.z:=by unfold a81 at h15;omega
 have r16:0<=1+v.d+v.e+(-1)*v.x+v.y+v.z+(-1)*v.A:=by unfold a91 at h16;omega
 have impossible:(0:ℤ)<=(-14854715):=by linear_combination 23477270*r0+135219882*r1+r2+105510480*r3+75801078*r4+211020960*r5+211020960*r6+270439768*r7+135219884*r8+9458*r9+2*r10+120365182*r11+90655780*r12+142191589*r13+120365182*r14+29709402*r15+211020960*r16
 omega
private theorem aux222 (v:Vars):c222 v:=by
 classical
 by_contra bad
 simp only [c222,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.a:=by unfold a90 at h0;omega
 have r1:0<=v.i:=by unfold a89 at h1;omega
 have r2:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h2;omega
 have r3:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=v.l:=by unfold a29 at h7;omega
 have r8:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a22 at h9;omega
 have r10:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a20 at h10;omega
 have r11:0<=2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a19 at h11;omega
 have r12:0<=1+v.f:=by unfold a14 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have impossible:(0:ℤ)<=(-455372924):=by linear_combination 70431810*r0+795553304*r1+3*r2+405659646*r3+405659646*r4+811319304*r5+405659652*r6+28374*r7+389893664*r8+7882997*r9+389893658*r10+397776655*r11+1096318756*r12+7882997*r13
 omega
private theorem aux223 (v:Vars):c223 v:=by
 classical
 by_contra bad
 simp only [c223,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=(-1)*v.d+(-1)*v.i+v.u+(-1)*v.w:=by unfold a83 at h2;omega
 have r3:0<=1+2*v.w+(-1)*v.x:=by unfold a72 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.x:=by unfold a67 at h4;omega
 have r5:0<=v.l:=by unfold a29 at h5;omega
 have r6:0<=2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a23 at h6;omega
 have r7:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a17 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a16 at h8;omega
 have r9:0<=v.h:=by unfold a15 at h9;omega
 have r10:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h10;omega
 have r11:0<=1+v.a+(-1)*v.g:=by unfold a5 at h11;omega
 have r12:0<=2+v.f:=by unfold a13 at h12;omega
 have r13:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a18 at h13;omega
 have impossible:(0:ℤ)<=(-309214956):=by linear_combination 1716547676*r0+6*r1+1622638608*r2+1622638596*r3+1622638596*r4+56748*r5+23305561*r6+93909080*r7+46954540*r8+70603531*r9+46954540*r10+46954540*r11+2137799975*r12+1575340626*r13
 omega
private theorem aux225 (v:Vars):c225 v:=by
 classical
 by_contra bad
 simp only [c225,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=v.i:=by unfold a89 at h0;omega
 have r1:0<=(-787670326)+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.u+(-270439764)*v.w:=by unfold a88 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.w+(-1)*v.A:=by unfold a78 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.z+2*v.A:=by unfold a77 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.z:=by unfold a75 at h4;omega
 have r5:0<=v.u+(-1)*v.v:=by unfold a62 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.v:=by unfold a61 at h6;omega
 have r7:0<=v.l:=by unfold a29 at h7;omega
 have r8:0<=2*v.c+(-2)*v.d+(-2)*v.e+v.h+(-1)*v.i:=by unfold a20 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a16 at h9;omega
 have r10:0<=v.h:=by unfold a15 at h10;omega
 have r11:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a7 at h11;omega
 have r12:0<=1+v.a+(-1)*v.g:=by unfold a5 at h12;omega
 have r13:0<=3+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+(-1)*v.d:=by unfold a10 at h14;omega
 have r15:0<=(-1)+(-2)*v.c+v.d+v.e+v.f+(-1)*v.h:=by unfold a19 at h15;omega
 have impossible:(0:ℤ)<=(-89128245):=by linear_combination 766755183*r0+3*r1+811319292*r2+405659646*r3+405659646*r4+811319304*r5+405659652*r6+28374*r7+361095537*r8+23477270*r9+361095543*r10+23477270*r11+23477270*r12+743106210*r13+91518655*r14+722191080*r15
 omega
theorem p54 (v:Vars) (_:Base v):c54 v:=by
 unfold c54 a31 a32 a89
 omega
theorem p58 (v:Vars) (_:Base v):c58 v:=by
 unfold c58 a2 a3 a13 a18 a21
 omega
theorem p59 (v:Vars) (_:Base v):c59 v:=by
 unfold c59 a21 a23
 omega
theorem p60 (v:Vars) (_:Base v):c60 v:=by
 unfold c60 a1 a16 a90
 omega
theorem p62 (v:Vars) (_:Base v):c62 v:=by
 unfold c62 a21 a22 a24
 omega
theorem p63 (v:Vars) (_:Base v):c63 v:=by
 unfold c63 a69 a70 a72
 omega
theorem p64 (v:Vars) (_:Base v):c64 v:=by
 unfold c64 a70 a71 a73
 omega
theorem p65 (v:Vars) (_:Base v):c65 v:=by
 unfold c65 a19 a67 a73 a74 a81
 omega
theorem p67 (v:Vars) (_:Base v):c67 v:=by
 unfold c67 a1 a2 a19 a24 a29 a61 a62 a67 a71 a72 a74 a79 a88 a89 a90 a91 a92
 omega
theorem p69 (v:Vars) (_:Base v):c69 v:=by
 unfold c69 a2 a10 a18 a66 a69 a75 a79 a91
 omega
theorem p73 (v:Vars) (_:Base v):c73 v:=by
 unfold c73 a2 a14 a15 a18 a23
 omega
theorem p74 (v:Vars) (_:Base v):c74 v:=by
 unfold c74 a78 a79 a81
 omega
theorem p75 (v:Vars) (_:Base v):c75 v:=by
 unfold c75 a18 a66 a73 a75 a81
 omega
theorem p80 (v:Vars) (_:Base v):c80 v:=by
 unfold c80 a1 a23 a29 a30 a32 a45 a47 a52 a55 a56 a62 a63 a74 a79 a82 a92 a93 a94
 omega
theorem p84 (v:Vars) (_:Base v):c84 v:=by
 unfold c84 a6 a8 a13
 omega
theorem p85 (v:Vars) (_:Base v):c85 v:=by
 unfold c85 a1 a8 a9 a10
 omega
theorem p89 (v:Vars) (_:Base v):c89 v:=by
 unfold c89 a4 a11 a14
 omega
theorem p92 (v:Vars) (_:Base v):c92 v:=by
 unfold c92 a2 a14 a15 a19 a21
 omega
theorem p95 (v:Vars) (_:Base v):c95 v:=by
 unfold c95 a15 a66 a69 a89 a95
 omega
theorem p97 (v:Vars) (_:Base v):c97 v:=by
 unfold c97 a2 a10 a14 a18 a21 a27
 omega
theorem p102 (v:Vars) (_:Base v):c102 v:=by
 unfold c102 a2 a7 a8 a14 a18 a22
 omega
theorem p103 (v:Vars) (_:Base v):c103 v:=by
 unfold c103 a2 a7 a8 a12 a96
 omega
theorem p127 (v:Vars) (_:Base v):c127 v:=by
 unfold c127 a1 a2 a18 a21 a29 a30 a31 a40 a50 a99
 omega
theorem p138 (v:Vars) (_:Base v):c138 v:=by
 unfold c138 a46 a47 a49
 omega
theorem p144 (v:Vars) (_:Base v):c144 v:=by
 unfold c144 a24 a52 a55 a56 a65 a82
 omega
theorem p145 (v:Vars) (_:Base v):c145 v:=by
 unfold c145 a11 a12
 omega
theorem p148 (v:Vars) (_:Base v):c148 v:=by
 unfold c148 a2 a10 a11 a16 a23 a29 a52 a55 a56 a61 a62 a67 a72 a82 a83 a88 a89
 omega
theorem p150 (v:Vars) (_:Base v):c150 v:=by
 unfold c150 a17 a19 a20
 omega
theorem p151 (v:Vars) (_:Base v):c151 v:=by
 unfold c151 a18 a19
 omega
theorem p161 (v:Vars) (_:Base v):c161 v:=by
 unfold c161 a46 a49 a50
 omega
theorem p180 (v:Vars) (_:Base v):c180 v:=by
 unfold c180 a1 a18 a22 a101 a102
 omega
theorem p186 (v:Vars) (_:Base v):c186 v:=by
 unfold c186 a22 a23 a35 a47
 omega
theorem p189 (v:Vars) (_:Base v):c189 v:=by
 unfold c189 a47 a50
 omega
theorem p202 (v:Vars) (_:Base v):c202 v:=by
 unfold c202 a2 a11 a19 a21 a47 a102 a103
 omega
theorem p206 (v:Vars) (_:Base v):c206 v:=by
 unfold c206 a22 a23 a24
 omega
theorem p207 (v:Vars) (_:Base v):c207 v:=by
 unfold c207 a2 a11 a19 a22 a29 a61 a62 a67 a69 a70 a74 a77 a88 a89 a90 a91 a92
 omega
theorem p217 (v:Vars) (_:Base v):c217 v:=by
 unfold c217 a2 a10 a18 a66 a71 a75 a76 a91
 omega
theorem p68 (v:Vars) (b:Base v):c68 v:=by
 have:=b.b45
 have:=b.b47
 have:=b.b42
 have:=b.b37
 have:=p65 v b
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b1
 have:=p67 v b
 have:=p64 v b
 classical
 by_contra bad
 simp_all only [c68,c45,c47,c42,c37,c65,c10,c0,c60,c20,c19,c54,c53,c39,c38,c63,c34,c33,c17,c1,c67,c64,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p70 (v:Vars) (b:Base v):c70 v:=by
 have:=b.b43
 have:=b.b38
 have:=b.b36
 have:=b.b1
 have:=p69 v b
 have:=p68 v b
 classical
 by_contra bad
 simp_all only [c70,c43,c38,c36,c1,c69,c68,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p72 (v:Vars) (b:Base v):c72 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b71
 classical
 by_contra bad
 simp_all only [c72,c20,c19,c54,c53,c39,c38,c63,c37,c34,c33,c17,c10,c9,c6,c4,c1,c71,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p79 (v:Vars) (b:Base v):c79 v:=by
 have:=b.b43
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b14
 have:=b.b9
 have:=b.b1
 have:=p73 v b
 have:=b.b76
 have:=b.b36
 have:=p75 v b
 have:=p72 v b
 have:=b.b45
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=p59 v b
 have:=p62 v b
 have:=b.b172
 have:=p70 v b
 have:=b.b46
 have:=p74 v b
 classical
 by_contra bad
 simp_all only [c79,c43,c10,c0,c60,c20,c19,c54,c53,c37,c34,c33,c17,c14,c9,c1,c73,c76,c36,c75,c72,c45,c39,c38,c63,c59,c62,c172,c70,c46,c74,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p81 (v:Vars) (b:Base v):c81 v:=by
 have:=b.b42
 have:=b.b34
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b20
 have:=b.b18
 have:=b.b17
 have:=b.b0
 have:=p80 v b
 classical
 by_contra bad
 simp_all only [c81,c42,c34,c31,c30,c29,c20,c18,c17,c0,c80,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p86 (v:Vars) (b:Base v):c86 v:=by
 have:=b.b7
 have:=b.b0
 have:=p85 v b
 classical
 by_contra bad
 simp_all only [c86,c7,c0,c85,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p91 (v:Vars) (b:Base v):c91 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b37
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b90
 classical
 by_contra bad
 simp_all only [c91,c20,c19,c54,c53,c39,c37,c17,c10,c9,c90,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p94 (v:Vars) (b:Base v):c94 v:=by
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b17
 have:=b.b10
 have:=b.b1
 have:=b.b3
 have:=p89 v b
 have:=b.b93
 have:=b.b9
 have:=p92 v b
 have:=b.b2
 have:=p58 v b
 have:=p91 v b
 classical
 by_contra bad
 simp_all only [c94,c53,c39,c38,c63,c37,c17,c10,c1,c3,c89,c93,c9,c92,c2,c58,c91,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p99 (v:Vars) (b:Base v):c99 v:=by
 have:=b.b53
 have:=b.b49
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b10
 have:=b.b1
 have:=b.b98
 classical
 by_contra bad
 simp_all only [c99,c53,c49,c31,c30,c29,c17,c10,c1,c98,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p101 (v:Vars) (b:Base v):c101 v:=by
 have:=b.b53
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b1
 have:=b.b3
 have:=p89 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b38
 have:=b.b36
 have:=b.b9
 have:=p95 v b
 have:=p94 v b
 have:=p99 v b
 have:=p97 v b
 have:=p73 v b
 have:=b.b10
 have:=b.b0
 have:=b.b2
 have:=p58 v b
 have:=b.b100
 classical
 by_contra bad
 simp_all only [c101,c53,c34,c33,c17,c1,c3,c89,c20,c19,c54,c38,c36,c9,c95,c94,c99,c97,c73,c10,c0,c2,c58,c100,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p108 (v:Vars) (b:Base v):c108 v:=by
 have:=b.b3
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b71
 have:=p89 v b
 have:=p101 v b
 have:=b.b13
 have:=b.b87
 have:=b.b8
 have:=p102 v b
 have:=p103 v b
 have:=b.b0
 have:=p60 v b
 have:=b.b105
 have:=b.b7
 have:=b.b107
 classical
 by_contra bad
 simp_all only [c108,c3,c20,c19,c54,c53,c39,c38,c63,c37,c34,c33,c17,c10,c9,c6,c4,c1,c71,c89,c101,c13,c87,c8,c102,c103,c0,c60,c105,c7,c107,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p114 (v:Vars) (b:Base v):c114 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b10
 have:=b.b2
 have:=b.b1
 have:=b.b3
 have:=p89 v b
 have:=b.b113
 classical
 by_contra bad
 simp_all only [c114,c20,c19,c54,c53,c34,c33,c17,c10,c2,c1,c3,c89,c113,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p119 (v:Vars) (b:Base v):c119 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=p101 v b
 have:=b.b11
 have:=b.b10
 have:=b.b2
 have:=b.b1
 have:=b.b3
 have:=p89 v b
 have:=b.b113
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b36
 have:=b.b9
 have:=p95 v b
 have:=b.b116
 have:=b.b6
 have:=b.b4
 have:=b.b118
 have:=b.b223
 classical
 by_contra bad
 simp_all only [c119,c20,c19,c54,c53,c34,c33,c17,c101,c11,c10,c2,c1,c3,c89,c113,c39,c38,c63,c37,c36,c9,c95,c116,c6,c4,c118,c223,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p121 (v:Vars) (b:Base v):c121 v:=by
 have:=b.b53
 have:=b.b46
 have:=b.b45
 have:=b.b43
 have:=b.b34
 have:=b.b33
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b25
 have:=b.b21
 have:=b.b20
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b0
 have:=b.b120
 have:=p119 v b
 classical
 by_contra bad
 simp_all only [c121,c53,c46,c45,c43,c34,c33,c31,c30,c29,c25,c21,c20,c17,c15,c10,c0,c120,c119,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p123 (v:Vars) (b:Base v):c123 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b46
 have:=b.b45
 have:=b.b43
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b2
 have:=b.b0
 have:=b.b122
 classical
 by_contra bad
 simp_all only [c123,c20,c19,c54,c53,c46,c45,c43,c34,c33,c17,c10,c9,c2,c0,c122,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p126 (v:Vars) (b:Base v):c126 v:=by
 have:=p79 v b
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b53
 have:=b.b45
 have:=b.b43
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b1
 have:=b.b2
 have:=p58 v b
 have:=b.b82
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b109
 have:=p81 v b
 have:=p108 v b
 have:=p123 v b
 have:=b.b16
 have:=p121 v b
 have:=b.b18
 have:=b.b42
 have:=b.b125
 have:=b.b124
 classical
 by_contra bad
 simp_all only [c126,c79,c10,c0,c60,c53,c45,c43,c39,c38,c63,c37,c34,c31,c30,c29,c17,c1,c2,c58,c82,c20,c19,c54,c109,c81,c108,c123,c16,c121,c18,c42,c125,c124,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p130 (v:Vars) (b:Base v):c130 v:=by
 have:=p101 v b
 have:=b.b6
 have:=b.b1
 have:=p102 v b
 have:=b.b13
 classical
 by_contra bad
 simp_all only [c130,c101,c6,c1,c102,c13,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p134 (v:Vars) (b:Base v):c134 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b17
 have:=b.b9
 have:=b.b133
 classical
 by_contra bad
 simp_all only [c134,c10,c0,c60,c20,c19,c54,c53,c39,c38,c63,c37,c17,c9,c133,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p139 (v:Vars) (b:Base v):c139 v:=by
 have:=b.b27
 have:=p138 v b
 classical
 by_contra bad
 simp_all only [c139,c27,c138,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p141 (v:Vars) (b:Base v):c141 v:=by
 have:=b.b53
 have:=b.b49
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=p139 v b
 have:=b.b19
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b0
 have:=p86 v b
 have:=b.b5
 have:=p84 v b
 have:=b.b140
 classical
 by_contra bad
 simp_all only [c141,c53,c49,c31,c30,c29,c139,c19,c17,c15,c10,c0,c86,c5,c84,c140,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p143 (v:Vars) (b:Base v):c143 v:=by
 have:=b.b53
 have:=b.b49
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=p141 v b
 have:=b.b25
 have:=b.b21
 have:=b.b17
 have:=b.b15
 have:=b.b10
 have:=b.b0
 have:=p86 v b
 have:=b.b5
 have:=p84 v b
 have:=b.b142
 classical
 by_contra bad
 simp_all only [c143,c53,c49,c31,c30,c29,c141,c25,c21,c17,c15,c10,c0,c86,c5,c84,c142,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p147 (v:Vars) (b:Base v):c147 v:=by
 have:=b.b53
 have:=b.b49
 have:=b.b34
 have:=b.b33
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b10
 have:=b.b1
 have:=b.b146
 classical
 by_contra bad
 simp_all only [c147,c53,c49,c34,c33,c31,c30,c29,c17,c10,c1,c146,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p153 (v:Vars) (b:Base v):c153 v:=by
 have:=p151 v b
 have:=b.b11
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b10
 have:=b.b1
 have:=b.b0
 have:=b.b152
 have:=p150 v b
 classical
 by_contra bad
 simp_all only [c153,c151,c11,c20,c19,c54,c53,c39,c38,c63,c37,c34,c33,c31,c30,c29,c17,c10,c1,c0,c152,c150,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p157 (v:Vars) (b:Base v):c157 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b10
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b71
 have:=p151 v b
 have:=b.b156
 have:=p147 v b
 classical
 by_contra bad
 simp_all only [c157,c20,c19,c54,c53,c39,c38,c63,c37,c34,c33,c17,c10,c9,c6,c4,c1,c71,c151,c156,c147,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p163 (v:Vars) (b:Base v):c163 v:=by
 have:=b.b49
 have:=b.b33
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b53
 have:=b.b45
 have:=b.b43
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b1
 have:=p119 v b
 have:=p153 v b
 have:=b.b2
 have:=p58 v b
 have:=b.b82
 have:=b.b35
 have:=b.b172
 have:=p62 v b
 have:=p144 v b
 classical
 by_contra bad
 simp_all only [c163,c49,c33,c10,c0,c60,c53,c45,c43,c39,c38,c63,c37,c34,c31,c30,c29,c17,c1,c119,c153,c2,c58,c82,c35,c172,c62,c144,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p165 (v:Vars) (b:Base v):c165 v:=by
 have:=b.b43
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b49
 have:=b.b44
 have:=b.b42
 have:=b.b37
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=b.b10
 have:=p119 v b
 have:=p157 v b
 have:=b.b1
 have:=p163 v b
 have:=b.b164
 have:=b.b36
 have:=p153 v b
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b34
 have:=b.b33
 have:=p148 v b
 have:=b.b154
 have:=b.b46
 have:=p74 v b
 have:=p75 v b
 classical
 by_contra bad
 simp_all only [c165,c43,c20,c19,c54,c53,c49,c44,c42,c37,c31,c30,c29,c17,c10,c119,c157,c1,c163,c164,c36,c153,c39,c38,c63,c34,c33,c148,c154,c46,c74,c75,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p171 (v:Vars) (b:Base v):c171 v:=by
 have:=b.b43
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b13
 have:=p101 v b
 have:=p134 v b
 have:=b.b49
 have:=b.b37
 have:=b.b33
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=p62 v b
 have:=p144 v b
 have:=b.b35
 have:=b.b34
 have:=b.b17
 have:=b.b1
 have:=b.b169
 have:=b.b36
 have:=p75 v b
 have:=p108 v b
 have:=p123 v b
 have:=b.b16
 have:=p143 v b
 have:=b.b28
 have:=p161 v b
 have:=b.b27
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b21
 have:=b.b15
 have:=b.b135
 have:=b.b26
 have:=p121 v b
 have:=b.b18
 have:=p127 v b
 have:=p79 v b
 have:=p165 v b
 have:=p145 v b
 have:=b.b128
 have:=p86 v b
 have:=b.b6
 have:=b.b131
 have:=p126 v b
 have:=b.b46
 have:=p74 v b
 classical
 by_contra bad
 simp_all only [c171,c43,c10,c0,c60,c20,c19,c54,c53,c13,c101,c134,c49,c37,c33,c31,c30,c29,c62,c144,c35,c34,c17,c1,c169,c36,c75,c108,c123,c16,c143,c28,c161,c27,c39,c38,c63,c21,c15,c135,c26,c121,c18,c127,c79,c165,c145,c128,c86,c6,c131,c126,c46,c74,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p173 (v:Vars) (b:Base v):c173 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b53
 have:=b.b45
 have:=b.b43
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b1
 have:=b.b172
 classical
 by_contra bad
 simp_all only [c173,c10,c0,c60,c53,c45,c43,c39,c38,c63,c37,c34,c33,c17,c1,c172,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p179 (v:Vars) (b:Base v):c179 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b17
 have:=b.b178
 classical
 by_contra bad
 simp_all only [c179,c10,c0,c60,c20,c19,c54,c53,c39,c38,c63,c37,c17,c178,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p181 (v:Vars) (b:Base v):c181 v:=by
 have:=b.b0
 have:=p180 v b
 classical
 by_contra bad
 simp_all only [c181,c0,c180,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p183 (v:Vars) (b:Base v):c183 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b45
 have:=b.b42
 have:=b.b38
 have:=b.b40
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b1
 have:=b.b182
 classical
 by_contra bad
 simp_all only [c183,c10,c0,c60,c20,c19,c54,c53,c45,c42,c38,c40,c37,c34,c33,c17,c1,c182,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p185 (v:Vars) (b:Base v):c185 v:=by
 have:=b.b43
 have:=b.b38
 have:=b.b36
 have:=b.b1
 have:=p69 v b
 classical
 by_contra bad
 simp_all only [c185,c43,c38,c36,c1,c69,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p188 (v:Vars) (b:Base v):c188 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b15
 have:=b.b6
 have:=b.b187
 have:=p86 v b
 classical
 by_contra bad
 simp_all only [c188,c10,c0,c60,c20,c19,c54,c53,c39,c38,c37,c34,c33,c17,c15,c6,c187,c86,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p197 (v:Vars) (b:Base v):c197 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=p189 v b
 have:=b.b27
 have:=p161 v b
 have:=p188 v b
 have:=b.b25
 have:=b.b21
 have:=b.b17
 have:=b.b15
 have:=b.b9
 have:=p86 v b
 have:=b.b6
 have:=b.b200
 classical
 by_contra bad
 simp_all only [c197,c10,c0,c60,c20,c19,c54,c53,c39,c38,c37,c34,c33,c189,c27,c161,c188,c25,c21,c17,c15,c9,c86,c6,c200,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p199 (v:Vars) (b:Base v):c199 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b53
 have:=b.b34
 have:=b.b33
 have:=b.b19
 have:=b.b17
 have:=b.b15
 have:=b.b6
 have:=b.b198
 have:=p86 v b
 classical
 by_contra bad
 simp_all only [c199,c10,c0,c60,c53,c34,c33,c19,c17,c15,c6,c198,c86,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p201 (v:Vars) (b:Base v):c201 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=p199 v b
 have:=b.b25
 have:=b.b21
 have:=b.b17
 have:=b.b15
 have:=b.b9
 have:=p86 v b
 have:=b.b6
 have:=b.b200
 classical
 by_contra bad
 simp_all only [c201,c10,c0,c60,c20,c19,c54,c53,c39,c38,c37,c34,c33,c199,c25,c21,c17,c15,c9,c86,c6,c200,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p203 (v:Vars) (b:Base v):c203 v:=by
 have:=b.b1
 have:=p202 v b
 classical
 by_contra bad
 simp_all only [c203,c1,c202,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p205 (v:Vars) (b:Base v):c205 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b53
 have:=b.b45
 have:=b.b43
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b3
 have:=p89 v b
 have:=p72 v b
 have:=p123 v b
 have:=b.b16
 have:=p59 v b
 have:=b.b13
 have:=p197 v b
 have:=b.b17
 have:=p203 v b
 have:=b.b204
 classical
 by_contra bad
 simp_all only [c205,c10,c0,c60,c53,c45,c43,c39,c38,c63,c37,c34,c33,c3,c89,c72,c123,c16,c59,c13,c197,c17,c203,c204,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p210 (v:Vars) (b:Base v):c210 v:=by
 have:=b.b13
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b42
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=p59 v b
 have:=p206 v b
 have:=b.b1
 have:=b.b45
 have:=b.b47
 have:=p65 v b
 have:=p64 v b
 have:=p108 v b
 have:=p185 v b
 have:=p67 v b
 have:=p207 v b
 have:=p205 v b
 have:=p123 v b
 have:=b.b16
 have:=p86 v b
 have:=p130 v b
 have:=p197 v b
 have:=p179 v b
 have:=p201 v b
 have:=b.b28
 have:=b.b209
 have:=p181 v b
 have:=p186 v b
 have:=p183 v b
 classical
 by_contra bad
 simp_all only [c210,c13,c10,c0,c60,c20,c19,c54,c53,c42,c39,c38,c63,c37,c34,c33,c17,c59,c206,c1,c45,c47,c65,c64,c108,c185,c67,c207,c205,c123,c16,c86,c130,c197,c179,c201,c28,c209,c181,c186,c183,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p216 (v:Vars) (b:Base v):c216 v:=by
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=p210 v b
 have:=b.b42
 have:=b.b39
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=p59 v b
 have:=b.b13
 have:=b.b1
 have:=b.b46
 have:=p74 v b
 have:=b.b219
 have:=b.b44
 have:=b.b43
 have:=b.b38
 have:=b.b36
 have:=p75 v b
 have:=b.b41
 have:=p108 v b
 have:=p217 v b
 classical
 by_contra bad
 simp_all only [c216,c10,c0,c60,c20,c19,c54,c53,c210,c42,c39,c37,c34,c33,c17,c59,c13,c1,c46,c74,c219,c44,c43,c38,c36,c75,c41,c108,c217,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p218 (v:Vars) (b:Base v):c218 v:=by
 have:=b.b44
 have:=b.b43
 have:=b.b36
 have:=b.b1
 have:=p217 v b
 classical
 by_contra bad
 simp_all only [c218,c44,c43,c36,c1,c217,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p220 (v:Vars) (b:Base v):c220 v:=by
 have:=b.b38
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=p79 v b
 have:=p171 v b
 have:=p206 v b
 have:=p108 v b
 have:=p216 v b
 have:=p101 v b
 have:=p173 v b
 have:=p70 v b
 have:=b.b42
 have:=b.b39
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=b.b1
 have:=b.b46
 have:=p74 v b
 have:=b.b219
 have:=p218 v b
 have:=b.b43
 have:=b.b36
 have:=p75 v b
 have:=b.b41
 classical
 by_contra bad
 simp_all only [c220,c38,c10,c0,c60,c20,c19,c54,c53,c79,c171,c206,c108,c216,c101,c173,c70,c42,c39,c37,c34,c33,c17,c1,c46,c74,c219,c218,c43,c36,c75,c41,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p221 (v:Vars) (b:Base v):c221 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=p119 v b
 have:=p134 v b
 have:=b.b49
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b31
 have:=b.b30
 have:=b.b29
 have:=b.b17
 have:=p220 v b
 have:=b.b11
 have:=p150 v b
 have:=b.b10
 have:=b.b1
 have:=b.b0
 have:=b.b152
 classical
 by_contra bad
 simp_all only [c221,c20,c19,c54,c53,c119,c134,c49,c39,c38,c63,c37,c34,c33,c31,c30,c29,c17,c220,c11,c150,c10,c1,c0,c152,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p224 (v:Vars) (b:Base v):c224 v:=by
 have:=p220 v b
 have:=b.b11
 have:=b.b10
 have:=b.b0
 have:=p60 v b
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b39
 have:=b.b38
 have:=p63 v b
 have:=b.b37
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=p221 v b
 have:=p59 v b
 have:=b.b13
 have:=p150 v b
 have:=b.b222
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b87
 have:=b.b223
 have:=p114 v b
 classical
 by_contra bad
 simp_all only [c224,c220,c11,c10,c0,c60,c20,c19,c54,c53,c39,c38,c63,c37,c34,c33,c17,c221,c59,c13,c150,c222,c9,c6,c4,c3,c1,c87,c223,c114,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p226 (v:Vars) (b:Base v):c226 v:=by
 have:=b.b20
 have:=b.b19
 have:=p54 v b
 have:=b.b53
 have:=b.b46
 have:=b.b45
 have:=b.b43
 have:=b.b34
 have:=b.b33
 have:=b.b17
 have:=p224 v b
 have:=b.b12
 have:=b.b10
 have:=b.b9
 have:=b.b6
 have:=b.b4
 have:=b.b1
 have:=b.b2
 have:=b.b0
 have:=b.b56
 have:=b.b225
 simp_all only [c226,c20,c19,c54,c53,c46,c45,c43,c34,c33,c17,c224,c12,c10,c9,c6,c4,c1,c2,c0,c56,c225,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zp__10 zhk zhV zp__8 zhe zho zrat zsiteM zes zfo zg0 zpd zctr zhrd zhap zhcr zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=(-3)))
  (h2:(zhk>=(-1)))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=(-7)))
  (h4:(((2*zhA)+((-2)*zp__8))>=(-2)))
  (h5:(((2*zhV)+zp__8)>=(-4)))
  (h6:(((2*zhA)+zp__7+(2*zp__10)+zp__8)>=0))
  (h7:((zp__8<=0)\/((((-2)*zhA)+((-1)*zp__7)+((-2)*zp__10)+((-1)*zp__8))>=0)))
  (h8:((zp__10>=0)\/((((-2)*zhA)+((-1)*zp__7))>=0)\/(((2*zhA)+zp__7)>=2)\/(zhV<=(-3))\/(zhV>=(-1))))
  (h9:(zhe>=0))
  (h10:(zp__7<=1))
  (h11:(((((-2)*zho)+((-2)*zhk)+(2*zhV)+((-2)*zp__10))>=0)\/((((-2)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+(2*zhV))>=0)))
  (h12:((((2*zhe)+((-2)*zhk)+(4*zhpr)+((-2)*zp__10)+((-2)*zhV))>=0)\/(((2*zhe)+((-2)*zho)+((-4)*zhk)+(4*zhpr)+((-4)*zp__10))>=0)))
  (h13:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+((-2)*zhk)+(2*zhV)+((-4)*zp__10))>=0)))
  (h14:(((((-2)*zhe)+(4*zhk)+((-2)*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhk)+((-4)*zp__10))>=0)))
  (h15:(zrat<=1))
  (h16:((zrat=zsiteM)\/(((2*zp__10)+((-2)*zhpr)+(2*zhk))<=0)))
  (h17:(zes>=0))
  (h18:(zes<=((-1)+zsiteM)))
  (h19:(zfo>=0))
  (h20:(zfo<=(1+(4*zho))))
  (h21:(zg0>=0))
  (h23:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))/\((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))<=(4*zhrd))/\((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))<=(zg0+(4*zhe))))))
  (h24:((((2*zpd)=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/(((2*zpd)=((2*zhk)+(2*zsiteM)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))/\(((2*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zhe)+(2*zhrd))<=((2*zhk)+(2*zsiteM))))))
  (h25:(((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))>=((2*zhA)+zp__7+zp__10+((-1)*((zp__7+zp__10)%2))))/\((¬(((zp__7+zp__10)%2)=1))\/((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))=((-1)+(2*zhA)+zp__7+zp__10)))))
  (h26:(((2*zhcr)>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*zhcr)=((-1)+zhk+zp__10)))))
  (h27:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h28:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk)+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk))))))
  (h29:((((2*zhcr)=((2*zhap)+(4*zp__10)+((-2)*zhpr)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/(((2*zhcr)=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/((((2*zho)+(2*zhgd)+((-2)*zp__10))=((2*zhap)+((-2)*zhpr)))/\(((2*zho)+(2*zhgd)+(2*zp__10))<=(2*zhcr))/\(((2*zho)+(2*zhgd)+((-2)*zp__10))<=((2*zhap)+((-2)*zhpr))))))
  : 0<=(787670325+(23477270*zhA)+(270439764*zho)+(105510478*zhV)+(525113542*zhpr)+((-532996539)*zp__10)+((-270439764)*zhk)+(270439764*zhgd)+(9458*zes)+(270439768*zhcr)):=by
  by_contra! bad
  let zd0:ℤ:=(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2)
  let zd1:ℤ:=((zp__7+zp__10)/2)
  let zd2:ℤ:=((zhk+zp__10)/2)
  let zd3:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd4:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd5:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd6:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zp__10,zhk,zhV,zp__8,zhe,zho,zrat,zsiteM,zes,zfo,zg0,zpd,zctr,zhrd,zhap,zd0,zd1,zhcr,zd2,zhgd,zd3,zd4,zd5,zd6⟩
  apply p226 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c7 a8 a9
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a10 a11 a12 a13 a14
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a15
    dsimp only [v]
    clear * - h9
    omega
  · unfold c10 a16
    dsimp only [v]
    clear * - h10
    omega
  · unfold c11 a17 a18
    dsimp only [v]
    clear * - h11
    omega
  · unfold c12 a19 a20
    dsimp only [v]
    clear * - h12
    omega
  · unfold c13 a21 a22
    dsimp only [v]
    clear * - h13
    omega
  · unfold c14 a23 a24
    dsimp only [v]
    clear * - h14
    omega
  · unfold c15 a25
    dsimp only [v]
    clear * - h15
    omega
  · unfold c16 a26 a27
    dsimp only [v]
    clear * - h16
    omega
  · unfold c17 a29
    dsimp only [v]
    clear * - h17
    omega
  · unfold c18 a30
    dsimp only [v]
    clear * - h18
    omega
  · unfold c19 a31
    dsimp only [v]
    clear * - h19
    omega
  · unfold c20 a32
    dsimp only [v]
    clear * - h20
    omega
  · unfold c21 a33
    dsimp only [v]
    clear * - h21
    omega
  · unfold c25 a40 a41
    dsimp only [v]
    clear * - h23
    omega
  · unfold c26 a42 a45
    dsimp only [v]
    clear * - h23
    omega
  · unfold c27 a46 a47
    dsimp only [v]
    clear * - h24
    omega
  · unfold c28 a49 a50
    dsimp only [v]
    clear * - h24
    omega
  · unfold c29 a52
    dsimp only [v]
    clear * -
    omega
  · unfold c30 a55
    dsimp only [v]
    clear * -
    omega
  · unfold c31 a56
    dsimp only [v]
    clear * - h25
    omega
  · unfold c33 a61
    dsimp only [v]
    clear * -
    omega
  · unfold c34 a62
    dsimp only [v]
    clear * - h26
    omega
  · unfold c35 a61 a63 a65
    dsimp only [v]
    clear * - h26
    omega
  · unfold c36 a66
    dsimp only [v]
    clear * -
    omega
  · unfold c37 a67
    dsimp only [v]
    clear * -
    omega
  · unfold c38 a69
    dsimp only [v]
    clear * -
    omega
  · unfold c39 a70
    dsimp only [v]
    clear * - h27
    omega
  · unfold c40 a69 a71 a72
    dsimp only [v]
    clear * - h27
    omega
  · unfold c41 a69 a71 a73
    dsimp only [v]
    clear * - h27
    omega
  · unfold c42 a74
    dsimp only [v]
    clear * -
    omega
  · unfold c43 a75
    dsimp only [v]
    clear * -
    omega
  · unfold c44 a76
    dsimp only [v]
    clear * -
    omega
  · unfold c45 a77
    dsimp only [v]
    clear * -
    omega
  · unfold c46 a78
    dsimp only [v]
    clear * - h28
    omega
  · unfold c47 a77 a79 a81
    dsimp only [v]
    clear * - h28
    omega
  · unfold c49 a82 a83
    dsimp only [v]
    clear * - h29
    omega
  · unfold c53 a88
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux56 v
  ·exact aux71 v
  ·exact aux76 v
  ·exact aux82 v
  ·exact aux87 v
  ·exact aux90 v
  ·exact aux93 v
  ·exact aux98 v
  ·exact aux100 v
  ·exact aux105 v
  ·exact aux107 v
  ·exact aux109 v
  ·exact aux113 v
  ·exact aux116 v
  ·exact aux118 v
  ·exact aux120 v
  ·exact aux122 v
  ·exact aux124 v
  ·exact aux125 v
  ·exact aux128 v
  ·exact aux131 v
  ·exact aux133 v
  ·exact aux135 v
  ·exact aux140 v
  ·exact aux142 v
  ·exact aux146 v
  ·exact aux152 v
  ·exact aux154 v
  ·exact aux156 v
  ·exact aux164 v
  ·exact aux169 v
  ·exact aux172 v
  ·exact aux178 v
  ·exact aux182 v
  ·exact aux187 v
  ·exact aux198 v
  ·exact aux200 v
  ·exact aux204 v
  ·exact aux209 v
  ·exact aux219 v
  ·exact aux222 v
  ·exact aux223 v
  ·exact aux225 v
end SquareAPCompactx2both2
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2both3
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
abbrev a2:=0<=(-4)+2*v.c+(-1)*v.d
abbrev a3:=0<=(-2)+v.e
abbrev a4:=0<=(-8)+2*v.a+v.b+4*v.f
abbrev a5:=0<=v.a+(-1)*v.g
abbrev a6:=0<=2*v.a+v.b+2*v.d+v.g
abbrev a7:=0<=v.h
abbrev a8:=0<=1+(-1)*v.b
abbrev a9:=0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i
abbrev a10:=0<=(-2)*v.c+v.d+v.e+v.f+(-1)*v.h
abbrev a13:=0<=(-2)*v.e+v.f+v.h
abbrev a14:=0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h
abbrev a17:=0<=1+(-1)*v.j
abbrev a18:=0<=v.j+(-1)*v.k
abbrev a19:=0<=v.c+(-1)*v.d+(-1)*v.e
abbrev a21:=0<=v.l
abbrev a22:=0<=(-1)+v.k+(-1)*v.l
abbrev a23:=0<=v.m
abbrev a24:=0<=1+4*v.i+(-1)*v.m
abbrev a25:=0<=(-2)+v.k
abbrev a26:=0<=(-1)*v.k
abbrev a27:=0<=(-2)+(-2)*v.a+(-1)*v.b+v.m
abbrev a55:=0<=(-1)*v.c+v.d+v.u+(-1)*v.v
abbrev a58:=0<=1+(-1)*v.b+(-1)*v.d+2*v.w
abbrev a59:=0<=(-1)*v.a+v.v+(-1)*v.w
abbrev a64:=0<=1+(-1)*v.d+(-1)*v.e+2*v.y
abbrev a65:=0<=v.x+(-1)*v.y
abbrev a69:=0<=v.h+(-1)*v.i+(-1)*v.A
abbrev a70:=0<=(-1)*v.h+v.i+v.A
abbrev a72:=0<=1+(-1)*v.A+2*v.B
abbrev a73:=0<=v.z+(-1)*v.B
abbrev a78:=0<=v.e+(-1)*v.f+v.i+v.C
abbrev a80:=0<=1+(-1)*v.d+(-1)*v.C+2*v.D
abbrev a81:=0<=v.c+(-1)*v.e+v.z+(-1)*v.D
abbrev a85:=0<=v.c+(-2)*v.d+(-1)*v.u+v.x
abbrev a86:=0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z
abbrev a87:=0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z
abbrev a89:=0<=v.d+v.i+(-1)*v.x+v.z
abbrev a91:=0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z
abbrev a92:=0<=1+(-2)*v.c+3*v.d+2*v.e+(-1)*v.h+(-1)*v.i+(-2)*v.y+(-2)*v.z+v.A
abbrev a93:=0<=1+(-1)*v.f
abbrev a94:=0<=(-1)*v.i
abbrev a95:=0<=1+(-1)*v.d+(-1)*v.e+v.i+v.y+v.z
abbrev a96:=0<=(-1)*v.A+v.B
abbrev a97:=0<=(-1)+v.A
abbrev a98:=0<=(-3)+v.c
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c4:=a5 v\/False
abbrev c5:=a6 v\/False
abbrev c6:=a7 v\/False
abbrev c7:=a8 v\/False
abbrev c8:=a9 v\/a10 v\/False
abbrev c9:=a13 v\/a14 v\/False
abbrev c10:=a17 v\/False
abbrev c11:=a18 v\/a19 v\/False
abbrev c12:=a21 v\/False
abbrev c13:=a22 v\/False
abbrev c14:=a23 v\/False
abbrev c15:=a24 v\/False
abbrev c16:=a25 v\/a26 v\/a27 v\/False
abbrev c17:=a55 v\/False
abbrev c18:=a58 v\/False
abbrev c19:=a59 v\/False
abbrev c20:=a64 v\/False
abbrev c21:=a65 v\/False
abbrev c22:=a69 v\/False
abbrev c23:=a70 v\/False
abbrev c24:=a72 v\/False
abbrev c25:=a73 v\/False
abbrev c26:=a78 v\/False
abbrev c27:=a80 v\/False
abbrev c28:=a81 v\/False
abbrev c29:=a85 v\/a86 v\/False
abbrev c30:=a87 v\/a89 v\/False
abbrev c31:=a91 v\/False
abbrev c34:=¬a91 v\/¬a86 v\/¬a70 v\/¬a65 v\/¬a21 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a92 v\/a93 v\/False
abbrev c36:=¬a91 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a21 v\/¬a14 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a86 v\/a93 v\/a94 v\/False
abbrev c40:=¬a93 v\/¬a91 v\/¬a81 v\/¬a80 v\/¬a78 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a27 v\/¬a24 v\/¬a21 v\/¬a14 v\/¬a7 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/False
abbrev c46:=¬a91 v\/¬a85 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a59 v\/¬a58 v\/¬a55 v\/¬a21 v\/¬a13 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a14 v\/a86 v\/a94 v\/False
abbrev c48:=¬a91 v\/¬a86 v\/¬a81 v\/¬a80 v\/¬a78 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a21 v\/¬a13 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a94 v\/False
abbrev c50:=¬a93 v\/¬a91 v\/¬a87 v\/¬a81 v\/¬a80 v\/¬a78 v\/¬a65 v\/¬a64 v\/¬a59 v\/¬a58 v\/¬a55 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a19 v\/¬a6 v\/¬a5 v\/¬a4 v\/¬a2 v\/False
abbrev c53:=¬a91 v\/¬a89 v\/¬a85 v\/¬a65 v\/¬a64 v\/¬a59 v\/¬a58 v\/¬a55 v\/¬a21 v\/¬a19 v\/¬a8 v\/¬a4 v\/¬a3 v\/¬a2 v\/False
abbrev c60:=¬a91 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a19 v\/¬a13 v\/¬a8 v\/¬a7 v\/¬a3 v\/¬a2 v\/a14 v\/False
abbrev c62:=¬a98 v\/¬a91 v\/¬a81 v\/¬a80 v\/¬a78 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a21 v\/¬a14 v\/¬a7 v\/¬a6 v\/¬a5 v\/¬a1 v\/a89 v\/a97 v\/False
abbrev c64:=¬a97 v\/¬a91 v\/¬a73 v\/¬a72 v\/¬a64 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a19 v\/¬a8 v\/¬a6 v\/¬a5 v\/¬a1 v\/a89 v\/a93 v\/a95 v\/False
abbrev c72:=¬a91 v\/¬a89 v\/¬a65 v\/¬a64 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a19 v\/¬a9 v\/¬a8 v\/¬a4 v\/¬a3 v\/¬a2 v\/False
abbrev c74:=¬a91 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a24 v\/¬a23 v\/¬a21 v\/¬a9 v\/¬a8 v\/¬a3 v\/¬a2 v\/¬a1 v\/a10 v\/a19 v\/False
abbrev c82:=¬a91 v\/¬a89 v\/¬a73 v\/¬a72 v\/¬a70 v\/¬a65 v\/¬a64 v\/¬a21 v\/¬a19 v\/¬a14 v\/¬a8 v\/¬a4 v\/¬a3 v\/¬a2 v\/a94 v\/False
abbrev c32:=¬a25 v\/¬a18 v\/¬a17 v\/False
abbrev c33:=¬a26 v\/¬a22 v\/¬a21 v\/False
abbrev c38:=¬a94 v\/¬a27 v\/¬a24 v\/¬a1 v\/False
abbrev c42:=¬a92 v\/¬a81 v\/¬a80 v\/¬a78 v\/¬a73 v\/¬a72 v\/¬a64 v\/¬a14 v\/¬a1 v\/a94 v\/a95 v\/False
abbrev c44:=¬a95 v\/¬a92 v\/¬a69 v\/¬a2 v\/False
abbrev c52:=a86 v\/a89 v\/False
abbrev c57:=¬a72 v\/a96 v\/a97 v\/False
abbrev c58:=¬a96 v\/¬a73 v\/¬a70 v\/¬a64 v\/¬a19 v\/¬a7 v\/a95 v\/a98 v\/False
abbrev c80:=¬a94 v\/¬a19 v\/¬a10 v\/¬a7 v\/a9 v\/False
abbrev c37:=¬a14 v\/a86 v\/a93 v\/a94 v\/False
abbrev c45:=¬a27 v\/¬a14 v\/False
abbrev c47:=a14 v\/a86 v\/a94 v\/False
abbrev c49:=¬a27 v\/False
abbrev c51:=¬a93 v\/¬a87 v\/False
abbrev c54:=a86 v\/False
abbrev c56:=¬a95 v\/¬a87 v\/False
abbrev c59:=a95 v\/a97 v\/a98 v\/False
abbrev c61:=a14 v\/False
abbrev c63:=a89 v\/a97 v\/False
abbrev c65:=a89 v\/False
abbrev c73:=¬a89 v\/¬a19 v\/¬a9 v\/False
abbrev c79:=a10 v\/False
private abbrev c83 (v:Vars):Prop:=False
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
 b34:c34 v
 b36:c36 v
 b40:c40 v
 b46:c46 v
 b48:c48 v
 b50:c50 v
 b53:c53 v
 b60:c60 v
 b62:c62 v
 b64:c64 v
 b72:c72 v
 b74:c74 v
 b82:c82 v
private theorem aux34 (v:Vars):c34 v:=by
 classical
 by_contra bad
 simp only [c34,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a86 at h1;omega
 have r2:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h2;omega
 have r3:0<=v.x+(-1)*v.y:=by unfold a65 at h3;omega
 have r4:0<=v.l:=by unfold a21 at h4;omega
 have r5:0<=1+(-1)*v.b:=by unfold a8 at h5;omega
 have r6:0<=(-2)+v.e:=by unfold a3 at h6;omega
 have r7:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h7;omega
 have r8:0<=2*v.a+v.b:=by unfold a1 at h8;omega
 have r9:0<=(-2)+2*v.c+(-3)*v.d+(-2)*v.e+v.h+v.i+2*v.y+2*v.z+(-1)*v.A:=by unfold a92 at h9;omega
 have r10:0<=(-2)+v.f:=by unfold a93 at h10;omega
 have impossible:(0:ℤ)<=(-76132658):=by linear_combination r0+2*r1+135219883*r2+270439766*r3+9458*r4+11738635*r5+2*r6+127336888*r7+11738635*r8+135219883*r9+105510478*r10
 omega
private theorem aux36 (v:Vars):c36 v:=by
 classical
 by_contra bad
 simp only [c36,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.z+(-1)*v.B:=by unfold a73 at h1;omega
 have r2:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a65 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h5;omega
 have r6:0<=v.l:=by unfold a21 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a14 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a8 at h8;omega
 have r9:0<=(-2)+v.e:=by unfold a3 at h9;omega
 have r10:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h10;omega
 have r11:0<=2*v.a+v.b:=by unfold a1 at h11;omega
 have r12:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a86 at h12;omega
 have r13:0<=(-2)+v.f:=by unfold a93 at h13;omega
 have r14:0<=(-1)+v.i:=by unfold a94 at h14;omega
 have impossible:(0:ℤ)<=(-228397968):=by linear_combination 3*r0+540879532*r1+270439766*r2+270439766*r3+1081759064*r4+540879532*r5+28374*r6+270439766*r7+35215905*r8+6*r9+787670313*r10+305655671*r11+270439760*r12+46091668*r13+270439766*r14
 omega
private theorem aux40 (v:Vars):c40 v:=by
 classical
 by_contra bad
 simp only [c40,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=1+(-1)*v.f:=by unfold a93 at h0;omega
 have r1:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a81 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a80 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a78 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a73 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h7;omega
 have r8:0<=v.x+(-1)*v.y:=by unfold a65 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h9;omega
 have r10:0<=(-2)+(-2)*v.a+(-1)*v.b+v.m:=by unfold a27 at h10;omega
 have r11:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h11;omega
 have r12:0<=v.l:=by unfold a21 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a14 at h13;omega
 have r14:0<=v.h:=by unfold a7 at h14;omega
 have r15:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a6 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h18;omega
 have impossible:(0:ℤ)<=(-396680431):=by linear_combination 694207432*r0+2*r1+176530672*r2+88265336*r3+88265336*r4+364348856*r5+182174428*r6+182174428*r7+540879536*r8+270439768*r9+67609941*r10+67609941*r11+18916*r12+182174424*r13+4*r14+46954540*r15+46954540*r16+202829825*r17+436848206*r18
 omega
private theorem aux46 (v:Vars):c46 v:=by
 classical
 by_contra bad
 simp only [c46,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a85 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a73 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h4;omega
 have r5:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a59 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a58 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a55 at h7;omega
 have r8:0<=v.l:=by unfold a21 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a8 at h10;omega
 have r11:0<=(-2)+v.e:=by unfold a3 at h11;omega
 have r12:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a14 at h14;omega
 have r15:0<=(-1)+v.d+v.i+(-1)*v.x+v.z:=by unfold a86 at h15;omega
 have r16:0<=(-1)+v.i:=by unfold a94 at h16;omega
 have impossible:(0:ℤ)<=(-158597300):=by linear_combination r0+329858576*r1+211020956*r2+105510478*r3+105510478*r4+329858576*r5+164929288*r6+329858576*r7+9458*r8+187975122*r9+11738635*r10+23045836*r11+262556771*r12+94203279*r13+82464644*r14+59418808*r15+105510478*r16
 omega
private theorem aux48 (v:Vars):c48 v:=by
 classical
 by_contra bad
 simp only [c48,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a86 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a81 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a80 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a78 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a73 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h7;omega
 have r8:0<=v.l:=by unfold a21 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a13 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a8 at h10;omega
 have r11:0<=(-2)+v.e:=by unfold a3 at h11;omega
 have r12:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+v.i:=by unfold a94 at h14;omega
 have impossible:(0:ℤ)<=(-181643136):=by linear_combination r0+270439768*r1+164929288*r2+82464644*r3+82464644*r4+375950244*r5+187975122*r6+187975122*r7+9458*r8+187975122*r9+11738635*r10+187975124*r11+180092127*r12+11738635*r13+270439766*r14
 omega
private theorem aux50 (v:Vars):c50 v:=by
 classical
 by_contra bad
 simp only [c50,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=1+(-1)*v.f:=by unfold a93 at h0;omega
 have r1:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.i+(-1)*v.u+v.z:=by unfold a87 at h2;omega
 have r3:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a81 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a80 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a78 at h5;omega
 have r6:0<=v.x+(-1)*v.y:=by unfold a65 at h6;omega
 have r7:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h7;omega
 have r8:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a59 at h8;omega
 have r9:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a58 at h9;omega
 have r10:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a55 at h10;omega
 have r11:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h11;omega
 have r12:0<=v.m:=by unfold a23 at h12;omega
 have r13:0<=v.l:=by unfold a21 at h13;omega
 have r14:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h14;omega
 have r15:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a6 at h15;omega
 have r16:0<=v.a+(-1)*v.g:=by unfold a5 at h16;omega
 have r17:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h18;omega
 have impossible:(0:ℤ)<=(-259792818):=by linear_combination 817825930*r0+3*r1+728697700*r2+82621592*r3+41310796*r4+41310796*r5+811319304*r6+405659652*r7+728697700*r8+364348850*r9+728697700*r10+10327699*r11+10327699*r12+28374*r13+364348844*r14+70431810*r15+70431810*r16+293917040*r17+564185095*r18
 omega
private theorem aux53 (v:Vars):c53 v:=by
 classical
 by_contra bad
 simp only [c53,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h1;omega
 have r2:0<=v.c+(-2)*v.d+(-1)*v.u+v.x:=by unfold a85 at h2;omega
 have r3:0<=v.x+(-1)*v.y:=by unfold a65 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h4;omega
 have r5:0<=(-1)*v.a+v.v+(-1)*v.w:=by unfold a59 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.d+2*v.w:=by unfold a58 at h6;omega
 have r7:0<=(-1)*v.c+v.d+v.u+(-1)*v.v:=by unfold a55 at h7;omega
 have r8:0<=v.l:=by unfold a21 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a8 at h10;omega
 have r11:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=(-2)+v.e:=by unfold a3 at h12;omega
 have r13:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have impossible:(0:ℤ)<=(-93709378):=by linear_combination 2*r0+540879528*r1+58555938*r2+1023203126*r3+511601563*r4+58555938*r5+29277969*r6+58555938*r7+18916*r8+964647188*r9+23477270*r10+52755239*r11+935369223*r12+42789948*r13
 omega
private theorem aux60 (v:Vars):c60 v:=by
 classical
 by_contra bad
 simp only [c60,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.z+(-1)*v.B:=by unfold a73 at h1;omega
 have r2:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a65 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h5;omega
 have r6:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h6;omega
 have r7:0<=v.m:=by unfold a23 at h7;omega
 have r8:0<=v.l:=by unfold a21 at h8;omega
 have r9:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h9;omega
 have r10:0<=(-2)*v.e+v.f+v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a8 at h11;omega
 have r12:0<=v.h:=by unfold a7 at h12;omega
 have r13:0<=(-2)+v.e:=by unfold a3 at h13;omega
 have r14:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h14;omega
 have r15:0<=(-1)+2*v.a+v.b+2*v.d+v.e+(-1)*v.f+(-1)*v.h:=by unfold a14 at h15;omega
 have impossible:(0:ℤ)<=(-36249569):=by linear_combination 2*r0+540879528*r1+270439764*r2+270439764*r3+540879536*r4+270439768*r5+67609941*r6+67609941*r7+18916*r8+634788616*r9+234498226*r10+23477270*r11+59418808*r12+809868038*r13+207719234*r14+23477270*r15
 omega
private theorem aux62 (v:Vars):c62 v:=by
 classical
 by_contra bad
 simp only [c62,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-3)+v.c:=by unfold a98 at h0;omega
 have r1:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h1;omega
 have r2:0<=v.c+(-1)*v.e+v.z+(-1)*v.D:=by unfold a81 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.C+2*v.D:=by unfold a80 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.C:=by unfold a78 at h4;omega
 have r5:0<=v.z+(-1)*v.B:=by unfold a73 at h5;omega
 have r6:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h7;omega
 have r8:0<=v.x+(-1)*v.y:=by unfold a65 at h8;omega
 have r9:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h9;omega
 have r10:0<=v.l:=by unfold a21 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=v.h:=by unfold a7 at h12;omega
 have r13:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a6 at h13;omega
 have r14:0<=v.a+(-1)*v.g:=by unfold a5 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h16;omega
 have r17:0<=(-1)*v.A:=by unfold a97 at h17;omega
 have impossible:(0:ℤ)<=(-1185886073):=by linear_combination 2098728428*r0+5*r1+526839282*r2+263419641*r3+263419641*r4+1581944082*r5+790972041*r6+1845363723*r7+595614296*r8+297807148*r9+47290*r10+790972031*r11+1054391692*r12+117386350*r13+117386350*r14+673585681*r15+756584544*r16+1054391682*r17
 omega
private theorem aux64 (v:Vars):c64 v:=by
 classical
 by_contra bad
 simp only [c64,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+v.A:=by unfold a97 at h0;omega
 have r1:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a73 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h3;omega
 have r4:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h4;omega
 have r5:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h5;omega
 have r6:0<=v.m:=by unfold a23 at h6;omega
 have r7:0<=v.l:=by unfold a21 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a8 at h9;omega
 have r10:0<=2*v.a+v.b+2*v.d+v.g:=by unfold a6 at h10;omega
 have r11:0<=v.a+(-1)*v.g:=by unfold a5 at h11;omega
 have r12:0<=2*v.a+v.b:=by unfold a1 at h12;omega
 have r13:0<=(-1)+(-1)*v.d+(-1)*v.i+v.x+(-1)*v.z:=by unfold a89 at h13;omega
 have r14:0<=(-2)+v.f:=by unfold a93 at h14;omega
 have r15:0<=(-2)+v.d+v.e+(-1)*v.i+(-1)*v.y+(-1)*v.z:=by unfold a95 at h15;omega
 have impossible:(0:ℤ)<=(-280881657):=by linear_combination 2100454176*r0+4*r1+4200908352*r2+2100454176*r3+1018695112*r4+1050227088*r5+1050227088*r6+37832*r7+2100454168*r8+39071547*r9+15765986*r10+15765986*r11+23305561*r12+1081759072*r13+422041912*r14+2037390224*r15
 omega
private theorem aux72 (v:Vars):c72 v:=by
 classical
 by_contra bad
 simp only [c72,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h1;omega
 have r2:0<=v.x+(-1)*v.y:=by unfold a65 at h2;omega
 have r3:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h3;omega
 have r4:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h4;omega
 have r5:0<=v.m:=by unfold a23 at h5;omega
 have r6:0<=v.l:=by unfold a21 at h6;omega
 have r7:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h7;omega
 have r8:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a9 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a8 at h9;omega
 have r10:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=(-2)+v.e:=by unfold a3 at h11;omega
 have r12:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have impossible:(0:ℤ)<=(-122987347):=by linear_combination 2*r0+540879528*r1+1081759064*r2+540879532*r3+29277969*r4+29277969*r5+18916*r6+847535312*r7+117111876*r8+23477270*r9+23477270*r10+964647192*r11+101345886*r12
 omega
private theorem aux74 (v:Vars):c74 v:=by
 classical
 by_contra bad
 simp only [c74,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.z+(-1)*v.B:=by unfold a73 at h1;omega
 have r2:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h3;omega
 have r4:0<=v.x+(-1)*v.y:=by unfold a65 at h4;omega
 have r5:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h5;omega
 have r6:0<=1+4*v.i+(-1)*v.m:=by unfold a24 at h6;omega
 have r7:0<=v.m:=by unfold a23 at h7;omega
 have r8:0<=v.l:=by unfold a21 at h8;omega
 have r9:0<=(-1)*v.d+(-1)*v.e+v.f+(-1)*v.i:=by unfold a9 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a8 at h10;omega
 have r11:0<=(-2)+v.e:=by unfold a3 at h11;omega
 have r12:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+2*v.c+(-1)*v.d+(-1)*v.e+(-1)*v.f+v.h:=by unfold a10 at h14;omega
 have r15:0<=(-1)+(-1)*v.c+v.d+v.e:=by unfold a19 at h15;omega
 have impossible:(0:ℤ)<=(-115892335):=by linear_combination 2*r0+540879528*r1+270439764*r2+270439764*r3+540879536*r4+270439768*r5+187975121*r6+187975121*r7+18916*r8+481460720*r9+23477270*r10+59418820*r11+465694730*r12+23477270*r13+270439764*r14+422041904*r15
 omega
private theorem aux82 (v:Vars):c82 v:=by
 classical
 by_contra bad
 simp only [c82,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=902936985+(-23477270)*v.a+(-525113542)*v.c+532996539*v.d+270439764*v.e+(-105510478)*v.f+(-270439764)*v.i+(-9458)*v.l+(-270439768)*v.x+(-270439764)*v.z:=by unfold a91 at h0;omega
 have r1:0<=v.d+v.i+(-1)*v.x+v.z:=by unfold a89 at h1;omega
 have r2:0<=v.z+(-1)*v.B:=by unfold a73 at h2;omega
 have r3:0<=1+(-1)*v.A+2*v.B:=by unfold a72 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.A:=by unfold a70 at h4;omega
 have r5:0<=v.x+(-1)*v.y:=by unfold a65 at h5;omega
 have r6:0<=1+(-1)*v.d+(-1)*v.e+2*v.y:=by unfold a64 at h6;omega
 have r7:0<=v.l:=by unfold a21 at h7;omega
 have r8:0<=v.c+(-1)*v.d+(-1)*v.e:=by unfold a19 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-2)*v.d+(-1)*v.e+v.f+v.h:=by unfold a14 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a8 at h10;omega
 have r11:0<=(-8)+2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=(-2)+v.e:=by unfold a3 at h12;omega
 have r13:0<=(-4)+2*v.c+(-1)*v.d:=by unfold a2 at h13;omega
 have r14:0<=(-1)+v.i:=by unfold a94 at h14;omega
 have impossible:(0:ℤ)<=(-322107352):=by linear_combination 5*r0+1235086944*r1+117111876*r2+58555938*r3+58555938*r4+2587285784*r5+1293642892*r6+47290*r7+2353062032*r8+58555938*r9+58693175*r10+117249113*r11+2353062042*r12+136252839*r13+58555938*r14
 omega
theorem p32 (v:Vars) (_:Base v):c32 v:=by
 unfold c32 a17 a18 a25
 omega
theorem p33 (v:Vars) (_:Base v):c33 v:=by
 unfold c33 a21 a22 a26
 omega
theorem p38 (v:Vars) (_:Base v):c38 v:=by
 unfold c38 a1 a24 a27 a94
 omega
theorem p42 (v:Vars) (_:Base v):c42 v:=by
 unfold c42 a1 a14 a64 a72 a73 a78 a80 a81 a92 a94 a95
 omega
theorem p44 (v:Vars) (_:Base v):c44 v:=by
 unfold c44 a2 a69 a92 a95
 omega
theorem p52 (v:Vars) (_:Base v):c52 v:=by
 unfold c52 a86 a89
 omega
theorem p57 (v:Vars) (_:Base v):c57 v:=by
 unfold c57 a72 a96 a97
 omega
theorem p58 (v:Vars) (_:Base v):c58 v:=by
 unfold c58 a7 a19 a64 a70 a73 a95 a96 a98
 omega
theorem p80 (v:Vars) (_:Base v):c80 v:=by
 unfold c80 a7 a9 a10 a19 a94
 omega
theorem p37 (v:Vars) (b:Base v):c37 v:=by
 have:=b.b31
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b12
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b36
 classical
 by_contra bad
 simp_all only [c37,c31,c25,c24,c23,c21,c20,c12,c7,c2,c1,c0,c36,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p45 (v:Vars) (b:Base v):c45 v:=by
 have:=b.b31
 have:=b.b28
 have:=b.b27
 have:=b.b26
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b15
 have:=b.b12
 have:=b.b6
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b40
 have:=b.b0
 have:=p38 v b
 have:=p37 v b
 have:=b.b7
 have:=b.b2
 have:=b.b34
 have:=p42 v b
 have:=b.b22
 have:=p44 v b
 classical
 by_contra bad
 simp_all only [c45,c31,c28,c27,c26,c25,c24,c23,c21,c20,c15,c12,c6,c5,c4,c3,c1,c40,c0,c38,c37,c7,c2,c34,c42,c22,c44,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p47 (v:Vars) (b:Base v):c47 v:=by
 have:=b.b31
 have:=b.b29
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b19
 have:=b.b18
 have:=b.b17
 have:=b.b12
 have:=b.b9
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b46
 classical
 by_contra bad
 simp_all only [c47,c31,c29,c25,c24,c23,c19,c18,c17,c12,c9,c7,c2,c1,c0,c46,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p49 (v:Vars) (b:Base v):c49 v:=by
 have:=b.b31
 have:=p45 v b
 have:=b.b15
 have:=b.b0
 have:=p38 v b
 have:=p47 v b
 have:=b.b28
 have:=b.b27
 have:=b.b26
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b12
 have:=b.b9
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b48
 classical
 by_contra bad
 simp_all only [c49,c31,c45,c15,c0,c38,c47,c28,c27,c26,c25,c24,c23,c12,c9,c7,c2,c1,c48,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p51 (v:Vars) (b:Base v):c51 v:=by
 have:=b.b13
 have:=b.b12
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b31
 have:=b.b28
 have:=b.b27
 have:=b.b26
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b18
 have:=b.b17
 have:=b.b15
 have:=b.b14
 have:=b.b5
 have:=b.b4
 have:=b.b3
 have:=b.b1
 have:=b.b50
 have:=b.b11
 have:=b.b10
 have:=p32 v b
 classical
 by_contra bad
 simp_all only [c51,c13,c12,c33,c49,c16,c31,c28,c27,c26,c21,c20,c19,c18,c17,c15,c14,c5,c4,c3,c1,c50,c11,c10,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p54 (v:Vars) (b:Base v):c54 v:=by
 have:=b.b13
 have:=b.b12
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b31
 have:=p52 v b
 have:=b.b29
 have:=b.b21
 have:=b.b20
 have:=b.b19
 have:=b.b18
 have:=b.b17
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b53
 have:=b.b11
 have:=b.b10
 have:=p32 v b
 classical
 by_contra bad
 simp_all only [c54,c13,c12,c33,c49,c16,c31,c52,c29,c21,c20,c19,c18,c17,c7,c3,c2,c1,c53,c11,c10,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p56 (v:Vars) (b:Base v):c56 v:=by
 have:=b.b31
 have:=p54 v b
 have:=b.b23
 have:=b.b21
 have:=b.b12
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b22
 have:=p44 v b
 have:=p51 v b
 have:=b.b34
 classical
 by_contra bad
 simp_all only [c56,c31,c54,c23,c21,c12,c7,c2,c1,c0,c22,c44,c51,c34,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p59 (v:Vars) (b:Base v):c59 v:=by
 have:=b.b13
 have:=b.b12
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b24
 have:=p57 v b
 have:=b.b25
 have:=b.b23
 have:=b.b20
 have:=b.b6
 have:=p58 v b
 have:=b.b11
 have:=b.b10
 have:=p32 v b
 classical
 by_contra bad
 simp_all only [c59,c13,c12,c33,c49,c16,c24,c57,c25,c23,c20,c6,c58,c11,c10,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p61 (v:Vars) (b:Base v):c61 v:=by
 have:=b.b13
 have:=b.b12
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b31
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b15
 have:=b.b14
 have:=b.b9
 have:=b.b7
 have:=b.b6
 have:=b.b2
 have:=b.b1
 have:=b.b60
 have:=b.b11
 have:=b.b10
 have:=p32 v b
 classical
 by_contra bad
 simp_all only [c61,c13,c12,c33,c49,c16,c31,c25,c24,c23,c21,c20,c15,c14,c9,c7,c6,c2,c1,c60,c11,c10,c32,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p63 (v:Vars) (b:Base v):c63 v:=by
 have:=b.b30
 have:=p56 v b
 have:=p59 v b
 have:=b.b31
 have:=b.b28
 have:=b.b27
 have:=b.b26
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b12
 have:=p61 v b
 have:=b.b6
 have:=b.b5
 have:=b.b4
 have:=b.b0
 have:=b.b62
 classical
 by_contra bad
 simp_all only [c63,c30,c56,c59,c31,c28,c27,c26,c25,c24,c23,c21,c20,c12,c61,c6,c5,c4,c0,c62,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p65 (v:Vars) (b:Base v):c65 v:=by
 have:=b.b13
 have:=b.b12
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b10
 have:=p32 v b
 have:=p63 v b
 have:=b.b31
 have:=b.b25
 have:=b.b24
 have:=b.b20
 have:=b.b15
 have:=b.b14
 have:=b.b7
 have:=b.b5
 have:=b.b4
 have:=b.b0
 have:=b.b30
 have:=p51 v b
 have:=p56 v b
 have:=b.b64
 have:=b.b11
 classical
 by_contra bad
 simp_all only [c65,c13,c12,c33,c49,c16,c10,c32,c63,c31,c25,c24,c20,c15,c14,c7,c5,c4,c0,c30,c51,c56,c64,c11,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p73 (v:Vars) (b:Base v):c73 v:=by
 have:=b.b31
 have:=b.b21
 have:=b.b20
 have:=b.b15
 have:=b.b14
 have:=b.b12
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b72
 classical
 by_contra bad
 simp_all only [c73,c31,c21,c20,c15,c14,c12,c7,c3,c2,c1,c72,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p79 (v:Vars) (b:Base v):c79 v:=by
 have:=p65 v b
 have:=b.b31
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b15
 have:=b.b14
 have:=b.b12
 have:=b.b8
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b0
 have:=b.b74
 have:=p73 v b
 classical
 by_contra bad
 simp_all only [c79,c65,c31,c25,c24,c23,c21,c20,c15,c14,c12,c8,c7,c2,c1,c0,c74,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p83 (v:Vars) (b:Base v):c83 v:=by
 have:=b.b31
 have:=p65 v b
 have:=b.b25
 have:=b.b24
 have:=b.b23
 have:=b.b21
 have:=b.b20
 have:=b.b12
 have:=b.b13
 have:=p33 v b
 have:=p49 v b
 have:=b.b16
 have:=b.b10
 have:=p32 v b
 have:=b.b11
 have:=p61 v b
 have:=b.b7
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=p79 v b
 have:=b.b6
 have:=b.b15
 have:=b.b14
 have:=b.b72
 have:=p80 v b
 have:=b.b82
 simp_all only [c83,c31,c65,c25,c24,c23,c21,c20,c12,c13,c33,c49,c16,c10,c32,c11,c61,c7,c3,c2,c1,c79,c6,c15,c14,c72,c80,c82,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zp__10 zhk zhV zp__8 zhe zho zrat zsiteM zes zfo zg0 zpd zctr zhrd zhAc zbool_eat zhap zhcr zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-1)*zp__10))>=4))
  (h2:(zhk>=2))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=8))
  (h4:(((2*zhA)+((-2)*zp__8))>=0))
  (h5:(((2*zhA)+zp__7+(2*zp__10)+zp__8)>=0))
  (h6:(zhe>=0))
  (h7:(zp__7<=1))
  (h8:(((((-2)*zho)+((-2)*zhk)+(2*zhV)+((-2)*zp__10))>=0)\/((((-2)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+(2*zhV))>=0)))
  (h10:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+((-2)*zhk)+(2*zhV)+((-4)*zp__10))>=0)))
  (h12:(zrat<=1))
  (h13:((zrat=zsiteM)\/(((2*zp__10)+((-2)*zhpr)+(2*zhk))<=0)))
  (h14:(zes>=0))
  (h15:(zes<=((-1)+zsiteM)))
  (h16:(zfo>=0))
  (h17:(zfo<=(1+(4*zho))))
  (h18:((¬(zsiteM=1))\/(zfo>=(2+(2*zhA)+zp__7))))
  (h25:(((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))>=((2*zhA)+zp__7+zp__10+((-1)*((zp__7+zp__10)%2))))/\((¬(((zp__7+zp__10)%2)=1))\/((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))=((-1)+(2*zhA)+zp__7+zp__10)))))
  (h26:(((2*zhcr)>=(zhk+zp__10+((-1)*((zhk+zp__10)%2))))/\((¬(((zhk+zp__10)%2)=1))\/((2*zhcr)=((-1)+zhk+zp__10)))))
  (h27:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h28:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk)+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk))))))
  (h29:((((2*zhcr)=((2*zhap)+(4*zp__10)+((-2)*zhpr)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/(((2*zhcr)=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zho)+(2*zhgd)+(2*zp__10)))/\((2*zhcr)<=((2*zhap)+(4*zp__10)+((-2)*zhpr))))\/((((2*zho)+(2*zhgd)+((-2)*zp__10))=((2*zhap)+((-2)*zhpr)))/\(((2*zho)+(2*zhgd)+(2*zp__10))<=(2*zhcr))/\(((2*zho)+(2*zhgd)+((-2)*zp__10))<=((2*zhap)+((-2)*zhpr))))))
  : 0<=((-902936986)+(23477270*zhA)+(270439764*zho)+(105510478*zhV)+(525113542*zhpr)+((-532996539)*zp__10)+((-270439764)*zhk)+(270439764*zhgd)+(9458*zes)+(270439768*zhcr)):=by
  by_contra! bad
  let zd0:ℤ:=((zp__7+zctr)/2)
  let zd1:ℤ:=(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2)
  let zd2:ℤ:=((zp__7+zp__10)/2)
  let zd3:ℤ:=((zhk+zp__10)/2)
  let zd4:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd5:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd6:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd7:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zp__10,zhk,zhV,zp__8,zhe,zho,zrat,zsiteM,zes,zfo,zg0,zpd,zctr,zhrd,zhAc,zbool_eat,zd0,zhap,zd1,zd2,zhcr,zd3,zhgd,zd4,zd5,zd6,zd7⟩
  apply p83 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c8 a9 a10
    dsimp only [v]
    clear * - h8
    omega
  · unfold c9 a13 a14
    dsimp only [v]
    clear * - h10
    omega
  · unfold c10 a17
    dsimp only [v]
    clear * - h12
    omega
  · unfold c11 a18 a19
    dsimp only [v]
    clear * - h13
    omega
  · unfold c12 a21
    dsimp only [v]
    clear * - h14
    omega
  · unfold c13 a22
    dsimp only [v]
    clear * - h15
    omega
  · unfold c14 a23
    dsimp only [v]
    clear * - h16
    omega
  · unfold c15 a24
    dsimp only [v]
    clear * - h17
    omega
  · unfold c16 a25 a26 a27
    dsimp only [v]
    clear * - h18
    omega
  · unfold c17 a55
    dsimp only [v]
    clear * -
    omega
  · unfold c18 a58
    dsimp only [v]
    clear * -
    omega
  · unfold c19 a59
    dsimp only [v]
    clear * - h25
    omega
  · unfold c20 a64
    dsimp only [v]
    clear * -
    omega
  · unfold c21 a65
    dsimp only [v]
    clear * - h26
    omega
  · unfold c22 a69
    dsimp only [v]
    clear * -
    omega
  · unfold c23 a70
    dsimp only [v]
    clear * -
    omega
  · unfold c24 a72
    dsimp only [v]
    clear * -
    omega
  · unfold c25 a73
    dsimp only [v]
    clear * - h27
    omega
  · unfold c26 a78
    dsimp only [v]
    clear * -
    omega
  · unfold c27 a80
    dsimp only [v]
    clear * -
    omega
  · unfold c28 a81
    dsimp only [v]
    clear * - h28
    omega
  · unfold c29 a85 a86
    dsimp only [v]
    clear * - h29
    omega
  · unfold c30 a87 a89
    dsimp only [v]
    clear * - h29
    omega
  · unfold c31 a91
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux34 v
  ·exact aux36 v
  ·exact aux40 v
  ·exact aux46 v
  ·exact aux48 v
  ·exact aux50 v
  ·exact aux53 v
  ·exact aux60 v
  ·exact aux62 v
  ·exact aux64 v
  ·exact aux72 v
  ·exact aux74 v
  ·exact aux82 v
end SquareAPCompactx2both3
end
section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option Elab.async false
namespace SquareAPCompactx2c00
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
 F : ℤ
section
variable (v:Vars)
abbrev a1:=0<=2*v.a+v.b
abbrev a2:=0<=2*v.c+(-2)*v.d+v.e
abbrev a3:=0<=v.e
abbrev a4:=0<=2*v.a+v.b+4*v.f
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
abbrev a20:=0<=v.j
abbrev a21:=0<=(-1)*v.j+v.k
abbrev a22:=0<=1+(-1)*v.k
abbrev a23:=0<=(-2)*v.a+(-1)*v.b+v.k+v.l
abbrev a24:=0<=1+4*v.i+(-1)*v.l
abbrev a25:=0<=(-1)*v.k
abbrev a26:=0<=(-2)*v.a+(-1)*v.b+v.l
abbrev a27:=0<=(-4)*v.h+v.l
abbrev a28:=0<=4*v.h+(-4)*v.i+(-1)*v.k
abbrev a29:=0<=4*v.h+(-1)*v.l
abbrev a30:=0<=(-4)*v.h+4*v.i+v.k
abbrev a31:=0<=(-4)*v.i+(-1)*v.k+v.l
abbrev a32:=0<=4*v.i+v.k+(-1)*v.l
abbrev a33:=0<=v.m
abbrev a34:=0<=v.n
abbrev a43:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q
abbrev a44:=0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q
abbrev a45:=0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p
abbrev a47:=0<=4*v.a+2*v.b+(-1)*v.k+(-1)*v.l+4*v.n+(-2)*v.p
abbrev a48:=0<=2*v.a+v.b+(-4)*v.h+(-1)*v.m+4*v.n
abbrev a49:=0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p
abbrev a52:=0<=(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p
abbrev a53:=0<=(-1)*v.h+(-1)*v.n+v.p
abbrev a54:=0<=(-1)*v.e+(-1)*v.k+v.p
abbrev a56:=0<=v.e+(-1)*v.h+v.k+(-1)*v.n
abbrev a57:=0<=v.e+v.k+(-1)*v.p
abbrev a66:=0<=v.t
abbrev a67:=0<=v.b+v.q+(-2)*v.v
abbrev a68:=0<=1+(-1)*v.b+(-1)*v.q+2*v.v
abbrev a70:=0<=(-1)*v.b+(-1)*v.q+2*v.v
abbrev a73:=0<=(-1)+2*v.a+v.b+v.q+(-2)*v.t
abbrev a81:=0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z
abbrev a83:=0<=v.b+v.e+(-2)*v.A
abbrev a84:=0<=1+(-1)*v.b+(-1)*v.e+2*v.A
abbrev a85:=0<=(-1)*v.a+(-1)*v.c+v.d+v.z+(-1)*v.A
abbrev a86:=0<=(-1)*v.b+(-1)*v.e+2*v.A
abbrev a90:=0<=(-1)*v.i+(-1)*v.y+v.B
abbrev a93:=0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B
abbrev a94:=0<=v.h+(-1)*v.i+(-1)*v.C
abbrev a95:=0<=(-1)*v.h+v.i+v.C
abbrev a97:=0<=1+(-1)*v.C+2*v.D
abbrev a98:=0<=v.y+(-1)*v.D
abbrev a102:=0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.E
abbrev a103:=0<=v.e+(-1)*v.f+v.i+v.E
abbrev a105:=0<=1+(-1)*v.e+(-1)*v.E+2*v.F
abbrev a106:=0<=v.c+(-1)*v.d+v.y+(-1)*v.F
abbrev a107:=0<=(-1)*v.e+(-1)*v.E+2*v.F
abbrev a109:=0<=(-1)+(-2)*v.c+2*v.d+v.e+(-2)*v.y+v.E
abbrev a110:=0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y
abbrev a111:=0<=v.z
abbrev a112:=0<=(-1)*v.e+v.f+(-1)*v.E+v.F
abbrev a113:=0<=(-1)*v.h+v.i+(-1)*v.C+v.D
abbrev a114:=0<=(-2)+(-1)*v.F
abbrev a115:=0<=(-1)+v.h+(-1)*v.i
abbrev a116:=0<=(-2)+v.A
abbrev a117:=0<=(-2)+v.e+v.f+2*v.i+v.E+(-1)*v.F
abbrev a118:=0<=(-1)+(-2)*v.c+2*v.d+v.v
abbrev a119:=0<=(-1)+v.A
abbrev a120:=0<=(-1)+v.b+v.c+(-1)*v.d+v.k+(-1)*v.v+(-1)*v.A
abbrev c0:=a1 v\/False
abbrev c1:=a2 v\/False
abbrev c2:=a3 v\/False
abbrev c3:=a4 v\/False
abbrev c6:=a7 v\/False
abbrev c7:=a8 v\/False
abbrev c8:=a10 v\/False
abbrev c9:=a11 v\/False
abbrev c10:=a12 v\/a13 v\/False
abbrev c11:=a14 v\/a15 v\/False
abbrev c12:=a16 v\/a17 v\/False
abbrev c13:=a20 v\/False
abbrev c14:=a21 v\/False
abbrev c15:=a22 v\/False
abbrev c16:=a23 v\/False
abbrev c17:=a24 v\/False
abbrev c18:=¬a22 v\/a25 v\/a26 v\/False
abbrev c19:=a27 v\/a28 v\/False
abbrev c20:=a28 v\/a29 v\/False
abbrev c21:=a30 v\/a31 v\/False
abbrev c22:=a30 v\/a32 v\/False
abbrev c23:=a33 v\/False
abbrev c24:=a34 v\/False
abbrev c25:=a43 v\/a45 v\/False
abbrev c26:=a44 v\/a45 v\/False
abbrev c27:=a47 v\/a48 v\/a49 v\/False
abbrev c28:=a47 v\/a48 v\/False
abbrev c29:=a49 v\/a52 v\/False
abbrev c30:=a53 v\/a54 v\/False
abbrev c31:=a56 v\/a57 v\/False
abbrev c33:=a66 v\/False
abbrev c34:=a67 v\/False
abbrev c35:=a68 v\/False
abbrev c36:=¬a68 v\/a70 v\/a73 v\/False
abbrev c37:=a81 v\/False
abbrev c39:=a83 v\/False
abbrev c40:=a84 v\/False
abbrev c41:=a85 v\/False
abbrev c42:=a90 v\/False
abbrev c43:=¬a84 v\/a86 v\/a93 v\/False
abbrev c44:=a94 v\/False
abbrev c45:=a95 v\/False
abbrev c46:=a97 v\/False
abbrev c47:=a98 v\/False
abbrev c48:=a102 v\/False
abbrev c49:=a103 v\/False
abbrev c50:=a105 v\/False
abbrev c51:=a106 v\/False
abbrev c52:=¬a105 v\/a107 v\/a109 v\/False
abbrev c53:=a110 v\/False
abbrev c56:=¬a111 v\/¬a110 v\/¬a85 v\/¬a84 v\/¬a81 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a7 v\/¬a2 v\/a17 v\/False
abbrev c63:=¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a32 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a2 v\/a13 v\/a16 v\/a27 v\/False
abbrev c67:=¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a17 v\/¬a11 v\/¬a4 v\/¬a2 v\/a13 v\/a16 v\/a31 v\/False
abbrev c75:=¬a113 v\/¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a28 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a14 v\/¬a12 v\/¬a11 v\/¬a2 v\/a16 v\/False
abbrev c77:=¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a32 v\/¬a28 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a17 v\/¬a11 v\/¬a2 v\/a13 v\/a16 v\/False
abbrev c81:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a27 v\/¬a25 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a4 v\/a16 v\/a31 v\/a107 v\/a114 v\/False
abbrev c87:=¬a115 v\/¬a112 v\/¬a110 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a86 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a4 v\/¬a2 v\/¬a1 v\/a107 v\/a116 v\/False
abbrev c90:=¬a117 v\/¬a116 v\/¬a110 v\/¬a102 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a83 v\/¬a70 v\/¬a43 v\/¬a21 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a2 v\/¬a1 v\/a107 v\/a114 v\/a118 v\/False
abbrev c96:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a53 v\/¬a34 v\/¬a25 v\/¬a20 v\/¬a17 v\/¬a11 v\/¬a7 v\/¬a4 v\/¬a2 v\/a54 v\/a107 v\/a114 v\/False
abbrev c98:=¬a114 v\/¬a112 v\/¬a110 v\/¬a106 v\/¬a105 v\/¬a103 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a7 v\/¬a4 v\/¬a2 v\/False
abbrev c101:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a73 v\/¬a66 v\/¬a44 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a4 v\/¬a2 v\/a16 v\/False
abbrev c102:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a20 v\/¬a17 v\/¬a11 v\/¬a4 v\/¬a2 v\/a16 v\/a107 v\/False
abbrev c106:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a85 v\/¬a81 v\/¬a27 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a2 v\/a13 v\/False
abbrev c109:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a49 v\/¬a33 v\/¬a28 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a4 v\/a12 v\/a54 v\/False
abbrev c118:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a12 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/a16 v\/False
abbrev c120:=¬a115 v\/¬a111 v\/¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a81 v\/¬a56 v\/¬a34 v\/¬a25 v\/¬a20 v\/¬a16 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/False
abbrev c122:=¬a113 v\/¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a20 v\/¬a17 v\/¬a16 v\/¬a11 v\/¬a4 v\/¬a3 v\/¬a2 v\/a13 v\/False
abbrev c127:=¬a115 v\/¬a110 v\/¬a106 v\/¬a105 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a32 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a3 v\/¬a2 v\/False
abbrev c131:=¬a119 v\/¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a83 v\/¬a54 v\/¬a52 v\/¬a45 v\/¬a34 v\/¬a32 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a8 v\/¬a2 v\/False
abbrev c133:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a57 v\/¬a49 v\/¬a45 v\/¬a33 v\/¬a32 v\/¬a25 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a8 v\/¬a3 v\/¬a2 v\/a30 v\/False
abbrev c142:=¬a119 v\/¬a111 v\/¬a110 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a83 v\/¬a81 v\/¬a20 v\/¬a16 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/False
abbrev c144:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a93 v\/¬a90 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a7 v\/¬a3 v\/¬a2 v\/False
abbrev c147:=¬a110 v\/¬a85 v\/¬a84 v\/¬a81 v\/¬a32 v\/¬a26 v\/¬a22 v\/¬a20 v\/¬a16 v\/¬a12 v\/¬a11 v\/¬a3 v\/¬a2 v\/a13 v\/a17 v\/False
abbrev c149:=¬a116 v\/¬a110 v\/¬a106 v\/¬a105 v\/¬a103 v\/¬a83 v\/¬a53 v\/¬a45 v\/¬a34 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a8 v\/¬a1 v\/a16 v\/False
abbrev c153:=¬a120 v\/¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a70 v\/¬a43 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a7 v\/¬a2 v\/¬a1 v\/a107 v\/a114 v\/False
abbrev c155:=¬a119 v\/¬a117 v\/¬a113 v\/¬a110 v\/¬a106 v\/¬a105 v\/¬a103 v\/¬a98 v\/¬a95 v\/¬a83 v\/¬a53 v\/¬a45 v\/¬a34 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a1 v\/False
abbrev c160:=¬a120 v\/¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a70 v\/¬a43 v\/¬a32 v\/¬a26 v\/¬a22 v\/¬a20 v\/¬a13 v\/¬a11 v\/¬a8 v\/¬a4 v\/¬a2 v\/a12 v\/False
abbrev c162:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a30 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a10 v\/¬a4 v\/¬a2 v\/a12 v\/a116 v\/False
abbrev c167:=¬a119 v\/¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a83 v\/¬a56 v\/¬a48 v\/¬a45 v\/¬a33 v\/¬a32 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a8 v\/¬a4 v\/a47 v\/False
abbrev c169:=¬a119 v\/¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a85 v\/¬a84 v\/¬a81 v\/¬a32 v\/¬a26 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a2 v\/False
abbrev c173:=¬a115 v\/¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a84 v\/¬a32 v\/¬a26 v\/¬a22 v\/¬a20 v\/¬a17 v\/¬a3 v\/¬a2 v\/a119 v\/False
abbrev c177:=¬a112 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a84 v\/¬a29 v\/¬a26 v\/¬a22 v\/¬a20 v\/¬a12 v\/¬a2 v\/a16 v\/a31 v\/a119 v\/False
abbrev c54:=¬a85 v\/¬a84 v\/¬a2 v\/¬a1 v\/a111 v\/False
abbrev c58:=¬a105 v\/¬a102 v\/¬a24 v\/¬a23 v\/¬a22 v\/¬a4 v\/a112 v\/False
abbrev c60:=¬a30 v\/¬a29 v\/a32 v\/False
abbrev c62:=a27 v\/a29 v\/False
abbrev c65:=¬a31 v\/¬a29 v\/a28 v\/False
abbrev c69:=a31 v\/a32 v\/False
abbrev c70:=¬a110 v\/¬a106 v\/¬a105 v\/¬a103 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a15 v\/¬a11 v\/¬a8 v\/¬a7 v\/¬a4 v\/¬a2 v\/a14 v\/False
abbrev c72:=¬a98 v\/¬a97 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a17 v\/a12 v\/False
abbrev c73:=¬a97 v\/¬a94 v\/¬a30 v\/¬a25 v\/a113 v\/False
abbrev c83:=¬a113 v\/¬a109 v\/¬a102 v\/¬a98 v\/¬a95 v\/¬a28 v\/¬a21 v\/¬a20 v\/¬a14 v\/False
abbrev c85:=¬a97 v\/¬a94 v\/a113 v\/a115 v\/False
abbrev c89:=¬a112 v\/¬a103 v\/a107 v\/a117 v\/False
abbrev c92:=¬a118 v\/¬a67 v\/¬a44 v\/¬a25 v\/¬a17 v\/¬a14 v\/¬a11 v\/¬a2 v\/False
abbrev c94:=¬a54 v\/¬a45 v\/¬a17 v\/a16 v\/False
abbrev c111:=a28 v\/a30 v\/False
abbrev c112:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a30 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a17 v\/¬a13 v\/¬a11 v\/¬a4 v\/¬a2 v\/a12 v\/False
abbrev c114:=¬a53 v\/¬a47 v\/¬a45 v\/¬a31 v\/¬a17 v\/a12 v\/False
abbrev c116:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a70 v\/¬a43 v\/¬a32 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a13 v\/¬a10 v\/¬a8 v\/¬a4 v\/¬a2 v\/a16 v\/a118 v\/False
abbrev c124:=¬a110 v\/¬a85 v\/¬a84 v\/¬a81 v\/¬a25 v\/¬a24 v\/¬a23 v\/¬a20 v\/¬a16 v\/¬a14 v\/¬a12 v\/¬a11 v\/¬a3 v\/¬a2 v\/a17 v\/False
abbrev c126:=¬a57 v\/¬a53 v\/a56 v\/False
abbrev c137:=¬a109 v\/¬a102 v\/¬a98 v\/¬a97 v\/¬a95 v\/a13 v\/False
abbrev c138:=¬a110 v\/¬a107 v\/¬a106 v\/¬a103 v\/¬a98 v\/¬a97 v\/¬a95 v\/¬a57 v\/¬a32 v\/¬a25 v\/¬a23 v\/¬a20 v\/¬a16 v\/¬a12 v\/¬a11 v\/¬a4 v\/¬a2 v\/a45 v\/False
abbrev c140:=¬a112 v\/¬a111 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a81 v\/¬a20 v\/¬a13 v\/¬a10 v\/¬a7 v\/¬a4 v\/¬a2 v\/a119 v\/False
abbrev c146:=¬a24 v\/a25 v\/a32 v\/False
abbrev c151:=¬a83 v\/¬a67 v\/¬a44 v\/¬a17 v\/¬a14 v\/a25 v\/a120 v\/False
abbrev c159:=¬a15 v\/¬a13 v\/a12 v\/False
abbrev c166:=a54 v\/a57 v\/False
abbrev c171:=¬a112 v\/¬a111 v\/¬a110 v\/¬a106 v\/¬a103 v\/¬a86 v\/¬a85 v\/¬a81 v\/¬a20 v\/¬a10 v\/¬a4 v\/¬a2 v\/a119 v\/False
abbrev c175:=¬a32 v\/¬a28 v\/a29 v\/False
abbrev c184:=¬a113 v\/¬a98 v\/¬a95 v\/¬a93 v\/¬a90 v\/¬a84 v\/¬a31 v\/¬a29 v\/¬a26 v\/¬a12 v\/¬a10 v\/a16 v\/a25 v\/a119 v\/False
abbrev c57:=¬a13 v\/a17 v\/False
abbrev c61:=¬a29 v\/a32 v\/False
abbrev c64:=¬a25 v\/¬a12 v\/a13 v\/a16 v\/a27 v\/False
abbrev c66:=¬a31 v\/a28 v\/False
abbrev c68:=¬a93 v\/¬a25 v\/a13 v\/a16 v\/a31 v\/False
abbrev c71:=¬a25 v\/a14 v\/False
abbrev c74:=¬a30 v\/¬a25 v\/a113 v\/False
abbrev c76:=¬a93 v\/¬a25 v\/a16 v\/a32 v\/False
abbrev c78:=¬a93 v\/¬a25 v\/a13 v\/a16 v\/False
abbrev c84:=¬a113 v\/¬a109 v\/¬a28 v\/¬a14 v\/False
abbrev c86:=a113 v\/a115 v\/False
abbrev c88:=¬a115 v\/¬a86 v\/¬a17 v\/¬a14 v\/a107 v\/a116 v\/False
abbrev c95:=¬a54 v\/¬a45 v\/a16 v\/False
abbrev c97:=¬a25 v\/¬a17 v\/a54 v\/a107 v\/a114 v\/False
abbrev c99:=¬a114 v\/¬a112 v\/¬a13 v\/False
abbrev c103:=¬a25 v\/a16 v\/a107 v\/False
abbrev c107:=¬a25 v\/a13 v\/a16 v\/False
abbrev c110:=¬a107 v\/¬a49 v\/¬a28 v\/¬a25 v\/¬a17 v\/¬a14 v\/a12 v\/a54 v\/False
abbrev c113:=¬a107 v\/¬a30 v\/¬a25 v\/¬a17 v\/a12 v\/False
abbrev c115:=¬a45 v\/¬a25 v\/a12 v\/a16 v\/False
abbrev c117:=¬a25 v\/a12 v\/a16 v\/False
abbrev c119:=¬a25 v\/a16 v\/False
abbrev c121:=¬a115 v\/¬a56 v\/¬a25 v\/False
abbrev c123:=¬a113 v\/¬a17 v\/¬a16 v\/a13 v\/False
abbrev c125:=¬a25 v\/a17 v\/False
abbrev c130:=¬a115 v\/¬a52 v\/¬a45 v\/¬a32 v\/¬a25 v\/¬a12 v\/a119 v\/False
abbrev c132:=¬a115 v\/¬a107 v\/¬a52 v\/¬a45 v\/¬a32 v\/¬a25 v\/¬a12 v\/False
abbrev c134:=¬a115 v\/¬a107 v\/¬a45 v\/¬a32 v\/¬a25 v\/¬a12 v\/a30 v\/False
abbrev c136:=¬a25 v\/a13 v\/a32 v\/False
abbrev c139:=¬a25 v\/a13 v\/False
abbrev c143:=¬a119 v\/¬a16 v\/¬a13 v\/False
abbrev c145:=¬a25 v\/False
abbrev c148:=a17 v\/False
abbrev c150:=¬a116 v\/¬a45 v\/¬a14 v\/a16 v\/False
abbrev c152:=¬a44 v\/¬a14 v\/a120 v\/False
abbrev c154:=¬a86 v\/¬a14 v\/¬a13 v\/a16 v\/a45 v\/a107 v\/False
abbrev c156:=¬a119 v\/¬a86 v\/¬a14 v\/¬a13 v\/a107 v\/False
abbrev c158:=¬a17 v\/¬a13 v\/a12 v\/a119 v\/False
abbrev c161:=a12 v\/a45 v\/False
abbrev c163:=¬a30 v\/a12 v\/False
abbrev c165:=¬a47 v\/a12 v\/False
abbrev c168:=a12 v\/False
abbrev c170:=¬a119 v\/False
abbrev c172:=¬a86 v\/False
abbrev c174:=¬a115 v\/False
abbrev c176:=a29 v\/False
abbrev c178:=¬a93 v\/a16 v\/a31 v\/a119 v\/False
abbrev c185:=¬a93 v\/a16 v\/a119 v\/False
abbrev c187:=a16 v\/a119 v\/False
private abbrev c189 (v:Vars):Prop:=False
end
structure Base (v:Vars):Prop where
 b0:c0 v
 b1:c1 v
 b2:c2 v
 b3:c3 v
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
 b33:c33 v
 b34:c34 v
 b35:c35 v
 b36:c36 v
 b37:c37 v
 b39:c39 v
 b40:c40 v
 b41:c41 v
 b42:c42 v
 b43:c43 v
 b44:c44 v
 b45:c45 v
 b46:c46 v
 b47:c47 v
 b48:c48 v
 b49:c49 v
 b50:c50 v
 b51:c51 v
 b52:c52 v
 b53:c53 v
 b56:c56 v
 b63:c63 v
 b67:c67 v
 b75:c75 v
 b77:c77 v
 b81:c81 v
 b87:c87 v
 b90:c90 v
 b96:c96 v
 b98:c98 v
 b101:c101 v
 b102:c102 v
 b106:c106 v
 b109:c109 v
 b118:c118 v
 b120:c120 v
 b122:c122 v
 b127:c127 v
 b131:c131 v
 b133:c133 v
 b142:c142 v
 b144:c144 v
 b147:c147 v
 b149:c149 v
 b153:c153 v
 b155:c155 v
 b160:c160 v
 b162:c162 v
 b167:c167 v
 b169:c169 v
 b173:c173 v
 b177:c177 v
private theorem aux56 (v:Vars):c56 v:=by
 classical
 by_contra bad
 simp only [c56,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩
 have r0:0<=v.z:=by unfold a111 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=(-1)*v.a+(-1)*v.c+v.d+v.z+(-1)*v.A:=by unfold a85 at h2;omega
 have r3:0<=1+(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a84 at h3;omega
 have r4:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h4;omega
 have r5:0<=v.j:=by unfold a20 at h5;omega
 have r6:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h6;omega
 have r7:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.h:=by unfold a7 at h9;omega
 have r10:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h10;omega
 have r11:0<=(-1)+2*v.a+v.b+4*v.d+(-1)*v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h11;omega
 have impossible:(0:ℤ)<=(-3):=by linear_combination 686414598*r0+3*r1+90887340*r2+45443670*r3+777301938*r4+12120*r5+429631144*r6+414772910*r7+10394748*r8+40980184*r9+567548723*r10+55838418*r11
 omega
private theorem aux63 (v:Vars):c63 v:=by
 classical
 by_contra bad
 simp only [c63,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=v.y+(-1)*v.D:=by unfold a98 at h1;omega
 have r2:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h4;omega
 have r5:0<=(-1)*v.k:=by unfold a25 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h6;omega
 have r7:0<=v.j:=by unfold a20 at h7;omega
 have r8:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h12;omega
 have r13:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h13;omega
 have r14:0<=(-1)+4*v.h+(-1)*v.l:=by unfold a27 at h14;omega
 have impossible:(0:ℤ)<=(-80000557):=by linear_combination 8*r0+2072805168*r1+1036402584*r2+1036402584*r3+443750068*r4+1011997913*r5+568247845*r6+32320*r7+738597688*r8+27719328*r9+595967173*r10+543603552*r11+779018080*r12+240606604*r13+124497777*r14
 omega
private theorem aux67 (v:Vars):c67 v:=by
 classical
 by_contra bad
 simp only [c67,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=v.y+(-1)*v.D:=by unfold a98 at h1;omega
 have r2:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h4;omega
 have r5:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h5;omega
 have r6:0<=(-1)*v.k:=by unfold a25 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h7;omega
 have r8:0<=v.j:=by unfold a20 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h13;omega
 have r14:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h14;omega
 have r15:0<=(-1)+4*v.i+v.k+(-1)*v.l:=by unfold a31 at h15;omega
 have impossible:(0:ℤ)<=(-8407347):=by linear_combination r0+277753032*r1+138876516*r2+138876516*r3+9326193*r4+18652386*r5+69438258*r6+34719129*r7+4040*r8+50825452*r9+3464916*r10+79683304*r11+67950444*r12+97377260*r13+9326196*r14+34719129*r15
 omega
private theorem aux75 (v:Vars):c75 v:=by
 classical
 by_contra bad
 simp only [c75,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)*v.h+v.i+(-1)*v.C+v.D:=by unfold a113 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.y+(-1)*v.D:=by unfold a98 at h2;omega
 have r3:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h5;omega
 have r6:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h6;omega
 have r7:0<=4*v.h+(-4)*v.i+(-1)*v.k:=by unfold a28 at h7;omega
 have r8:0<=1+4*v.i+(-1)*v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h11;omega
 have r12:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have r15:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h15;omega
 have impossible:(0:ℤ)<=(-221435131):=by linear_combination 2827618760*r0+3*r1+4353104976*r2+762743108*r3+3590361868*r4+1787901519*r5+3575803038*r6+1777506771*r7+1777506771*r8+1777506771*r9+12120*r10+292131780*r11+2064875652*r12+10394748*r13+203851332*r14+984178236*r15
 omega
private theorem aux77 (v:Vars):c77 v:=by
 classical
 by_contra bad
 simp only [c77,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=v.y+(-1)*v.D:=by unfold a98 at h1;omega
 have r2:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h2;omega
 have r3:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h3;omega
 have r4:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h4;omega
 have r5:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h5;omega
 have r6:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h6;omega
 have r7:0<=4*v.h+(-4)*v.i+(-1)*v.k:=by unfold a28 at h7;omega
 have r8:0<=(-1)*v.k:=by unfold a25 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h13;omega
 have r14:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h14;omega
 have r15:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h15;omega
 have impossible:(0:ℤ)<=(-292421434):=by linear_combination r0+2827618760*r1+1413809380*r2+1413809380*r3+1284259057*r4+2568518114*r5+592502257*r6+239049912*r7+945954602*r8+592502257*r9+4040*r10+688291884*r11+3464916*r12+67950444*r13+97377260*r14+328059412*r15
 omega
private theorem aux81 (v:Vars):c81 v:=by
 classical
 by_contra bad
 simp only [c81,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-4)*v.h+v.l:=by unfold a27 at h4;omega
 have r5:0<=(-1)*v.k:=by unfold a25 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h7;omega
 have r8:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h11;omega
 have r12:0<=(-1)+4*v.i+v.k+(-1)*v.l:=by unfold a31 at h12;omega
 have r13:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h13;omega
 have r14:0<=1+v.F:=by unfold a114 at h14;omega
 have impossible:(0:ℤ)<=(-108440875):=by linear_combination 5008988808*r0+16*r1+4145610336*r2+3490092468*r3+163879467*r4+163879467*r5+64640*r6+738597688*r7+572438096*r8+55438656*r9+794036344*r10+655517916*r11+163879467*r12+1518896340*r13+2174414208*r14
 omega
private theorem aux87 (v:Vars):c87 v:=by
 classical
 by_contra bad
 simp only [c87,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+v.h+(-1)*v.i:=by unfold a115 at h0;omega
 have r1:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=v.y+(-1)*v.D:=by unfold a98 at h4;omega
 have r5:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h6;omega
 have r7:0<=(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a86 at h7;omega
 have r8:0<=v.j:=by unfold a20 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=2*v.a+v.b:=by unfold a1 at h13;omega
 have r14:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h14;omega
 have r15:0<=1+(-1)*v.A:=by unfold a116 at h15;omega
 have impossible:(0:ℤ)<=(-28):=by linear_combination 13859676*r0+1064121936*r1+4*r2+532060968*r3+1036402584*r4+518201292*r5+518201292*r6+13859664*r7+16160*r8+184649422*r9+319692194*r10+163600663*r11+341618622*r12+34908423*r13+532060968*r14+27719328*r15
 omega
private theorem aux90 (v:Vars):c90 v:=by
 classical
 by_contra bad
 simp only [c90,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-2)+v.e+v.f+2*v.i+v.E+(-1)*v.F:=by unfold a117 at h0;omega
 have r1:0<=(-2)+v.A:=by unfold a116 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=(-1)*v.e+v.f+(-1)*v.i+(-1)*v.E:=by unfold a102 at h3;omega
 have r4:0<=v.y+(-1)*v.D:=by unfold a98 at h4;omega
 have r5:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h6;omega
 have r7:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h7;omega
 have r8:0<=(-1)*v.b+(-1)*v.q+2*v.v:=by unfold a70 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a43 at h9;omega
 have r10:0<=(-1)*v.j+v.k:=by unfold a21 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h13;omega
 have r14:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h16;omega
 have r17:0<=1+v.F:=by unfold a114 at h17;omega
 have r18:0<=2*v.c+(-2)*v.d+(-1)*v.v:=by unfold a118 at h18;omega
 have impossible:(0:ℤ)<=(-78):=by linear_combination 859262294*r0+36*r1+6*r2+941222650*r3+1554603876*r4+777301938*r5+777301938*r6+18*r7+20789514*r8+20789514*r9+20789514*r10+20813754*r11+256184619*r12+479538291*r13+470848905*r14+297763629*r15+81960356*r16+1023183006*r17+41579028*r18
 omega
private theorem aux96 (v:Vars):c96 v:=by
 classical
 by_contra bad
 simp only [c96,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-1)*v.h+(-1)*v.n+v.p:=by unfold a53 at h4;omega
 have r5:0<=v.n:=by unfold a34 at h5;omega
 have r6:0<=(-1)*v.k:=by unfold a25 at h6;omega
 have r7:0<=v.j:=by unfold a20 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a7 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=(-1)+v.e+v.k+(-1)*v.p:=by unfold a54 at h13;omega
 have r14:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h14;omega
 have r15:0<=1+v.F:=by unfold a114 at h15;omega
 have impossible:(0:ℤ)<=(-85394887):=by linear_combination 554568833*r0+2*r1+518201292*r2+518201292*r3+92324717*r4+92324717*r5+92324717*r6+8080*r7+92324711*r8+6929832*r9+6*r10+99254543*r11+71554762*r12+92324717*r13+36367541*r14+36367541*r15
 omega
private theorem aux98 (v:Vars):c98 v:=by
 classical
 by_contra bad
 simp only [c98,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-2)+(-1)*v.F:=by unfold a114 at h0;omega
 have r1:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=1+(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a105 at h4;omega
 have r5:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h7;omega
 have r8:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a7 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have impossible:(0:ℤ)<=(-49027346):=by linear_combination 55957176*r0+462244116*r1+2*r2+518201292*r3+55957176*r4+518201292*r5+8080*r6+92324711*r7+92324717*r8+6929832*r9+6*r10+99254543*r11+163879479*r12
 omega
private theorem aux101 (v:Vars):c101 v:=by
 classical
 by_contra bad
 simp only [c101,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-1)+2*v.a+v.b+v.q+(-2)*v.t:=by unfold a73 at h4;omega
 have r5:0<=v.t:=by unfold a66 at h5;omega
 have r6:0<=2*v.a+v.b+4*v.d+(-2)*v.e+(-2)*v.h+v.k+(-1)*v.q:=by unfold a44 at h6;omega
 have r7:0<=1+(-1)*v.k:=by unfold a22 at h7;omega
 have r8:0<=v.j:=by unfold a20 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h9;omega
 have r10:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h13;omega
 have r14:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h14;omega
 have impossible:(0:ℤ)<=(-28237862):=by linear_combination 2072805168*r0+8*r1+2072805168*r2+2072805168*r3+27978579*r4+55957158*r5+27978579*r6+27978579*r7+32320*r8+397277423*r9+285363083*r10+27719328*r11+369039593*r12+571582131*r13+55957182*r14
 omega
private theorem aux102 (v:Vars):c102 v:=by
 classical
 by_contra bad
 simp only [c102,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=v.y+(-1)*v.D:=by unfold a98 at h4;omega
 have r5:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h6;omega
 have r7:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h7;omega
 have r8:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h13;omega
 have r14:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h14;omega
 have r15:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h15;omega
 have impossible:(0:ℤ)<=(-15187474):=by linear_combination 277753032*r0+r1+194754520*r2+236253776*r3+82998512*r4+41499256*r5+41499256*r6+9326193*r7+18652386*r8+4040*r9+50825452*r10+3464916*r11+44964175*r12+67950444*r13+9326196*r14+41499256*r15
 omega
private theorem aux106 (v:Vars):c106 v:=by
 classical
 by_contra bad
 simp only [c106,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a86 at h4;omega
 have r5:0<=(-1)*v.a+(-1)*v.c+v.d+v.z+(-1)*v.A:=by unfold a85 at h5;omega
 have r6:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h6;omega
 have r7:0<=(-4)*v.h+v.l:=by unfold a27 at h7;omega
 have r8:0<=(-1)*v.k:=by unfold a25 at h8;omega
 have r9:0<=1+4*v.i+(-1)*v.l:=by unfold a24 at h9;omega
 have r10:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h15;omega
 have r16:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h16;omega
 have impossible:(0:ℤ)<=(-16470408):=by linear_combination 138797344*r0+r1+138797344*r2+138797344*r3+60151651*r4+120303302*r5+120303302*r6+6994647*r7+1048618*r8+8043265*r9+1048618*r10+4040*r11+32173060*r12+3464916*r13+64665185*r14+67950444*r15+27978588*r16
 omega
private theorem aux109 (v:Vars):c109 v:=by
 classical
 by_contra bad
 simp only [c109,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a49 at h4;omega
 have r5:0<=v.m:=by unfold a33 at h5;omega
 have r6:0<=4*v.h+(-4)*v.i+(-1)*v.k:=by unfold a28 at h6;omega
 have r7:0<=(-1)*v.k:=by unfold a25 at h7;omega
 have r8:0<=1+4*v.i+(-1)*v.l:=by unfold a24 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=(-1)+2*v.d+(-1)*v.f+v.i:=by unfold a12 at h15;omega
 have r16:0<=(-1)+v.e+v.k+(-1)*v.p:=by unfold a54 at h16;omega
 have impossible:(0:ℤ)<=(-57078223):=by linear_combination r0+129550323*r1+259100646*r2+129550323*r3+33975222*r4+33975222*r5+9992964*r6+93343377*r7+35385897*r8+1410675*r9+4040*r10+60151651*r11+35777381*r12+3464916*r13+99002464*r14+27978591*r15+67950444*r16
 omega
private theorem aux118 (v:Vars):c118 v:=by
 classical
 by_contra bad
 simp only [c118,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=v.j:=by unfold a20 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h5;omega
 have r6:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h6;omega
 have r7:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=v.i:=by unfold a8 at h9;omega
 have r10:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h12;omega
 have impossible:(0:ℤ)<=(-28237862):=by linear_combination 2072805168*r0+8*r1+2072805168*r2+2072805168*r3+32320*r4+341320265*r5+285363083*r6+55957158*r7+27719328*r8+55957158*r9+369039593*r10+571582131*r11+55957182*r12
 omega
private theorem aux120 (v:Vars):c120 v:=by
 classical
 by_contra bad
 simp only [c120,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+v.h+(-1)*v.i:=by unfold a115 at h0;omega
 have r1:0<=v.z:=by unfold a111 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.y+(-1)*v.D:=by unfold a98 at h3;omega
 have r4:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h5;omega
 have r6:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h6;omega
 have r7:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a56 at h7;omega
 have r8:0<=v.n:=by unfold a34 at h8;omega
 have r9:0<=(-1)*v.k:=by unfold a25 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=v.i:=by unfold a8 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h15;omega
 have impossible:(0:ℤ)<=(-115980313):=by linear_combination 156670840*r0+184649422*r1+r2+74451224*r3+37225612*r4+37225612*r5+184649422*r6+368440776*r7+368440776*r8+368440776*r9+4040*r10+248995548*r11+3464916*r12+193896452*r13+3464916*r14+73002993*r15
 omega
private theorem aux122 (v:Vars):c122 v:=by
 classical
 by_contra bad
 simp only [c122,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)*v.h+v.i+(-1)*v.C+v.D:=by unfold a113 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.y+(-1)*v.D:=by unfold a98 at h2;omega
 have r3:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h3;omega
 have r4:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h4;omega
 have r5:0<=v.j:=by unfold a20 at h5;omega
 have r6:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h6;omega
 have r7:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h7;omega
 have r8:0<=1+(-1)*v.b:=by unfold a11 at h8;omega
 have r9:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h9;omega
 have r10:0<=v.e:=by unfold a3 at h10;omega
 have r11:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h11;omega
 have r12:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h12;omega
 have impossible:(0:ℤ)<=(-15090926):=by linear_combination 172733764*r0+2*r1+518201292*r2+172733764*r3+345467528*r4+8080*r5+92324711*r6+231122061*r7+6929832*r8+99254543*r9+490222713*r10+135900888*r11+194754520*r12
 omega
private theorem aux127 (v:Vars):c127 v:=by
 classical
 by_contra bad
 simp only [c127,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+v.h+(-1)*v.i:=by unfold a115 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=1+(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a105 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=v.y+(-1)*v.D:=by unfold a98 at h5;omega
 have r6:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h7;omega
 have r8:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h8;omega
 have r9:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h9;omega
 have r10:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h10;omega
 have r11:0<=(-1)*v.k:=by unfold a25 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.k+v.l:=by unfold a23 at h12;omega
 have r13:0<=v.j:=by unfold a20 at h13;omega
 have r14:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=v.e:=by unfold a3 at h16;omega
 have r17:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h17;omega
 have impossible:(0:ℤ)<=(-167065586):=by linear_combination 300080824*r0+r1+194754520*r2+97377260*r3+97377260*r4+600161648*r5+300080824*r6+300080824*r7+267907761*r8+535815522*r9+264442845*r10+528885690*r11+264442845*r12+4040*r13+360232472*r14+3464916*r15+328059412*r16+67950444*r17
 omega
private theorem aux131 (v:Vars):c131 v:=by
 classical
 by_contra bad
 simp only [c131,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+v.A:=by unfold a119 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h5;omega
 have r6:0<=(-1)*v.e+(-1)*v.k+v.p:=by unfold a54 at h6;omega
 have r7:0<=(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p:=by unfold a52 at h7;omega
 have r8:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a45 at h8;omega
 have r9:0<=v.n:=by unfold a34 at h9;omega
 have r10:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h13;omega
 have r14:0<=1+(-1)*v.b:=by unfold a11 at h14;omega
 have r15:0<=v.i:=by unfold a8 at h15;omega
 have r16:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h16;omega
 have impossible:(0:ℤ)<=(-99254547):=by linear_combination 791740908*r0+r1+129550323*r2+259100646*r3+129550323*r4+395870454*r5+3464916*r6+73287748*r7+150040412*r8+293150992*r9+73287748*r10+293150992*r11+4040*r12+392405535*r13+399335370*r14+228804866*r15+35777381*r16
 omega
private theorem aux133 (v:Vars):c133 v:=by
 classical
 by_contra bad
 simp only [c133,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=v.e+v.k+(-1)*v.p:=by unfold a57 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+(-4)*v.h+v.k+v.l+(-1)*v.m+2*v.p:=by unfold a49 at h5;omega
 have r6:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a45 at h6;omega
 have r7:0<=v.m:=by unfold a33 at h7;omega
 have r8:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h8;omega
 have r9:0<=(-1)*v.k:=by unfold a25 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h11;omega
 have r12:0<=1+(-1)*v.b:=by unfold a11 at h12;omega
 have r13:0<=v.i:=by unfold a8 at h13;omega
 have r14:0<=v.e:=by unfold a3 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h15;omega
 have r16:0<=(-1)+4*v.h+(-4)*v.i+(-1)*v.k:=by unfold a30 at h16;omega
 have impossible:(0:ℤ)<=(-143110581):=by linear_combination r0+129550323*r1+259100646*r2+129550323*r3+143110580*r4+146575496*r5+150040412*r6+146575496*r7+146575496*r8+439726488*r9+4040*r10+392405535*r11+3464916*r12+521955858*r13+249294958*r14+35777381*r15+146575496*r16
 omega
private theorem aux142 (v:Vars):c142 v:=by
 classical
 by_contra bad
 simp only [c142,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+v.A:=by unfold a119 at h0;omega
 have r1:0<=v.z:=by unfold a111 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.y+(-1)*v.D:=by unfold a98 at h3;omega
 have r4:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h4;omega
 have r5:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h5;omega
 have r6:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h6;omega
 have r7:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h7;omega
 have r8:0<=v.j:=by unfold a20 at h8;omega
 have r9:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h9;omega
 have r10:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=v.i:=by unfold a8 at h12;omega
 have r13:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h13;omega
 have r14:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h14;omega
 have impossible:(0:ℤ)<=(-10095345):=by linear_combination 101571744*r0+184649422*r1+r2+74451224*r3+37225612*r4+37225612*r5+50785872*r6+184649422*r7+4040*r8+143110580*r9+105884968*r10+54250788*r11+37225612*r12+3464916*r13+178887961*r14
 omega
private theorem aux144 (v:Vars):c144 v:=by
 classical
 by_contra bad
 simp only [c144,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h4;omega
 have r5:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h5;omega
 have r6:0<=v.j:=by unfold a20 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h7;omega
 have r8:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h8;omega
 have r9:0<=1+(-1)*v.b:=by unfold a11 at h9;omega
 have r10:0<=v.h:=by unfold a7 at h10;omega
 have r11:0<=v.e:=by unfold a3 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have impossible:(0:ℤ)<=(-95789628):=by linear_combination 457609732*r0+r1+457609732*r2+457609732*r3+99254543*r4+198509086*r5+4040*r6+95789627*r7+167065585*r8+3464916*r9+71275958*r10+27978588*r11+103588423*r12
 omega
private theorem aux147 (v:Vars):c147 v:=by
 classical
 by_contra bad
 simp only [c147,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=(-1)*v.a+(-1)*v.c+v.d+v.z+(-1)*v.A:=by unfold a85 at h1;omega
 have r2:0<=1+(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a84 at h2;omega
 have r3:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h3;omega
 have r4:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h4;omega
 have r5:0<=(-2)*v.a+(-1)*v.b+v.l:=by unfold a26 at h5;omega
 have r6:0<=1+(-1)*v.k:=by unfold a22 at h6;omega
 have r7:0<=v.j:=by unfold a20 at h7;omega
 have r8:0<=(-2)*v.e+v.f+v.h:=by unfold a16 at h8;omega
 have r9:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h9;omega
 have r10:0<=1+(-1)*v.b:=by unfold a11 at h10;omega
 have r11:0<=v.e:=by unfold a3 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=(-1)+2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a13 at h13;omega
 have r14:0<=(-1)+2*v.a+v.b+4*v.d+(-1)*v.e+(-1)*v.f+(-1)*v.h:=by unfold a17 at h14;omega
 have impossible:(0:ℤ)<=(-97377261):=by linear_combination r0+259100646*r1+129550323*r2+259100646*r3+114402433*r4+114402433*r5+114402433*r6+4040*r7+150040412*r8+457609732*r9+3464916*r10+478099824*r11+67950444*r12+97377260*r13+247417672*r14
 omega
private theorem aux149 (v:Vars):c149 v:=by
 classical
 by_contra bad
 simp only [c149,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-2)+v.A:=by unfold a116 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=1+(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a105 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h5;omega
 have r6:0<=(-1)*v.h+(-1)*v.n+v.p:=by unfold a53 at h6;omega
 have r7:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a45 at h7;omega
 have r8:0<=v.n:=by unfold a34 at h8;omega
 have r9:0<=1+(-1)*v.k:=by unfold a22 at h9;omega
 have r10:0<=v.j:=by unfold a20 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=v.i:=by unfold a8 at h14;omega
 have r15:0<=2*v.a+v.b:=by unfold a1 at h15;omega
 have r16:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h16;omega
 have impossible:(0:ℤ)<=(-1262051784):=by linear_combination 1528082254*r0+2*r1+518201292*r2+259100646*r3+259100646*r4+764041127*r5+927920594*r6+927920594*r7+927920594*r8+927920594*r9+8080*r10+1020245305*r11+71554762*r12+770970959*r13+259100646*r14+99254543*r15+163879473*r16
 omega
private theorem aux153 (v:Vars):c153 v:=by
 classical
 by_contra bad
 simp only [c153,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩
 have r0:0<=(-1)+v.b+v.c+(-1)*v.d+v.k+(-1)*v.v+(-1)*v.A:=by unfold a120 at h0;omega
 have r1:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a86 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.q+2*v.v:=by unfold a70 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a43 at h7;omega
 have r8:0<=1+(-1)*v.k:=by unfold a22 at h8;omega
 have r9:0<=v.j:=by unfold a20 at h9;omega
 have r10:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h10;omega
 have r11:0<=1+(-1)*v.b:=by unfold a11 at h11;omega
 have r12:0<=v.h:=by unfold a7 at h12;omega
 have r13:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h13;omega
 have r14:0<=2*v.a+v.b:=by unfold a1 at h14;omega
 have r15:0<=(-1)+v.e+v.E+(-2)*v.F:=by unfold a107 at h15;omega
 have r16:0<=1+v.F:=by unfold a114 at h16;omega
 have impossible:(0:ℤ)<=(-85394881):=by linear_combination 184649422*r0+859262288*r1+2*r2+518201292*r3+518201292*r4+92324711*r5+92324711*r6+92324711*r7+92324711*r8+8080*r9+184649428*r10+6929832*r11+6*r12+163879479*r13+99254543*r14+341060996*r15+341060996*r16
 omega
private theorem aux155 (v:Vars):c155 v:=by
 classical
 by_contra bad
 simp only [c155,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)+v.A:=by unfold a119 at h0;omega
 have r1:0<=(-2)+v.e+v.f+2*v.i+v.E+(-1)*v.F:=by unfold a117 at h1;omega
 have r2:0<=(-1)*v.h+v.i+(-1)*v.C+v.D:=by unfold a113 at h2;omega
 have r3:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h3;omega
 have r4:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h4;omega
 have r5:0<=1+(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a105 at h5;omega
 have r6:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h6;omega
 have r7:0<=v.y+(-1)*v.D:=by unfold a98 at h7;omega
 have r8:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h8;omega
 have r9:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h9;omega
 have r10:0<=(-1)*v.h+(-1)*v.n+v.p:=by unfold a53 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a45 at h11;omega
 have r12:0<=v.n:=by unfold a34 at h12;omega
 have r13:0<=1+(-1)*v.k:=by unfold a22 at h13;omega
 have r14:0<=v.j:=by unfold a20 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h15;omega
 have r16:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h16;omega
 have r17:0<=1+(-1)*v.b:=by unfold a11 at h17;omega
 have r18:0<=2*v.a+v.b:=by unfold a1 at h18;omega
 have impossible:(0:ℤ)<=(-47696667):=by linear_combination 1665398854*r0+63480782*r1+109252982*r2+2*r3+408948310*r4+236214546*r5+172733764*r6+109252982*r7+109252982*r8+832699427*r9+668819948*r10+668819948*r11+668819948*r12+668819948*r13+8080*r14+761144659*r15+126181253*r16+839629259*r17+99254543*r18
 omega
private theorem aux160 (v:Vars):c160 v:=by
 classical
 by_contra bad
 simp only [c160,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_⟩
 have r0:0<=(-1)+v.b+v.c+(-1)*v.d+v.k+(-1)*v.v+(-1)*v.A:=by unfold a120 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a86 at h5;omega
 have r6:0<=(-1)*v.b+(-1)*v.q+2*v.v:=by unfold a70 at h6;omega
 have r7:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+2*v.e+2*v.h+(-1)*v.k+v.q:=by unfold a43 at h7;omega
 have r8:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.l:=by unfold a26 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a22 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=v.i:=by unfold a8 at h14;omega
 have r15:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h15;omega
 have r16:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h16;omega
 have r17:0<=(-1)+2*v.d+(-1)*v.f+v.i:=by unfold a12 at h17;omega
 have impossible:(0:ℤ)<=(-17304512):=by linear_combination 92324714*r0+r1+129550323*r2+259100646*r3+129550323*r4+46162357*r5+46162357*r6+46162357*r7+25392933*r8+25392933*r9+71555290*r10+4040*r11+92324714*r12+3464916*r13+27978588*r14+75020206*r15+81939738*r16+3*r17
 omega
private theorem aux162 (v:Vars):c162 v:=by
 classical
 by_contra bad
 simp only [c162,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩
 have r0:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h0;omega
 have r1:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a86 at h4;omega
 have r5:0<=(-4)*v.h+4*v.i+v.k:=by unfold a30 at h5;omega
 have r6:0<=1+(-1)*v.k:=by unfold a22 at h6;omega
 have r7:0<=v.j:=by unfold a20 at h7;omega
 have r8:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h8;omega
 have r9:0<=(-2)*v.c+2*v.d+v.f+(-1)*v.h:=by unfold a13 at h9;omega
 have r10:0<=v.b:=by unfold a10 at h10;omega
 have r11:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h11;omega
 have r12:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h12;omega
 have r13:0<=(-1)+2*v.d+(-1)*v.f+v.i:=by unfold a12 at h13;omega
 have r14:0<=1+(-1)*v.A:=by unfold a116 at h14;omega
 have impossible:(0:ℤ)<=(-14851183):=by linear_combination r0+129550323*r1+259100646*r2+129550323*r3+24531048*r4+13127409*r5+13127409*r6+4040*r7+84682699*r8+32173063*r9+21066132*r10+88147615*r11+67950444*r12+77040687*r13+49062096*r14
 omega
private theorem aux167 (v:Vars):c167 v:=by
 classical
 by_contra bad
 simp only [c167,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)+v.A:=by unfold a119 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=(-1)*v.e+(-1)*v.E+2*v.F:=by unfold a107 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=v.b+v.e+(-2)*v.A:=by unfold a83 at h5;omega
 have r6:0<=v.e+(-1)*v.h+v.k+(-1)*v.n:=by unfold a56 at h6;omega
 have r7:0<=2*v.a+v.b+(-4)*v.h+(-1)*v.m+4*v.n:=by unfold a48 at h7;omega
 have r8:0<=2*v.a+v.b+4*v.d+(-2)*v.e+v.k+(-1)*v.p:=by unfold a45 at h8;omega
 have r9:0<=v.m:=by unfold a33 at h9;omega
 have r10:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h10;omega
 have r11:0<=1+(-1)*v.k:=by unfold a22 at h11;omega
 have r12:0<=v.j:=by unfold a20 at h12;omega
 have r13:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h13;omega
 have r14:0<=2*v.c+(-2)*v.d+(-1)*v.f+v.h:=by unfold a14 at h14;omega
 have r15:0<=1+(-1)*v.b:=by unfold a11 at h15;omega
 have r16:0<=v.i:=by unfold a8 at h16;omega
 have r17:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h17;omega
 have r18:0<=(-1)+(-4)*v.a+(-2)*v.b+v.k+v.l+(-4)*v.n+2*v.p:=by unfold a47 at h18;omega
 have impossible:(0:ℤ)<=(-114415405):=by linear_combination 1097409288*r0+4*r1+518201292*r2+1036402584*r3+518201292*r4+548704644*r5+35604420*r6+137176158*r7+256550106*r8+137176158*r9+128275053*r10+548704632*r11+16160*r12+441199528*r13+143109524*r14+562564308*r15+5101080*r16+317883034*r17+128275053*r18
 omega
private theorem aux169 (v:Vars):c169 v:=by
 classical
 by_contra bad
 simp only [c169,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
 have r0:0<=(-1)+v.A:=by unfold a119 at h0;omega
 have r1:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=(-1)*v.a+(-1)*v.c+v.d+v.z+(-1)*v.A:=by unfold a85 at h5;omega
 have r6:0<=1+(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a84 at h6;omega
 have r7:0<=v.c+(-2)*v.d+v.e+v.i+v.y+(-1)*v.z:=by unfold a81 at h7;omega
 have r8:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h8;omega
 have r9:0<=(-2)*v.a+(-1)*v.b+v.l:=by unfold a26 at h9;omega
 have r10:0<=1+(-1)*v.k:=by unfold a22 at h10;omega
 have r11:0<=v.j:=by unfold a20 at h11;omega
 have r12:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h12;omega
 have r13:0<=1+(-1)*v.b:=by unfold a11 at h13;omega
 have r14:0<=2*v.a+v.b+4*v.f:=by unfold a4 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h15;omega
 have impossible:(0:ℤ)<=(-5281286):=by linear_combination 55957176*r0+194754520*r1+r2+194754520*r3+194754520*r4+64346126*r5+4194475*r6+64346126*r7+15037912*r8+15037912*r9+15037912*r10+4040*r11+60151648*r12+31443504*r13+50675891*r14+67950444*r15
 omega
private theorem aux173 (v:Vars):c173 v:=by
 classical
 by_contra bad
 simp only [c173,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)+v.h+(-1)*v.i:=by unfold a115 at h0;omega
 have r1:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h1;omega
 have r2:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h2;omega
 have r3:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h3;omega
 have r4:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h4;omega
 have r5:0<=v.y+(-1)*v.D:=by unfold a98 at h5;omega
 have r6:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h6;omega
 have r7:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h7;omega
 have r8:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h8;omega
 have r9:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h9;omega
 have r10:0<=1+(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a84 at h10;omega
 have r11:0<=4*v.i+v.k+(-1)*v.l:=by unfold a32 at h11;omega
 have r12:0<=(-2)*v.a+(-1)*v.b+v.l:=by unfold a26 at h12;omega
 have r13:0<=1+(-1)*v.k:=by unfold a22 at h13;omega
 have r14:0<=v.j:=by unfold a20 at h14;omega
 have r15:0<=(-2)*v.a+(-1)*v.b+(-4)*v.d+v.e+v.f+v.h:=by unfold a17 at h15;omega
 have r16:0<=v.e:=by unfold a3 at h16;omega
 have r17:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h17;omega
 have r18:0<=(-1)*v.A:=by unfold a119 at h18;omega
 have impossible:(0:ℤ)<=(-1):=by linear_combination 202703564*r0+194754520*r1+r2+194754520*r3+194754520*r4+931117552*r5+465558776*r6+465558776*r7+433385713*r8+866771426*r9+3464916*r10+167065585*r11+167065585*r12+167065585*r13+4040*r14+262855212*r15+234147068*r16+67950444*r17+6929832*r18
 omega
private theorem aux177 (v:Vars):c177 v:=by
 classical
 by_contra bad
 simp only [c177,not_or,not_not] at bad
 rcases bad with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,_⟩
 have r0:0<=(-1)*v.e+v.f+(-1)*v.E+v.F:=by unfold a112 at h0;omega
 have r1:0<=(-1)+(-6929832)*v.a+(-330655408)*v.c+515304830*v.d+(-128102095)*v.e+(-262855212)*v.f+(-259100646)*v.i+(-4040)*v.j+(-259100646)*v.y:=by unfold a110 at h1;omega
 have r2:0<=v.c+(-1)*v.d+v.y+(-1)*v.F:=by unfold a106 at h2;omega
 have r3:0<=v.e+(-1)*v.f+v.i+v.E:=by unfold a103 at h3;omega
 have r4:0<=v.y+(-1)*v.D:=by unfold a98 at h4;omega
 have r5:0<=1+(-1)*v.C+2*v.D:=by unfold a97 at h5;omega
 have r6:0<=(-1)*v.h+v.i+v.C:=by unfold a95 at h6;omega
 have r7:0<=(-1)+2*v.a+v.b+2*v.d+(-1)*v.e+(-2)*v.B:=by unfold a93 at h7;omega
 have r8:0<=(-1)*v.i+(-1)*v.y+v.B:=by unfold a90 at h8;omega
 have r9:0<=1+(-1)*v.b+(-1)*v.e+2*v.A:=by unfold a84 at h9;omega
 have r10:0<=4*v.h+(-1)*v.l:=by unfold a29 at h10;omega
 have r11:0<=(-2)*v.a+(-1)*v.b+v.l:=by unfold a26 at h11;omega
 have r12:0<=1+(-1)*v.k:=by unfold a22 at h12;omega
 have r13:0<=v.j:=by unfold a20 at h13;omega
 have r14:0<=(-2)*v.d+v.f+(-1)*v.i:=by unfold a12 at h14;omega
 have r15:0<=2*v.c+(-2)*v.d+v.e:=by unfold a2 at h15;omega
 have r16:0<=(-1)+2*v.e+(-1)*v.f+(-1)*v.h:=by unfold a16 at h16;omega
 have r17:0<=(-1)+4*v.i+v.k+(-1)*v.l:=by unfold a31 at h17;omega
 have r18:0<=(-1)*v.A:=by unfold a119 at h18;omega
 have impossible:(0:ℤ)<=(-198509090):=by linear_combination 194754520*r0+r1+194754520*r2+194754520*r3+873701264*r4+436850632*r5+436850632*r6+404677569*r7+809355138*r8+3464916*r9+167749425*r10+401212653*r11+233463228*r12+4040*r13+497002280*r14+67950444*r15+234147068*r16+233463228*r17+6929832*r18
 omega
theorem p54 (v:Vars) (_:Base v):c54 v:=by
 unfold c54 a1 a2 a84 a85 a111
 omega
theorem p58 (v:Vars) (_:Base v):c58 v:=by
 unfold c58 a4 a22 a23 a24 a102 a105 a112
 omega
theorem p60 (v:Vars) (_:Base v):c60 v:=by
 unfold c60 a29 a30 a32
 omega
theorem p62 (v:Vars) (_:Base v):c62 v:=by
 unfold c62 a27 a29
 omega
theorem p65 (v:Vars) (_:Base v):c65 v:=by
 unfold c65 a28 a29 a31
 omega
theorem p69 (v:Vars) (_:Base v):c69 v:=by
 unfold c69 a31 a32
 omega
theorem p70 (v:Vars) (_:Base v):c70 v:=by
 unfold c70 a2 a4 a7 a8 a11 a14 a15 a20 a23 a24 a25 a103 a105 a106 a110
 omega
theorem p72 (v:Vars) (_:Base v):c72 v:=by
 unfold c72 a12 a17 a90 a93 a95 a97 a98
 omega
theorem p73 (v:Vars) (_:Base v):c73 v:=by
 unfold c73 a25 a30 a94 a97 a113
 omega
theorem p83 (v:Vars) (_:Base v):c83 v:=by
 unfold c83 a14 a20 a21 a28 a95 a98 a102 a109 a113
 omega
theorem p85 (v:Vars) (_:Base v):c85 v:=by
 unfold c85 a94 a97 a113 a115
 omega
theorem p89 (v:Vars) (_:Base v):c89 v:=by
 unfold c89 a103 a107 a112 a117
 omega
theorem p92 (v:Vars) (_:Base v):c92 v:=by
 unfold c92 a2 a11 a14 a17 a25 a44 a67 a118
 omega
theorem p94 (v:Vars) (_:Base v):c94 v:=by
 unfold c94 a16 a17 a45 a54
 omega
theorem p111 (v:Vars) (_:Base v):c111 v:=by
 unfold c111 a28 a30
 omega
theorem p112 (v:Vars) (_:Base v):c112 v:=by
 unfold c112 a2 a4 a11 a12 a13 a17 a20 a23 a24 a25 a30 a103 a106 a107 a110
 omega
theorem p114 (v:Vars) (_:Base v):c114 v:=by
 unfold c114 a12 a17 a31 a45 a47 a53
 omega
theorem p116 (v:Vars) (_:Base v):c116 v:=by
 unfold c116 a2 a4 a8 a10 a13 a16 a20 a23 a25 a32 a43 a70 a103 a106 a107 a110 a118
 omega
theorem p124 (v:Vars) (_:Base v):c124 v:=by
 unfold c124 a2 a3 a11 a12 a14 a16 a17 a20 a23 a24 a25 a81 a84 a85 a110
 omega
theorem p126 (v:Vars) (_:Base v):c126 v:=by
 unfold c126 a53 a56 a57
 omega
theorem p137 (v:Vars) (_:Base v):c137 v:=by
 unfold c137 a13 a95 a97 a98 a102 a109
 omega
theorem p138 (v:Vars) (_:Base v):c138 v:=by
 unfold c138 a2 a4 a11 a12 a16 a20 a23 a25 a32 a45 a57 a95 a97 a98 a103 a106 a107 a110
 omega
theorem p140 (v:Vars) (_:Base v):c140 v:=by
 unfold c140 a2 a4 a7 a10 a13 a20 a81 a86 a103 a106 a110 a111 a112 a119
 omega
theorem p146 (v:Vars) (_:Base v):c146 v:=by
 unfold c146 a24 a25 a32
 omega
theorem p151 (v:Vars) (_:Base v):c151 v:=by
 unfold c151 a14 a17 a25 a44 a67 a83 a120
 omega
theorem p159 (v:Vars) (_:Base v):c159 v:=by
 unfold c159 a12 a13 a15
 omega
theorem p166 (v:Vars) (_:Base v):c166 v:=by
 unfold c166 a54 a57
 omega
theorem p171 (v:Vars) (_:Base v):c171 v:=by
 unfold c171 a2 a4 a10 a20 a81 a85 a86 a103 a106 a110 a111 a112 a119
 omega
theorem p175 (v:Vars) (_:Base v):c175 v:=by
 unfold c175 a28 a29 a32
 omega
theorem p184 (v:Vars) (_:Base v):c184 v:=by
 unfold c184 a10 a12 a16 a25 a26 a29 a31 a84 a90 a93 a95 a98 a113 a119
 omega
theorem p57 (v:Vars) (b:Base v):c57 v:=by
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b37
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b6
 have:=b.b56
 classical
 by_contra bad
 simp_all only [c57,c41,c40,c1,c0,c54,c53,c37,c13,c12,c9,c6,c56,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p61 (v:Vars) (b:Base v):c61 v:=by
 have:=b.b22
 have:=p60 v b
 classical
 by_contra bad
 simp_all only [c61,c22,c60,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p64 (v:Vars) (b:Base v):c64 v:=by
 have:=p62 v b
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b16
 have:=b.b13
 have:=b.b9
 have:=b.b3
 have:=b.b1
 have:=b.b63
 have:=p61 v b
 classical
 by_contra bad
 simp_all only [c64,c62,c53,c47,c46,c45,c16,c13,c9,c3,c1,c63,c61,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p66 (v:Vars) (b:Base v):c66 v:=by
 have:=b.b20
 have:=p65 v b
 classical
 by_contra bad
 simp_all only [c66,c20,c65,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p68 (v:Vars) (b:Base v):c68 v:=by
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=b.b16
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b3
 have:=b.b1
 have:=b.b67
 classical
 by_contra bad
 simp_all only [c68,c53,c47,c46,c45,c42,c16,c13,c12,c9,c3,c1,c67,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p71 (v:Vars) (b:Base v):c71 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b50
 have:=b.b49
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=b.b11
 have:=b.b9
 have:=b.b7
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=p70 v b
 classical
 by_contra bad
 simp_all only [c71,c53,c51,c50,c49,c17,c16,c13,c11,c9,c7,c6,c3,c1,c70,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p74 (v:Vars) (b:Base v):c74 v:=by
 have:=b.b46
 have:=b.b44
 have:=p73 v b
 classical
 by_contra bad
 simp_all only [c74,c46,c44,c73,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p76 (v:Vars) (b:Base v):c76 v:=by
 have:=b.b46
 have:=b.b44
 have:=b.b22
 have:=p73 v b
 have:=b.b53
 have:=b.b47
 have:=b.b45
 have:=b.b42
 have:=p69 v b
 have:=p66 v b
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=p71 v b
 have:=b.b12
 have:=p72 v b
 have:=b.b9
 have:=b.b1
 have:=b.b75
 classical
 by_contra bad
 simp_all only [c76,c46,c44,c22,c73,c53,c47,c45,c42,c69,c66,c17,c16,c13,c71,c12,c72,c9,c1,c75,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p78 (v:Vars) (b:Base v):c78 v:=by
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p76 v b
 have:=b.b16
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b3
 have:=b.b1
 have:=b.b67
 have:=p66 v b
 have:=b.b77
 classical
 by_contra bad
 simp_all only [c78,c53,c47,c46,c45,c42,c76,c16,c13,c12,c9,c3,c1,c67,c66,c77,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p84 (v:Vars) (b:Base v):c84 v:=by
 have:=b.b48
 have:=b.b47
 have:=b.b45
 have:=b.b14
 have:=b.b13
 have:=p83 v b
 classical
 by_contra bad
 simp_all only [c84,c48,c47,c45,c14,c13,c83,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p86 (v:Vars) (b:Base v):c86 v:=by
 have:=b.b46
 have:=b.b44
 have:=p85 v b
 classical
 by_contra bad
 simp_all only [c86,c46,c44,c85,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p88 (v:Vars) (b:Base v):c88 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b49
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b13
 have:=b.b1
 have:=b.b0
 have:=b.b87
 classical
 by_contra bad
 simp_all only [c88,c50,c48,c17,c16,c15,c3,c58,c53,c49,c47,c46,c45,c13,c1,c0,c87,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p95 (v:Vars) (b:Base v):c95 v:=by
 have:=b.b12
 have:=p94 v b
 classical
 by_contra bad
 simp_all only [c95,c12,c94,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p97 (v:Vars) (b:Base v):c97 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b30
 have:=b.b24
 have:=b.b13
 have:=b.b9
 have:=b.b6
 have:=b.b1
 have:=b.b96
 classical
 by_contra bad
 simp_all only [c97,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c30,c24,c13,c9,c6,c1,c96,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p99 (v:Vars) (b:Base v):c99 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b50
 have:=b.b49
 have:=b.b13
 have:=b.b9
 have:=b.b6
 have:=b.b3
 have:=b.b1
 have:=b.b98
 have:=p57 v b
 classical
 by_contra bad
 simp_all only [c99,c53,c51,c50,c49,c13,c9,c6,c3,c1,c98,c57,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p103 (v:Vars) (b:Base v):c103 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b46
 have:=b.b44
 have:=b.b40
 have:=b.b47
 have:=b.b45
 have:=b.b42
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=b.b102
 have:=b.b43
 have:=p71 v b
 have:=p89 v b
 have:=b.b39
 have:=b.b35
 have:=b.b33
 have:=b.b52
 have:=p137 v b
 have:=p99 v b
 have:=p97 v b
 have:=p94 v b
 have:=b.b26
 have:=b.b101
 have:=b.b36
 have:=b.b25
 have:=b.b14
 have:=b.b0
 have:=b.b34
 have:=p92 v b
 have:=b.b90
 have:=p88 v b
 have:=p85 v b
 have:=p84 v b
 have:=b.b19
 have:=b.b20
 have:=p65 v b
 have:=b.b81
 classical
 by_contra bad
 simp_all only [c103,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c46,c44,c40,c47,c45,c42,c13,c12,c9,c1,c102,c43,c71,c89,c39,c35,c33,c52,c137,c99,c97,c94,c26,c101,c36,c25,c14,c0,c34,c92,c90,c88,c85,c84,c19,c20,c65,c81,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p107 (v:Vars) (b:Base v):c107 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b40
 have:=p78 v b
 have:=b.b43
 have:=b.b41
 have:=b.b37
 have:=b.b10
 have:=p64 v b
 have:=b.b13
 have:=b.b9
 have:=b.b1
 have:=b.b106
 classical
 by_contra bad
 simp_all only [c107,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c40,c78,c43,c41,c37,c10,c64,c13,c9,c1,c106,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p110 (v:Vars) (b:Base v):c110 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b23
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=b.b9
 have:=b.b3
 have:=b.b109
 classical
 by_contra bad
 simp_all only [c110,c53,c51,c49,c23,c17,c16,c13,c9,c3,c109,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p113 (v:Vars) (b:Base v):c113 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=b.b10
 have:=b.b9
 have:=b.b3
 have:=b.b1
 have:=p112 v b
 classical
 by_contra bad
 simp_all only [c113,c53,c51,c49,c17,c16,c13,c10,c9,c3,c1,c112,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p115 (v:Vars) (b:Base v):c115 v:=by
 have:=b.b12
 have:=p94 v b
 have:=b.b30
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b13
 have:=b.b10
 have:=b.b9
 have:=b.b6
 have:=b.b1
 have:=b.b98
 have:=p97 v b
 have:=p113 v b
 have:=b.b21
 have:=p114 v b
 have:=b.b41
 have:=b.b40
 have:=b.b0
 have:=p54 v b
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p72 v b
 have:=b.b43
 have:=b.b37
 have:=b.b8
 have:=p140 v b
 have:=b.b39
 have:=p166 v b
 have:=p126 v b
 have:=b.b23
 have:=b.b22
 have:=p71 v b
 have:=b.b7
 have:=b.b167
 have:=p111 v b
 have:=p110 v b
 have:=b.b27
 classical
 by_contra bad
 simp_all only [c115,c12,c94,c30,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c13,c10,c9,c6,c1,c98,c97,c113,c21,c114,c41,c40,c0,c54,c47,c46,c45,c42,c72,c43,c37,c8,c140,c39,c166,c126,c23,c22,c71,c7,c167,c111,c110,c27,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p117 (v:Vars) (b:Base v):c117 v:=by
 have:=b.b35
 have:=b.b53
 have:=p103 v b
 have:=b.b51
 have:=b.b49
 have:=p115 v b
 have:=b.b25
 have:=b.b12
 have:=p113 v b
 have:=b.b22
 have:=b.b16
 have:=b.b13
 have:=b.b10
 have:=b.b8
 have:=b.b7
 have:=b.b3
 have:=b.b1
 have:=b.b34
 have:=b.b26
 have:=p71 v b
 have:=b.b9
 have:=p92 v b
 have:=p116 v b
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b15
 have:=p58 v b
 have:=b.b33
 have:=b.b101
 have:=b.b36
 classical
 by_contra bad
 simp_all only [c117,c35,c53,c103,c51,c49,c115,c25,c12,c113,c22,c16,c13,c10,c8,c7,c3,c1,c34,c26,c71,c9,c92,c116,c50,c48,c17,c15,c58,c33,c101,c36,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p119 (v:Vars) (b:Base v):c119 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b13
 have:=b.b12
 have:=p107 v b
 have:=p117 v b
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b118
 classical
 by_contra bad
 simp_all only [c119,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c13,c12,c107,c117,c9,c7,c1,c118,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p121 (v:Vars) (b:Base v):c121 v:=by
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b37
 have:=b.b24
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b120
 have:=p119 v b
 classical
 by_contra bad
 simp_all only [c121,c41,c40,c1,c0,c54,c53,c47,c46,c45,c37,c24,c13,c9,c7,c3,c120,c119,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p123 (v:Vars) (b:Base v):c123 v:=by
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b13
 have:=b.b9
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b122
 classical
 by_contra bad
 simp_all only [c123,c53,c47,c46,c45,c13,c9,c3,c2,c1,c122,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p125 (v:Vars) (b:Base v):c125 v:=by
 have:=b.b53
 have:=b.b41
 have:=b.b40
 have:=b.b37
 have:=b.b17
 have:=b.b16
 have:=b.b13
 have:=b.b12
 have:=p71 v b
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b9
 have:=b.b6
 have:=b.b56
 have:=b.b10
 have:=b.b2
 have:=p124 v b
 classical
 by_contra bad
 simp_all only [c125,c53,c41,c40,c37,c17,c16,c13,c12,c71,c1,c0,c54,c9,c6,c56,c10,c2,c124,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p130 (v:Vars) (b:Base v):c130 v:=by
 have:=b.b40
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b37
 have:=b.b13
 have:=b.b8
 have:=p171 v b
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=b.b9
 have:=b.b2
 have:=b.b127
 have:=b.b43
 classical
 by_contra bad
 simp_all only [c130,c40,c50,c48,c17,c16,c15,c3,c58,c41,c1,c0,c54,c53,c51,c49,c37,c13,c8,c171,c47,c46,c45,c42,c9,c2,c127,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p132 (v:Vars) (b:Base v):c132 v:=by
 have:=p121 v b
 have:=b.b31
 have:=p126 v b
 have:=p130 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b39
 have:=b.b24
 have:=b.b15
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b131
 have:=b.b30
 classical
 by_contra bad
 simp_all only [c132,c121,c31,c126,c130,c53,c51,c49,c39,c24,c15,c13,c9,c7,c1,c131,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p134 (v:Vars) (b:Base v):c134 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=p121 v b
 have:=b.b31
 have:=p132 v b
 have:=b.b29
 have:=b.b23
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b2
 have:=b.b1
 have:=b.b133
 classical
 by_contra bad
 simp_all only [c134,c53,c51,c49,c121,c31,c132,c29,c23,c13,c9,c7,c2,c1,c133,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p136 (v:Vars) (b:Base v):c136 v:=by
 have:=b.b46
 have:=b.b44
 have:=b.b22
 have:=p73 v b
 have:=p107 v b
 have:=p123 v b
 have:=p125 v b
 classical
 by_contra bad
 simp_all only [c136,c46,c44,c22,c73,c107,c123,c125,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p139 (v:Vars) (b:Base v):c139 v:=by
 have:=b.b53
 have:=b.b50
 have:=b.b48
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=p137 v b
 have:=b.b52
 have:=b.b51
 have:=b.b49
 have:=b.b13
 have:=p125 v b
 have:=p107 v b
 have:=b.b9
 have:=b.b3
 have:=b.b2
 have:=b.b1
 have:=b.b122
 have:=p86 v b
 have:=p121 v b
 have:=b.b31
 have:=p136 v b
 have:=b.b16
 have:=b.b10
 have:=p74 v b
 have:=p134 v b
 have:=p138 v b
 classical
 by_contra bad
 simp_all only [c139,c53,c50,c48,c47,c46,c45,c137,c52,c51,c49,c13,c125,c107,c9,c3,c2,c1,c122,c86,c121,c31,c136,c16,c10,c74,c134,c138,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p143 (v:Vars) (b:Base v):c143 v:=by
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b39
 have:=b.b37
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b142
 classical
 by_contra bad
 simp_all only [c143,c41,c40,c1,c0,c54,c53,c47,c46,c45,c39,c37,c13,c9,c7,c3,c142,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p145 (v:Vars) (b:Base v):c145 v:=by
 have:=b.b40
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b37
 have:=b.b13
 have:=p139 v b
 have:=b.b8
 have:=b.b6
 have:=p119 v b
 have:=p143 v b
 have:=p140 v b
 have:=b.b42
 have:=p125 v b
 have:=b.b9
 have:=b.b2
 have:=b.b144
 have:=b.b43
 classical
 by_contra bad
 simp_all only [c145,c40,c50,c48,c17,c16,c15,c3,c58,c41,c1,c0,c54,c53,c51,c49,c37,c13,c139,c8,c6,c119,c143,c140,c42,c125,c9,c2,c144,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p148 (v:Vars) (b:Base v):c148 v:=by
 have:=b.b53
 have:=b.b41
 have:=b.b40
 have:=b.b37
 have:=b.b17
 have:=p125 v b
 have:=p146 v b
 have:=b.b15
 have:=b.b18
 have:=b.b13
 have:=b.b12
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b9
 have:=b.b6
 have:=b.b56
 have:=b.b10
 have:=b.b2
 have:=b.b147
 classical
 by_contra bad
 simp_all only [c148,c53,c41,c40,c37,c17,c125,c146,c15,c18,c13,c12,c1,c0,c54,c9,c6,c56,c10,c2,c147,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p150 (v:Vars) (b:Base v):c150 v:=by
 have:=b.b53
 have:=b.b51
 have:=b.b50
 have:=b.b49
 have:=b.b39
 have:=b.b24
 have:=b.b15
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b7
 have:=b.b0
 have:=b.b149
 have:=p94 v b
 have:=b.b30
 classical
 by_contra bad
 simp_all only [c150,c53,c51,c50,c49,c39,c24,c15,c13,c12,c9,c7,c0,c149,c94,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p152 (v:Vars) (b:Base v):c152 v:=by
 have:=b.b39
 have:=b.b34
 have:=p148 v b
 have:=p145 v b
 have:=p151 v b
 classical
 by_contra bad
 simp_all only [c152,c39,c34,c148,c145,c151,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p154 (v:Vars) (b:Base v):c154 v:=by
 have:=b.b26
 have:=p152 v b
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b35
 have:=b.b33
 have:=b.b13
 have:=b.b12
 have:=b.b9
 have:=b.b1
 have:=b.b101
 have:=b.b36
 have:=b.b25
 have:=b.b6
 have:=b.b0
 have:=b.b98
 have:=b.b153
 classical
 by_contra bad
 simp_all only [c154,c26,c152,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c35,c33,c13,c12,c9,c1,c101,c36,c25,c6,c0,c98,c153,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p156 (v:Vars) (b:Base v):c156 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b49
 have:=p89 v b
 have:=b.b53
 have:=b.b51
 have:=b.b47
 have:=b.b45
 have:=b.b39
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b46
 have:=b.b37
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b142
 have:=p154 v b
 have:=p57 v b
 have:=p94 v b
 have:=b.b30
 have:=b.b24
 have:=b.b155
 have:=p150 v b
 have:=b.b87
 have:=p86 v b
 classical
 by_contra bad
 simp_all only [c156,c50,c48,c17,c16,c15,c3,c58,c49,c89,c53,c51,c47,c45,c39,c41,c40,c1,c0,c54,c46,c37,c13,c9,c7,c142,c154,c57,c94,c30,c24,c155,c150,c87,c86,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p158 (v:Vars) (b:Base v):c158 v:=by
 have:=b.b40
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b37
 have:=b.b13
 have:=b.b8
 have:=b.b6
 have:=p140 v b
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p72 v b
 have:=b.b43
 classical
 by_contra bad
 simp_all only [c158,c40,c50,c48,c17,c16,c15,c3,c58,c41,c1,c0,c54,c53,c51,c49,c37,c13,c8,c6,c140,c47,c46,c45,c42,c72,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p161 (v:Vars) (b:Base v):c161 v:=by
 have:=b.b39
 have:=b.b34
 have:=b.b26
 have:=b.b10
 have:=p57 v b
 have:=p159 v b
 have:=b.b11
 have:=p145 v b
 have:=p151 v b
 have:=b.b53
 have:=b.b40
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p72 v b
 have:=b.b43
 have:=p158 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b37
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b142
 have:=p154 v b
 have:=b.b51
 have:=b.b49
 have:=b.b35
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=p58 v b
 have:=b.b33
 have:=b.b101
 have:=b.b36
 have:=b.b25
 have:=p146 v b
 have:=b.b18
 have:=b.b160
 classical
 by_contra bad
 simp_all only [c161,c39,c34,c26,c10,c57,c159,c11,c145,c151,c53,c40,c47,c46,c45,c42,c72,c43,c158,c41,c1,c0,c54,c37,c13,c9,c7,c3,c142,c154,c51,c49,c35,c50,c48,c17,c16,c15,c58,c33,c101,c36,c25,c146,c18,c160,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p163 (v:Vars) (b:Base v):c163 v:=by
 have:=b.b10
 have:=p57 v b
 have:=p158 v b
 have:=b.b40
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p72 v b
 have:=b.b43
 have:=p159 v b
 have:=b.b11
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b15
 have:=b.b13
 have:=b.b8
 have:=b.b3
 have:=b.b1
 have:=p161 v b
 have:=b.b41
 have:=b.b0
 have:=p54 v b
 have:=b.b39
 have:=b.b37
 have:=b.b9
 have:=b.b7
 have:=b.b142
 have:=p150 v b
 have:=b.b162
 have:=p156 v b
 classical
 by_contra bad
 simp_all only [c163,c10,c57,c158,c40,c47,c46,c45,c42,c72,c43,c159,c11,c53,c51,c49,c15,c13,c8,c3,c1,c161,c41,c0,c54,c39,c37,c9,c7,c142,c150,c162,c156,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p165 (v:Vars) (b:Base v):c165 v:=by
 have:=p161 v b
 have:=p163 v b
 have:=b.b21
 have:=b.b10
 have:=p57 v b
 have:=p114 v b
 have:=p158 v b
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b39
 have:=b.b37
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b142
 have:=p95 v b
 have:=b.b30
 classical
 by_contra bad
 simp_all only [c165,c161,c163,c21,c10,c57,c114,c158,c41,c40,c1,c0,c54,c53,c47,c46,c45,c39,c37,c13,c9,c7,c3,c142,c95,c30,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p168 (v:Vars) (b:Base v):c168 v:=by
 have:=b.b10
 have:=p57 v b
 have:=p158 v b
 have:=b.b53
 have:=b.b40
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=p72 v b
 have:=b.b43
 have:=p159 v b
 have:=b.b11
 have:=p156 v b
 have:=b.b51
 have:=b.b49
 have:=b.b39
 have:=p161 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b37
 have:=b.b13
 have:=b.b9
 have:=b.b7
 have:=b.b3
 have:=b.b142
 have:=p95 v b
 have:=p166 v b
 have:=b.b30
 have:=p126 v b
 have:=p165 v b
 have:=b.b28
 have:=b.b23
 have:=p163 v b
 have:=b.b22
 have:=b.b15
 have:=b.b167
 classical
 by_contra bad
 simp_all only [c168,c10,c57,c158,c53,c40,c47,c46,c45,c42,c72,c43,c159,c11,c156,c51,c49,c39,c161,c41,c1,c0,c54,c37,c13,c9,c7,c3,c142,c95,c166,c30,c126,c165,c28,c23,c163,c22,c15,c167,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p170 (v:Vars) (b:Base v):c170 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b41
 have:=b.b40
 have:=b.b37
 have:=p145 v b
 have:=p146 v b
 have:=b.b18
 have:=b.b13
 have:=p168 v b
 have:=b.b9
 have:=b.b1
 have:=b.b169
 classical
 by_contra bad
 simp_all only [c170,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c41,c40,c37,c145,c146,c18,c13,c168,c9,c1,c169,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p172 (v:Vars) (b:Base v):c172 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b41
 have:=b.b40
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b37
 have:=b.b13
 have:=b.b8
 have:=p171 v b
 have:=p170 v b
 classical
 by_contra bad
 simp_all only [c172,c50,c48,c17,c16,c15,c3,c58,c41,c40,c1,c0,c54,c53,c51,c49,c37,c13,c8,c171,c170,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p174 (v:Vars) (b:Base v):c174 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b40
 have:=p172 v b
 have:=b.b43
 have:=b.b42
 have:=p145 v b
 have:=p146 v b
 have:=b.b18
 have:=b.b13
 have:=p148 v b
 have:=b.b2
 have:=b.b1
 have:=p170 v b
 have:=b.b173
 classical
 by_contra bad
 simp_all only [c174,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c47,c46,c45,c40,c172,c43,c42,c145,c146,c18,c13,c148,c2,c1,c170,c173,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p176 (v:Vars) (b:Base v):c176 v:=by
 have:=b.b17
 have:=p145 v b
 have:=b.b20
 have:=p175 v b
 have:=p146 v b
 classical
 by_contra bad
 simp_all only [c176,c17,c145,c20,c175,c146,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p178 (v:Vars) (b:Base v):c178 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b47
 have:=b.b46
 have:=b.b45
 have:=b.b42
 have:=b.b40
 have:=p176 v b
 have:=b.b13
 have:=b.b12
 have:=p72 v b
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b118
 have:=p68 v b
 have:=b.b18
 have:=b.b177
 classical
 by_contra bad
 simp_all only [c178,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c47,c46,c45,c42,c40,c176,c13,c12,c72,c9,c7,c1,c118,c68,c18,c177,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p185 (v:Vars) (b:Base v):c185 v:=by
 have:=b.b46
 have:=b.b44
 have:=p174 v b
 have:=p85 v b
 have:=b.b47
 have:=b.b45
 have:=b.b42
 have:=b.b40
 have:=p178 v b
 have:=p176 v b
 have:=b.b15
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b13
 have:=b.b12
 have:=p72 v b
 have:=b.b9
 have:=b.b7
 have:=b.b1
 have:=b.b118
 have:=p78 v b
 have:=b.b18
 have:=b.b8
 have:=p184 v b
 classical
 by_contra bad
 simp_all only [c185,c46,c44,c174,c85,c47,c45,c42,c40,c178,c176,c15,c50,c48,c17,c16,c3,c58,c53,c51,c49,c13,c12,c72,c9,c7,c1,c118,c78,c18,c8,c184,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p187 (v:Vars) (b:Base v):c187 v:=by
 have:=b.b40
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b41
 have:=b.b1
 have:=b.b0
 have:=p54 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b37
 have:=b.b13
 have:=b.b8
 have:=p171 v b
 have:=p185 v b
 have:=b.b43
 classical
 by_contra bad
 simp_all only [c187,c40,c50,c48,c17,c16,c15,c3,c58,c41,c1,c0,c54,c53,c51,c49,c37,c13,c8,c171,c185,c43,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem p189 (v:Vars) (b:Base v):c189 v:=by
 have:=b.b50
 have:=b.b48
 have:=b.b17
 have:=b.b16
 have:=b.b15
 have:=b.b3
 have:=p58 v b
 have:=b.b53
 have:=b.b51
 have:=b.b49
 have:=b.b40
 have:=p172 v b
 have:=b.b43
 have:=b.b42
 have:=b.b13
 have:=p148 v b
 have:=b.b46
 have:=b.b44
 have:=p174 v b
 have:=p85 v b
 have:=b.b47
 have:=b.b45
 have:=p170 v b
 have:=p187 v b
 have:=b.b9
 have:=b.b2
 have:=b.b1
 have:=b.b122
 have:=b.b6
 have:=b.b144
 simp_all only [c189,c50,c48,c17,c16,c15,c3,c58,c53,c51,c49,c40,c172,c43,c42,c13,c148,c46,c44,c174,c85,c47,c45,c170,c187,c9,c2,c1,c122,c6,c144,not_or,not_not,not_true_eq_false,not_false_eq_true,false_or,or_false]
theorem cut {zhA zp__7 zhpr zhR zhk zhV zp__8 zhe zho zes zsiteM zfo zg0 zhrd zpd zctr zhAd zhAc zbool_eat zbool_ebt zhBc zhgd:ℤ}
  (h0:(((2*zhA)+zp__7)>=0))
  (h1:(((2*zhpr)+((-2)*zhR)+zhk)>=0))
  (h2:(zhk>=0))
  (h3:(((2*zhA)+zp__7+(4*zhV))>=0))
  (h6:(zhe>=0))
  (h7:(zho>=0))
  (h9:(zp__7>=0))
  (h10:(zp__7<=1))
  (h11:(((((-2)*zho)+(2*zhV)+((-4)*zhR))>=0)\/((((-2)*zhe)+((-4)*zhpr)+(4*zhR)+(2*zhV))>=0)))
  (h12:((((2*zhe)+(4*zhpr)+((-4)*zhR)+((-2)*zhV))>=0)\/(((2*zhe)+((-2)*zho)+(4*zhpr)+((-8)*zhR))>=0)))
  (h13:((((2*zhe)+((-4)*zhk)+(2*zhV))>=0)\/((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+(2*zhk)+(2*zhV)+((-8)*zhR))>=0)))
  (h15:(zes>=0))
  (h16:(zes<=zsiteM))
  (h17:(zsiteM<=1))
  (h18:(zfo>=((2*zhA)+zp__7+((-1)*zsiteM))))
  (h19:(zfo<=(1+(4*zho))))
  (h20:((¬(zsiteM=1))\/(zfo>=((2*zhA)+zp__7))))
  (h21:((zfo=(4*zhe))\/((zsiteM+(4*zho))<=(4*zhe))))
  (h22:(((4*zhe)<=(zsiteM+(4*zho)))\/(zfo=(zsiteM+(4*zho)))))
  (h24:(zg0>=0))
  (h25:(zhrd>=0))
  (h27:(((zpd=((2*zhe)+zctr))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((zpd=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(zpd<=((2*zhe)+zctr))/\(zpd<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))\/((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))/\(((2*zhe)+zctr)<=zpd)/\(((2*zhe)+zctr)<=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))))
  (h28:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))/\(((4*zhA)+(2*zp__7)+(4*zhrd))<=(zfo+zsiteM+(2*zpd)))/\(((2*zhA)+zp__7+(4*zhrd))<=(zg0+(4*zhe))))\/(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))/\((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))<=(4*zhrd))/\((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))<=(zg0+(4*zhe))))))
  (h29:((((2*zpd)=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/(((2*zpd)=((2*zhk)+(2*zsiteM)))/\((2*zpd)<=((2*zhe)+(2*zhrd)))/\((2*zpd)<=((2*zhk)+(2*zsiteM))))\/((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))/\(((2*zhe)+(2*zhrd))<=(2*zpd))/\(((2*zhe)+(2*zhrd))<=((2*zhk)+(2*zsiteM))))))
  (h32:(zhAc>=0))
  (h33:(((zbool_eat<=0)/\((2*zhAc)>=((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))/\((¬(((zp__7+zctr)%2)=1))\/((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))\/((¬(zbool_eat<=0))/\(((zp__7+zctr)%2)=0))))
  (h35:(((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))>=((2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk+((-1)*((zp__7+zhk)%2))))/\((¬(((zp__7+zhk)%2)=1))\/((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))=((-1)+(2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk)))))
  (h36:(((2*(((2*zho)+(2*zhgd))/2))>=((2*zhA)+zp__7+(2*zhR)+((-1)*zhk)+((-1)*((zp__7+zhk)%2))))/\((¬(((zp__7+zhk)%2)=1))\/((2*(((2*zho)+(2*zhgd))/2))=((-1)+(2*zhA)+zp__7+(2*zhR)+((-1)*zhk))))))
  (h37:(((2*zhgd)>=((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))/\((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))\/((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
  (h38:(((2*zhgd)>=((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2))))/\((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2)=1))\/((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk)))))
  : 0<=((6929832*zhA)+(259100646*zho)+(262855212*zhV)+(330655408*zhpr)+((-515304830)*zhR)+(128102095*zhk)+(259100646*zhgd)+(4040*zes)):=by
  by_contra! bad
  let zd0:ℤ:=((zfo+zsiteM+zp__7+zg0)/2)
  let zd1:ℤ:=(zp__7/2)
  let zd2:ℤ:=((zp__7+zctr)/2)
  let zd3:ℤ:=(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2)
  let zd4:ℤ:=((zp__7+zhk)/2)
  let zd5:ℤ:=(((2*zho)+(2*zhgd))/2)
  let zd6:ℤ:=(((2*zhe)+((-2)*zho))/2)
  let zd7:ℤ:=((((2*zhe)+((-2)*zho))/2)/2)
  let zd8:ℤ:=(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)
  let zd9:ℤ:=(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)/2)
  let v:Vars := ⟨zhA,zp__7,zhpr,zhR,zhk,zhV,zp__8,zhe,zho,zes,zsiteM,zfo,zg0,zhrd,zd0,zpd,zctr,zhAd,zd1,zhAc,zbool_eat,zd2,zbool_ebt,zhBc,zhgd,zd3,zd4,zd5,zd6,zd7,zd8,zd9⟩
  apply p189 v
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · unfold c6 a7
    dsimp only [v]
    clear * - h6
    omega
  · unfold c7 a8
    dsimp only [v]
    clear * - h7
    omega
  · unfold c8 a10
    dsimp only [v]
    clear * - h9
    omega
  · unfold c9 a11
    dsimp only [v]
    clear * - h10
    omega
  · unfold c10 a12 a13
    dsimp only [v]
    clear * - h11
    omega
  · unfold c11 a14 a15
    dsimp only [v]
    clear * - h12
    omega
  · unfold c12 a16 a17
    dsimp only [v]
    clear * - h13
    omega
  · unfold c13 a20
    dsimp only [v]
    clear * - h15
    omega
  · unfold c14 a21
    dsimp only [v]
    clear * - h16
    omega
  · unfold c15 a22
    dsimp only [v]
    clear * - h17
    omega
  · unfold c16 a23
    dsimp only [v]
    clear * - h18
    omega
  · unfold c17 a24
    dsimp only [v]
    clear * - h19
    omega
  · unfold c18 a22 a25 a26
    dsimp only [v]
    clear * - h20
    omega
  · unfold c19 a27 a28
    dsimp only [v]
    clear * - h21
    omega
  · unfold c20 a28 a29
    dsimp only [v]
    clear * - h21
    omega
  · unfold c21 a30 a31
    dsimp only [v]
    clear * - h22
    omega
  · unfold c22 a30 a32
    dsimp only [v]
    clear * - h22
    omega
  · unfold c23 a33
    dsimp only [v]
    clear * - h24
    omega
  · unfold c24 a34
    dsimp only [v]
    clear * - h25
    omega
  · unfold c25 a43 a45
    dsimp only [v]
    clear * - h27
    omega
  · unfold c26 a44 a45
    dsimp only [v]
    clear * - h27
    omega
  · unfold c27 a47 a48 a49
    dsimp only [v]
    clear * - h28
    omega
  · unfold c28 a47 a48
    dsimp only [v]
    clear * - h28
    omega
  · unfold c29 a49 a52
    dsimp only [v]
    clear * - h28
    omega
  · unfold c30 a53 a54
    dsimp only [v]
    clear * - h29
    omega
  · unfold c31 a56 a57
    dsimp only [v]
    clear * - h29
    omega
  · unfold c33 a66
    dsimp only [v]
    clear * - h32
    omega
  · unfold c34 a67
    dsimp only [v]
    clear * -
    omega
  · unfold c35 a68
    dsimp only [v]
    clear * -
    omega
  · unfold c36 a68 a70 a73
    dsimp only [v]
    clear * - h33
    omega
  · unfold c37 a81
    dsimp only [v]
    clear * -
    omega
  · unfold c39 a83
    dsimp only [v]
    clear * -
    omega
  · unfold c40 a84
    dsimp only [v]
    clear * -
    omega
  · unfold c41 a85
    dsimp only [v]
    clear * - h35
    omega
  · unfold c42 a90
    dsimp only [v]
    clear * -
    omega
  · unfold c43 a84 a86 a93
    dsimp only [v]
    clear * - h36
    omega
  · unfold c44 a94
    dsimp only [v]
    clear * -
    omega
  · unfold c45 a95
    dsimp only [v]
    clear * -
    omega
  · unfold c46 a97
    dsimp only [v]
    clear * -
    omega
  · unfold c47 a98
    dsimp only [v]
    clear * - h37
    omega
  · unfold c48 a102
    dsimp only [v]
    clear * -
    omega
  · unfold c49 a103
    dsimp only [v]
    clear * -
    omega
  · unfold c50 a105
    dsimp only [v]
    clear * -
    omega
  · unfold c51 a106
    dsimp only [v]
    clear * - h38
    omega
  · unfold c52 a105 a107 a109
    dsimp only [v]
    clear * - h38
    omega
  · unfold c53 a110
    dsimp only [v]
    clear * - bad
    omega
  ·exact aux56 v
  ·exact aux63 v
  ·exact aux67 v
  ·exact aux75 v
  ·exact aux77 v
  ·exact aux81 v
  ·exact aux87 v
  ·exact aux90 v
  ·exact aux96 v
  ·exact aux98 v
  ·exact aux101 v
  ·exact aux102 v
  ·exact aux106 v
  ·exact aux109 v
  ·exact aux118 v
  ·exact aux120 v
  ·exact aux122 v
  ·exact aux127 v
  ·exact aux131 v
  ·exact aux133 v
  ·exact aux142 v
  ·exact aux144 v
  ·exact aux147 v
  ·exact aux149 v
  ·exact aux153 v
  ·exact aux155 v
  ·exact aux160 v
  ·exact aux162 v
  ·exact aux167 v
  ·exact aux169 v
  ·exact aux173 v
  ·exact aux177 v
end SquareAPCompactx2c00
end

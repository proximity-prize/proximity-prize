import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
private theorem y7(x:ℤ):0<=(-1)+(-x)\/0<=x:=by omega
private theorem y5(x:ℤ):0<=(-x)\/0<=(-1)+x:=by omega
private theorem y2(a b x:ℤ)(h:a+b=-1):0<=a+(-x)\/0<=b+x:=by omega
private theorem y9(x:ℤ):0<=1+(2)*(x/2)+(-x):=by omega
private theorem z2(x:ℤ):0<=3+(4)*(x/4)+(-x):=by omega
private theorem w4(x:ℤ):0<=(-4)*(x/4)+x:=by omega
private theorem p3(x:ℤ):0<=7+(8)*(x/8)+(-x):=by omega
private theorem z1(a b:ℤ):0<=(-4)*((a-b)/4)+a+(-b):=by omega
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open Lean (RArray)
open Int.Internal.Linear
private abbrev y1{α:Type} := @RArray.branch α
private abbrev y3{α:Type} := @RArray.leaf α
private abbrev p2:=Expr.var
private abbrev z0:=Expr.num
private abbrev y0:=Expr.add
private abbrev p0:=Expr.neg
private abbrev y8:=Formula.alt
private abbrev y4:=Formula.le (.num 0)
private abbrev y6(t:ℤ)(i:ℕ):=Expr.mulL t (.var i)
private abbrev w3(i:ℕ):=Expr.neg (.var i)
private abbrev w7:=(p2 10)
private abbrev nP6:=(y3 (y4 w7))
private abbrev j0:=(w3 7)
private abbrev z6:=(z0 1)
private abbrev z9:=(w3 8)
private abbrev G4:=(y3 (y4 (y0 z6 z9)))
private abbrev X5:=(y6 (-2) 3)
private abbrev z4:=(p2 12)
private abbrev y0s:=(y3 (y4 (y0 (y0 X5 z9) z4)))
private abbrev X4:=(y6 (2) 3)
private abbrev w0:=(p2 8)
private abbrev w6:=(w3 12)
private abbrev y0t:=(y3 (y4 (y0 (y0 X4 w0) w6)))
private abbrev C6:=(y3 (y4 z4))
private abbrev w1:=(p2 11)
private abbrev y0u:=(y3 (y4 (y0 w7 w1)))
private abbrev S1:=(y6 (2) 11)
private abbrev y0c:=(y0 (y0 j0 (y6 (3) 10)) S1)
private abbrev K0:=(y6 (-4) 14)
private abbrev p4:=(w3 15)
private abbrev y0j:=(y3 (y4 (y0 (y0 y0c K0) p4)))
private abbrev S0:=(p2 6)
private abbrev U2:=(y3 (y4 S0))
private abbrev G6:=(y6 (-4) 5)
private abbrev j6:=(p2 16)
private abbrev p9:=(w3 16)
private abbrev w8:=(w3 11)
private abbrev z5:=(p2 13)
private abbrev y0k:=(y3 (y4 (y0 (y0 (y0 (y0 w8 z4) z5) p4) p9)))
private abbrev w5:=(w3 13)
private abbrev j3:=(p2 15)
private abbrev y0l:=(y3 (y4 (y0 (y0 (y0 (y0 w1 w6) w5) j3) j6)))
private abbrev j1:=(p2 1)
private abbrev D1:=(y6 (-2) 4)
private abbrev G5:=(y6 (2) 4)
private abbrev Q6:=(y0 z6 (y6 (2) 0))
private abbrev H4:=(w3 6)
private abbrev nP8:=(y3 (y4 (y0 Q6 H4)))
private abbrev p6:=(w3 9)
private abbrev z8:=(p2 9)
private abbrev U3:=(y3 (y4 z8))
private abbrev C3:=(y4 p6)
private abbrev z7:=(p0 z6)
private abbrev S3:=(y0 z7 (y6 (-2) 0))
private abbrev M9:=(y6 (-16) 2)
private abbrev G7:=(y6 (3) 9)
private abbrev K1:=(y0 z7 (w3 0))
private abbrev H5:=(p2 0)
private abbrev D7:=(y3 (y8 (y4 K1) (y4 H5)))
private abbrev N0:=(y8 (y4 (y0 z7 (w3 2))) (y4 (p2 2)))
private abbrev L0:=(w3 3)
private abbrev N1:=(y0 z7 L0)
private abbrev j8:=(p2 3)
private abbrev Q7:=(y3 (y8 (y4 N1) (y4 j8)))
private abbrev J9:=(w3 1)
private abbrev V7:=(y0 z7 J9)
private abbrev U9:=(y3 (y8 (y4 V7) (y4 j1)))
private abbrev V2:=(y4 (y0 z7 w1))
private abbrev S6:=(y3 (y8 (y4 w8) V2))
private abbrev p5:=(p2 4)
private abbrev X9:=(y6 (-2) 5)
private abbrev p1:=(w3 4)
private abbrev D5:=(y0 z7 p1)
private abbrev C0:=(y6 (2) 5)
private abbrev j5:=(p2 7)
private abbrev X3:=(y3 (y4 j5))
private abbrev y0d:=(y1 1 nP6 X3)
private abbrev w9:=(p2 14)
private abbrev C4:=(y3 (y4 w9))
private abbrev C1:=(y3 (y4 j6))
private abbrev V0:=(y6 (4) 2)
private abbrev y0w:=(y3 (y4 (y0 (y0 z6 C0) w5)))
private abbrev V3:=(y0 z6 (w3 2))
private abbrev C7:=(y3 (y4 (y0 V3 X4)))
private abbrev D8:=(z0 4)
private abbrev J8:=(p0 D8)
private abbrev U4:=(y3 (y4 (y0 J8 z8)))
private abbrev N2:=(y0 z7 (p2 2))
private abbrev y0b:=(y3 (y4 N2))
private abbrev V1:=(y3 (y4 p9))
private abbrev J4:=(y6 (-2) 9)
private abbrev S4:=(y6 (2) 9)
private abbrev j4:=(z0 2)
private abbrev p7:=(p0 j4)
private abbrev y0a:=(y3 (y8 (y4 (y0 z6 p1)) (y4 (y0 p7 p5))))
private abbrev j7:=(z0 3)
private abbrev y0m:=(y0 p7 z5)
private abbrev j2:=(w3 5)
private abbrev H3:=(p2 5)
private abbrev S7:=(y3 (y8 (y4 j2) (y4 (y0 z7 H3))))
private abbrev J7:=(p0 j7)
private abbrev y0n:=(y8 (y4 (y0 j4 w8)) (y4 (y0 J7 w1)))
private abbrev y0o:=(y4 (y0 p7 (p2 2)))
private abbrev C2:=(y3 (y8 (y4 V3) y0o))
private abbrev y0p:=(y8 (y4 (w3 0)) (y4 (y0 z7 H5)))
private abbrev N3:=(y1 1 U3 U2)
private abbrev K7:=(y3 (y4 (y0 H4 z8)))
private abbrev y0v:=(y1 2 N3 (y1 3 K7 C4))
private abbrev V4:=(y0 z6 j0)
private abbrev y0H:=(y0 (y0 D1 j0) z4)
private abbrev y0I:=(y1 7 (y3 (y4 (y0 (y0 G5 j5) w6))) C6)
private abbrev F9:=(y6 (2) 10)
private abbrev E7:=(y0 (y0 H4 G7) F9)
private abbrev y0J:=(y0 (y0 E7 K0) p4)
private abbrev K2:=(y3 (y4 H3))
private abbrev V8:=(y3 (y4 (y0 V0 z9)))
private abbrev p8:=(w3 10)
private abbrev V9:=(y3 (y4 (y0 (y0 (y0 (y0 p8 z4) z5) p4) p9)))
private abbrev I0:=(y3 (y4 (y0 (y0 (y0 (y0 w7 w6) w5) j3) j6)))
private abbrev I1:=(y3 (y4 (y0 Q6 j2)))
private abbrev I2:=(y3 (y4 (y0 J8 w0)))
private abbrev F8:=(y3 (y4 z5))
private abbrev C8:=(y4 w5)
private abbrev U0:=(y6 (-2) 8)
private abbrev E8:=(y0 (y0 j2 U0) w1)
private abbrev y0K:=(y8 (y4 (y0 (y0 E8 z4) j3)) (y4 (y0 (y0 (y0 U0 z8) S1) z4)))
private abbrev y0L:=(y3 (y4 (y0 (y0 (y0 j1 z9) z8) z4)))
private abbrev X2:=(p0 (z0 5))
private abbrev N4:=(y4 (y0 X2 w0))
private abbrev V5:=(y4 (y0 z7 j6))
private abbrev I3:=(y4 (y0 z7 p9))
private abbrev I4:=(y4 (y0 j7 w8))
private abbrev D2:=(p0 (z0 6))
private abbrev y0M:=(y3 (y8 (y4 (y0 j7 z9)) (y8 N4 (y8 V5 (y8 I3 (y8 I4 (y4 (y0 D2 j1))))))))
private abbrev K8:=(y0 p7 j1)
private abbrev y0N:=(y8 (y4 (y0 j7 z9)) (y8 N4 (y8 V5 (y8 I3 (y4 K8)))))
private abbrev G8:=(y6 (3) 8)
private abbrev G9:=(y3 (y8 C3 (y4 (y0 z7 z8))))
private abbrev J6:=(y4 p5)
private abbrev y0q:=(y8 (y4 D5) J6)
private abbrev y0e:=(y4 (y0 z7 w7))
private abbrev y0r:=(y8 (y4 p8) y0e)
private abbrev y0O:=(y8 (y4 (y0 z6 p4)) (y4 (y0 p7 j3)))
private abbrev w2:=(w3 14)
private abbrev y0x:=(y4 (y0 z7 w9))
private abbrev y0f:=(y3 (y8 (y4 w2) y0x))
private abbrev V6:=(y0 z6 p8)
private abbrev y0P:=(y3 (y4 (y0 V6 w2)))
private abbrev Q0:=(y3 (y4 w0))
private abbrev y0y:=(y1 6 Q0 G4)
private abbrev I5:=(y0 H4 J4)
private abbrev nP4:=(y6 (2) 12)
private abbrev D6:=(y6 (4) 9)
private abbrev y0Q:=(y0 (y0 j4 U0) D6)
private abbrev y0R:=(y8 (y4 (y0 D8 w6)) (y4 (y0 X2 z4)))
private abbrev y0z:=(y4 (y0 j4 w6))
private abbrev Q8:=(y3 (y8 y0z (y4 (y0 J7 z4))))
private abbrev C5:=(y6 (-2) 10)
private abbrev Q1:=(y3 (y8 (y4 L0) (y4 (y0 z7 j8))))
private abbrev S8:=(y3 (y4 w1))
private abbrev N5:=(y3 (y4 (y0 j0 w1)))
private abbrev U1:=(y3 (y4 j3))
private abbrev y0g:=(y0 z6 w8)
private abbrev K9:=(y3 (y4 (y0 y0g p4)))
private abbrev H7:=(y6 (-2) 2)
private abbrev H8:=(y6 (2) 2)
private abbrev y0S:=(y3 (y4 (y0 w1 z4)))
private abbrev H6:=(y6 (-4) 15)
private abbrev N6:=(y3 (y4 (y0 (y0 (y0 (y0 j0 (y6 (3) 11)) nP4) H6) p9)))
private abbrev nPj:=(p2 17)
private abbrev nPl:=(w3 17)
private abbrev X0:=(y3 (y4 (y0 (y0 (y0 (y0 w6 z5) w9) p9) nPl)))
private abbrev X1:=(y3 (y4 (y0 (y0 (y0 (y0 z4 w5) w2) j6) nPj)))
private abbrev M0:=(y6 (-2) 16)
private abbrev S9:=(y4 p4)
private abbrev K3:=(y6 (-4) 3)
private abbrev K4:=(y6 (4) 3)
private abbrev N7:=(y3 (y4 (y0 j4 w7)))
private abbrev U5:=(y6 (-5) 13)
private abbrev X6:=(y6 (4) 16)
private abbrev E9:=(y8 (y4 (y0 j4 w5)) (y4 (y0 J7 z5)))
private abbrev Q9:=(y0 z7 j1)
private abbrev S2:=(y6 (-2) 11)
private abbrev U6:=(y6 (-2) 12)
private abbrev D0:=(y6 (2) 15)
private abbrev D9:=(y6 (-2) 15)
private abbrev M1:=(y0 p7 j8)
private abbrev N8:=(y0 z6 L0)
private abbrev y0A:=(y0 z6 w6)
private abbrev N9:=(y8 (y4 y0A) (y4 (y0 p7 z4)))
private abbrev S5:=(y3 (y8 (y4 z9) (y4 (y0 z7 w0))))
private abbrev M2:=(y3 (y8 S9 (y4 (y0 z7 j3))))
private abbrev G0:=(y0 z6 J9)
private abbrev T0:=(y3 (y4 (y0 (y0 X5 z9) z5)))
private abbrev T1:=(y3 (y4 (y0 (y0 X4 w0) w5)))
private abbrev M3:=(y3 (y4 nPj))
private abbrev I6:=(y3 (y4 (y0 (y6 (-4) 1) z8)))
private abbrev K5:=(y6 (4) 1)
private abbrev M4:=(y3 (y4 (y0 K5 p6)))
private abbrev y0T:=(y1 12 (y1 11 U2 M3) (y1 13 I6 M4))
private abbrev F0:=(y3 (y4 (y0 G6 w9)))
private abbrev y0B:=(y0 j7 (y6 (4) 5))
private abbrev F1:=(y3 (y4 (y0 y0B w2)))
private abbrev H9:=(y3 (y4 (y0 G0 H8)))
private abbrev y0U:=(y0 (y0 D8 (y6 (-4) 8)) (y6 (8) 9))
private abbrev Q2:=(y3 (y4 Q9))
private abbrev X7:=(y3 (y4 nPl))
private abbrev U7:=(y3 (y4 (y0 w0 p4)))
private abbrev T2:=(y3 (y4 (y0 (y0 (y6 (-4) 4) w0) w2)))
private abbrev T3:=(y0 (y0 z6 (y6 (4) 4)) z9)
private abbrev T4:=(y3 (y4 (y0 T3 w9)))
private abbrev T5:=(y8 (y4 (y0 (y0 z7 G6) w9)) (y4 (y0 z6 w7)))
private abbrev T6:=(y8 (y4 (y0 j7 p6)) (y8 (y4 (y0 X2 z8)) (y8 (y4 w2) (y8 (y4 (y0 (y6 (4) 5) w2)) (y8 (y4 (y0 (y0 p7 G6) w9)) (y4 w7))))))
private abbrev T7:=(y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 S3 M9) (y6 (7) 7)) G8) D6) (y6 (-6) 10)) (y6 (-24) 11)) (y6 (-8) 12)) U5) (y6 (16) 15)) X6)))
private abbrev M5:=(y3 (y8 (y4 G0) (y4 K8)))
private abbrev T8:=(y8 (y4 (y0 j4 L0)) (y4 (y0 J7 j8)))
private abbrev I7:=(y0 z7 p5)
private abbrev Q3:=(y3 (y8 (y4 p1) (y4 I7)))
private abbrev T9:=(y8 (y4 (y0 j7 p9)) (y4 (y0 J8 j6)))
private abbrev M6:=(y3 (y8 (y4 (y0 z7 j2)) (y4 H3)))
private abbrev P0:=(y8 (y4 (y0 (y0 p5 H3) z9)) (y4 (y0 (y0 D5 j2) w0)))
private abbrev J5:=(p0 (z0 7))
private abbrev G1:=(y3 (y8 (y4 N8) (y4 M1)))
private abbrev P1:=(y8 (y4 (y0 (z0 6) w2)) (y4 (y0 J5 w9)))
private abbrev U8:=(y8 (y4 (y0 z6 j2)) (y4 (y0 p7 H3)))
private abbrev X8:=(y4 (y0 z6 H4))
private abbrev P2:=(y3 (y4 (y0 Q6 p1)))
private abbrev G2:=(y6 (-2) 7)
private abbrev y0h:=(y6 (4) 7)
private abbrev J3:=(y6 (4) 15)
private abbrev y0C:=(y0 J8 z4)
private abbrev y0V:=(y8 (y4 (y0 j7 w6)) (y4 y0C))
private abbrev P3:=(y8 (y4 V6) (y4 (y0 p7 w7)))
private abbrev I8:=(y4 (y0 z7 S0))
private abbrev D3:=(y3 (y8 (y4 H4) I8))
private abbrev D4:=(y6 (2) 13)
private abbrev P4:=(y3 (y4 (y0 (y0 (y0 w1 D4) H6) p9)))
private abbrev P5:=(y3 (y8 (y4 (w3 2)) (y4 N2)))
private abbrev I9:=(y8 (y4 (y0 j7 j2)) (y4 (y0 J8 H3)))
private abbrev G3:=(y6 (-2) 13)
private abbrev K6:=(p0 (z0 13))
private abbrev y0W:=(y3 (y8 X8 (y4 (y0 p7 S0))))
private abbrev E0:=(y3 (y4 (y0 z9 w1)))
private abbrev F2:=(y0 z6 p6)
private abbrev y0i:=(y4 F2)
private abbrev y0X:=(y0 (y0 D1 p6) z5)
private abbrev y0Y:=(y0 (y0 G5 z8) w5)
private abbrev y0Z:=(y0 (y0 z9 (y6 (3) 11)) nP4)
private abbrev y0D:=(y3 (y4 (y0 Q6 j0)))
private abbrev C9:=(y6 (-4) 11)
private abbrev M7:=(y6 (4) 11)
private abbrev Q4:=(y6 (2) 8)
private abbrev y0E:=(y0 z6 H5)
private abbrev Q5:=(y3 (y8 (y4 j0) (y4 (y0 z7 j5))))
private abbrev y0G:=(y8 (y4 (y0 j4 J9)) (y4 (y0 J7 j1)))
private abbrev F3:=(y3 (y4 (y0 z6 j1)))
private abbrev F4:=(y0 (y0 z7 (y6 (-4) 0)) (y6 (-4) 1))
private abbrev E2:=(y3 (y4 (y0 F2 w5)))
private abbrev E3:=(y0 (y0 E7 (y6 (-4) 13)) w2)
private abbrev E4:=(y0 (y0 (y0 (y0 p8 w1) z4) w2) p4)
private abbrev E5:=(y0 (y0 (y0 (y0 w7 w8) w6) w9) j3)
private abbrev E6:=(y3 (y4 (y0 (y0 z6 G5) w6)))
private abbrev P6:=(y3 (y4 (y0 j5 w5)))
private abbrev P7:=(y0 (y0 (y0 (y0 (y0 F4 (y6 (-24) 3)) (y6 (6) 6)) (y6 (-6) 7)) (y6 (6) 8)) (y6 (-19) 9))
private abbrev y00:=(y3 (y4 (y0 V0 p8)))
private abbrev M8:=(y6 (-2) 6)
private abbrev E1:=(y0 J8 w7)
private abbrev P8:=(y0 (y0 (y0 z7 K4) z8) p8)
private abbrev P9:=(y0 (y0 K3 p6) w7)
private abbrev F5:=(y3 (y4 y0E))
private abbrev Z0:=(y0 (y0 z9 z8) w7)
private abbrev F6:=(y0 (y0 z7 (y6 (-41) 0)) M9)
private abbrev Z1:=(y3 (y4 (y0 V4 w8)))
private abbrev Z2:=(y0 (y0 (y0 (y0 p1 (y6 (3) 7)) Q4) C9) w6)
private abbrev Z3:=(y3 (y4 (y0 K5 H4)))
private abbrev Z4:=(y0 (y0 Z0 w6) w5)
private abbrev Z5:=(y0 (y0 (y0 (y0 w0 p6) p8) z4) z5)
private abbrev F7:=(y0 J8 S0)
private abbrev Z6:=(y3 (y4 (y0 H3 w8)))
private abbrev Z7:=(y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 F6 (y6 (-3) 4)) (y6 (-15) 5)) (y6 (41) 6)) (y6 (-100) 7)) (y6 (-41) 8)) (y6 (-41) 9)) (y6 (100) 11)) (y6 (11) 12)) (y6 (-85) 13)))
private abbrev Z8:=(y3 (y8 C8 (y4 (y0 z7 z5))))
private abbrev y01:=(y8 (y4 (y0 z6 (w3 0))) (y4 (y0 p7 H5)))
private abbrev y0F:=(y8 (y4 (y0 j4 z9)) (y4 (y0 J7 w0)))
private abbrev y02:=(y8 (y4 (y0 j4 (w3 2))) (y4 (y0 J7 (p2 2))))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def h9:=(y1 23 (y1 11 (y1 5 (y1 2 (y1 1 S8 X3) (y1 3 N5 (y1 4 U1 K9))) (y1 8 (y1 6 Q0 (y1 7 G4 (y3 (y4 (y0 (y0 H7 z9) z5))))) (y1 9 (y3 (y4 (y0 (y0 H8 w0) w5))) (y1 10 F8 y0S)))) (y1 17 (y1 14 (y1 12 N6 (y1 13 U2 (y3 (y4 (y0 G6 nPj))))) (y1 15 (y3 (y4 (y0 (y6 (4) 5) nPl))) (y1 16 X0 X1))) (y1 20 (y1 18 nP8 (y1 19 (y3 (y4 (y0 (y0 j7 (y6 (4) 4)) w2))) (y3 (y4 (y0 (y0 (z0 7) (y6 (8) 1)) p6))))) (y1 21 (y3 (y8 (y4 (y0 (y0 S1 z5) M0)) (y4 (y0 (y0 (y0 (y0 z9 z8) w1) z5) p9)))) (y1 22 U3 (y3 C3)))))) (y1 34 (y1 28 (y1 25 (y1 24 (y3 (y8 (y4 j6) (y4 (y0 z4 j6)))) (y3 (y8 S9 (y4 y0m)))) (y1 26 (y3 (y4 (y0 (y0 K3 w0) w2))) (y1 27 (y3 (y4 (y0 (y0 (y0 z6 K4) z9) w9))) N7))) (y1 31 (y1 29 (y3 (y8 (y4 (y0 (y0 z7 (y6 (-4) 4)) w9)) (y4 w7))) (y1 30 (y3 (y8 (y4 (y0 (y0 j4 (y6 (4) 4)) w2)) (y4 (y0 z6 w7)))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 S3 (y6 (-16) 1)) (y6 (7) 7)) G8) D6) (y6 (-6) 10)) (y6 (-24) 11)) (y6 (-8) 12)) U5) (y6 (16) 15)) X6))))) (y1 32 U9 (y1 33 (y3 N0) D7)))) (y1 40 (y1 37 (y1 35 (y3 E9) (y1 36 (y3 (y8 (y4 (y0 Q9 (p2 2))) (y4 (y0 J9 (w3 2))))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 N2 X5) X9) w0) S2) U6) D0)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (w3 2) X4) C0) z9) S1) nP4) D9)))))) (y1 38 (y3 (y8 (y4 (y0 (y0 M1 (y6 (-3) 4)) w9)) (y4 (y0 (y0 N8 (y6 (3) 4)) w2)))) (y1 39 (y3 N9) (y3 (y8 (y4 (y0 (y0 (y0 Q9 w1) z4) D9)) (y4 (y0 (y0 (y0 J9 w8) w6) D0))))))) (y1 43 (y1 41 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 J9 L0) j2) w8) w6) j3)) (y4 (y0 (y0 (y0 (y0 (y0 Q9 j8) H3) w1) z4) p4)))) (y1 42 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 z7 j8) (y6 (-3) 5)) S2) w5) w9) j6)) (y4 (y0 (y0 (y0 (y0 (y0 L0 (y6 (3) 5)) S1) z5) w2) p9)))) S5)) (y1 44 (y3 (y8 (y4 (y0 p5 j2)) (y4 (y0 D5 H3)))) (y1 45 M2 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 G0 p5) j2) p6) w8) w6) j3)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 K8 p1) H3) z8) w1) z4) p4))))))))))
private def bKB:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem L9(c:Int.Internal.Linear.Context)(h:present c h9):False :=
 sumFalse c h9
  (WD 28 (WD 31 (jI 398723 0x7a4093) (WD 32 (jI 132484 0xd80046) (WD 33 (WS 13 3 0x4109044818) (WD 23 (bKB 0x2209043f004b4d5921c1880041245036ec1d087e0016891d5921c1880041245036f188e63c11800816140f7914255683abcab17c230248427440180136b06c11c1423d1a201063910c9e6289d3a5c46cb0292a008e8a49c4fa41f0014471c123d8b57e01ffc5a311218411ac1c4231f2b4b8dd4c45f27d2b90020a7221abe0a4e10d0060902802024502cefaf04f804a80b9301dc131c001007180fbce7a71ae6290023844315a058006138e079c774924056324067531800180e2c1b74e616e1852451984be83071b71b30800a338f095c9cbe2048074964958057ccf90a200288e342371b67801fc450040386049f29088022840081220117752235051fc5050f0211670f2f238727a209742e0014072013bff14243c08459c3cac861c9e902dd0b800501c804ef5a3ad36001117a0015600ce0a0604c204d4880310e442a750bad26f6a1071c73c74484808e010471a103aeb44d6a10734f1d20002380411c603ae99456005ec02be6929431001047160ebe5211004508010244022f22528acd7a8e2226038bf8195cb61307b239475f14088f6401ca722183d08d48fcc08c4082a00f0a4a9a24d0a60988028ce40257987827c0255e5c980ae0c131c001007180fb902529a4242082a34973d00850683100519c804ae3af09268048a48e796033898c000c071e10b8b968c5040e1c38f0e84a8041245838f30f0428f0095793220339463800200e301f78d4aa568f4b9e24578054109f101b11245212c59e200c33910a9f3c30d28304b1f008e4165f138c0f2396923480394e402c7a10c121ca21244be0213525c1c06423ca8aa842be401c072017bcead60240029abcf0c91c0e600c29180db9e73c51b9870c848030a4482ce715b761a19262063600c07160c3f56bc6674d909c400301c502cf3a811c2bb2f1e02404a3010e100da0608c55a3100721c8056e46006c8a0040b0a07b8ee92480ac6480cea63000301c5836f9e1920c0080b08073e5211004508010244022e4f) (bKB 0x4412087e00969ab2438310008248a06de3302398f046002058503de4509c636b6830007e1205c00807160c3a874c4a4118015804e2a022898c000c07200fbcc3c13e012af2e4c05706098e0008038c07deb09daf48b001069806d06322e186000519c7846f48fcc08c4082a00f0a4a9a24d0a60988028ce40257204a53484841054692e7a010a0d06200a3390095e61e0851e012af264406728c7000401c603ef52b7ddea086012e67963a8093c34a400411c8044f9e1869418258f804720b2f89c60791cb491a401ca720163acfce882212ce5b63a88d2000411c703cea2756c930039c4081108004048a059f39e20d704204704010122816770addcc1846124293006138c061e756c930039c4081108004048a059cf39e28dcc386424018522416738adbb0d0c931031b006038b061d6510642899a362c401812241777499456005ec02be6929431001047160ebc8a16943f013c982146820e28e5f2d38f5847ca92f400619c8056e27c04f5f080791c262bf37c912633109dc93cb59a3001ca720193a793c7c20240605186f809ecfa214400519c704ae46006c8a0040b0a07be5211004508010244022e31))))) (bKB 0x427d5201420987c00ad75634a4188004124583afb0008c0040b0806b9210fc00ad75614b41880041245036ef4812600c2b0606ba08482240c015e09))
  h (by decide+kernel)
private def H0:=(y1 28 (y1 14 (y1 7 (y1 3 (y1 1 S8 (y1 2 X3 N5)) (y1 5 (y1 4 U1 K9) y0y)) (y1 10 (y1 8 T0 (y1 9 T1 N6)) y0T)) (y1 21 (y1 17 (y1 15 X0 (y1 16 X1 nP8)) (y1 19 (y1 18 F0 F1) (y1 20 H9 (y3 (y8 (y4 (y0 (y0 w1 z5) p9)) (y8 (y4 (y0 (y0 (y0 (y0 z9 S4) S1) z5) M0)) (y4 (y0 (y0 (y0 y0U (y6 (10) 11)) (y6 (8) 13)) (y6 (-10) 16))))))))) (y1 24 (y1 22 U4 (y1 23 Q2 X7)) (y1 26 (y1 25 U7 (y3 (y4 (y0 p6 z5)))) (y1 27 (y3 (y8 (y4 (y0 (y0 J4 z5) j6)) (y4 (y0 (y0 J4 w1) z5)))) T2))))) (y1 42 (y1 35 (y1 31 (y1 29 T4 (y1 30 N7 (y3 T5))) (y1 33 (y1 32 (y3 T6) T7) (y1 34 D7 M5))) (y1 38 (y1 36 (y3 T8) (y1 37 Q3 S5)) (y1 40 (y1 39 S6 (y3 T9)) (y1 41 M6 (y3 P0))))) (y1 49 (y1 45 (y1 43 Q8 (y1 44 S7 (y3 (y8 (y4 (y0 (z0 6) p9)) (y4 (y0 J5 j6)))))) (y1 47 (y1 46 (y3 y0R) M2) (y1 48 (y3 (y8 (y4 (y0 (y0 (y0 p1 (y6 (3) 5)) w0) w2)) (y4 (y0 (y0 (y0 I7 (y6 (-3) 5)) z9) w9)))) G1))) (y1 52 (y1 50 (y3 (y8 (y4 (y0 D8 p9)) (y4 (y0 X2 j6)))) (y1 51 (y3 (y8 (y4 (y0 (y0 (y0 p7 (y6 (3) 4)) j2) w9)) (y4 (y0 (y0 (y0 z6 (y6 (-3) 4)) H3) w2)))) (y3 (y8 J6 (y4 D5))))) (y1 54 (y1 53 (y3 P1) (y3 (y8 (y4 (y0 (y0 (y0 (z0 6) L0) G5) j2)) (y4 (y0 (y0 (y0 J5 j8) D1) H3))))) (y1 55 (y3 (y8 (y4 (y0 (z0 5) w6)) (y4 (y0 D2 z4)))) (y3 U8)))))))
private def bKC:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem J0(c:Int.Internal.Linear.Context)(h:present c H0):False :=
 sumFalse c H0
  (WD 26 (WD 30 (WD 31 (WS 12 2 0x83e82a) (WD 31 (WD 33 (WS 13 3 0x4109040814) (WD 34 (WS 14 3 0x204420f881a) (jI 533387 0xb84025b4d7e0b28e188))) (WD 33 (WS 13 3 0x4109040814) (WD 35 (WD 36 (WD 31 (WD 37 (jI 668560 0x8cf64800e3497959e9c08f1e0ec7c81) (WD 40 (jI 263557 0x62019c492) (WS 14 3 0x205020f883c))) (bKC 0x7cf84005d4b85f53ca386200208e2c1afd09982c04f8c4025b55f53c64880208e2c1cf9b06602300102c281ffa52a221c1818230020243021f9d6ab60b19355cbdb3728509fc4c610ec0278a5cf048084ea27c4e4284e738a1ea0910b00020c7241cfcfe31360b809f4b78200aa1f1ca873e27ee4c300030ce482efbf8c482e033f0200aa26392e39f16a0a8e15400519c9059f6012218030408086004058905ffa85914060d6ed65068c20f0580c1602018891a137f7c22b1801016100efa8508c67c13dc459e120411dc0813d51d6088a302001c891c16fca17c39c8af02002a820e5e544c1640028d23825f8b6f818030b0780c0202158151052079a04f4d1700050249061f2124408039444890a6004058a067fda40b8c0080b08077ef6839b365f135c0802abcf9f16a651f3860800c33900a3e4261dcb12360104b0a097f7c22b1801016100ef9b06602300102c281ff1929d84e04015009fc21c0631109f3860800c33900a7f73266c192384d03020e28228200809180cfcd833011800816140ffde39af9108a5d9010f4a8a0a351080519c6847fed205c6004058403bf7aa60c55942858279e8f7ce82fabfc93e9093a3752803f00e538d0a7f438d1be505d5f89d24946aa007e014671a117d4330bc0e19bd8097014022444c398b205ce612d4245080418e4834fe4cccf94409240080b0a087c4005019029c420980100e2817ff6902e300202c201df471363e0bf6fd35ab8140451139dcee7715aa6ca0b2800e53920cfe6c19808c0040b0a07fc69137311004f061865965b9840208e3420fef8456300202c201dfb4ea4690054a1f0a3c033a13e70c10018671a11fee5e30824b8580be043042bb007f008238b07ffbe1158c0080b08077dfbf8c69001c6932b8de79f12c8f0c20028ce4026fd4ad6142825520b1fc9d016f800a048705fe4b04373216b000c290e09fe803e5a000812180efdc3f2fdd5640150e4641f1c4a9e7c48057c28400619c885bf1f0bc9ca28045b41f878cf047214d30800a239109ff0c661008e2084a52e42008071a0d7f4832b1401016100ef99ee3c1d9200a8119177c09cf0337cb8f01d83e4080719c9061f83e83c018e5d)) (jI 668561 0x1f8ec90054782f2b3d3811e3c1d39a7c81)) (WD 34 (jI 533389 0x261e10097147dcf14b42188) (jI 533387 0xb84025b4d7e0b28e188)))))) (bKC 0x853a30b2802b8abea78c90c400411c5835fc1110e0c0c118010121810fe6a92a6849c0400569d4ccc510860002012301ffd6514944293f33f75b5cf048082e8ce69f1390a139ce287a82442c000831c906ff1b8fcbf6ed6f0400d1e67c72a1cf89fb930c000c33920b3fb9409fe8402bea5cf048082eaa7c4e4284e338ce287a82442c000831c886ffff1b015e96f0400d53e3950e3c789fb930c000c33910afefe2ab87dd2e0400d264fce8c18b3098610014672414fc53fb1ae0400d57c725c71e3c5a84c300028ce4427f9f0bc95608025c01f878cf087008e698400511c8051f7e1782001a162440018382078d9796110100a34900a7ee5f049e06023642fe820e22302e66083e0010092214fcd833011800816140ff928802ad1b852e0279a2646000401c603ff4109040814029e1d)) (jI 394124 0xaa939e82280693458))
  h (by decide+kernel)
private def H2:=(y1 17 (y1 8 (y1 4 (y1 2 (y1 1 U3 K2) (y1 3 (y3 (y4 (y0 j2 z8))) C4)) (y1 6 (y1 5 (y3 X8) (y3 (y4 (y0 (y0 X5 H4) z4)))) (y1 7 (y3 (y4 (y0 (y0 X4 S0) w6))) C6))) (y1 12 (y1 10 (y1 9 (y3 (y4 (y0 (y0 (y0 (y0 j2 G7) F9) K0) p4))) (y3 J6)) (y1 11 C1 (y3 (y4 (y0 K5 j0))))) (y1 14 (y1 13 V9 I0) (y1 15 P2 (y1 16 H9 (y3 (y4 (y0 J8 j5)))))))) (y1 26 (y1 21 (y1 19 (y1 18 Q2 V1) (y1 20 F8 (y3 C8))) (y1 23 (y1 22 (y3 V2) (y3 (y8 (y4 (y0 (y0 (y0 (y0 p1 G2) w1) z4) j3)) (y4 (y0 (y0 (y0 G2 z8) S1) z4))))) (y1 24 (y3 (y4 (y0 (y0 j4 w0) w8))) (y1 25 (y3 (y8 I4 (y4 (y0 J7 w0)))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 S3 M9) (y6 (7) 5)) (y6 (3) 6)) y0h) (y6 (-6) 8)) (y6 (-24) 9)) (y6 (-8) 10)) (y6 (-5) 12)) (y6 (16) 14)) J3))))))) (y1 30 (y1 28 (y1 27 (y3 y0V) G1) (y1 29 D7 (y3 P3))) (y1 32 (y1 31 (y3 (y8 (y4 (y0 D8 j0)) (y4 (y0 X2 j5)))) D3) (y1 33 Q1 (y1 34 S5 Q7))))))
private theorem J2(c:Int.Internal.Linear.Context)(h:present c H2):False :=
 sumFalse c H2
  (WD 22 (WD 26 (jI 393873 0x806957739c0b598a00f47030) (WD 27 (jI 132484 0x813044) (WD 28 (jI 132227 0x7489) (WD 29 (jI 533138 0x2221685642200e1e85307d1fa1) (WD 30 (WD 31 (jI 668561 0x14603222b881821d07d406102075a318) (jI 529293 0x108c2642b2baf723a4a2988)) (jI 668561 0x14203222b8818223ea03081039d1a318)))))) (WD 24 (WD 32 (jI 525198 0x1f00b0a2238d0e02003265892) (WD 28 (jI 132227 0x7489) (WD 33 (jI 533388 0x34481984c78587ece1870) (jI 394124 0x22b28160ce7e692470)))) (WD 28 (jI 132227 0x7489) (WD 34 (jI 132484 0xe80044) (jI 394125 0x2d2806081bb298052478)))))
  h (by decide+kernel)
private def H1:=(y1 33 (y1 16 (y1 8 (y1 4 (y1 2 (y1 1 S8 X3) (y1 3 N5 U1)) (y1 6 (y1 5 K9 G4) (y1 7 T0 T1))) (y1 12 (y1 10 (y1 9 N6 U2) (y1 11 M3 I6)) (y1 14 (y1 13 M4 X0) (y1 15 X1 nP8)))) (y1 24 (y1 20 (y1 18 (y1 17 F0 F1) (y1 19 H9 U4)) (y1 22 (y1 21 X7 U7) (y1 23 (y3 (y4 (y0 (y0 I5 z5) j6))) (y3 (y4 (y0 (y0 (y0 S0 S4) w5) p9)))))) (y1 28 (y1 26 (y1 25 P4 (y3 (y4 (y0 (y0 (y0 y0Q (y6 (5) 11)) (y6 (4) 13)) (y6 (-5) 16))))) (y1 27 (y3 (y8 S9 I8)) T2)) (y1 30 (y1 29 T4 N7) (y1 31 (y3 T5) (y1 32 (y3 T6) T7)))))) (y1 50 (y1 41 (y1 37 (y1 35 (y1 34 (y3 N9) D7) (y1 36 M5 P5)) (y1 39 (y1 38 (y3 (y8 (y4 (y0 (z0 14) w2)) (y4 (y0 (p0 (z0 15)) w9)))) (y3 T8)) (y1 40 (y3 (y8 (y4 (y0 J8 p1)) (y4 (y0 j7 p5)))) (y3 (y8 (y4 (y0 (z0 11) p9)) (y4 (y0 (p0 (z0 12)) j6))))))) (y1 45 (y1 43 (y1 42 (y3 (y8 (y4 (y0 G0 (p2 2))) (y4 (y0 K8 (w3 2))))) (y3 (y8 (y4 (y0 (z0 9) w5)) (y4 (y0 (p0 (z0 10)) z5))))) (y1 44 (y3 (y8 (y4 (y0 j7 L0)) (y4 (y0 J8 j8)))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (z0 11) j5) z8) S2) w5) w2)) (y4 (y0 (y0 (y0 (y0 (y0 (p0 (z0 12)) j0) p6) S1) z5) w9)))))) (y1 47 (y1 46 (y3 I9) (y3 P0)) (y1 48 (y3 (y8 (y4 (y0 (z0 8) w5)) (y4 (y0 (p0 (z0 9)) z5)))) (y1 49 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 V7 H8) w0) J4) w8) z4) G3) (y6 (2) 16))) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 j1 H7) z9) S4) w1) w6) D4) M0)))) (y3 (y8 (y4 (y0 (z0 12) p6)) (y4 (y0 K6 z8))))))))) (y1 58 (y1 54 (y1 52 (y1 51 D3 S5) (y1 53 (y3 (y8 (y4 (y0 X2 p1)) (y4 (y0 D8 p5)))) (y3 (y8 (y4 (y0 (z0 17) p9)) (y4 (y0 (p0 (z0 18)) j6)))))) (y1 56 (y1 55 (y3 (y8 (y4 (y0 D8 L0)) (y4 (y0 X2 j8)))) (y3 (y8 (y4 (y0 D2 p1)) (y4 (y0 (z0 5) p5))))) (y1 57 S6 y0f))) (y1 62 (y1 60 (y1 59 G1 (y3 y0q)) (y1 61 M6 (y3 E9))) (y1 64 (y1 63 (y3 P1) y0W) (y1 65 (y3 (y8 (y4 (y0 (y0 (y0 p7 p1) j2) w0)) (y4 (y0 (y0 (y0 z6 p5) H3) z9)))) (y1 66 Q8 (y3 (y8 (y4 (y0 p7 p1)) (y4 (y0 z6 p5)))))))))))
private def Z9:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem J1(c:Int.Internal.Linear.Context)(h:present c H1):False :=
 sumFalse c H1
  (WD 30 (WD 31 (WS 12 2 0x83e826) (WD 31 (Z9 0x1111921293b0892a1401016100efa92b2c2d2e2f30312a36373c4e04f96628ca91df102ca10325300e079c400511c9059ff029ce65713498c7ee27506a39f869e8008139109ff2d1010a0040d08077d91ba1a60be6e17296807f31491dc155ba4a2ff651999e629c2080414e4839fb334352a1fcb3908150f201f27010f000712a2f8808051a48857f34834864018e66a27f340239103c293ec0f1e7c49024786100146724167c5f1846aac03f110250b3c141b1b3b112458e1880310e442ef9ac7e1fa3601f9105439992078f3e2482c7185800619c905df7e2c5c33c067112f16026c024664dd081993305c1c000e43920cbfc0f02a681807045a161a000c09180e7c510fc3f3ac047220a8733240f1e7c49026aa38c2c0030ce4c31fb7820b46180202c2821f1f82562ba9ca2116200ae7d0b641000a238e093e84cd03d504401040118314000c091a0f7cce5797ea79220a8734260f5e5460b32a4e7188030ce482dfff33e38992f1240162232b23e42148dc212e400621c8859f4c4e50525426ba514519288ef84289040ca54b0e38800a33910a3e384fa7f5fa241297004ec023724e38b0ea8f90201c8522177c7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6110188830040585043e2bbe3782412802706002bd300c2b58b1c24018851e157d04842320900a79023107c40c0177411103c812029e35) (WD 38 (Z9 0x11109e1d8f8f8fa7031d84020bb890a83f2031810392aa8c60028ce442afb07b0654280202c2821f83e83c018f07d03c1078055cf8f971d14be96037846fd109494012c0204e2c1cf9f09810ffb2100b9518f0a49041880041246045f463d2bd1e0904a009c1800af4c0305698a8e1200e428f0aff00cdb2983360080b08077d91c1737029fe500974189e825b85641c80208e3c24fc1421c0db00dddc07f8508610538030a4603df27e01fe6c3007fffa109d09c8a11053e2719c8409c527593885d001063920f3f89002d01fe13400788200809160d7c6808c18dec7aacf01080940e4b0f81c2e3709ba989b04840039124c37ff18505c2802034201ff7a46b6ea010a210141400083006058a06fec1007cc9b75b6dd0d1d5ab84b011e1b0b6221a4898256ab8c9505b4cd70204024c9221efcd20d21900638fc9ac4fc1cdedd9e02100281c7e2b1385c6e1374394609080072249871f6242ba031347006058604ffc614170a0080d0807fd91c1f04e1011a2db029ffe84274ca110a719c8409c5270624f98880418e4437fa40c222da4406fbed123d590b2626d113c3100619c7853f4c03c4ee7a0d5c54c0414d0b500c048a083f1860b180140a968870a0146b100d7dcd785d91e02101290c1ea276a1304a40039123427fd049e0854880498030a4382bf6f04168c30040585043f07d078031dec106220c010161410f8c0afe002b892310029680201c5837f7074f3a057c202bc017d9024ba912006138f083eec78981eea44ba92100092d103482010471c117f040639b05440d04420091149840288e3821f8808fa8d04c800020e208020245837f411103c812029e45) (Z9 0x110f8f8fbb882f047f6407300b853e00184e3c1dfa42e2829402713816e5e4bd479512041233490011d4541420392c144a400721c906bf66d94c19b004058403beb0b4a8282e44154020fa9200d1821e000c091c107cd63f0fd1b00fc882a1ccc903c79f1241638c2c0030ce482efcb382569394422c05f2685b20800511c6843f24b0dcb3c5811d080410023430c0008248f08ffc614170a0080d0807fc7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6e06168c30040585043e267e5109601fa5fb9e29484310010471a10fe0fa0f0063a77450118f20057c214482064a6a071c400519c8851f411103c812029e1d)))) (WD 61 (jI 398471 0xa093c10a910093) (WD 64 (jI 263812 0xe30a0b85) (Z9 0xf10488ed167031d8915d448541f9018c081c95546300146722157cf8f8f9d1f2130c8854140101a100ffa3242b3808f10dd08fec80e60170a7c00309c7841f2df310aec6019e070139782968008138e087e8242119048053d7f807fac05bc9f42c638df23001805894717c6f90b0be255eb53a631c0051ce4841fa32035fe1105601fc6f88a0840950e08b400411c804ff847e702312b02df9218d14277a42438915caad13a800a33920b7ecc28cfc31ed00ff9e80545d2c7c1c5c801c4de98b6121001c872419fc71488f1301fe7a035989f5c8117a45e1420030ce3c2afe1908308818020342823f707d66c0af12056a106f45015304c32008038f093ec91860b180140a968870a0146b100d7e1170f8f8d20d219006389c33a02fe202d921f633e12224808514698400509c9059f6242ba031347006058604fee033dbf1014a1000c36a00c29180dfd0aadc828211c018161813f8fc03f6e05f9103479992078f3e24809b244c7185800619c9063f7b04188830040585043e8c90ace023c437423fb2039805c29f000c271e107cb7cc42bb1806781c04e5e0a5a00204e3821fa090846412014f204620f881802ef07d04c031d04440f20480a7a21f1f2326077fe0881a00fe1f6a301148105a4880519c704ff3e423e3e1ec01ae880b011f2587d4b07a87e41008238e097ecdb2983360080b08077d71d1747c636a47eb808406859d878d858f85127c404028d2482efa8cac3801034201bf6e06168c30040585043ee4b8ecc22b719ca0080b0a087dc213e809064fd70101700060abe46061644a07c708030d2442df88f088097fd4be6716442008712c42b3c41d18072a46859f3aab9473b81658300b48900b4bc4b100a248e097eec5c315a594200104b0a097d90f328e67b841590872583c438de9f104020524026fba0ae0ee1bd7d83601820cb1598030a4703ff42ab720a0847006058604fe802db1012b807e2a1f009c0cc107555318014652014fcd687815807f4b1e017561f47e840208a3822fa13101102e01f8a87c027033041d554c6005194804df1874401700fa3363e013064088fc5bfa900a22900a3e3d8035d10161601fe6fa960f50fc82010471c12fe0fa098063a08881e409014f37c0df06a1126380412092189182700060392097e5f))))
  h (by decide+kernel)
theorem xf2wb74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (hp:HPass (2*g) u n ht)
 (hh3:g=0->u%4=3 -> -1<=ht)
 (tw4:(e-u)%4<=1) :
 0<=8*k+5*r-3*e-4*w-4*g+24*i-7*b-16*v+a-(a%2)+2*(g-g%8)+6*ht:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=e:=by clear*-en;omega
  have f6:0<=1+(-e):=by clear*-eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0<=r:=by clear*-rn;omega
  have f10:0<=i+k:=by clear*-ki;omega
  have f11:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f12:0<=a:=by clear*-an;omega
  have f13:0<=(-4)*(z/4)+z:=by clear*-zd;omega
  have f14:0<=(4)*(z/4)+(-z):=by clear*-zd;omega
  have f15:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f16:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f17:0<=1+(2)*(a/2)+(-a):=y9 _
  have f18:0<=3+(4)*(u/4)+(-u):=z2 _
  have f19:0<=7+(8)*(g/8)+(-g):=p3 _
  have f20:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear*-sp;omega
  have f21:0<=g:=by clear*-g0;omega
  have f22:0<=(-g):=by clear*-g0;omega
  have f23:(0<=w\/0<=k+w):=by clear*-zero;first | omega | (by_contra! tmp;have a0:=zero (by omega);omega)
  have f24:(0<=(-v)\/0<=(-2)+r):=by clear*-z3 ii vn iv;omega
  have f25:0<=(-4)*((e-u)/4)+e+(-u):=z1 _ _
  have f26:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f27:0<=2+ht:=by clear*-hl;omega
  have f28:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear*-h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f29:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear*-hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f30:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad g0;omega
  have f31:(0<=(-1)+(-(g/8))\/0<=(g/8)):=y7 _
  have f32:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=y7 _
  have f33:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f34:(0<=2+(-r)\/0<=(-3)+r):=y2 2 (-3) _ rfl
  have f35:(0<=(-1)+(g/8)+((r-e)/2)\/0<=(-(g/8))+(-((r-e)/2))):=by clear*-;omega
  have f36:(0<=(-1)+((r-e)/2)+(-2)*((e-u)/4)+(-2)*(z/4)+e+(-2)*i+(-2)*k+(2)*v\/0<=(-((r-e)/2))+(2)*((e-u)/4)+(2)*(z/4)+(-e)+(2)*i+(2)*k+(-2)*v):=by clear*-;omega
  have f37:(0<=(-2)+((e-u)/4)+(-3)*(u/4)+u\/0<=1+(-((e-u)/4))+(3)*(u/4)+(-u)):=by clear*-;omega
  have f38:(0<=1+(-k)\/0<=(-2)+k):=y2 1 (-2) _ rfl
  have f39:(0<=(-1)+(g/8)+i+k+(-2)*v\/0<=(-(g/8))+(-i)+(-k)+(2)*v):=by clear*-;omega
  have f40:(0<=(-(g/8))+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+v\/0<=(-1)+(g/8)+((e-u)/4)+(z/4)+i+k+(-v)):=by clear*-;omega
  have f41:(0<=(-1)+((e-u)/4)+(-3)*(z/4)+(-2)*i+(-r)+u+w\/0<=(-((e-u)/4))+(3)*(z/4)+(2)*i+r+(-u)+(-w)):=by clear*-;omega
  have f42:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f43:(0<=(u/4)+(-(z/4))\/0<=(-1)+(-(u/4))+(z/4)):=by clear*-;omega
  have f44:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f45:(0<=1+(-(g/8))+(u/4)+(-(z/4))+(-g)+(-i)+(-k)+v\/0<=(-2)+(g/8)+(-(u/4))+(z/4)+g+i+k+(-v)):=by clear*-;omega
  exact L9 (y1 9 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 (g/8))) (y1 3 (y3 ((r-e)/2)) (y3 ((e-u)/4)))) (y1 6 (y1 5 (y3 (u/4)) (y3 (z/4))) (y1 7 (y3 a) (y1 8 (y3 b) (y3 e))))) (y1 13 (y1 11 (y1 10 (y3 g) (y3 ht)) (y1 12 (y3 i) (y3 k))) (y1 15 (y1 14 (y3 r) (y3 u)) (y1 16 (y3 v) (y1 17 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=e:=by clear*-en;omega
  have f6:0<=1+(-e):=by clear*-eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0<=a:=by clear*-an;omega
  have f11:0<=z:=by clear*-zn;omega
  have f12:0<=(-4)*(g/4)+g:=by clear*-gd;omega
  have f13:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f16:0<=1+(2)*(a/2)+(-a):=y9 _
  have f17:0<=(-4)*(u/4)+u:=w4 _
  have f18:0<=3+(4)*(u/4)+(-u):=z2 _
  have f19:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f20:(0<=i+r+(-w)\/(0<=(-e)+(2)*g+(2)*i+r+(-2)*w\/0<=4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear*-ml;omega
  have f21:0<=(-4)+g:=by clear*-ge gd;omega
  have f22:0<=(-1)+(g/4):=by clear*-ge gd;omega
  have f23:0<=(-z):=by clear*-zz;omega
  have f24:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-g)+r:=by clear*-far;omega
  have f26:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear*-far;omega
  have f27:0<=(-4)*((e-u)/4)+e+(-u):=z1 _ _
  have f28:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f29:0<=2+ht:=by clear*-hl;omega
  have f30:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear*-h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f33:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f34:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=y2 1 (-2) _ rfl
  have f35:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=y2 2 (-3) _ rfl
  have f36:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=y5 _
  have f37:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f38:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f39:(0<=3+(-w)\/0<=(-4)+w):=y2 3 (-4) _ rfl
  have f40:(0<=(-1)+(-(u/4))\/0<=(u/4)):=y7 _
  have f41:(0<=((e-u)/4)+(u/4)+(-e)\/0<=(-1)+(-((e-u)/4))+(-(u/4))+e):=by clear*-;omega
  have f42:(0<=2+(-k)\/0<=(-3)+k):=y2 2 (-3) _ rfl
  have f43:(0<=(-(u/4))\/0<=(-1)+(u/4)):=y5 _
  have f44:(0<=6+(-w)\/0<=(-7)+w):=y2 6 (-7) _ rfl
  have f45:(0<=4+(-k)\/0<=(-5)+k):=y2 4 (-5) _ rfl
  have f46:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f47:(0<=(-((e-u)/4))+(3)*(u/4)+e+(-u)\/0<=(-1)+((e-u)/4)+(-3)*(u/4)+(-e)+u):=by clear*-;omega
  have f48:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=y2 1 (-2) _ rfl
  have f49:(0<=4+(-w)\/0<=(-5)+w):=y2 4 (-5) _ rfl
  have f50:(0<=(-2)+(3)*((e-u)/4)+(-(u/4))+u\/0<=1+(-3)*((e-u)/4)+(u/4)+(-u)):=by clear*-;omega
  have f51:(0<=((e-u)/4)\/0<=(-1)+(-((e-u)/4))):=by clear*-;omega
  have f52:(0<=6+(-u)\/0<=(-7)+u):=y2 6 (-7) _ rfl
  have f53:(0<=6+(-((r-e)/2))+(2)*((e-u)/4)+(-(u/4))\/0<=(-7)+((r-e)/2)+(-2)*((e-u)/4)+(u/4)):=by clear*-;omega
  have f54:(0<=5+(-k)\/0<=(-6)+k):=y2 5 (-6) _ rfl
  have f55:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=y2 1 (-2) _ rfl
  exact J0 (y1 9 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 (g/4))) (y1 3 (y3 (g/8)) (y3 ((r-e)/2)))) (y1 6 (y1 5 (y3 ((e-u)/4)) (y3 (u/4))) (y1 7 (y3 a) (y1 8 (y3 b) (y3 e))))) (y1 13 (y1 11 (y1 10 (y3 g) (y3 ht)) (y1 12 (y3 i) (y3 k))) (y1 15 (y1 14 (y3 r) (y3 u)) (y1 16 (y3 v) (y1 17 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-e):=by clear*-eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0<=r:=by clear*-rn;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0<=a:=by clear*-an;omega
  have f10:0<=z:=by clear*-zn;omega
  have f11:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f14:0<=1+(2)*(a/2)+(-a):=y9 _
  have f15:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f16:0<=(-4)+g:=by clear*-ge gd;omega
  have f17:0<=(-1)+(g/4):=by clear*-ge gd;omega
  have f18:0<=(-z):=by clear*-zz;omega
  have f19:0<=u:=by clear*-near;omega
  have f20:0<=(-u):=by clear*-near;omega
  have f21:0<=(-1)+n:=by clear*-near;omega
  have f22:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f23:0<=2+ht+(-n):=by clear*-hn;omega
  have f24:(0<=3+(-n)\/0<=(-3)+ht):=by clear*-hn;omega
  have f25:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f26:(0<=3+(-r)\/0<=(-4)+r):=y2 3 (-4) _ rfl
  have f27:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=y2 1 (-2) _ rfl
  have f28:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f29:(0<=1+(-k)\/0<=(-2)+k):=y2 1 (-2) _ rfl
  have f30:(0<=4+(-g)\/0<=(-5)+g):=y2 4 (-5) _ rfl
  have f31:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f32:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=y5 _
  have f33:(0<=(-ht)\/0<=(-1)+ht):=y5 _
  have f34:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=y7 _
  exact J2 (y1 8 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 (g/4))) (y1 3 (y3 (g/8)) (y3 ((r-e)/2)))) (y1 6 (y1 5 (y3 a) (y3 b)) (y1 7 (y3 e) (y3 g)))) (y1 12 (y1 10 (y1 9 (y3 ht) (y3 i)) (y1 11 (y3 k) (y3 n))) (y1 14 (y1 13 (y3 r) (y3 u)) (y1 15 (y3 v) (y1 16 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=1+(-e):=by clear*-eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0<=a:=by clear*-an;omega
  have f10:0<=z:=by clear*-zn;omega
  have f11:0<=(-4)*(g/4)+g:=by clear*-gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0<=1+(2)*(a/2)+(-a):=y9 _
  have f16:0<=(-4)*(u/4)+u:=w4 _
  have f17:0<=3+(4)*(u/4)+(-u):=z2 _
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:0<=(-4)+g:=by clear*-ge gd;omega
  have f20:0<=(-z):=by clear*-zz;omega
  have f21:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear*-high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f26:(0<=(-v)\/0<=(-1)+a):=by clear*-high ii iv vn;omega
  have f27:0<=(-4)*((e-u)/4)+e+(-u):=z1 _ _
  have f28:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f29:0<=2+ht:=by clear*-hl;omega
  have f30:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear*-h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f33:(0<=1+(-k)\/0<=(-2)+k):=y2 1 (-2) _ rfl
  have f34:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f35:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=y2 1 (-2) _ rfl
  have f36:(0<=(-(g/8))\/0<=(-1)+(g/8)):=y5 _
  have f37:(0<=14+(-u)\/0<=(-15)+u):=y2 14 (-15) _ rfl
  have f38:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=y2 2 (-3) _ rfl
  have f39:(0<=(-4)+(-((e-u)/4))\/0<=3+((e-u)/4)):=y2 (-4) 3 _ rfl
  have f40:(0<=11+(-w)\/0<=(-12)+w):=y2 11 (-12) _ rfl
  have f41:(0<=1+(-(g/4))+(g/8)\/0<=(-2)+(g/4)+(-(g/8))):=by clear*-;omega
  have f42:(0<=9+(-r)\/0<=(-10)+r):=y2 9 (-10) _ rfl
  have f43:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=y2 3 (-4) _ rfl
  have f44:(0<=11+b+g+(-2)*i+(-r)+(-u)\/0<=(-12)+(-b)+(-g)+(2)*i+r+u):=by clear*-;omega
  have f45:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=y2 3 (-4) _ rfl
  have f46:(0<=((e-u)/4)+(u/4)+(-e)\/0<=(-1)+(-((e-u)/4))+(-(u/4))+e):=by clear*-;omega
  have f47:(0<=8+(-r)\/0<=(-9)+r):=y2 8 (-9) _ rfl
  have f48:(0<=(-1)+(-(g/4))+(2)*(g/8)+e+(-2)*g+(-i)+k+(-2)*r+(2)*w\/0<=(g/4)+(-2)*(g/8)+(-e)+(2)*g+i+(-k)+(2)*r+(-2)*w):=by clear*-;omega
  have f49:(0<=12+(-g)\/0<=(-13)+g):=y2 12 (-13) _ rfl
  have f50:(0<=(-a)\/0<=(-1)+a):=y5 _
  have f51:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f52:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=y2 (-5) 4 _ rfl
  have f53:(0<=17+(-w)\/0<=(-18)+w):=y2 17 (-18) _ rfl
  have f54:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=y2 4 (-5) _ rfl
  have f55:(0<=(-6)+(-((e-u)/4))\/0<=5+((e-u)/4)):=y2 (-6) 5 _ rfl
  have f56:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f57:(0<=(-u)\/0<=(-1)+u):=y5 _
  have f58:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=y2 1 (-2) _ rfl
  have f59:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=y7 _
  have f60:(0<=(-1)+(-(u/4))\/0<=(u/4)):=y7 _
  have f61:(0<=2+(-r)\/0<=(-3)+r):=y2 2 (-3) _ rfl
  have f62:(0<=6+(-u)\/0<=(-7)+u):=y2 6 (-7) _ rfl
  have f63:(0<=1+(-a)\/0<=(-2)+a):=y2 1 (-2) _ rfl
  have f64:(0<=(-2)+(-((e-u)/4))+(-(u/4))+e\/0<=1+((e-u)/4)+(u/4)+(-e)):=by clear*-;omega
  have f65:(0<=2+(-k)\/0<=(-3)+k):=y2 2 (-3) _ rfl
  have f66:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=y2 (-2) 1 _ rfl
  exact J1 (y1 9 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 (g/4))) (y1 3 (y3 (g/8)) (y3 ((r-e)/2)))) (y1 6 (y1 5 (y3 ((e-u)/4)) (y3 (u/4))) (y1 7 (y3 a) (y1 8 (y3 b) (y3 e))))) (y1 13 (y1 11 (y1 10 (y3 g) (y3 ht)) (y1 12 (y3 i) (y3 k))) (y1 15 (y1 14 (y3 r) (y3 u)) (y1 16 (y3 v) (y1 17 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩⟩,⟨⟨⟨⟨f50,f51⟩,⟨f52,f53⟩⟩,⟨⟨f54,f55⟩,⟨f56,f57⟩⟩⟩,⟨⟨⟨f58,f59⟩,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩⟩⟩⟩
private def j9:=(y1 11 (y1 5 (y1 2 (y1 1 Q0 (y3 (y4 (y0 j2 w0)))) (y1 3 (y3 (y4 (y0 (y0 z6 z9) w8))) (y1 4 (y3 X8) (y3 (y4 (y0 (y0 X5 H4) w7)))))) (y1 8 (y1 6 (y3 (y4 (y0 (y0 X4 S0) p8))) (y1 7 nP6 (y3 (y4 (y0 w0 z8))))) (y1 9 (y3 (y4 (y0 (y0 (y0 (y0 j2 G8) S4) C9) w6))) (y1 10 (y3 J6) F3)))) (y1 16 (y1 13 (y1 12 P2 (y3 (y4 (y0 (y0 (z0 7) (y6 (8) 2)) j0)))) (y1 14 X3 (y1 15 (y3 (y4 j0)) (y3 (y4 (y0 (y0 w0 w7) w6)))))) (y1 19 (y1 17 (y3 (y8 (y4 w8) (y4 (y0 p7 w7)))) (y1 18 (y3 (y8 (y4 (y0 (y0 (y0 j1 z8) p8) z4)) (y4 (y0 (y0 (y0 j1 p6) w7) w6)))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 F4 (y6 (-24) 2)) (y6 (6) 5)) (y6 (2) 6)) (y6 (6) 7)) (y6 (-19) 8)) (y6 (-8) 9)) (y6 (-6) 10)) (y6 (20) 11)) (y6 (4) 12)))))) (y1 20 (y3 N0) (y1 21 D7 Q7)))))
private theorem L1(c:Int.Internal.Linear.Context)(h:present c j9):False :=
 sumFalse c j9
  (WD 19 (jI 398467 0xf500c) (WD 16 (WD 17 (WD 20 (jI 132227 0x6029) (WD 21 (jI 132228 0xf0023) (jI 664205 0xc62f0185c2c2c02e94ab10))) (WD 21 (jI 132228 0xf0023) (WD 20 (jI 132227 0x6029) (jI 664203 0x18c5e0313a5806d794580)))) (jI 664204 0x5e04b4b91846009a30844)))
  h (by decide+kernel)
private def h2:=(y1 20 (y1 10 (y1 5 (y1 2 N3 (y1 3 K7 (y1 4 F8 E2))) (y1 7 (y1 6 X3 (y3 (y4 E3))) (y1 8 K2 (y1 9 U1 V8)))) (y1 15 (y1 12 (y1 11 (y3 (y4 E4)) (y3 (y4 E5))) (y1 13 F3 (y1 14 (y3 (y4 (y0 (y0 j1 D1) z4))) E6))) (y1 17 (y1 16 I1 C7) (y1 18 I2 (y1 19 y0b (y3 S9)))))) (y1 30 (y1 25 (y1 22 (y1 21 P6 E0) (y1 23 (y3 (y8 (y4 (y0 (y6 (-5) 8) M7)) (y4 (y0 (y0 U0 w1) w9)))) (y1 24 (y3 (y8 (y4 (y0 (y0 z8 w1) w2)) (y4 (y0 (y0 (y0 H3 Q4) w8) w2)))) (y3 (y4 (y0 (y0 (y0 (y0 P7 (y6 (-8) 10)) (y6 (-6) 11)) (y6 (20) 13)) (y6 (4) 14))))))) (y1 27 (y1 26 D7 (y3 (y8 (y4 (y0 j7 w2)) (y4 (y0 J8 w9))))) (y1 28 (y3 N9) (y1 29 Q3 U9)))) (y1 35 (y1 32 (y1 31 (y3 (y8 (y4 (y0 j4 p8)) (y4 (y0 J7 w7)))) D3) (y1 33 G9 (y1 34 Q5 C2))) (y1 37 (y1 36 (y3 U8) (y3 y0p)) (y1 38 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 j7 H5) j1) H7) (y6 (6) 3)) p1) H4) j5) z9) G7) F9) w1) (y6 (-4) 13)) w2)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 J8 (w3 0)) J9) H8) (y6 (-6) 3)) p5) S0) j0) w0) (y6 (-3) 9)) C5) w8) (y6 (4) 13)) w9)))) (y1 39 S7 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 z6 j1) (y6 (-3) 2)) (y6 (6) 3)) H4) j5) U0) G7) w7) S1) (y6 (-3) 13))) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 p7 J9) (y6 (3) 2)) (y6 (-6) 3)) S0) j0) Q4) (y6 (-3) 9)) p8) S2) (y6 (3) 13)))))))))))
private theorem L2(c:Int.Internal.Linear.Context)(h:present c h2):False :=
 sumFalse c h2
  (WD 22 (jI 664205 0x1315dbc85e68f009e0fb194c) (WD 25 (jI 132227 0x64e7) (WD 26 (jI 533133 0x5980ad5d12e00fd4b484a4) (WD 27 (jI 787343 0x22140780c8a5777b3ca20b089615640000) (WD 28 (jI 132227 0x418e) (WD 29 (WD 30 (WD 31 (WD 32 (jI 263052 0x8c00e0846120b21) (jI 533388 0x6857009616a0bbca2c93)) (jI 533388 0x137009616a0bbca2c906a)) (WD 33 (WD 34 (WD 23 (jI 664461 0xc1b47cc00c509daef2d8b288) (WD 35 (jI 664462 0x860da3e818a6276b84b2d8b2c8) (WD 36 (WS 13 3 0x412108c81e) (jI 533387 0x6017c25859b9bbd7241148)))) (jI 533387 0x5c047c02585bbbd7241148)) (WD 37 (jI 263051 0x36e88027ad0848c30) (WD 23 (jI 533135 0x6007800fe63082af210914422) (WD 38 (jI 533135 0x10c02fcc62615790848a003c28) (WD 39 (jI 263305 0x35600541562540) (jI 664209 0x1623003d3017c6a61d8941e2445a9b98c))))))) (jI 533388 0x33c0258ca0be8b049148)))))))
  h (by decide+kernel)
private def h4:=(y1 16 (y1 8 (y1 4 y0v (y1 6 (y1 5 (y3 (y4 (y0 F2 w2))) (y3 (y4 y0H))) y0I)) (y1 12 (y1 10 (y1 9 (y3 (y4 (y0 z8 w7))) (y3 (y4 y0J))) (y1 11 K2 C1)) (y1 14 (y1 13 V8 V9) (y1 15 I0 I1)))) (y1 24 (y1 20 (y1 18 (y1 17 C7 I2) (y1 19 V1 (y3 (y4 (y0 j5 w2))))) (y1 22 (y1 21 F8 (y3 C8)) (y1 23 (y3 y0K) y0L))) (y1 28 (y1 26 (y1 25 y0M (y3 y0N)) (y1 27 (y3 (y4 (y0 (y0 (y0 (y0 P7 (y6 (-8) 10)) (y6 (-6) 12)) (y6 (20) 14)) J3))) Q1)) (y1 30 (y1 29 D7 (y3 y0r)) (y1 31 G9 (y1 32 (y3 (y8 (y4 (y0 (y0 (y0 (y0 D5 j0) w0) w8) w9)) (y4 (y0 (y0 (y0 (y0 p5 j5) z9) w1) w2)))) Q5))))))
private def bKH:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem L4(c:Int.Internal.Linear.Context)(h:present c h4):False :=
 sumFalse c h4
  (bKH 0x163060c183070d9e7c53d0defc0c05a42004d2800208a3c20f717c27a04bd7e00b80e0815009c24400c328f097dc228008120c0bf74c993e64c9c4030cb1070d522ee2cd2440008238d073ee66e6418d67e82f621802ea5b900208a4422f708a002048302fe0ca058067832824019c604c09000812140ef70216486091610014747804003400b8864018852013fb8450010241817f065044033bc64c9f3264e1610990062f40b648da970280200e341ef708a002048302fe0ca058067832824019c604c09000812140ef148022383062428115c102284854c10b00a339109fe0ca08806762890840a21721004038b057e0c2058067830824019db3879f14f437bf030169080134a0008228f083dc228008120c0bfe41d98c006048403be0c208806760c183060e1b3cf8a7a1bdf8180b484009a500041147841ec2f005a52bdd2634c8118001467180efb8450010241817ec99326504c45442d7550ec252c382c6c6402f081a60018052215fc1940b00cf065048033c084a139432eeee13583a307c56017467200061948855f065044033c1840b00cf061048033b670f3e29e86f7e0602d210026940010451e107b8450010241817fc83b31800c0908077c1841100ce4f)
  h (by decide+kernel)
private def h3:=(y1 25 (y1 12 (y1 6 (y1 3 (y1 1 S8 (y1 2 Q0 E0)) (y1 4 U1 (y1 5 K9 (y3 y0i)))) (y1 9 (y1 7 (y3 (y4 y0X)) (y1 8 (y3 (y4 y0Y)) (y3 (y4 (y0 (y0 y0Z H6) p9))))) (y1 10 X3 (y1 11 M3 (y3 (y4 (y0 (y6 (-4) 2) w7))))))) (y1 18 (y1 15 (y1 13 y00 (y1 14 X0 X1)) (y1 16 F3 (y1 17 (y3 (y4 (y0 (y0 j1 M8) w9))) (y3 (y4 (y0 (y0 z6 (y6 (2) 6)) w2)))))) (y1 21 (y1 19 y0D (y1 20 F0 F1)) (y1 23 (y1 22 C7 (y3 (y4 E1))) (y1 24 X7 (y3 (y4 (y0 z8 p4)))))))) (y1 38 (y1 31 (y1 28 (y1 26 (y3 (y4 (y0 (y0 (y0 j0 C5) z5) j6))) (y1 27 (y3 (y4 (y0 (y0 (y0 j5 F9) w5) p9))) P4)) (y1 29 (y3 (y4 (y0 (y0 (y0 (y0 (y0 j4 J4) (y6 (4) 10)) (y6 (5) 11)) (y6 (4) 13)) (y6 (-5) 16)))) (y1 30 (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 F4 (y6 (-24) 3)) (y6 (6) 8)) (y6 (-6) 9)) (y6 (6) 10)) (y6 (-19) 11)) (y6 (-8) 12)) (y6 (-6) 13)) (y6 (20) 15)) X6))) D7))) (y1 34 (y1 32 (y3 T9) (y1 33 (y3 (y8 (y4 (y0 z6 w2)) (y4 (y0 p7 w9)))) D3)) (y1 36 (y1 35 (y3 (y8 (y4 (y0 j7 w5)) (y4 (y0 J8 z5)))) y0a) (y1 37 S7 C2)))) (y1 44 (y1 41 (y1 39 M2 (y1 40 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 z7 H7) w8) w5) j3) j6)) (y4 (y0 (y0 (y0 (y0 H8 w1) z5) p4) p9)))) Q8)) (y1 42 S6 (y1 43 G9 (y3 (y8 (y4 (y0 (y0 j4 w5) j3)) (y4 (y0 (y0 J7 z5) p4))))))) (y1 47 (y1 45 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 j4 H5) j1) H7) (y6 (6) 3)) z9) z8) p8) M7) nP4) z5) H6) p9)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 J7 (w3 0)) J9) H8) (y6 (-6) 3)) w0) p6) w7) C9) U6) w5) J3) j6)))) (y1 46 Q1 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 z7 K4) p5) z8) w5) j3)) (y4 (y0 (y0 (y0 (y0 K3 p1) p6) z5) p4)))))) (y1 49 (y1 48 (y3 (y8 (y4 (y0 (y0 P8 z5) p4)) (y4 (y0 (y0 P9 w5) j3)))) (y3 (y8 (y4 (y0 (y0 (y0 P8 w1) z5) p4)) (y4 (y0 (y0 (y0 P9 w8) w5) j3))))) (y1 50 (y3 I9) (y3 (y8 (y4 (y0 (y0 z7 C0) H4)) (y4 (y0 X9 S0))))))))))
private def bKI:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem L3(c:Int.Internal.Linear.Context)(h:present c h3):False :=
 sumFalse c h3
  (bKI 0x3c7d02144914234c4aaa70228503aafbca920e28d8e000a338f08de55ab97b062c8703e4983e03fb003497863fe31627d90e74c3140018672417ba0c8826411015ef104087e04fc06b5924200033482014471e11bd8b006b33180201100302c402ef60c01accc840430000c0b100bb9407ec0a508046c02e86aa0520030146840e82d2129054057d89c61b4500fc325a148eca138008138e07df54d411b65100010122013781a0450020584035e94a2ea3e600e8522f59d1a04d95124b100c338e091e974e3c4de11289183147260a5606276e4c45c80390e442d7823c4a0c4144c41004048a059e50a70bf6604388749dc2d262b1282c22194430316000729c8860f4260f85c5f110c02525c5463428d1c648080519c804ceb3a2c79166022ab070c9852601fa9c00100720133d2476959808aae9a567040a008038c071c80ba5d26393009418af18b1a7d23244028ce402678c404a21060040b0a07bc894792b026c22012600c29100abcc24d5810ac104006148704de750e1c5ab86019a0174d8132b14a0008038f085e954ac50a11de30001fdd34ace081401007180fb99ba9540a8a0020243824e3227e492a02459106600c09140cbac4b7015c2091080a79880309c6036e39b600b9a136600c090e0a3afc3bc9810d1d38877172984cae0e1b8238f874801c10880729c986ae8212101044057a2140780d8a1757d3ca20b28814312b2000000601c8056e28300d4298174d12507040940010071c103b6848010241816e41)
  h (by decide+kernel)
theorem xf2fa74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4->z=0->u=0->2<=D/\(4<=n->6<=D)) :
 0<=8*k+6*r-2*e-4*w-6*g+19*i-6*b-20*v+2*a-2*(a%2)+4*(1*D)+3*(g-g%8)+8*(if 0<g then e else 0):=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only[g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=(-b)+i:=by clear*-bi;omega
  have f2:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f3:0<=1+(-e):=by clear*-eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f6:0<=r:=by clear*-rn;omega
  have f7:0<=i+k:=by clear*-ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0<=a:=by clear*-an;omega
  have f10:0<=1+D:=by clear*-lo;omega
  have f11:0<=1+(2)*(a/2)+(-a):=y9 _
  have f12:0<=7+(8)*(g/8)+(-g):=p3 _
  have f13:0<=g:=by clear*-g0;omega
  have f14:0<=(-g):=by clear*-g0;omega
  have f15:0<=i+r+(-w):=by clear*-wi;omega
  have f16:(0<=(-v)\/0<=(-2)+r):=by clear*-z3 ii vn iv;omega
  have f17:(0<=D+k+(-r)+w\/0<=D+(-k)+r+(-w)):=by clear*-zl;omega
  have f18:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(2)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad g0;omega
  have f19:(0<=(-1)+(-(g/8))\/0<=(g/8)):=y7 _
  have f20:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f21:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=y7 _
  exact L1 (y1 6 (y1 3 (y1 1 (y3 (a/2)) (y1 2 (y3 D) (y3 (g/8)))) (y1 4 (y3 ((r-e)/2)) (y1 5 (y3 a) (y3 b)))) (y1 9 (y1 7 (y3 e) (y1 8 (y3 g) (y3 i))) (y1 11 (y1 10 (y3 k) (y3 r)) (y1 12 (y3 v) (y3 w))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=e:=by clear*-en;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f7:0<=a:=by clear*-an;omega
  have f8:0<=z:=by clear*-zn;omega
  have f9:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f10:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f11:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f12:0<=1+D:=by clear*-lo;omega
  have f13:0<=D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f14:0<=1+(2)*(u/2)+(-u):=y9 _
  have f15:0<=1+(2)*(a/2)+(-a):=y9 _
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0<=(-4)+g:=by clear*-ge gd;omega
  have f18:0<=(-1)+(g/4):=by clear*-ge gd;omega
  have f19:0<=(-z):=by clear*-zz;omega
  have f20:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-g)+r:=by clear*-far;omega
  have f22:(0<=(-5)*g+(4)*r\/0<=(-2)*g+r+w):=by clear*-far;omega
  have f23:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear*-far;omega
  have f24:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f25:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f26:(0<=3+(-w)\/0<=(-4)+w):=y2 3 (-4) _ rfl
  have f27:(0<=1+(-u)\/0<=(-2)+u):=y2 1 (-2) _ rfl
  have f28:(0<=(-(u/2))\/0<=(-1)+(u/2)):=y5 _
  have f29:(0<=(-1)+(-D)\/0<=D):=y7 _
  have f30:(0<=2+(-k)\/0<=(-3)+k):=y2 2 (-3) _ rfl
  have f31:(0<=(-b)\/0<=(-1)+b):=y5 _
  have f32:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f33:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f34:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=y2 1 (-2) _ rfl
  have f35:(0<=1+(-a)\/0<=(-2)+a):=y2 1 (-2) _ rfl
  have f36:(0<=(-(a/2))\/0<=(-1)+(a/2)):=y5 _
  have f37:(0<=3+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-(u/2))+(-b)+e+(-g)+(3)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-4)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+(u/2)+b+(-e)+g+(-3)*i+(-2)*k+(-r)+(4)*v+w):=by clear*-;omega
  have f38:(0<=(-a)\/0<=(-1)+a):=y5 _
  have f39:(0<=1+D+(-3)*(g/4)+(6)*(g/8)+(-b)+e+(-2)*g+(3)*i+k+(2)*r+(-3)*v\/0<=(-2)+(-D)+(3)*(g/4)+(-6)*(g/8)+b+(-e)+(2)*g+(-3)*i+(-k)+(-2)*r+(3)*v):=by clear*-;omega
  exact L2 (y1 8 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 D)) (y1 3 (y3 (g/4)) (y3 (g/8)))) (y1 6 (y1 5 (y3 (u/2)) (y3 a)) (y1 7 (y3 b) (y3 e)))) (y1 12 (y1 10 (y1 9 (y3 g) (y3 i)) (y1 11 (y3 k) (y3 r))) (y1 14 (y1 13 (y3 u) (y3 v)) (y1 15 (y3 w) (y3 z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0<=r:=by clear*-rn;omega
  have f8:0<=i+k:=by clear*-ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0<=a:=by clear*-an;omega
  have f11:0<=z:=by clear*-zn;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0<=1+(2)*(a/2)+(-a):=y9 _
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0<=(-4)+g:=by clear*-ge gd;omega
  have f18:0<=(-z):=by clear*-zz;omega
  have f19:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20:0<=u:=by clear*-near;omega
  have f21:0<=(-u):=by clear*-near;omega
  have f22:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f23:0<=D+(-g)+i+r:=by clear*-near;omega
  have f24:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/(0<=3+(-n)\/0<=(-6)+D))))):=by clear*-flat near;by_contra! tmp;obtain⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/0<=(-2)+D)))):=by clear*-flat near;by_contra! tmp;obtain⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f26:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f27:(0<=(-(g/8))\/0<=(-1)+(g/8)):=y5 _
  have f28:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f29:(0<=(-k)\/0<=(-1)+k):=y5 _
  have f30:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f31:(0<=(-1)+(-((r-e)/2))+(-e)+g+(-n)+v\/0<=((r-e)/2)+e+(-g)+n+(-v)):=by clear*-;omega
  have f32:(0<=(-e)\/0<=(-1)+e):=y5 _
  exact L4 (y1 8 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 D)) (y1 3 (y3 (g/4)) (y3 (g/8)))) (y1 6 (y1 5 (y3 ((r-e)/2)) (y3 a)) (y1 7 (y3 b) (y3 e)))) (y1 12 (y1 10 (y1 9 (y3 g) (y3 i)) (y1 11 (y3 k) (y3 n))) (y1 14 (y1 13 (y3 r) (y3 u)) (y1 15 (y3 v) (y1 16 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=1+(-e):=by clear*-eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0<=a:=by clear*-an;omega
  have f10:0<=z:=by clear*-zn;omega
  have f11:0<=(-4)*(g/4)+g:=by clear*-gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0<=1+D:=by clear*-lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=y9 _
  have f18:0<=1+(2)*(a/2)+(-a):=y9 _
  have f19:0<=(-4)*(u/4)+u:=w4 _
  have f20:0<=3+(4)*(u/4)+(-u):=z2 _
  have f21:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f22:0<=(-4)+g:=by clear*-ge gd;omega
  have f23:0<=(-z):=by clear*-zz;omega
  have f24:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-a)+(-2)*g+r+w:=by clear*-high;omega
  have f26:0<=a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f27:0<=i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f28:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f29:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f30:(0<=(-1)+(-(a/2))\/0<=(a/2)):=y7 _
  have f31:(0<=3+(-w)\/0<=(-4)+w):=y2 3 (-4) _ rfl
  have f32:(0<=1+(-u)\/0<=(-2)+u):=y2 1 (-2) _ rfl
  have f33:(0<=(-(u/2))\/0<=(-1)+(u/2)):=y5 _
  have f34:(0<=3+(-r)\/0<=(-4)+r):=y2 3 (-4) _ rfl
  have f35:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=y2 1 (-2) _ rfl
  have f36:(0<=(-(u/4))\/0<=(-1)+(u/4)):=y5 _
  have f37:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=y2 1 (-2) _ rfl
  have f38:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f39:(0<=(-1)+(-2)*(g/4)+(-i)+(-r)+v+w\/0<=(2)*(g/4)+i+r+(-v)+(-w)):=by clear*-;omega
  have f40:(0<=2+(-k)\/0<=(-3)+k):=y2 2 (-3) _ rfl
  have f41:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f42:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f43:(0<=2+(-r)+v\/0<=(-3)+r+(-v)):=by clear*-;omega
  have f44:(0<=2+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-b)+e+(-g)+(4)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-3)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+b+(-e)+g+(-4)*i+(-2)*k+(-r)+(4)*v+w):=by clear*-;omega
  have f45:(0<=(-(g/8))\/0<=(-1)+(g/8)):=y5 _
  have f46:(0<=(-1)+(4)*(g/8)+((r-e)/2)+e+(-r)+v\/0<=(-4)*(g/8)+(-((r-e)/2))+(-e)+r+(-v)):=by clear*-;omega
  have f47:(0<=(-1)+(4)*(g/8)+e+(-g)+r+(-v)\/0<=(-4)*(g/8)+(-e)+g+(-r)+v):=by clear*-;omega
  have f48:(0<=(-1)+(4)*(g/8)+e+(-g)+i+r+(-v)\/0<=(-4)*(g/8)+(-e)+g+(-i)+(-r)+v):=by clear*-;omega
  have f49:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=y2 3 (-4) _ rfl
  have f50:(0<=(-1)+(2)*(u/4)+(-(u/2))\/0<=(-2)*(u/4)+(u/2)):=by clear*-;omega
  exact L3 (y1 9 (y1 4 (y1 2 (y1 1 (y3 (a/2)) (y3 D)) (y1 3 (y3 (g/4)) (y3 (g/8)))) (y1 6 (y1 5 (y3 ((r-e)/2)) (y3 (u/4))) (y1 7 (y3 (u/2)) (y1 8 (y3 a) (y3 b))))) (y1 13 (y1 11 (y1 10 (y3 e) (y3 g)) (y1 12 (y3 i) (y3 k))) (y1 15 (y1 14 (y3 r) (y3 u)) (y1 16 (y3 v) (y1 17 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩⟩,⟨⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩⟩⟩
private def h5:=(y1 18 (y1 9 (y1 4 (y1 2 y0d (y1 3 C4 y0P)) (y1 6 (y1 5 G4 y0s) (y1 7 y0t (y1 8 C6 y0u)))) (y1 13 (y1 11 (y1 10 y0j U2) (y1 12 C1 M4)) (y1 15 (y1 14 y0k y0l) (y1 16 F5 (y1 17 (y3 (y4 (y0 (y0 H5 X9) z5))) y0w))))) (y1 27 (y1 22 (y1 20 (y1 19 H9 (y3 (y8 (y4 (y0 (y0 I5 w1) D0)) (y4 (y0 (y0 S1 w6) D0))))) (y1 21 (y3 (y8 (y4 (y0 (y0 F9 z4) D9)) (y4 (y0 (y0 Z0 z4) p4)))) U3)) (y1 24 (y1 23 (y3 C3) (y3 (y8 (y4 w2) (y4 (y0 p7 z4))))) (y1 25 (y3 (y4 (y0 (y0 (y6 (-4) 4) w0) w5))) (y1 26 (y3 (y4 (y0 T3 z5))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 F6 (y6 (-3) 7)) (y6 (82) 8)) (y6 (41) 9)) (y6 (-100) 10)) (y6 (-41) 11)) (y6 (-41) 12)) (y6 (100) 14)) (y6 (11) 15)) (y6 (-85) 16)))))))) (y1 31 (y1 29 (y1 28 Q7 (y3 y0O)) (y1 30 M6 Q8)) (y1 33 (y1 32 (y3 N0) Q3) (y1 34 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 j8 H3) z9) w7) z4) w2) p4)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 N1 j2) w0) p8) w6) w9) j3)))) (y1 35 S5 (y3 (y8 (y4 (y0 N8 z9)) (y4 (y0 M1 w0))))))))))
private def bKJ:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem L5(c:Int.Internal.Linear.Context)(h:present c h5):False :=
 sumFalse c h5
  (bKJ 0x36509a00847a084844f4211b05cbd090880a081e59a1fe8b62f0075c00b39c7870eea12e7013a825003e64a661006128b065f2c1029c0000e180e77cba33851b1f424405a8e517524a1a88f50464b8380010038d0ade8ecf1518cc403a1681a0ab5518a386390831e00418e382d73d7778ca41160e0f5a9019e12275ce64f5a2dcf80eb8012638f0cdc664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207aee888d85c3fd7d142205103d6600bdb2f01d70051ca4038774f974670a363e84880b51ca2ea4943511ea08c970700020071a15bd1d9e2a319880742d034156aa31470c721063c00831c705ae7aeef194822c1c1eb52033c244eb9cc9eb45b9f01d70024c71e19bbcd12ec0058c5c2cda82a12ba75820bc00701c684efe41351800c0908073be814787d01128d363b19464a32fb8d831020deb5b8500024c71e18bd1f0f8bd74081476d8ec27ac8a3228c9f71b0620436e14000a31c806cfe41351800c0908073ae7cea24670f3446f201a8345a82a12bd446320823001c071a13bd1d9e2a319880742d034156aa31470c721063c00831c705af01480c0040b0806b9ea8bc92a0251a1ea89067024bac99d5b2783ac00801c705cf013108e17a0212113e8846dfa1211281e59a1fe8b62f0075c00b39c706af4787d01128d363b19464a32fb8d831020deb5b8500024c71e18bfaf05e2e2d0107a8c683d2710bd009175899aad89e075800a41c786afe41351800c0908073b85b10169a54487a514062a4944a30ac0c8171010038d0add3407aec67204f50638135146390a24f50419fccca40638012338f0c9e13a1347348e0040040487049cc2f59b2ec2eb44a240054040288e301e774f8664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207adb63a2236170ff5f450881440f59803ef011f0051ca4038774fa109a39a470020020243824e33279748e00578a2d06855d75842f0018071a12bf904d46003024201cef1f0f0a1804dc28ca1d4228127450d0bc00701c604afe41351800c0908073be80d5c0f0826007506316c2bcd40ea15fc2f1c66bca042024e71e1938a3cf2f5c00a34c729713d51451453ece242806c80820092148066fe41351800c0908073e6002200102c201ae51)
  h (by decide+kernel)
private def h6:=(y1 14 (y1 7 (y1 3 (y1 1 X3 (y1 2 (y3 J6) S8)) (y1 5 (y1 4 Z1 (y3 (y4 (y0 j5 w0)))) (y1 6 (y3 (y4 Z2)) F8))) (y1 10 (y1 8 Z3 (y1 9 (y3 (y4 Z4)) (y3 (y4 Z5)))) (y1 12 (y1 11 F5 (y3 (y4 (y0 (y0 H5 X5) w7)))) (y1 13 (y3 (y4 (y0 (y0 z6 X4) p8))) H9)))) (y1 21 (y1 17 (y1 15 (y3 (y4 F7)) (y1 16 Q2 Z6)) (y1 19 (y1 18 K7 (y3 (y8 (y4 (y0 (y0 M8 z8) z4)) (y4 (y0 (y0 M8 j5) z8))))) (y1 20 (y3 Z7) Z8))) (y1 24 (y1 22 Q1 (y1 23 S7 (y3 (y8 (y4 (y0 j7 p8)) (y4 E1))))) (y1 26 (y1 25 S6 (y3 (y8 (y4 (y0 D8 z9)) N4))) (y1 27 D7 G1)))))
private theorem L6(c:Int.Internal.Linear.Context)(h:present c h6):False :=
 sumFalse c h6
  (WD 18 (WD 20 (WD 21 (jI 1208975 0xfa42046d941389c1387c5995f1f3c42edc129308) (WD 22 (jI 1073807 0xb84a4231b16e2e120b94833c4975ccc00ff047c) (WD 23 (jI 934542 0x40e400b482e343a5160dd86200f370c4) (WD 24 (jI 1069710 0x2dc902cc231b6e242e9ea4975c33803cf247c) (WD 25 (WD 26 (WD 27 (jI 132227 0x4d4c) (jI 398220 0x20051ac4210461521)) (jI 1069710 0x3d6902cc231bb02e007c89475c33ab74f275c)) (jI 934541 0x4b7202a30874a308a928b7ba3d4)))))) (jI 1069709 0x2a604481f4e9b07a51c32514a4ba294)) (jI 934541 0xa2f1551d28c22a4a04a28ba17c))
  h (by decide+kernel)
private def h8:=(y1 14 (y1 7 (y1 3 (y1 1 X3 (y1 2 (y3 J6) Z1)) (y1 5 (y1 4 (y3 (y4 (y0 z6 j2))) (y3 (y4 (y0 (y0 X5 j2) z8)))) (y1 6 (y3 (y4 (y0 (y0 X4 H3) p6))) U3))) (y1 10 (y1 8 (y3 (y4 Z2)) (y1 9 F8 Z3)) (y1 12 (y1 11 (y3 (y4 Z4)) (y3 (y4 Z5))) (y1 13 H9 (y3 (y4 F7)))))) (y1 21 (y1 17 (y1 15 Z6 (y1 16 nP6 (y3 (y4 p8)))) (y1 19 (y1 18 (y3 (y4 (y0 (y0 (y0 H5 H4) j5) z8))) (y3 Z7)) (y1 20 S7 Q7))) (y1 24 (y1 22 Q5 (y1 23 (y3 y01) (y3 y0F))) (y1 26 (y1 25 (y3 (y8 (y4 (y0 j4 p6)) (y4 (y0 J7 z8)))) S6) (y1 27 (y3 (y8 (y4 (y0 z7 w6)) (y4 z4))) (y3 (y8 (y4 (y0 N1 w1)) (y4 (y0 j8 w8)))))))))
private theorem L8(c:Int.Internal.Linear.Context)(h:present c h8):False :=
 sumFalse c h8
  (WD 19 (jI 1069710 0x5d041eac82dc28b89128eb867240099e4a0) (WD 20 (jI 132228 0xe8023) (WD 21 (WD 22 (jI 1069710 0x922c8211b64702e244a3ae19c026b70f22ec) (WD 23 (WD 24 (WD 25 (jI 1069711 0x5b804c961fc107ab2251712251d70cf491e4a0) (WD 26 (jI 926607 0xcf68c80a2544378403c289415da895710668) (WD 27 (jI 262795 0x322011a0175415481) (jI 263301 0x11809244)))) (jI 934542 0xf05a08d3c0026ba9c69111a18805cdd)) (jI 922510 0x31121d004d130f308568118fe05c618))) (jI 1073807 0x384947e020f5522285c24451d7334915b9e1))))
  h (by decide+kernel)
private def h7:=(y1 37 (y1 18 (y1 9 (y1 4 (y1 2 N3 (y1 3 K7 F8)) (y1 6 (y1 5 E2 (y3 (y4 V4))) (y1 7 (y3 (y4 E3)) (y1 8 K2 U1)))) (y1 13 (y1 11 (y1 10 (y3 (y4 (y0 (y6 (-4) 1) w0))) (y3 (y4 (y0 K5 z9)))) (y1 12 (y3 (y4 E4)) (y3 (y4 E5)))) (y1 15 (y1 14 F5 (y3 (y4 (y0 (y0 H5 D1) z4)))) (y1 16 E6 (y1 17 (y3 (y4 (y0 j1 H7))) H9))))) (y1 27 (y1 22 (y1 20 (y1 19 Q2 (y3 S9)) (y1 21 P6 (y3 (y4 (y0 E8 w9))))) (y1 24 (y1 23 (y3 (y4 (y0 (y0 (y0 z8 S1) (y6 (-4) 13)) w2))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 j4 G2) (y6 (4) 8)) (y6 (5) 9)) M7) (y6 (-5) 14))))) (y1 25 (y3 (y4 (y0 (y0 K3 j5) w6))) (y1 26 (y3 (y4 (y0 (y0 (y0 z6 K4) j0) z4))) (y3 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 F6 (y6 (-3) 6)) (y6 (-15) 7)) (y6 (41) 8)) (y6 (-100) 9)) (y6 (-41) 10)) (y6 (-41) 11)) (y6 (100) 13)) (y6 (11) 14)) (y6 (-85) 15)))))))) (y1 32 (y1 29 (y1 28 (y3 P3) D3) (y1 30 (y3 y0n) (y1 31 (y3 (y8 (y4 (y0 p7 L0)) (y4 (y0 z6 j8)))) M5))) (y1 34 (y1 33 P5 (y3 (y8 (y4 (y0 J7 L0)) (y4 (y0 j4 j8))))) (y1 35 (y3 (y8 (y4 (y0 (y0 (y0 (y0 z6 (y6 (2) 1)) p6) w8) z5)) (y4 (y0 (y0 (y0 (y0 p7 (y6 (-2) 1)) z8) w1) w5)))) (y1 36 (y3 (y8 (y4 (y0 (z0 8) z9)) (y4 (y0 (p0 (z0 9)) w0)))) (y3 y0G))))))) (y1 55 (y1 46 (y1 41 (y1 39 (y1 38 (y3 (y8 (y4 (y0 (z0 17) w6)) (y4 (y0 (p0 (z0 18)) z4)))) (y3 (y8 (y4 (y0 (z0 6) p8)) (y4 (y0 J5 w7))))) (y1 40 (y3 (y8 (y4 (y0 (y0 (y0 K6 j8) j0) z4)) (y4 (y0 (y0 (y0 (z0 12) L0) j5) w6)))) (y3 (y8 (y4 (y0 X2 L0)) (y4 (y0 D8 j8)))))) (y1 43 (y1 42 (y3 (y8 (y4 (y0 (z0 7) p1)) (y4 (y0 (p0 (z0 8)) p5)))) G9) (y1 44 Z8 (y1 45 D7 (y3 (y8 (y4 (y0 (y0 (y0 F7 w0) p6) w8)) (y4 (y0 (y0 (y0 (y0 j7 H4) z9) z8) w1)))))))) (y1 50 (y1 48 (y1 47 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y6 (2) 0) U0) D6) w7) S1) (y6 (-3) 13)) J3)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 S3 Q4) (y6 (-4) 9)) p8) S2) (y6 (3) 13)) H6)))) (y3 (y8 (y4 (y0 (z0 12) z9)) (y4 (y0 K6 w0))))) (y1 49 C2 (y3 (y8 (y4 (y0 (z0 12) p1)) (y4 (y0 K6 p5)))))) (y1 52 (y1 51 (y3 (y8 (y4 (y0 (y0 (y0 H5 S0) z8) D0)) (y4 (y0 (y0 (y0 K1 H4) p6) D9)))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y6 (2) 1) (p2 2)) p6) p8) z5) j3)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 z7 (y6 (-2) 1)) (w3 2)) z8) w7) w5) p4))))) (y1 53 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y6 (2) 0) (y6 (3) 1)) H8) (y6 (-3) 8)) D6) F9) w1) G3) J3)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 S3 (y6 (-3) 1)) H7) G8) (y6 (-4) 9)) C5) w8) D4) H6)))) (y1 54 (y3 (y8 (y4 (y0 (z0 10) p1)) (y4 (y0 (p0 (z0 11)) p5)))) (y3 (y8 (y4 (y0 (y0 (z0 11) w8) D4)) (y4 (y0 (y0 (p0 (z0 12)) w1) G3))))))))) (y1 64 (y1 59 (y1 57 (y1 56 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (z0 7) (y6 (-3) 1)) w0) w8) z5)) (y4 (y0 (y0 (y0 (y0 (p0 (z0 8)) (y6 (3) 1)) z9) w1) w5)))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 (z0 5) (w3 0)) (y6 (3) 3)) p5) j0)) (y4 (y0 (y0 (y0 (y0 D2 H5) (y6 (-3) 3)) p1) j5))))) (y1 58 (y3 (y8 (y4 (y0 (z0 23) w2)) (y4 (y0 (p0 (z0 24)) w9)))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 J5 (w3 0)) j8) p5) j0)) (y4 (y0 (y0 (y0 (y0 (z0 6) H5) L0) p1) j5)))))) (y1 61 (y1 60 Q5 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 H5 j1) S0) (y6 (2) 7)) (y6 (-5) 8)) J4) w8) w5) (y6 (4) 14)) J3)) (y4 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 (y0 K1 J9) H4) G2) (y6 (5) 8)) S4) w1) z5) K0) H6))))) (y1 62 (y3 (y8 (y4 (y0 (y0 D8 J9) j3)) (y4 (y0 (y0 X2 j1) p4)))) (y1 63 (y3 (y8 (y4 (y0 (z0 26) w2)) (y4 (y0 (p0 (z0 27)) w9)))) (y3 (y8 (y4 (y0 (y0 (y0 (y0 (z0 20) w0) w8) z5) w2)) (y4 (y0 (y0 (y0 (y0 (p0 (z0 21)) z9) w1) w5) w9)))))))) (y1 69 (y1 66 (y1 65 (y3 (y8 (y4 (y0 (z0 5) J9)) (y4 (y0 D2 j1)))) (y3 y02)) (y1 67 (y3 (y8 (y4 (y0 (z0 15) p1)) (y4 (y0 (p0 (z0 16)) p5)))) (y1 68 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (z0 7) (w3 0)) L0) p5) w6)) (y4 (y0 (y0 (y0 (y0 (p0 (z0 8)) H5) j8) p1) z4)))) (y3 (y8 (y4 (y0 (z0 6) J9)) (y4 (y0 J5 j1))))))) (y1 71 (y1 70 (y3 (y8 (y4 (y0 (z0 18) p8)) (y4 (y0 (p0 (z0 19)) w7)))) (y3 (y8 (y4 (y0 (z0 37) w6)) (y4 (y0 (p0 (z0 38)) z4))))) (y1 72 (y3 (y8 (y4 (y0 (z0 18) p1)) (y4 (y0 (p0 (z0 19)) p5)))) (y1 73 (y3 (y8 (y4 (y0 (y0 (y0 (y0 (y0 K1 p5) p6) p8) D4) p4)) (y4 (y0 (y0 (y0 (y0 (y0 H5 p1) z8) w7) G3) j3)))) Q3)))))))
private def bKK:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem L7(c:Int.Internal.Linear.Context)(h:present c h7):False :=
 sumFalse c h7
  (WD 27 (jI 1074062 0x3e001280386ae073a0e80548a0331dc2ca761) (WD 28 (WD 29 (jI 1340302 0xf7950000f185801c315c073506444540b069d4821) (WD 30 (WD 31 (jI 1340303 0x28387aec107a1141904bda2e7e83d094d241e24b22008f8) (WD 32 (WS 13 3 0x410107c822) (WD 33 (WD 34 (jI 263304 0x89800b443090) (bKK 0x8c9094b147e500aee62c413703bd07f8a3e350c137050527f25c41c70028871e1c1d4310c241401016100e3b02e3233342b3d136043826a04e0e90e6a3408d4c4e1425c1b800831c705c76a6c6e62787a7c7e80828486888a8c8e902c00406b86023c0c4c0ea1e55354019f613022a792e1c000e03900d4ec18f8e8209a220200809100b1d08e44620780a79502c40cf61810e0a4c0e91e6a3350063a9130228b848c00831c786a740f12318276320e020228161006058c07cf4dc2171bc1780a7242047821840283234d2f4253490799c44011f0028e7201e9c60828f1058090c010121c15399c14a0b3c42bc4043c04701c4c84a2390283630714402080082a4806e74209100822029e224821006e9019ca00dd944b3a4492712001ca518149d8259b009c2204a04010162417390b0f5c05fa203d2a008700944072a81505e82178a2a0831800a39c78707187602a015d1ec1bc057818e26294092391e00a8478718c84a45417b0016938f100eecf015d06117e68a027c8a556af168410c2f0412ec961ca5881e0750002d271e201dc1c9d1d9e1e8872e007eb1e86c0578132ae128970a82ce32154c05400414e40333b61004271b2af712fa0578400cecea163b85723f079c00939c6866735006ac49a7e05784d4b404fc5342acca329160368012038c0c4fd1386bcb8a16c0011f0c2a6e031c406600146720141c8219e26528c0101618123b7b2f5cc7b9bd3300870c944342a3d28f52e1099c5152815dc00a39c78727189e430b004830040587050e3c4b00df0001f8acc0764200c27160e9c450fc39f80cf6221bc7c547c20f49800310e34263e7242a83644043811c0e32cc6445139050ac61ca2010400929c806874809180af0351736213785e104800a038c088f208063b14b4010a4a00008071a0d1f1b18a016a0048c0101620153b11538813d801e3e148ef1fc82e88f3b2148cf66afe80719480607a0fe5b409f662e0d43bc42d6517a8350deb04c3900e338f0bcea0f73d7d0203d04280c81bd129b9bd01e834c1832125884023c002d091e1d9d3139414971625c0ae100cfc8290700184a28183af300b1f85c12812803382246a27721618027c29c0f3c468429118ca030800a41c887e7e01d660a006058403cf41508af7108210067044283221725ecfa10a283cce22011f0024e7201c1f898c2e0b806706c78280623e98904439d80a0669b97e40380e44343aa1e71572c405e0802730751e6a2a36a019d493044b0e5c80831480687569bc3804f04d409c1d23cd46811a989c284b8370010638e0b8eb4b840a333f0ee6078002384000c29180e1d2024ba7013c15c8ec510549e6040280e3022388887180eea96480420130d00301c683c7614109c832029ec3301d0860080b0a081c7c357013c04a00e21ce83a0152280cc770b29d840418e382f39024108c40a01773308d84b8bd420493f67a84851a7ae732719f0010010638f0c0e5f)) (jI 1180560 0x7d82789dc0211f246805e6611f1270f3846842a1794a0308)))) (bKK 0x15a4147039d37021c198009e0ec4781f1a2744018c06278284681bc0049ce403a3b063e3a08268880802024402c792543fc48c05faba588046a298cf3519a8031d489811030d7101063900d4ecc6e7ad9d8151001384188f0463a0270200cdc032840ac0020c9201a1d00b1e7ecc104f8a3402cd3bacc13e14e079e2342148bc65018400520e40393a880afc2f085353a8025100e037e2ac4a02a05e834408592da28888093a4807a7156077b0c07f58805260748f1a85466a00c7522604517091801063900e0e0d))) (jI 1209230 0x1a5014019aa09a0ec8f9a8e838d4e2684e249c772)))
  h (by decide+kernel)
theorem xf2fb74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (tw4:(e-u)%4<=1) :
 0<=41*k+41*r-82*e-11*w-41*g+100*i+3*b-100*v+41*(1*D)+2*(g-g%8)+85*z+97*(if 0<g then e else 0):=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only[g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=v:=by clear*-vn;omega
  have f3:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f4:0<=1+(-e):=by clear*-eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0<=r:=by clear*-rn;omega
  have f8:0<=i+k:=by clear*-ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0<=a:=by clear*-an;omega
  have f11:0<=z:=by clear*-zn;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0<=1+D:=by clear*-lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=y9 _
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear*-sh;omega
  have f20:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear*-sp;omega
  have f21:0<=g:=by clear*-g0;omega
  have f22:0<=(-g):=by clear*-g0;omega
  have f23:(0<=(-v)\/0<=(-2)+r):=by clear*-z3 ii vn iv;omega
  have f24:0<=(-4)*((e-u)/4)+e+(-u):=z1 _ _
  have f25:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f26:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(82)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad g0;omega
  have f27:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=y7 _
  have f28:(0<=1+(-w)\/0<=(-2)+w):=y2 1 (-2) _ rfl
  have f29:(0<=(-1)+(-(u/2))\/0<=(u/2)):=y7 _
  have f30:(0<=2+(-r)\/0<=(-3)+r):=y2 2 (-3) _ rfl
  have f31:(0<=(-1)+(-(g/8))\/0<=(g/8)):=y7 _
  have f32:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=y5 _
  have f33:(0<=((r-e)/2)+(u/2)+(-e)+i+r+(-v)+(-w)\/0<=(-1)+(-((r-e)/2))+(-(u/2))+e+(-i)+(-r)+v+w):=by clear*-;omega
  have f34:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f35:(0<=1+(-((r-e)/2))+(-e)\/0<=(-2)+((r-e)/2)+e):=by clear*-;omega
  exact L5 (y1 8 (y1 4 (y1 2 (y1 1 (y3 D) (y3 (g/4))) (y1 3 (y3 (g/8)) (y3 ((r-e)/2)))) (y1 6 (y1 5 (y3 ((e-u)/4)) (y3 (u/2))) (y1 7 (y3 a) (y3 b)))) (y1 12 (y1 10 (y1 9 (y3 e) (y3 g)) (y1 11 (y3 i) (y3 k))) (y1 14 (y1 13 (y3 r) (y3 u)) (y1 15 (y3 v) (y1 16 (y3 w) (y3 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=v:=by clear*-vn;omega
  have f3:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f4:0<=i+k:=by clear*-ki;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f6:0<=z:=by clear*-zn;omega
  have f7:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f8:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f9:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f10:0<=1+D:=by clear*-lo;omega
  have f11:0<=D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f12:0<=1+(2)*(u/2)+(-u):=y9 _
  have f13:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f14:0<=(-4)+g:=by clear*-ge gd;omega
  have f15:0<=(-1)+(g/4):=by clear*-ge gd;omega
  have f16:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f17:0<=(-g)+r:=by clear*-far;omega
  have f18:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear*-far;omega
  have f19:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f20:(0<=(-z)\/0<=(-1)+z):=y5 _
  have f21:(0<=(-(u/2))\/0<=(-1)+(u/2)):=y5 _
  have f22:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f23:(0<=3+(-u)\/0<=(-4)+u):=y2 3 (-4) _ rfl
  have f24:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f25:(0<=4+(-k)\/0<=(-5)+k):=y2 4 (-5) _ rfl
  have f26:(0<=(-1)+(-D)\/0<=D):=y7 _
  have f27:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=y2 1 (-2) _ rfl
  exact L6 (y1 7 (y1 3 (y1 1 (y3 D) (y1 2 (y3 (g/4)) (y3 (g/8)))) (y1 5 (y1 4 (y3 (u/2)) (y3 b)) (y1 6 (y3 e) (y3 g)))) (y1 10 (y1 8 (y3 i) (y1 9 (y3 k) (y3 r))) (y1 12 (y1 11 (y3 u) (y3 v)) (y1 13 (y3 w) (y3 z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f3:0<=1+(-e):=by clear*-eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f6:0<=r:=by clear*-rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f8:0<=z:=by clear*-zn;omega
  have f9:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f10:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f11:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f12:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f13:0<=(-4)+g:=by clear*-ge gd;omega
  have f14:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f15:0<=u:=by clear*-near;omega
  have f16:0<=(-u):=by clear*-near;omega
  have f17:0<=D+(-g)+i+r:=by clear*-near;omega
  have f18:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f19:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f20:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=y7 _
  have f21:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f22:(0<=1+(-D)\/0<=(-2)+D):=y2 1 (-2) _ rfl
  have f23:(0<=2+(-k)\/0<=(-3)+k):=y2 2 (-3) _ rfl
  have f24:(0<=2+(-r)\/0<=(-3)+r):=y2 2 (-3) _ rfl
  have f25:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f26:(0<=(-1)+(-w)\/0<=w):=y7 _
  have f27:(0<=(-1)+(-((r-e)/2))+v\/0<=((r-e)/2)+(-v)):=by clear*-;omega
  exact L8 (y1 7 (y1 3 (y1 1 (y3 D) (y1 2 (y3 (g/4)) (y3 (g/8)))) (y1 5 (y1 4 (y3 ((r-e)/2)) (y3 b)) (y1 6 (y3 e) (y3 g)))) (y1 10 (y1 8 (y3 i) (y1 9 (y3 k) (y3 r))) (y1 12 (y1 11 (y3 u) (y3 v)) (y1 13 (y3 w) (y3 z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only[if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear*-ii;omega
  have f1:0<=b:=by clear*-bn;omega
  have f2:0<=(-b)+i:=by clear*-bi;omega
  have f3:0<=v:=by clear*-vn;omega
  have f4:0<=1+(-i)+(-v):=by clear*-iv;omega
  have f5:0<=1+(-e):=by clear*-eu;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f7:0<=a:=by clear*-an;omega
  have f8:0<=z:=by clear*-zn;omega
  have f9:0<=(-4)*(g/4)+g:=by clear*-gd;omega
  have f10:0<=(4)*(g/4)+(-g):=by clear*-gd;omega
  have f11:0<=(-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f12:0<=k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f13:0<=1+D:=by clear*-lo;omega
  have f14:0<=D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f15:0<=1+(2)*(u/2)+(-u):=y9 _
  have f16:0<=(g/4)+(-2)*(g/8):=by clear*-gd;omega
  have f17:0<=1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f18:0<=(-1)+(g/4):=by clear*-ge gd;omega
  have f19:0<=(-z):=by clear*-zz;omega
  have f20:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-a)+(-2)*g+r+w:=by clear*-high;omega
  have f22:0<=i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f23:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f24:0<=(-4)*((e-u)/4)+e+(-u):=z1 _ _
  have f25:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f26:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f27:(0<=1+(-k)\/0<=(-2)+k):=y2 1 (-2) _ rfl
  have f28:(0<=(-b)\/0<=(-1)+b):=y5 _
  have f29:(0<=2+(-r)\/0<=(-3)+r):=y2 2 (-3) _ rfl
  have f30:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=y2 (-2) 1 _ rfl
  have f31:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=y2 1 (-2) _ rfl
  have f32:(0<=(-(g/8))\/0<=(-1)+(g/8)):=y5 _
  have f33:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=y2 (-3) 2 _ rfl
  have f34:(0<=1+(2)*(g/4)+(-i)+(-r)+v\/0<=(-2)+(-2)*(g/4)+i+r+(-v)):=by clear*-;omega
  have f35:(0<=8+(-g)\/0<=(-9)+g):=y2 8 (-9) _ rfl
  have f36:(0<=2+(-(g/4))\/0<=(-3)+(g/4)):=y2 2 (-3) _ rfl
  have f37:(0<=17+(-u)\/0<=(-18)+u):=y2 17 (-18) _ rfl
  have f38:(0<=6+(-k)\/0<=(-7)+k):=y2 6 (-7) _ rfl
  have f39:(0<=(-13)+((e-u)/4)+(-e)+u\/0<=12+(-((e-u)/4))+e+(-u)):=by clear*-;omega
  have f40:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=y2 (-5) 4 _ rfl
  have f41:(0<=7+(-(u/2))\/0<=(-8)+(u/2)):=y2 7 (-8) _ rfl
  have f42:(0<=(-i)\/0<=(-1)+i):=y5 _
  have f43:(0<=(-v)\/0<=(-1)+v):=y5 _
  have f44:(0<=(-1)+(-D)\/0<=D):=y7 _
  have f45:(0<=(-4)+b+g+(-i)+(-r)\/0<=3+(-b)+(-g)+i+r):=by clear*-;omega
  have f46:(0<=(2)*D+(-2)*g+(4)*i+k+(2)*r+(-3)*v+(4)*z\/0<=(-1)+(-2)*D+(2)*g+(-4)*i+(-k)+(-2)*r+(3)*v+(-4)*z):=by clear*-;omega
  have f47:(0<=12+(-g)\/0<=(-13)+g):=y2 12 (-13) _ rfl
  have f48:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=y2 1 (-2) _ rfl
  have f49:(0<=12+(-(u/2))\/0<=(-13)+(u/2)):=y2 12 (-13) _ rfl
  have f50:(0<=D+b+i+(2)*z\/0<=(-1)+(-D)+(-b)+(-i)+(-2)*z):=by clear*-;omega
  have f51:(0<=(2)*(g/4)+(g/8)+(-i)+(-k)+v+z\/0<=(-1)+(-2)*(g/4)+(-(g/8))+i+k+(-v)+(-z)):=by clear*-;omega
  have f52:(0<=(2)*D+(3)*(g/4)+(2)*(g/8)+(-3)*g+(4)*i+(2)*k+r+(-2)*v+(4)*z\/0<=(-1)+(-2)*D+(-3)*(g/4)+(-2)*(g/8)+(3)*g+(-4)*i+(-2)*k+(-r)+(2)*v+(-4)*z):=by clear*-;omega
  have f53:(0<=10+(-(u/2))\/0<=(-11)+(u/2)):=y2 10 (-11) _ rfl
  have f54:(0<=11+(-r)+(2)*v\/0<=(-12)+r+(-2)*v):=by clear*-;omega
  have f55:(0<=7+(-3)*(g/4)+g+(-r)+v\/0<=(-8)+(3)*(g/4)+(-g)+r+(-v)):=by clear*-;omega
  have f56:(0<=5+(-D)+(3)*((e-u)/4)+(u/2)+(-e)\/0<=(-6)+D+(-3)*((e-u)/4)+(-(u/2))+e):=by clear*-;omega
  have f57:(0<=23+(-w)\/0<=(-24)+w):=y2 23 (-24) _ rfl
  have f58:(0<=(-7)+(-D)+((e-u)/4)+(u/2)+(-e)\/0<=6+D+(-((e-u)/4))+(-(u/2))+e):=by clear*-;omega
  have f59:(0<=(-e)\/0<=(-1)+e):=y5 _
  have f60:(0<=D+(g/4)+b+(2)*e+(-5)*g+(-2)*i+(-r)+(-v)+(4)*w+(4)*z\/0<=(-1)+(-D)+(-(g/4))+(-b)+(-2)*e+(5)*g+(2)*i+r+v+(-4)*w+(-4)*z):=by clear*-;omega
  have f61:(0<=4+(-(g/4))+z\/0<=(-5)+(g/4)+(-z)):=by clear*-;omega
  have f62:(0<=26+(-w)\/0<=(-27)+w):=y2 26 (-27) _ rfl
  have f63:(0<=20+g+(-r)+v+(-w)\/0<=(-21)+(-g)+r+(-v)+w):=by clear*-;omega
  have f64:(0<=5+(-(g/4))\/0<=(-6)+(g/4)):=y2 5 (-6) _ rfl
  have f65:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=y2 2 (-3) _ rfl
  have f66:(0<=15+(-(u/2))\/0<=(-16)+(u/2)):=y2 15 (-16) _ rfl
  have f67:(0<=7+(-D)+(-((e-u)/4))+(u/2)+(-u)\/0<=(-8)+D+((e-u)/4)+(-(u/2))+u):=by clear*-;omega
  have f68:(0<=6+(-(g/4))\/0<=(-7)+(g/4)):=y2 6 (-7) _ rfl
  have f69:(0<=18+(-k)\/0<=(-19)+k):=y2 18 (-19) _ rfl
  have f70:(0<=37+(-u)\/0<=(-38)+u):=y2 37 (-38) _ rfl
  have f71:(0<=18+(-(u/2))\/0<=(-19)+(u/2)):=y2 18 (-19) _ rfl
  have f72:(0<=(-1)+(-D)+(u/2)+(-i)+(-k)+(2)*v+(-z)\/0<=D+(-(u/2))+i+k+(-2)*v+z):=by clear*-;omega
  have f73:(0<=(-(u/2))\/0<=(-1)+(u/2)):=y5 _
  exact L7 (y1 8 (y1 4 (y1 2 (y1 1 (y3 D) (y3 (g/4))) (y1 3 (y3 (g/8)) (y3 ((e-u)/4)))) (y1 6 (y1 5 (y3 (u/2)) (y3 a)) (y1 7 (y3 b) (y3 e)))) (y1 12 (y1 10 (y1 9 (y3 g) (y3 i)) (y1 11 (y3 k) (y3 r))) (y1 14 (y1 13 (y3 u) (y3 v)) (y1 15 (y3 w) (y3 z))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩⟩⟩,⟨⟨⟨⟨f55,f56⟩,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩⟩,⟨⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩,⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60

import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:= @RArray.leaf α
private abbrev b {α:Type}:= @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev _nv (i:Nat):=m (-1) (v i)
private abbrev JA:=s 0 3 7 0x112249
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
theorem qTz {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:0<=x1)
 (r1:0<=x3)
 (r2:0<=(-1)*x1+(-1)*x3+2*x4+x5)
 (r3:0<=1+(-1)*x5)
 (r4:0<=x0)
 (r5:0<=x4+(-2)*x2+(-1)*x0)
 (r6:0<= -1+x2+(-1)*x4)
 : False:=by
 exact Gap74.uci (b 3 (b 1 (l x0) (b 2 (l x1) (l x2))) (b 4 (l x3) (b 5 (l x4) (l x5))))
  (b 3 (b 1 (l (q (v 1))) (b 2 (l (q (v 3))) (l (q (a (a (a (_nv 1) (_nv 3)) (m 2 (v 4))) (v 5)))))) (b 5 (b 4 (l (q (a (k 1) (_nv 5)))) (l (q (v 0)))) (b 6 (l (q (a (a (v 4) (m (-2) (v 2))) (_nv 0)))) (l (q (a (a (k (-1)) (v 2)) (_nv 4)))))))
  JA
  ⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩ (by decide +kernel)
theorem qTA {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:0<=x1)
 (r1:0<=x3)
 (r2:0<=(-1)*x1+(-1)*x3+2*x4+x5)
 (r3:0<=1+(-1)*x5)
 (r4:0<=x0)
 (r5:0<=x4+(-2)*x2+(-1)*x0)
 (r6:0<= -1+x2+(-1)*x4)
 : False:=by
 exact Gap74.uci (b 3 (b 1 (l x0) (b 2 (l x1) (l x2))) (b 4 (l x3) (b 5 (l x4) (l x5))))
  (b 3 (b 1 (l (q (v 1))) (b 2 (l (q (v 3))) (l (q (a (a (a (_nv 1) (_nv 3)) (m 2 (v 4))) (v 5)))))) (b 5 (b 4 (l (q (a (k 1) (_nv 5)))) (l (q (v 0)))) (b 6 (l (q (a (a (v 4) (m (-2) (v 2))) (_nv 0)))) (l (q (a (a (k (-1)) (v 2)) (_nv 4)))))))
  JA
  ⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩ (by decide +kernel)
theorem qTB {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:0<=x1)
 (r1:0<=x3)
 (r2:0<=(-1)*x1+(-1)*x3+2*x4+x5)
 (r3:0<=1+(-1)*x5)
 (r4:0<=x0)
 (r5:0<=x4+(-2)*x2+(-1)*x0)
 (r6:0<= -1+x2+(-1)*x4)
 : False:=by
 exact Gap74.uci (b 3 (b 1 (l x0) (b 2 (l x1) (l x2))) (b 4 (l x3) (b 5 (l x4) (l x5))))
  (b 3 (b 1 (l (q (v 1))) (b 2 (l (q (v 3))) (l (q (a (a (a (_nv 1) (_nv 3)) (m 2 (v 4))) (v 5)))))) (b 5 (b 4 (l (q (a (k 1) (_nv 5)))) (l (q (v 0)))) (b 6 (l (q (a (a (v 4) (m (-2) (v 2))) (_nv 0)))) (l (q (a (a (k (-1)) (v 2)) (_nv 4)))))))
  JA
  ⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩ (by decide +kernel)
theorem qTC {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:0<=x1)
 (r1:0<=1+x3)
 (r2:0<=(-1)*x1+(-1)*x3+2*x4+x5)
 (r3:0<=1+(-1)*x5)
 (r4:0<=x0)
 (r5:0<=x4+(-2)*x2+(-1)*x0)
 (r6:0<= -1+x2+(-1)*x4)
 : False:=by
 exact Gap74.uci (b 3 (b 1 (l x0) (b 2 (l x1) (l x2))) (b 4 (l x3) (b 5 (l x4) (l x5))))
  (b 3 (b 1 (l (q (v 1))) (b 2 (l (q (a (k 1) (v 3)))) (l (q (a (a (a (_nv 1) (_nv 3)) (m 2 (v 4))) (v 5)))))) (b 5 (b 4 (l (q (a (k 1) (_nv 5)))) (l (q (v 0)))) (b 6 (l (q (a (a (v 4) (m (-2) (v 2))) (_nv 0)))) (l (q (a (a (k (-1)) (v 2)) (_nv 4)))))))
  JA
  ⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩ (by decide +kernel)
theorem qTD {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:0<=x1)
 (r1:0<=1+x3)
 (r2:0<=(-1)*x1+(-1)*x3+2*x4+x5)
 (r3:0<=1+(-1)*x5)
 (r4:0<=x0)
 (r5:0<=x4+(-2)*x2+(-1)*x0)
 (r6:0<= -1+x2+(-1)*x4)
 : False:=by
 exact Gap74.uci (b 3 (b 1 (l x0) (b 2 (l x1) (l x2))) (b 4 (l x3) (b 5 (l x4) (l x5))))
  (b 3 (b 1 (l (q (v 1))) (b 2 (l (q (a (k 1) (v 3)))) (l (q (a (a (a (_nv 1) (_nv 3)) (m 2 (v 4))) (v 5)))))) (b 5 (b 4 (l (q (a (k 1) (_nv 5)))) (l (q (v 0)))) (b 6 (l (q (a (a (v 4) (m (-2) (v 2))) (_nv 0)))) (l (q (a (a (k (-1)) (v 2)) (_nv 4)))))))
  JA
  ⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩ (by decide +kernel)
theorem K5T {zF zH zP zR zT zU zX zY za zb zd ze zg zg1 zh zi zl zm zo zoPhi2 zpi zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:((za+zh)=((2*zo)+zy)))
 (r14:(zy<=1))
 (a7:(zF>=0))
 (r18:(zo=((2*zd)+zF)))
 :0<=((0+((-1)*zd))+(1*zo)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·exact qTz (x0:=zF) (x1:=za) (x2:=zd) (x3:=zh) (x4:=zo) (x5:=zy)
   (by clear * - r5;omega)
   (by clear * - r6;omega)
   (by clear * - r7;omega)
   (by clear * - r14;omega)
   (by clear * - a7;omega)
   (by clear * - r18;omega)
   (by clear * - no;omega)
 ·exact qTA (x0:=zF) (x1:=za) (x2:=zd) (x3:=zh) (x4:=zo) (x5:=zy)
   (by clear * - r5;omega)
   (by clear * - r6;omega)
   (by clear * - r7;omega)
   (by clear * - r14;omega)
   (by clear * - a7;omega)
   (by clear * - r18;omega)
   (by clear * - no;omega)
 ·exact qTB (x0:=zF) (x1:=za) (x2:=zd) (x3:=zh) (x4:=zo) (x5:=zy)
   (by clear * - r5;omega)
   (by clear * - r6;omega)
   (by clear * - r7;omega)
   (by clear * - r14;omega)
   (by clear * - a7;omega)
   (by clear * - r18;omega)
   (by clear * - no;omega)
 ·exact qTC (x0:=zF) (x1:=za) (x2:=zd) (x3:=zh) (x4:=zo) (x5:=zy)
   (by clear * - r5;omega)
   (by clear * - r6;omega)
   (by clear * - r7;omega)
   (by clear * - r14;omega)
   (by clear * - a7;omega)
   (by clear * - r18;omega)
   (by clear * - no;omega)
 ·exact qTD (x0:=zF) (x1:=za) (x2:=zd) (x3:=zh) (x4:=zo) (x5:=zy)
   (by clear * - r5;omega)
   (by clear * - r6;omega)
   (by clear * - r7;omega)
   (by clear * - r14;omega)
   (by clear * - a7;omega)
   (by clear * - r18;omega)
   (by clear * - no;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

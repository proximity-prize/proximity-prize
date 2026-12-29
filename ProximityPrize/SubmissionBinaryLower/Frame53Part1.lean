import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
-- AG_BIN6_FRAME67_FASTPEEL73_V2_77
open ProximityPrize.SubmissionBinaryLower.ugQ
open Int.Internal.Linear
noncomputable section
private abbrev bR {α:Type} (i:Nat) (a b:Lean.RArray α):Lean.RArray α:=.branch i a b
private abbrev lR {α:Type} (a:α):Lean.RArray α:=.leaf a
private abbrev aE := Expr.add
private abbrev sE := Expr.sub
private abbrev nE := Expr.neg
private abbrev mE := Expr.mulL
private abbrev kE := Expr.num
private abbrev oF := Formula.alt
private abbrev pF := Formula.both
private abbrev gF (e:Expr):Formula:=.le (.num 0) e
private abbrev hF (e:Expr):Lean.RArray Formula:=.leaf (.le (.num 0) e)
private abbrev cE (q:ℤ) (i:Nat):Expr:=.mulL q (.var i)
private abbrev dE (i:Nat):Expr:=.neg (.var i)
private abbrev xV0:Expr:=.var 0
private abbrev xV1:Expr:=.var 1
private abbrev xV2:Expr:=.var 2
private abbrev xV3:Expr:=.var 3
private abbrev xV4:Expr:=.var 4
private abbrev xV5:Expr:=.var 5
private abbrev xV6:Expr:=.var 6
private abbrev xV7:Expr:=.var 7
private abbrev xV8:Expr:=.var 8
private abbrev xV9:Expr:=.var 9
private abbrev xV10:Expr:=.var 10
private abbrev xV11:Expr:=.var 11
private abbrev xV12:Expr:=.var 12
private abbrev xV13:Expr:=.var 13
private abbrev xV14:Expr:=.var 14
private abbrev xV15:Expr:=.var 15
private abbrev xV16:Expr:=.var 16
private abbrev xV17:Expr:=.var 17
private abbrev xV18:Expr:=.var 18
private abbrev xV19:Expr:=.var 19
private abbrev xV20:Expr:=.var 20
private abbrev xV21:Expr:=.var 21
private abbrev xV22:Expr:=.var 22
private abbrev xV23:Expr:=.var 23
private abbrev xV24:Expr:=.var 24
private abbrev xV25:Expr:=.var 25
private abbrev xV26:Expr:=.var 26
private abbrev xV27:Expr:=.var 27
private abbrev xV28:Expr:=.var 28
private abbrev xV29:Expr:=.var 29
private abbrev xV30:Expr:=.var 30
private abbrev xV31:Expr:=.var 31
private abbrev xV32:Expr:=.var 32
private abbrev xV33:Expr:=.var 33
private abbrev xV34:Expr:=.var 34
private abbrev xV35:Expr:=.var 35
private abbrev xV36:Expr:=.var 36
private abbrev xV37:Expr:=.var 37
private abbrev xV38:Expr:=.var 38
private abbrev xV39:Expr:=.var 39
private abbrev xV40:Expr:=.var 40
private abbrev xV41:Expr:=.var 41
private abbrev xV42:Expr:=.var 42
private abbrev xV43:Expr:=.var 43
private abbrev xV44:Expr:=.var 44
private abbrev xV45:Expr:=.var 45
private abbrev xV46:Expr:=.var 46
private abbrev xV47:Expr:=.var 47
private abbrev xV48:Expr:=.var 48
private abbrev xV49:Expr:=.var 49
private abbrev xV50:Expr:=.var 50
private abbrev xV51:Expr:=.var 51
private abbrev xV52:Expr:=.var 52
private abbrev xV53:Expr:=.var 53
private abbrev xV54:Expr:=.var 54
private abbrev xV55:Expr:=.var 55
private abbrev xV56:Expr:=.var 56
private abbrev xV57:Expr:=.var 57
private abbrev xV58:Expr:=.var 58
private abbrev xV59:Expr:=.var 59
private abbrev xV60:Expr:=.var 60
private abbrev xV61:Expr:=.var 61
private abbrev xV62:Expr:=.var 62
private abbrev xV63:Expr:=.var 63
set_option maxRecDepth 24000
set_option maxHeartbeats 200000000 in
theorem uBgb {k l s a d o Z i b t R H T g e m C W:ℤ}
  (n:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (x:0≤1-e)
  (r:0≤H)
  (L:0≤1-i-H)
  (d2:0 ≤ -2*d+o)
  (w:0≤1+2*d-o)
  (P:0≤g)
  (Q:0≤a)
  (b1:0 ≤ -a-2*d+3*o+i)
  (a0:0≤Z)
  (a9:0≤1-Z)
  (b5:0≤a-Z)
  (c8:0 ≤ m)
  (a7:0≤2*o+4*g-m)
  (M:0≤k+2*i-m)
  (f3:0 ≤ s)
  (h:0≤t)
  (a8:0≤k+3*i+T)
  (V:0≤1+4*R-e+C)
  (A:0≤1+4*T+C)
  (j:0 ≤ -l+2*s-o)
  (F:0≤2*a+2*i+4*R+m)
  (f1:0≤k+2*i)
  (c3:0≤1+2*d+i)
  (f2:0≤a+i+2*R+m)
  (c9:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (D:0 ≤ -k+2*a-4*H+2*W)
  (U:0≤k-2*a+4*H-2*W)
  (c0:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (f4:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c4:0≤7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (a2:0≤17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (b0:0 ≤ -s∨0≤l-2*s+o)
  (f:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (a3:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (K:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (O:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (E:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (q:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (b2:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (u:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (d8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (c:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (y:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a1:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (d3:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (c5:0 ≤ -g∨0 ≤ -t)
  (I:0 ≤ -R+T∨0 ≤ -8+R-T)
  (d9:0≤t-g∨0 ≤ -4-t+g)
  (z:0 ≤ -2-W∨0≤W)
  (b7:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (J:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -l+o∨0 ≤ -2+l-o)
  (v:0 ≤ -i∨0 ≤ -1+i)
  (b3:0 ≤ -b∨0 ≤ -1+b)
  (G:0 ≤ -1-d∨0≤d)
  (a6:0 ≤ -1-o∨0≤o)
  (b8:0 ≤ -1-R∨0≤R)
  (c1:0≤2*R-W∨0 ≤ -4-2*R+W)
  (S:0 ≤ -s∨0 ≤ -1+s)
  (e0:0 ≤ -8*s+R-T∨0 ≤ -8+8*s-R+T)
  (d0:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (e1:0 ≤ -8-6*t-2*R+2*T+6*g∨0≤6*t+2*R-2*T-6*g)
  (b4:0 ≤ -2-2*o-W∨0≤2*o+W)
  (e2:0 ≤ -W∨0 ≤ -2+W)
  (a5:0≤d-o∨0 ≤ -1-d+o)
  (d4:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d5:0 ≤ -a∨0 ≤ -1+a)
  (e3:0 ≤ -4*o+t-g∨0 ≤ -4+4*o-t+g)
  (a4:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (e4:0 ≤ -d∨0 ≤ -1+d)
  (e5:0 ≤ -8-8*i+R-T∨0≤8*i-R+T)
  (d1:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (c6:0 ≤ -2*R-W∨0 ≤ -4+2*R+W)
  (b9:0 ≤ -i+b∨0 ≤ -1+i-b)
  (b6:0 ≤ -2-2*b-W∨0≤2*b+W)
  (e6:0 ≤ -d+b∨0 ≤ -1+d-b)
  (c2:0 ≤ -k-2*b∨0 ≤ -2+k+2*b)
  (e7:0 ≤ -8-R+T∨0≤R-T)
  (e8:0 ≤ -4*s+2*R-4*T-W∨0 ≤ -4+4*s-2*R+4*T+W)
  (e9:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (d6:0≤2*t-2*g∨0 ≤ -8-2*t+2*g)
  (d7:0 ≤ -9*R+T∨0 ≤ -8+9*R-T)
  (f0:0 ≤ -4*b-2*R-W∨0 ≤ -4+4*b+2*R+W)
    : 0≤22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H := by
  apply le_of_not_gt; intro hneg
  have hc : 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H ≤ -1 := by clear * - hneg; omega
  exact ugQ.peelBPEFalse (bR 9 (bR 4 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (lR a))) (bR 6 (bR 5 (lR d) (lR o)) (bR 7 (lR Z) (bR 8 (lR i) (lR b))))) (bR 13 (bR 11 (bR 10 (lR t) (lR R)) (bR 12 (lR H) (lR T))) (bR 15 (bR 14 (lR g) (lR e)) (bR 16 (lR m) (bR 17 (lR C) (lR W)))))) (bR 44 (bR 22 (bR 11 (bR 5 (bR 2 (bR 1 (lR (.le (aE (aE (aE (sE (aE (sE (aE (aE (sE (sE (cE 22 0) (cE 9 1)) (cE 10 2)) (cE 9 3)) (cE 14 4)) (cE 12 5)) (cE 69 7)) (cE 30 8)) xV9) (cE 4 10)) (cE 4 11)) (kE (-1)))) (hF (sE xV7 xV8))) (bR 3 (hF (aE (dE 7) xV14)) (bR 4 (hF (sE (kE 1) xV14)) (hF xV11)))) (bR 8 (bR 6 (hF (sE (sE (kE 1) xV7) xV11)) (bR 7 (hF (aE (cE (-2) 4) xV5)) (hF (sE (aE (kE 1) (cE 2 4)) xV5)))) (bR 9 (hF xV13) (bR 10 (hF xV3) (hF (aE (aE (sE (dE 3) (cE 2 4)) (cE 3 5)) xV7)))))) (bR 16 (bR 13 (bR 12 (hF xV6) (hF (sE (kE 1) xV6))) (bR 14 (hF (sE xV3 xV6)) (bR 15 (hF xV15) (hF (sE (aE (cE 2 5) (cE 4 13)) xV15))))) (bR 19 (bR 17 (hF (sE (aE xV0 (cE 2 7)) xV15)) (bR 18 (hF xV2) (hF xV9))) (bR 20 (hF (aE (aE xV0 (cE 3 7)) xV12)) (bR 21 (hF (aE (sE (aE (kE 1) (cE 4 10)) xV14) xV16)) (hF (aE (aE (kE 1) (cE 4 12)) xV16))))))) (bR 33 (bR 27 (bR 24 (bR 23 (hF (sE (aE (dE 1) (cE 2 2)) xV5)) (hF (aE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV15))) (bR 25 (hF (aE xV0 (cE 2 7))) (bR 26 (hF (aE (aE (kE 1) (cE 2 4)) xV7)) (hF (aE (aE (aE xV3 xV7) (cE 2 10)) xV15))))) (bR 30 (bR 28 (hF (sE (aE (sE (aE (aE (aE (sE (cE 15 0) (cE 20 2)) (cE 3 3)) (cE 6 4)) (cE 2 5)) xV6) (cE 50 7)) (cE 2 8))) (bR 29 (hF (aE (sE (aE (dE 0) (cE 2 3)) (cE 4 11)) (cE 2 17))) (hF (sE (aE (sE xV0 (cE 2 3)) (cE 4 11)) (cE 2 17))))) (bR 31 (hF (aE (aE (sE (sE (aE (aE (sE (sE (cE 9 0) xV1) (cE 10 2)) (cE 2 3)) (cE 4 4)) xV5) (cE 3 6)) (cE 31 7)) (cE 3 11))) (bR 32 (hF (aE (aE (aE (sE (aE (sE (aE (aE (sE (cE 17 0) (cE 22 2)) (cE 5 3)) (cE 6 4)) (cE 5 6)) (cE 58 7)) (cE 8 8)) xV9) (cE 2 10)) (cE 5 11))) (hF (aE (sE (aE (sE (aE (sE (sE (cE 7 0) (cE 2 1)) (cE 5 2)) (cE 2 3)) (cE 2 6)) (cE 24 7)) (cE 8 8)) xV10)))))) (bR 38 (bR 35 (bR 34 (hF (aE (aE (aE (sE (aE (sE (sE (aE (aE (sE (sE (cE 17 0) xV1) (cE 20 2)) (cE 5 3)) (cE 10 4)) (cE 3 5)) (cE 3 6)) (cE 56 7)) (cE 8 8)) xV9) (cE 2 10)) (cE 4 11))) (lR (oF (gF (dE 2)) (gF (aE (sE xV1 (cE 2 2)) xV5))))) (bR 36 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV16)) (oF (gF (sE (aE (sE (cE 4 7) xV14) (cE 4 15)) xV16)) (gF (sE (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 3 5)) (cE 2 7)) (cE 2 15)) xV16))))) (bR 37 (lR (oF (gF (sE (aE (aE xV3 (cE 3 7)) (cE 2 15)) xV16)) (gF (sE (aE (sE (cE 4 7) xV14) (cE 4 15)) xV16)))) (lR (oF (gF (aE (dE 1) (cE 2 7))) (gF (aE (sE (aE (sE (dE 1) xV5) (cE 2 7)) (cE 2 13)) (cE 2 15)))))))) (bR 41 (bR 39 (lR (oF (gF (sE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV15)) (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 13)) xV15)))) (bR 40 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 13)) (cE 3 15))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 13)) xV15)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 13)) xV15))))) (lR (oF (gF (dE 14)) (oF (pF (gF (dE 13)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (kE (-1)) xV13)) (gF (aE (sE (kE (-1)) (cE 2 4)) xV5)))))))) (bR 42 (lR (oF (gF (dE 8)) (oF (gF (aE (kE (-1)) xV3)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV15))))) (bR 43 (lR (oF (gF (dE 8)) (oF (gF (dE 15)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV15))))) (lR (oF (gF (dE 8)) (oF (gF (dE 3)) (oF (gF (aE (kE (-2)) xV3)) (oF (gF (aE (kE 1) xV0)) (gF xV10)))))))))))) (bR 66 (bR 55 (bR 49 (bR 46 (bR 45 (lR (oF (gF (sE (aE (sE xV3 xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-2)) xV3) xV7) xV14) xV15)))) (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV9) xV10)) (gF (sE (sE (dE 2) xV12) xV13)))))) (bR 47 (lR (oF (gF (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 2 5)) (cE 2 10)) (cE 2 13))) (gF (sE (sE (aE (aE (aE (sE (aE (aE (kE 2) (cE 2 3)) (cE 4 4)) (cE 2 5)) (cE 2 7)) (cE 4 10)) (cE 8 13)) (cE 2 14)) xV15)))) (bR 48 (lR (oF (gF (dE 8)) (oF (gF (sE xV3 xV15)) (gF (sE (aE xV0 xV6) xV15))))) (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 13)))))))) (bR 52 (bR 50 (lR (oF (gF (sE (sE (sE (dE 1) xV5) (cE 2 9)) (cE 2 10))) (gF (sE (sE (sE (dE 1) xV5) (cE 2 12)) (cE 2 13))))) (bR 51 (lR (oF (gF (dE 13)) (gF (dE 9)))) (lR (oF (gF (aE (dE 10) xV12)) (gF (sE (aE (kE (-8)) xV10) xV12)))))) (bR 53 (lR (oF (gF (sE xV9 xV13)) (gF (aE (sE (kE (-4)) xV9) xV13)))) (bR 54 (lR (oF (gF (sE (kE (-2)) xV17)) (gF xV17))) (lR (oF (gF (sE (sE (kE (-4)) xV0) (cE 2 6))) (gF (aE xV0 (cE 2 6))))))))) (bR 60 (bR 57 (bR 56 (lR (oF (gF (sE (kE (-2)) xV0)) (gF xV0))) (lR (oF (gF (aE (dE 1) xV5)) (gF (sE (aE (kE (-2)) xV1) xV5))))) (bR 58 (lR (oF (gF (dE 7)) (gF (aE (kE (-1)) xV7)))) (bR 59 (lR (oF (gF (dE 8)) (gF (aE (kE (-1)) xV8)))) (lR (oF (gF (sE (kE (-1)) xV4)) (gF xV4)))))) (bR 63 (bR 61 (lR (oF (gF (sE (kE (-1)) xV5)) (gF xV5))) (bR 62 (lR (oF (gF (sE (kE (-1)) xV10)) (gF xV10))) (lR (oF (gF (sE (cE 2 10) xV17)) (gF (aE (sE (kE (-4)) (cE 2 10)) xV17)))))) (bR 64 (lR (oF (gF (dE 2)) (gF (aE (kE (-1)) xV2)))) (bR 65 (lR (oF (gF (sE (aE (cE (-8) 2) xV10) xV12)) (gF (aE (sE (aE (kE (-8)) (cE 8 2)) xV10) xV12)))) (lR (oF (gF (sE (aE (sE (aE (kE 4) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-6)) xV3) xV7) xV14) xV15))))))))) (bR 77 (bR 71 (bR 68 (bR 67 (lR (oF (gF (aE (aE (sE (sE (kE (-8)) (cE 6 9)) (cE 2 10)) (cE 2 12)) (cE 6 13))) (gF (sE (sE (aE (cE 6 9) (cE 2 10)) (cE 2 12)) (cE 6 13))))) (lR (oF (gF (sE (sE (kE (-2)) (cE 2 5)) xV17)) (gF (aE (cE 2 5) xV17))))) (bR 69 (lR (oF (gF (dE 17)) (gF (aE (kE (-2)) xV17)))) (bR 70 (lR (oF (gF (sE xV4 xV5)) (gF (aE (sE (kE (-1)) xV4) xV5)))) (lR (oF (gF (aE (dE 3) xV6)) (gF (sE (aE (kE (-2)) xV3) xV6))))))) (bR 74 (bR 72 (lR (oF (gF (dE 3)) (gF (aE (kE (-1)) xV3)))) (bR 73 (lR (oF (gF (sE (aE (cE (-4) 5) xV9) xV13)) (gF (aE (sE (aE (kE (-4)) (cE 4 5)) xV9) xV13)))) (lR (oF (gF (sE (aE (sE (aE (kE 2) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-4)) xV3) xV7) xV14) xV15)))))) (bR 75 (lR (oF (gF (dE 4)) (gF (aE (kE (-1)) xV4)))) (bR 76 (lR (oF (gF (sE (aE (sE (kE (-8)) (cE 8 7)) xV10) xV12)) (gF (aE (sE (cE 8 7) xV10) xV12)))) (lR (oF (gF (sE (aE (sE (aE (kE 6) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-8)) xV3) xV7) xV14) xV15)))))))) (bR 82 (bR 79 (bR 78 (lR (oF (gF (sE (cE (-2) 10) xV17)) (gF (aE (aE (kE (-4)) (cE 2 10)) xV17)))) (lR (oF (gF (aE (dE 7) xV8)) (gF (sE (aE (kE (-1)) xV7) xV8))))) (bR 80 (lR (oF (gF (sE (sE (kE (-2)) (cE 2 8)) xV17)) (gF (aE (cE 2 8) xV17)))) (bR 81 (lR (oF (gF (aE (dE 4) xV8)) (gF (sE (aE (kE (-1)) xV4) xV8)))) (lR (oF (gF (sE (dE 0) (cE 2 8))) (gF (aE (aE (kE (-2)) xV0) (cE 2 8)))))))) (bR 85 (bR 83 (lR (oF (gF (aE (sE (kE (-8)) xV10) xV12)) (gF (sE xV10 xV12)))) (bR 84 (lR (oF (gF (sE (sE (aE (cE (-4) 2) (cE 2 10)) (cE 4 12)) xV17)) (gF (aE (aE (sE (aE (kE (-4)) (cE 4 2)) (cE 2 10)) (cE 4 12)) xV17)))) (lR (oF (gF (sE (sE (sE (kE (-4)) xV0) (cE 2 6)) (cE 4 10))) (gF (aE (aE xV0 (cE 2 6)) (cE 4 10))))))) (bR 86 (lR (oF (gF (sE (cE 2 9) (cE 2 13))) (gF (aE (sE (kE (-8)) (cE 2 9)) (cE 2 13))))) (bR 87 (lR (oF (gF (aE (cE (-9) 10) xV12)) (gF (sE (aE (kE (-8)) (cE 9 10)) xV12)))) (lR (oF (gF (sE (sE (cE (-4) 8) (cE 2 10)) xV17)) (gF (aE (aE (aE (kE (-4)) (cE 4 8)) (cE 2 10)) xV17))))))))))) 0x3c5e449a289a1094140e344f28a8344e0c98144c209c0c92147080193c4a28a480180c4c186c447c44880c423c4c345c14511c322834246434641c460c8c3c820c1a0c8e30ac800f04703c1e305a287c2856148600a2449e2056284004620030142c1c0a0052104628003c2e144f40280800087e3850803b803a80118039803880373c5480368035100c0c3a803480330c482860108a20742c3a80138032181a141e803180048030802f802e802d802c802b802a185e802908448006302680288027006c802680250c5e0c2e80248023341e003a285a8022802180201c9c801f801e285c801d2054284c801c801b800b082c0038801a205210328017144e28283806800524423c46302a085a0c143c1c801680088015287a282e28668014044a00600c560c38107630668012205e8010181840480026402a800e005e0054800d800c0c46800a4046100e1816002014780c1238043c203450800980001c041c72341020028007006e2c0a042c446a80028003800110512c082424 0x102f98170000071cd6058c1300001011da28b02b020ee503c42d844b000000000225884500000d045815ac090000071cd001c49f000000000a439052000000000051bc210000000008078c2f0283e403c42d842d088d6d14443fb05b000000001212887f00000e01d6049c05000000000a3c900f000000000c0c8c1b000000000a28105d000000000649805500000a19d212a003000000002023b80500000909442d842d000000000e398c1300000216c216805f0000000016049c0b00000e01ce02bc4700000000001dbc2100001011d815ac09000000002023b02b000000001c03b45100000000062ebc50000000002235bc55000000002235ac0901872a0bd212a0030000000008078c13000000002235b45100000000043fb05b05812a0a5212a003000000001a08b02b000000000216804300000000083b945200000000042d844b0000071cd001981700000403c42d842d088d6e01d6049c0500000a0a5212a00300000d145815ac0900000000002a8c39000000000037bc55000000000e39ac0b020ee503c42d842d0484a800c42d842d000000002235b807000000000e39b8050000000016049c0500000000083b940f000000001815ac09000000001c039c0500000a0bd212a00300000000042d842d000000001212a003 (pS 60 (pC 18039 14 0x32d1433c1a8cb5d3539293eb882cb3a6c36942334e65475896a014cb451525361b4b010d4e06d8103af0661b4a2a11d088c0816704ce9b4055e4632d14467b8527e38c85c0daca0546618609bb61dba659d9c9319dc762b28356a7427f855a0ccb3353c6158552a1490983ee28e9c622e59aa58d09885ba999f387e28f29684645423151750be2e499892781341804698564408c0832171629b6929090ca09840ac542334e5a7c5c111324b86b4b3c165f12d08c65a288cf707d0628ae0b81b6140a8c65be96732ddc06418ae526cef104b330c304c570665bb80ce2b967b3ba412b53a13fc2ad290ae088b2005a99b726c62b025f992a5d967323261cc2b54a828a8c3f0aa0c9f0570444a158550) (pS 57 (pC 16759 9 0x1ab0b61dc989b2ce07708370bb92f9e8a4d4d96848e97bc273a5d4557cb0c537ad0385f0ed6be6d1a8870b618a140ba447be79a887a4a6387444d8862c68759445cf5d9ef0b323d97d37cb85626c80ab2881f0aecba2312121ba9b9806efb577e9be43ca31557594462426ab312e4604df318a2b90ac2bae49aeeb30dd4bd2d5dd26fc48721e298ab0ac2bacae49aeeb3aad2b34b80cde6b21c4c22b89985d3ede3c949a9094059e2f941a942aca207c2bb62158574f330cd4a026f293c060d668502e9e6619b43ce0b37c2736626ad42ae9e6619a93029ada0d5a7a) (pS 59 (pC 4401 1 0x55944f85) (pS 53 (pS 54 (pC 4433 1 0x4aa0745b22185) (pS 40 (pC 4385 1 0x193d0905) (pS 40 (pS 58 (pC 5649 1 0x11a242f83a416da5d5212b79aec20f) (pS 63 (pC 4369 1 0x621eb0916c8a919b728207) (pS 69 (pC 4401 1 0x1138d1217c99cdb4d9b73f6060ce849) (pS 45 (pC 4449 1 0x13a17f85) (pS 45 (pC 22631 11 0x11198625b85229720982770231a067158416a5c8271086d3be1010cb081f52090d8277c2d5c36e580ad2a38417a9048692dadb681f93332c2074652c3456a04ccb4d248e3082d1930bb4ce66441c61e1a7a4157856e56229706d02e04633e62b02d4b4ae10da869d8d76a31a42052461ba2c95e209df08c6a39c56105a2c9592dadb68181333282074c462588ad41cb169a1382d6338ac71841e8c5dd9339984ca38c3c358a17c4ad34c304ce530a85c17638e42769b48583e8bf60204a6bca518cc534d83ec50be257048d1b82d0730a9896048a29e56dd6d3ac5b21cc2ab4061758556) (pC 18535 14 0x4b191e58b44b7ec4054e11e2be6aaed58394c576638a27a3989f5a5b327963684dcb15ae7907faf143f1614924c5e7568d63ec59c4631eb91b810396b921aac6e1b0a2926ead4a07969c8c89c8e8d79c1f6ce249968199a4751ca68182c1e8c4c4768391cc445886b1a9315816bcb2175855e258e38eba3199cdb0722c3b5cc1fc5690ae20f6644fa71aaeae3b241a3e0fd47082d53942eb0aa889b31aaeae213b241a616a38416944185fe151091b81ecd7b53684052138ac29f841e89a3c534d301393a5470f607ae1188f48ea99af680a0271593b083c8cc7a774269a66bda02a89c57105ae2774a137351b294c2aa7285d61550828addb0ec653644052338aea75841ec88dc46730a40ccc5a536462b014662b02c8adaa7a48d46923315816a9ca17585549055e15b95881998b4a6c8c56028cc5605915b54f491a8d24662b02d53942eb0aa819c873badb4ac30adcadbada758b6439855680c2eb0aacf8908191ceeb20778100a43701acc531983e918091b8b8c5501c1cb24b4b98338ac20b80)))))) (pS 78 (pS 48 (pS 43 (pC 4449 1 0x407f227385) (pS 43 (pC 4433 1 0xdd6d3ac5b23985) (pS 43 (pC 18295 15 0x7ad0f1e4d7996de9ca45302d815a0be9ab664202815dcf20b410f8fed8e49336e81493cdbce065b7192c26b8aa6ab9aae484fb380e4e104a72a93788161f1b67e9cc0966ddd289eb4f49eb99c67da88562d8132415a0886a5ace4c102af2cfc88e70abc8c86d25954152d672808151bd47b6d52d6723a721c96095a9d09fe15690eb81b291470e0ba75c0f463345310dbd212d6040b7dc87a319a2856235510a8af0251b4da35a0c96532380a8d40487a209b56622b1096acc308250624b6a318ac79a12e308251a8090f44136acc4b45621584be04a32d4e84ff0ab4e12a890cab0adc95d284dcd46ca298505b8d155ba5ed6a46e92805a18609b56ad8ad5a91ba4b0156a7427f855a56f4da9a1b09236814c2b7242a72fc88e70aa92a5db6aab59b70ca0057e) (pC 6263 15 0x32237118e615062cb324a836a02801554d7f5f4a301300e4b4876107a087c7f6c72499b740a49b36f340cb67192c26b8aa6ab991772bd992702539549b058161f1b67e9cc09666504a3859eae6a36d21398132415a0886a2939300abcb3f2239c2af2368c504b545260151988310516cad6708174621b7aca5a7db115b12dc0626a0c496f4fb78cf33840a8d4bdad2d349871cc209464a5ad18884545260156ba7d47b96c8ed6bab4690a1c2f4d216af25ae3e1d7568d6142c06718be9412e6a36514c2a30a635a0c96532300a298d77a532280ab4298d77a532280ab48c94a9cbf2239c2aa48257856e56)))) (pC 14199 15 0x1549b82b9284742fa028e9ce1c135815a0be9ab664202815dcf20b410f8fed8e49336e81493cdbce065b7192c26b8aa6ab9aae57b3364e04a7232a9364b22459498d67302519549bc40b0f8db3f4e604b32a9360aa38c8563384e604c97a8f621aab56339380abcb3f2239c2af46828f66b0205aec88a2d2095a950579338fa9d8d349f945315c416b5d20baaf2eae3b241a020754e5f911ce1552fbd579757109d920d0103a502bcc76c1a883738a00744)) (pC 4454 2 0x11a0a3de263a32d38db2baa56db3d841aab898e908b6d2ea9954a6cf6106cc))))) (pC 22647 20 0x318302c5423a153966480b42aca300c04f75b38eb4876107d1467328c03013d3a5db2876507894673cdd8e9a9e364fd0228399a7b5cd20bd598c1bd8c36caaee4a0fa1e77fa31b1ab99417451799cfb447b138ffa04577330a69984c175d4119354a5a19d5537510ecf503f146e600fa79f10d00fca225c69ba47194174cb942ae6b2541b9e1f2f67aa0153a855cd64a83c3e6cd7b3d500f42ae6b2541e1f5caf67aa015393016b63bb1d00645a88e0f12d402c15014ab28c03013d3a59baa8ed07d01543c2fb4a4fc3ae52955351b998f87c412d4966da0ba52aa7e51b924c625b86a4b3694cc5a62746956792e4b227a819173a140ef191803c928327a120aa1c10c459855e4418bc9890994d150d99d3a7b90c51d562f26275b281dc20d40c8e6a97c3b036af12c94aaa27282692d946018164c928cbb710ee20f2ee5bcd09d4f4ba8f2b41730f4a5113ac6733d2f43cecd302c99a03a07467337996f2b39730f51291da79f10d00d64c92900e3aa4a16924c5ae31623121a39b76d5bd15073abece5ea34fd51f50477008ed91fd984710a74b02d16255c2d06128c2b2554d7af143c8fb65383171292b3c7b10c211f5e40e350f23ed62e26535059e53d9487108ae28327a120aa15825976c7726258516c5f33a8b127ba49fc8a330bcc60c0bc40b0f8a5002b3468a6f59c96460a2906d202ac2330531ae46125948368015198c1816a29280ab4c60c0b51494055a))))) ⟨⟨⟨⟨⟨⟨hc,n⟩,⟨p,⟨x,r⟩⟩⟩,⟨⟨L,⟨d2,w⟩⟩,⟨P,⟨Q,b1⟩⟩⟩⟩,⟨⟨⟨a0,a9⟩,⟨b5,⟨c8,a7⟩⟩⟩,⟨⟨M,⟨f3,h⟩⟩,⟨a8,⟨V,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨j,F⟩,⟨f1,⟨c3,f2⟩⟩⟩,⟨⟨c9,⟨D,U⟩⟩,⟨c0,⟨f4,c4⟩⟩⟩⟩,⟨⟨⟨a2,b0⟩,⟨f,⟨a3,K⟩⟩⟩,⟨⟨O,⟨E,q⟩⟩,⟨b2,⟨u,N⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d8,c⟩,⟨B,⟨y,a1⟩⟩⟩,⟨⟨d3,⟨c5,I⟩⟩,⟨d9,⟨z,b7⟩⟩⟩⟩,⟨⟨⟨J,c7⟩,⟨v,⟨b3,G⟩⟩⟩,⟨⟨a6,⟨b8,c1⟩⟩,⟨S,⟨e0,d0⟩⟩⟩⟩⟩,⟨⟨⟨⟨e1,b4⟩,⟨e2,⟨a5,d4⟩⟩⟩,⟨⟨d5,⟨e3,a4⟩⟩,⟨e4,⟨e5,d1⟩⟩⟩⟩,⟨⟨⟨c6,b9⟩,⟨b6,⟨e6,c2⟩⟩⟩,⟨⟨e7,⟨e8,e9⟩⟩,⟨d6,⟨d7,f0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
set_option maxHeartbeats 200000000 in
theorem uBgh {k l s a d o Z i b t R H T v g e m C W:ℤ}
  (a1:0 ≤ i)
  (d9:0≤b)
  (n:0 ≤ i-b)
  (f:0 ≤ -i+e)
  (J:0≤1-e)
  (b8:0≤H)
  (a4:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (y:0≤1+2*d-o)
  (V:0≤g)
  (Q:0≤a)
  (G:0 ≤ -a-2*d+3*o+i)
  (c:0≤Z)
  (b9:0 ≤ m)
  (U:0≤2*o+4*g-m)
  (E:0≤k+2*i-m)
  (u:0≤t)
  (z:0≤k+3*i+T)
  (c0:0≤1+4*R-e+C)
  (F:0≤1+4*T+C)
  (p:0 ≤ -l+2*s-o)
  (b0:0≤2*a+2*i+4*R+m)
  (d4:0≤k+2*i)
  (e0:0≤1+2*d+i)
  (a3:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (e1:0 ≤ -k+2*a-4*H+2*W)
  (d3:0≤k-2*a+4*H-2*W)
  (L:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (a5:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (N:0≤1+t+v-g)
  (a7:0 ≤ -s∨0≤l-2*s+o)
  (a0:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (q:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (x:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (w:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (S:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (h:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (c3:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (P:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (j:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (r:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (b2:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (b4:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (b5:0 ≤ -g∨0 ≤ -t)
  (c8:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -s∨0 ≤ -1+s)
  (A:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (O:0 ≤ -1-d∨0≤d)
  (b3:0 ≤ -o∨0 ≤ -1+o)
  (b6:0 ≤ -s+d∨0 ≤ -1+s-d)
  (a9:0 ≤ -R+T∨0 ≤ -4+R-T)
  (a2:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (c1:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -g∨0 ≤ -1+g)
  (c2:0 ≤ -k∨0 ≤ -2+k)
  (M:0 ≤ -d∨0 ≤ -1+d)
  (a6:0 ≤ -i∨0 ≤ -1+i)
  (c5:0 ≤ -m∨0 ≤ -1+m)
  (c6:0 ≤ -b∨0 ≤ -1+b)
  (d5:0 ≤ -2+k-2*i∨0 ≤ -k+2*i)
  (c9:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (d6:0 ≤ -2-k-2*T∨0≤k+2*T)
  (I:0 ≤ -v∨0 ≤ -2+v)
  (d7:0 ≤ -2*d∨0 ≤ -2+2*d)
  (b7:0 ≤ -a+2*o+Z∨0 ≤ -2+a-2*o-Z)
  (d0:0 ≤ -2*s+a-Z∨0 ≤ -2+2*s-a+Z)
  (c4:0 ≤ -W∨0 ≤ -1+W)
  (b1:0 ≤ -1-R∨0≤R)
  (d1:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (d8:0 ≤ -2+2*a-v∨0 ≤ -2*a+v)
  (d2:0 ≤ -4+R-T-4*g∨0 ≤ -R+T+4*g)
    : 0≤41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v := by
  apply le_of_not_gt; intro hneg
  have hc : 41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v ≤ -1 := by clear * - hneg; omega
  exact ugQ.peelBPEFalse (bR 9 (bR 4 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (lR a))) (bR 6 (bR 5 (lR d) (lR o)) (bR 7 (lR Z) (bR 8 (lR i) (lR b))))) (bR 14 (bR 11 (bR 10 (lR t) (lR R)) (bR 12 (lR H) (bR 13 (lR T) (lR v)))) (bR 16 (bR 15 (lR g) (lR e)) (bR 17 (lR m) (bR 18 (lR C) (lR W)))))) (bR 37 (bR 18 (bR 9 (bR 4 (bR 2 (bR 1 (lR (.le (aE (aE (sE (aE (aE (sE (aE (aE (sE (sE (cE 41 0) (cE 8 1)) (cE 39 2)) (cE 8 3)) (cE 19 4)) (cE 5 5)) (cE 6 6)) (cE 137 7)) (cE 14 8)) (cE 6 9)) (cE 3 13)) (kE (-1)))) (hF xV7)) (bR 3 (hF xV8) (hF (sE xV7 xV8)))) (bR 6 (bR 5 (hF (aE (dE 7) xV15)) (hF (sE (kE 1) xV15))) (bR 7 (hF xV11) (bR 8 (hF (sE (sE (kE 1) xV7) xV11)) (hF (aE (cE (-2) 4) xV5)))))) (bR 13 (bR 11 (bR 10 (hF (sE (aE (kE 1) (cE 2 4)) xV5)) (hF xV14)) (bR 12 (hF xV3) (hF (aE (aE (sE (dE 3) (cE 2 4)) (cE 3 5)) xV7)))) (bR 15 (bR 14 (hF xV6) (hF xV16)) (bR 16 (hF (sE (aE (cE 2 5) (cE 4 14)) xV16)) (bR 17 (hF (sE (aE xV0 (cE 2 7)) xV16)) (hF xV9)))))) (bR 27 (bR 22 (bR 20 (bR 19 (hF (aE (aE xV0 (cE 3 7)) xV12)) (hF (aE (sE (aE (kE 1) (cE 4 10)) xV15) xV17))) (bR 21 (hF (aE (aE (kE 1) (cE 4 12)) xV17)) (hF (sE (aE (dE 1) (cE 2 2)) xV5)))) (bR 24 (bR 23 (hF (aE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV16)) (hF (aE xV0 (cE 2 7)))) (bR 25 (hF (aE (aE (kE 1) (cE 2 4)) xV7)) (bR 26 (hF (sE (aE (sE (aE (aE (aE (sE (cE 15 0) (cE 20 2)) (cE 3 3)) (cE 6 4)) (cE 2 5)) xV6) (cE 50 7)) (cE 2 8))) (hF (aE (sE (aE (dE 0) (cE 2 3)) (cE 4 11)) (cE 2 18))))))) (bR 32 (bR 29 (bR 28 (hF (sE (aE (sE xV0 (cE 2 3)) (cE 4 11)) (cE 2 18))) (hF (aE (aE (sE (aE (sE (aE (aE (sE xV0 (cE 2 2)) xV3) (cE 2 4)) xV6) (cE 6 7)) (cE 2 8)) (cE 4 9)) (cE 2 13)))) (bR 30 (hF (aE (aE (sE (aE (sE (aE (aE (sE (sE (cE 7 0) (cE 4 1)) (cE 2 2)) (cE 2 3)) (cE 4 4)) (cE 3 5)) (cE 25 7)) (cE 3 8)) (cE 4 9)) (cE 2 13))) (bR 31 (hF (sE (aE (aE (kE 1) xV9) xV13) xV14)) (lR (oF (gF (dE 2)) (gF (aE (sE xV1 (cE 2 2)) xV5))))))) (bR 34 (bR 33 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV17)) (oF (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17)) (gF (sE (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 3 5)) (cE 2 7)) (cE 2 16)) xV17))))) (lR (oF (gF (sE (aE (aE xV3 (cE 3 7)) (cE 2 16)) xV17)) (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17))))) (bR 35 (lR (oF (gF (aE (dE 1) (cE 2 7))) (gF (aE (sE (aE (sE (dE 1) xV5) (cE 2 7)) (cE 2 14)) (cE 2 16))))) (bR 36 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 14)) (cE 3 16))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 14)) xV16)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 14)) xV16))))) (lR (oF (gF (dE 15)) (oF (pF (gF (dE 14)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (kE (-1)) xV14)) (gF (aE (sE (kE (-1)) (cE 2 4)) xV5)))))))))))) (bR 55 (bR 46 (bR 41 (bR 39 (bR 38 (lR (oF (gF (dE 8)) (oF (gF (aE (kE (-1)) xV3)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV16))))) (lR (oF (gF (dE 8)) (oF (gF (dE 16)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV16)))))) (bR 40 (lR (oF (gF (dE 8)) (oF (gF (dE 3)) (oF (gF (aE (kE (-2)) xV3)) (oF (gF (aE (kE 1) xV0)) (gF xV10)))))) (lR (oF (gF (sE (aE (sE xV3 xV7) xV15) xV16)) (gF (aE (sE (aE (sE (kE (-2)) xV3) xV7) xV15) xV16)))))) (bR 43 (bR 42 (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV9) xV10)) (gF (sE (sE (dE 2) xV12) xV14))))) (lR (oF (gF (dE 2)) (oF (gF (aE (sE (cE (-4) 2) (cE 4 9)) xV17)) (gF (sE (sE (aE (cE (-4) 2) (cE 2 4)) xV5) (cE 4 12))))))) (bR 44 (lR (oF (gF (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 2 5)) (cE 2 10)) (cE 2 14))) (gF (sE (sE (aE (aE (aE (sE (aE (aE (kE 2) (cE 2 3)) (cE 4 4)) (cE 2 5)) (cE 2 7)) (cE 4 10)) (cE 8 14)) (cE 2 15)) xV16)))) (bR 45 (lR (oF (gF (aE (aE (aE xV1 xV5) (cE 2 12)) (cE 2 14))) (gF (aE (aE (sE (cE (-2) 9) (cE 2 10)) (cE 2 12)) (cE 2 14))))) (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 14))))))))) (bR 50 (bR 48 (bR 47 (lR (oF (gF (dE 14)) (gF (dE 9)))) (lR (oF (gF (sE (kE (-2)) xV13)) (gF xV13)))) (bR 49 (lR (oF (gF (dE 2)) (gF (aE (kE (-1)) xV2)))) (lR (oF (gF (sE (aE (kE (-1)) xV9) xV14)) (oF (gF (aE (sE (kE (-1)) xV9) xV14)) (gF (sE (aE xV9 xV13) xV14))))))) (bR 52 (bR 51 (lR (oF (gF (sE (kE (-1)) xV4)) (gF xV4))) (lR (oF (gF (dE 5)) (gF (aE (kE (-1)) xV5))))) (bR 53 (lR (oF (gF (aE (dE 2) xV4)) (gF (sE (aE (kE (-1)) xV2) xV4)))) (bR 54 (lR (oF (gF (aE (dE 10) xV12)) (gF (sE (aE (kE (-4)) xV10) xV12)))) (lR (oF (gF (aE (dE 3) xV6)) (gF (sE (aE (kE (-2)) xV3) xV6))))))))) (bR 64 (bR 59 (bR 57 (bR 56 (lR (oF (gF (sE (kE (-2)) xV0)) (gF xV0))) (lR (oF (gF (dE 14)) (gF (aE (kE (-1)) xV14))))) (bR 58 (lR (oF (gF (dE 0)) (gF (aE (kE (-2)) xV0)))) (lR (oF (gF (dE 4)) (gF (aE (kE (-1)) xV4)))))) (bR 61 (bR 60 (lR (oF (gF (dE 7)) (gF (aE (kE (-1)) xV7)))) (lR (oF (gF (dE 16)) (gF (aE (kE (-1)) xV16))))) (bR 62 (lR (oF (gF (dE 8)) (gF (aE (kE (-1)) xV8)))) (bR 63 (lR (oF (gF (sE (aE (kE (-2)) xV0) (cE 2 7))) (gF (aE (dE 0) (cE 2 7))))) (lR (oF (gF (sE (dE 0) (cE 2 7))) (gF (aE (aE (kE (-2)) xV0) (cE 2 7))))))))) (bR 69 (bR 66 (bR 65 (lR (oF (gF (sE (sE (kE (-2)) xV0) (cE 2 12))) (gF (aE xV0 (cE 2 12))))) (lR (oF (gF (dE 13)) (gF (aE (kE (-2)) xV13))))) (bR 67 (lR (oF (gF (cE (-2) 4)) (gF (aE (kE (-2)) (cE 2 4))))) (bR 68 (lR (oF (gF (aE (aE (dE 3) (cE 2 5)) xV6)) (gF (sE (sE (aE (kE (-2)) xV3) (cE 2 5)) xV6)))) (lR (oF (gF (sE (aE (cE (-2) 2) xV3) xV6)) (gF (aE (sE (aE (kE (-2)) (cE 2 2)) xV3) xV6))))))) (bR 71 (bR 70 (lR (oF (gF (dE 18)) (gF (aE (kE (-1)) xV18)))) (lR (oF (gF (sE (kE (-1)) xV10)) (gF xV10)))) (bR 72 (lR (oF (gF (sE (aE (sE (aE (kE 2) xV3) xV7) xV15) xV16)) (gF (aE (sE (aE (sE (kE (-4)) xV3) xV7) xV15) xV16)))) (bR 73 (lR (oF (gF (sE (aE (kE (-2)) (cE 2 3)) xV13)) (gF (aE (cE (-2) 3) xV13)))) (lR (oF (gF (sE (sE (aE (kE (-4)) xV10) xV12) (cE 4 14))) (gF (aE (aE (dE 10) xV12) (cE 4 14)))))))))))) 0x801c1030007c28923092108430580c47145804583c50103224540c388020203810380c881c18243c285a1412141014320c4e402c1c47007e4050082a1074243a0c3280212438385c043e4047200410183054043a3462005a4426207a083e1c24381e004a245c2856801b2c0c345e282c343c8015404038700c5610100032804280418040803f10548011803e1c44800b803d14470c864454803c803b3852383c803a8039007234380c1880382462002e8037800880368035343a800d80348033284780328031401e302480301466186c802f800e144910684020800f802e802d0c400c4a802c204c306a802b286a802a8029802814184042802780268025407880244440488a802380222c0e801f3862801e006e801d801a14468019305280180c2c3c480c6c444280178016401c1056141e80148013801210491c768010106408604428800c8007800a8009285208541c02800510128004288c0c5000243c0a20060020800280068001004c04440c16404c34820c42181a80033c08085238483028242238141c08042a8000 0x10c2c14e214c04d0400e606c2158025000000001025981b000000000430905500000305ca24105700000f02ce048c1700000000200ebc0b000000000012b43900000700de04c0430000021542158021000000001607a8270000000008098c43000004194a098c1900000801c215802100000511c429905503806507c6241057000000000e048c17000007024010b025000000002221b815000000000e3bbc0900000000121d981b06906908d003981b000000001a41a463000000001e04c44300000214c21580250000000008098c19000000000e04c04300000f02ce04981b000000001211885500000801cc0d9065000000001c31b43d00000000083a941100000000083a944a000002185829c42900000507c6241057000000001211b463000000000429844500000000083a9413000000000430b05300000000060b94480000000004298025000000002028c44300000801cc0d941f000000001e249c09000000000222883f00000000021580210000000016069c0f00000000121c8445000000000012c021000000000e01bc0900000908c430c45500000801cc0d842b0000000008329413000000000429905500000000121c842b0000000006241057000000001231b43d000000001211b43d000000001211886100000000042a842b00000c0a5003981b000000000010b025000000000429842b000000001026981b000000001a41a423000000001e059c09000000001003981b (pS 48 (pC 12630 2 0x1f4d455678aaf18768330825f567e38af155e30ed066104e4) (pS 41 (pC 4449 1 0x1c16185) (pS 41 (pC 18295 18 0x53140f65a727b2a21e80e99afb00c662797d4c784f58f58af938b6ddccb61306f28f6cb1a418c3a448c86419c548e58d9cd566b151d6d4459f904a20c9c67a415951cc472bbcc445b076ab7589de60d6c662d559ada507b2b2188cba0cb32339844d7af1e13da4a8c6fd9a686dc4d56331183464e33d21b7719a665b44e9081591752b7ef7723ed78ce902aed063c8f1b874bf669a52056488f133f7899c9ecc96ca88cc6b019cd24fc83578d51b12cdb20ef40928481584dbe9660a12396c09b1adf2091af06c0385b2f777b52544327944e906e98691b13065ea062ab22da4ca6e481d306bc1b08e16cbd92cf6a4ac864f289d20d4c5a611ed950be98190341488cb606d8ed79058d681d8447b6535e80a5443b5b4c6907ad2448b08922a4728f6b31a40cc2b33e8d767cd02ab25222658e6b2d0993e9135b1851b12f8453c0ec70cc2ae9a9e6259a5b00a77dd84b015a1d9c8651724ddb1c88a2779f9693de466a306a0831c09ec97b3aa0b08ad2ab082693f38c453851ad031c09ec97b3aa0b027eb08153b6585645b42e260c40d02b6b2999747840fb2c375c4c188281ee8b69329b12075a4ed91938cf4975985b0a9d09f84f70a9c35a063813d92df75643a58458102bd30c08a6309c2aeecb1eb3500a62dd8479ac0768766204638548858114c613855dd9d5350794af14ec79a8056848788ec261853e446231f6727be4f90f312ceb7ac435e5966b19a41ac432719e90dbb8cd332e890815910950e42618554) (pS 65 (pS 42 (pC 4449 1 0x7216185) (pS 42 (pC 14455 12 0xd8eaf4b3507040f95e0649c04d31a1c860919c11d785581e604069b54d8942c225a41fa28c451854cc43609928c1c088816905acb38d064990c431185d8ba4cc7f58389448e513f2c462180c16b898a757516bdc107f573000ac30584d0b0896109e8a3114615303533a16ab709e374181609da8eb05584161a999ad15b9ce13a0c0b04ed47582ac20b864c5605e931e14eff410596a27e58ab882d116ba1604d296d4a6a32055ae8588052b29c88a2625840e910bd26c18bb4b9ee94a5ba189a581a412908d006210be605ba64b445355907ec3319106b50cb8fad0b10427e50939e413e2cbd99652148e0342583a8763307b10231c2b17899166594852380d03ac1d841ec491221b724dfe90ac65b120495e55b482c36e4d4c7f73b00c09294896905ab1aa36258061b720a52d21495a40a8d0b42d56c819854acd7a733bfa095b0facbc6b39d209866a913536e87143946f33129c6c412c90beb428d509f93a4e7904b178991664b48523392639841ac4bb0a8d896421c2b92428476130c29f2966200916872a6f5eedbb44d01577432c9d26ed94316c4b081f959637441f0ce8aa862544c63c82d754bc1056c39acdf62331ac056c485dd489a749bb650fb44b0815213174d3a6ad3259b227da25840a98a554ec6324c16c698769a58cc2096442) (pS 33 (pC 5990 11 0x3e8280916a22b69cd243b509c2097d05f520f0a3ec09311a827e904b1b3053ac1b6acc7b334827959637441e147d8afca8f663482c64c41508c73a9d4c1b128e9833c585f227ec9122c2248b21c3559ad474c363036d5a8f666904f695a5346cd8ed571583624e4e1d672ec8de611948b96cc14eb02862402ccc209c4fa0bea41a284a4c46809fa412c6cc14eb456acc7b33482740a119068a1393f28081797163463187051508c73c5137759a0a7835182f6749066ce1593b22b5673d99a413225694d1b363b559914432a09c3da7fcb098a32b14c31554edd5935106e561292ce0b23c8351735182b49d7894c690d99a41388d51b4a2c9d593b09267082714c) (pS 40 (pC 18535 10 0x671c9212ae2426a53523356da11e41ea7516bdc17306c00290ba6154c2685848b098c610de8d92e5db662a30bd014ae285816981b7259fac39d90ea0e995303d31c6b50bd6e251aa125222a44892c4a7516bdc17345000a42e9c2a9c2685c26c229c22de8d92e5db662a3045014ae2858169862cfd61cea2c875074ca981e98c46c972edb3151814a08145628581e88ac32e3d26552d76e0108ea6b3357904a338faeb712c4109291149cc209662926e2018490bad34d5040e321a4a629c8755b4e0cb894103b8d31634818c3beda624b853388a84639e2d48ab3492ccb0182d28d48dd90f89c257c5137693f6905a536483f2448e09b3ee660593214073c4e906c2d6a1765a2e7d61ce81435a40ac5228a4dccc0b264270e789d20d62850577c551da6d6afe4bad9e4609448500f7eadda698a786a304b3243a476161853e) (pC 14455 13 0x210be68dedd8a7462399f689a2361cb0226a56a2582cc30446da82ab612c20f534c0942358cc3036a4aadc50b096109a5128166ad3068d83736a4225a41694b5d97fa058cc31d6d435634897907a212816a3e2060ea53514332c4625ce1f83d58c4a05aa90a70ad4b5d08497711a6982708241423a1092ec7534e913e4129451d0a9a32ec7534e9138c8352919c79bd438547c2920baee2425c02da8983f8ce348ead90ccbe83f10dc6179ef837cec0341552d40528ec71844b084d5b9bd12f003092edb500b2d944f106a33e38c3a6b62b09e3805b548f8412e9e212ea61b8fc05b73704955582dd227e4518ed146228c2a6621b4ccd4c79393af072b6b9b82d1bd209c436999291c3dcf8b954f9613796ad8ace3c84d5c99ab86e5d070cdc11d4195ab536859ccdb098a6909ab0cba64bc59297c8322de54b016b3c8251a4b35d3c6c6bde0c373dd383708e86d09a1b3785e908c2526138c2ae3a64a470dcb31939b529b50cc68f8cd084d8b74dc32184ca47c3ab6692f396f8222e9a0d2fb7b9186d259bc660946704ccd25e1fca9883db59874da9766f59a913e422899b0192baee60201a855e4a43b604d309610796601a084948099319b543158961309ab2d742125d80a6982708251b45188a30a984a09928b9d48ab3cd80d457d84750f5c8e85ec91da413ccb2d8871e2786d4d302521a57941914aa46873596c0627c845192bc2885f33ee4b1bcfca9265844bc83eb62b4104ca57ba2b63b05146104a354d68eaad95609bcda8eacb184eb483e18a3b2cc497db5bca0c9ca6baca0944ad8ac1b04ddb18eb3af09a8c28c1dae749c21a17158a6e949a0463855c624ad154ea4255c9e7e52932c225e41ec4a6981290ca95e5c9aa51a1fa5b089d21146564c8a8c58))))) (pC 18278 12 0xb1743a17a212721a245c1fea03f4be0c9f531451563d8c672ab196bb021ab848f5399b2fc663e984c8edabdc2ade433700a8076338c2c3098c21723b6af2e619b805013b1ce384e949708af5b44d15337c3067eb154b1fbd62391c2626cc62cc6505bb530df20575b6b8e24b0184cb30d95a8e95630bae24b484eb4c0db18cc05bc39f2067876367c9836258558c67076cbb0cf824859f38fc9ea60d8d0156319b3615868867963f7732384c4d80fa0b6234b8505b122d9b08c344339eccd20994338258916868ce6ab1282949d20d95b864dc33a469c90af021aa26604b16ebc2ade7470a400a40587594961079661b0d10929013a5e73a92e914eb689a219e4f1233a244998c5bb6a9307521a2407a752b2e114cb30d868aa5f270f4c2f3092c213ad3015db31e14eeb700e095738f0982634052cc4da1ca9e01921589602c019511a7a316c2b606652a0998c20b6569260ba2a15e1480876b08158d9828d0616606cab44ddc08b514ec9353504ddf587314664065460a5a1586b5673d99a413014b6136872a7899650ac4b481d98a49934433e249e690ad20b80a5b09b43953c4cb285625a40f02448869015a26ece7719841b23a54390b0c2d4))))) ⟨⟨⟨⟨⟨⟨hc,a1⟩,⟨d9,n⟩⟩,⟨⟨f,J⟩,⟨b8,⟨a4,a8⟩⟩⟩⟩,⟨⟨⟨y,V⟩,⟨Q,G⟩⟩,⟨⟨c,b9⟩,⟨U,⟨E,u⟩⟩⟩⟩⟩,⟨⟨⟨⟨z,c0⟩,⟨F,p⟩⟩,⟨⟨b0,d4⟩,⟨e0,⟨a3,e1⟩⟩⟩⟩,⟨⟨⟨d3,L⟩,⟨a5,⟨N,a7⟩⟩⟩,⟨⟨a0,q⟩,⟨D,⟨x,w⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨S,h⟩,⟨c3,P⟩⟩,⟨⟨j,r⟩,⟨B,⟨b2,b4⟩⟩⟩⟩,⟨⟨⟨b5,c8⟩,⟨K,A⟩⟩,⟨⟨O,b3⟩,⟨b6,⟨a9,a2⟩⟩⟩⟩⟩,⟨⟨⟨⟨c1,c7⟩,⟨c2,M⟩⟩,⟨⟨a6,c5⟩,⟨c6,⟨d5,c9⟩⟩⟩⟩,⟨⟨⟨d6,I⟩,⟨d7,⟨b7,d0⟩⟩⟩,⟨⟨c4,b1⟩,⟨d1,⟨d8,d2⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs

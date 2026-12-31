import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _h0:=0x408a8072b06ee05a785458513848082e482c382a0824e0102008f0020800
private def _h1:=0x408a107c486ee05a7054585138480838482c382a0824e010500a9008f0020800
private def _h2:=0x41a8860815084820e0828401a004
private def _h3:=0xc892241a8e06638168f854120e0402e120b0082404078a0100e03940084e01a00043c0080800
private def _h4:=0x541a870332805e2d0b9581693c2a1484f3208c50100541c2d82c3205426091600750008a600db0013e80109800
private def _h5:=0x2506a120660785c7005a6a854140501004f20846128382402c2082a040240d00e5a0088a806ba0047800204000
private def _h6:=0x13c39020666e0bd181688c288504e0409848118b4161202a050484a069240c320101401048012580102800
private def _h7:=0x34150405020125604816118d042060e0802ad008a78201e068a8160402920082c0181000
private def _h8:=0xd00521005078048160460c842060382002a0c8289e0241e01a2a016200122b80a480082c00604000
private def _h9:=0x42181082041a8e856a0148e04c3c11c7844100f0082aa40902022140685018240081000
private def _ha:=0x606256060c40523904cd00481c8420603c1002a1c828520240c01a0c8181f8126200a620081c00602000
private def _hb:=0x20cc18188942a100503809048110101f0603c9404820080600f0c01a0102430020e00302000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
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
private abbrev jP := Proof.step
private abbrev kP := Proof.sum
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
  exact IntSum67.sumFalse (bR 9 (bR 4 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (lR a))) (bR 6 (bR 5 (lR d) (lR o)) (bR 7 (lR Z) (bR 8 (lR i) (lR b))))) (bR 13 (bR 11 (bR 10 (lR t) (lR R)) (bR 12 (lR H) (lR T))) (bR 15 (bR 14 (lR g) (lR e)) (bR 16 (lR m) (bR 17 (lR C) (lR W)))))) (bR 44 (bR 22 (bR 11 (bR 5 (bR 2 (bR 1 (lR (.le (aE (aE (aE (sE (aE (sE (aE (aE (sE (sE (cE 22 0) (cE 9 1)) (cE 10 2)) (cE 9 3)) (cE 14 4)) (cE 12 5)) (cE 69 7)) (cE 30 8)) xV9) (cE 4 10)) (cE 4 11)) (kE (-1)))) (hF (sE xV7 xV8))) (bR 3 (hF (aE (dE 7) xV14)) (bR 4 (hF (sE (kE 1) xV14)) (hF xV11)))) (bR 8 (bR 6 (hF (sE (sE (kE 1) xV7) xV11)) (bR 7 (hF (aE (cE (-2) 4) xV5)) (hF (sE (aE (kE 1) (cE 2 4)) xV5)))) (bR 9 (hF xV13) (bR 10 (hF xV3) (hF (aE (aE (sE (dE 3) (cE 2 4)) (cE 3 5)) xV7)))))) (bR 16 (bR 13 (bR 12 (hF xV6) (hF (sE (kE 1) xV6))) (bR 14 (hF (sE xV3 xV6)) (bR 15 (hF xV15) (hF (sE (aE (cE 2 5) (cE 4 13)) xV15))))) (bR 19 (bR 17 (hF (sE (aE xV0 (cE 2 7)) xV15)) (bR 18 (hF xV2) (hF xV9))) (bR 20 (hF (aE (aE xV0 (cE 3 7)) xV12)) (bR 21 (hF (aE (sE (aE (kE 1) (cE 4 10)) xV14) xV16)) (hF (aE (aE (kE 1) (cE 4 12)) xV16))))))) (bR 33 (bR 27 (bR 24 (bR 23 (hF (sE (aE (dE 1) (cE 2 2)) xV5)) (hF (aE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV15))) (bR 25 (hF (aE xV0 (cE 2 7))) (bR 26 (hF (aE (aE (kE 1) (cE 2 4)) xV7)) (hF (aE (aE (aE xV3 xV7) (cE 2 10)) xV15))))) (bR 30 (bR 28 (hF (sE (aE (sE (aE (aE (aE (sE (cE 15 0) (cE 20 2)) (cE 3 3)) (cE 6 4)) (cE 2 5)) xV6) (cE 50 7)) (cE 2 8))) (bR 29 (hF (aE (sE (aE (dE 0) (cE 2 3)) (cE 4 11)) (cE 2 17))) (hF (sE (aE (sE xV0 (cE 2 3)) (cE 4 11)) (cE 2 17))))) (bR 31 (hF (aE (aE (sE (sE (aE (aE (sE (sE (cE 9 0) xV1) (cE 10 2)) (cE 2 3)) (cE 4 4)) xV5) (cE 3 6)) (cE 31 7)) (cE 3 11))) (bR 32 (hF (aE (aE (aE (sE (aE (sE (aE (aE (sE (cE 17 0) (cE 22 2)) (cE 5 3)) (cE 6 4)) (cE 5 6)) (cE 58 7)) (cE 8 8)) xV9) (cE 2 10)) (cE 5 11))) (hF (aE (sE (aE (sE (aE (sE (sE (cE 7 0) (cE 2 1)) (cE 5 2)) (cE 2 3)) (cE 2 6)) (cE 24 7)) (cE 8 8)) xV10)))))) (bR 38 (bR 35 (bR 34 (hF (aE (aE (aE (sE (aE (sE (sE (aE (aE (sE (sE (cE 17 0) xV1) (cE 20 2)) (cE 5 3)) (cE 10 4)) (cE 3 5)) (cE 3 6)) (cE 56 7)) (cE 8 8)) xV9) (cE 2 10)) (cE 4 11))) (lR (oF (gF (dE 2)) (gF (aE (sE xV1 (cE 2 2)) xV5))))) (bR 36 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV16)) (oF (gF (sE (aE (sE (cE 4 7) xV14) (cE 4 15)) xV16)) (gF (sE (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 3 5)) (cE 2 7)) (cE 2 15)) xV16))))) (bR 37 (lR (oF (gF (sE (aE (aE xV3 (cE 3 7)) (cE 2 15)) xV16)) (gF (sE (aE (sE (cE 4 7) xV14) (cE 4 15)) xV16)))) (lR (oF (gF (aE (dE 1) (cE 2 7))) (gF (aE (sE (aE (sE (dE 1) xV5) (cE 2 7)) (cE 2 13)) (cE 2 15)))))))) (bR 41 (bR 39 (lR (oF (gF (sE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV15)) (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 13)) xV15)))) (bR 40 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 13)) (cE 3 15))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 13)) xV15)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 13)) xV15))))) (lR (oF (gF (dE 14)) (oF (pF (gF (dE 13)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (kE (-1)) xV13)) (gF (aE (sE (kE (-1)) (cE 2 4)) xV5)))))))) (bR 42 (lR (oF (gF (dE 8)) (oF (gF (aE (kE (-1)) xV3)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV15))))) (bR 43 (lR (oF (gF (dE 8)) (oF (gF (dE 15)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV15))))) (lR (oF (gF (dE 8)) (oF (gF (dE 3)) (oF (gF (aE (kE (-2)) xV3)) (oF (gF (aE (kE 1) xV0)) (gF xV10)))))))))))) (bR 66 (bR 55 (bR 49 (bR 46 (bR 45 (lR (oF (gF (sE (aE (sE xV3 xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-2)) xV3) xV7) xV14) xV15)))) (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV9) xV10)) (gF (sE (sE (dE 2) xV12) xV13)))))) (bR 47 (lR (oF (gF (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 2 5)) (cE 2 10)) (cE 2 13))) (gF (sE (sE (aE (aE (aE (sE (aE (aE (kE 2) (cE 2 3)) (cE 4 4)) (cE 2 5)) (cE 2 7)) (cE 4 10)) (cE 8 13)) (cE 2 14)) xV15)))) (bR 48 (lR (oF (gF (dE 8)) (oF (gF (sE xV3 xV15)) (gF (sE (aE xV0 xV6) xV15))))) (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 13)))))))) (bR 52 (bR 50 (lR (oF (gF (sE (sE (sE (dE 1) xV5) (cE 2 9)) (cE 2 10))) (gF (sE (sE (sE (dE 1) xV5) (cE 2 12)) (cE 2 13))))) (bR 51 (lR (oF (gF (dE 13)) (gF (dE 9)))) (lR (oF (gF (aE (dE 10) xV12)) (gF (sE (aE (kE (-8)) xV10) xV12)))))) (bR 53 (lR (oF (gF (sE xV9 xV13)) (gF (aE (sE (kE (-4)) xV9) xV13)))) (bR 54 (lR (oF (gF (sE (kE (-2)) xV17)) (gF xV17))) (lR (oF (gF (sE (sE (kE (-4)) xV0) (cE 2 6))) (gF (aE xV0 (cE 2 6))))))))) (bR 60 (bR 57 (bR 56 (lR (oF (gF (sE (kE (-2)) xV0)) (gF xV0))) (lR (oF (gF (aE (dE 1) xV5)) (gF (sE (aE (kE (-2)) xV1) xV5))))) (bR 58 (lR (oF (gF (dE 7)) (gF (aE (kE (-1)) xV7)))) (bR 59 (lR (oF (gF (dE 8)) (gF (aE (kE (-1)) xV8)))) (lR (oF (gF (sE (kE (-1)) xV4)) (gF xV4)))))) (bR 63 (bR 61 (lR (oF (gF (sE (kE (-1)) xV5)) (gF xV5))) (bR 62 (lR (oF (gF (sE (kE (-1)) xV10)) (gF xV10))) (lR (oF (gF (sE (cE 2 10) xV17)) (gF (aE (sE (kE (-4)) (cE 2 10)) xV17)))))) (bR 64 (lR (oF (gF (dE 2)) (gF (aE (kE (-1)) xV2)))) (bR 65 (lR (oF (gF (sE (aE (cE (-8) 2) xV10) xV12)) (gF (aE (sE (aE (kE (-8)) (cE 8 2)) xV10) xV12)))) (lR (oF (gF (sE (aE (sE (aE (kE 4) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-6)) xV3) xV7) xV14) xV15))))))))) (bR 77 (bR 71 (bR 68 (bR 67 (lR (oF (gF (aE (aE (sE (sE (kE (-8)) (cE 6 9)) (cE 2 10)) (cE 2 12)) (cE 6 13))) (gF (sE (sE (aE (cE 6 9) (cE 2 10)) (cE 2 12)) (cE 6 13))))) (lR (oF (gF (sE (sE (kE (-2)) (cE 2 5)) xV17)) (gF (aE (cE 2 5) xV17))))) (bR 69 (lR (oF (gF (dE 17)) (gF (aE (kE (-2)) xV17)))) (bR 70 (lR (oF (gF (sE xV4 xV5)) (gF (aE (sE (kE (-1)) xV4) xV5)))) (lR (oF (gF (aE (dE 3) xV6)) (gF (sE (aE (kE (-2)) xV3) xV6))))))) (bR 74 (bR 72 (lR (oF (gF (dE 3)) (gF (aE (kE (-1)) xV3)))) (bR 73 (lR (oF (gF (sE (aE (cE (-4) 5) xV9) xV13)) (gF (aE (sE (aE (kE (-4)) (cE 4 5)) xV9) xV13)))) (lR (oF (gF (sE (aE (sE (aE (kE 2) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-4)) xV3) xV7) xV14) xV15)))))) (bR 75 (lR (oF (gF (dE 4)) (gF (aE (kE (-1)) xV4)))) (bR 76 (lR (oF (gF (sE (aE (sE (kE (-8)) (cE 8 7)) xV10) xV12)) (gF (aE (sE (cE 8 7) xV10) xV12)))) (lR (oF (gF (sE (aE (sE (aE (kE 6) xV3) xV7) xV14) xV15)) (gF (aE (sE (aE (sE (kE (-8)) xV3) xV7) xV14) xV15)))))))) (bR 82 (bR 79 (bR 78 (lR (oF (gF (sE (cE (-2) 10) xV17)) (gF (aE (aE (kE (-4)) (cE 2 10)) xV17)))) (lR (oF (gF (aE (dE 7) xV8)) (gF (sE (aE (kE (-1)) xV7) xV8))))) (bR 80 (lR (oF (gF (sE (sE (kE (-2)) (cE 2 8)) xV17)) (gF (aE (cE 2 8) xV17)))) (bR 81 (lR (oF (gF (aE (dE 4) xV8)) (gF (sE (aE (kE (-1)) xV4) xV8)))) (lR (oF (gF (sE (dE 0) (cE 2 8))) (gF (aE (aE (kE (-2)) xV0) (cE 2 8)))))))) (bR 85 (bR 83 (lR (oF (gF (aE (sE (kE (-8)) xV10) xV12)) (gF (sE xV10 xV12)))) (bR 84 (lR (oF (gF (sE (sE (aE (cE (-4) 2) (cE 2 10)) (cE 4 12)) xV17)) (gF (aE (aE (sE (aE (kE (-4)) (cE 4 2)) (cE 2 10)) (cE 4 12)) xV17)))) (lR (oF (gF (sE (sE (sE (kE (-4)) xV0) (cE 2 6)) (cE 4 10))) (gF (aE (aE xV0 (cE 2 6)) (cE 4 10))))))) (bR 86 (lR (oF (gF (sE (cE 2 9) (cE 2 13))) (gF (aE (sE (kE (-8)) (cE 2 9)) (cE 2 13))))) (bR 87 (lR (oF (gF (aE (cE (-9) 10) xV12)) (gF (sE (aE (kE (-8)) (cE 9 10)) xV12)))) (lR (oF (gF (sE (sE (cE (-4) 8) (cE 2 10)) xV17)) (gF (aE (aE (aE (kE (-4)) (cE 4 8)) (cE 2 10)) xV17))))))))))) (jP 60 (jP 40 (kP 13 6 0x30f10504192051025004) (jP 40 (kP 14 4 0x41e2050207881c) (jP 53 (kP 14 10 0x81e106a20e08202071014403a008801a004) (jP 63 (kP 19 14 0x703f528782a0d42a0e8f4190082e090580209004101b01467024a0028780100800) (jP 41 (jP 45 (kP 12 2 0x87e85a) (jP 45 (kP 19 14 0x1f03f42078320d5d8169e0290c83a440647e0b89016780243f04050051500502000) (jP 51 (kP 20 16 0x6e07e520781d06ac2066c205a5a052c20500e83a3382e1b02c03024338202f0144400e2e00a03000) (jP 35 (kP 21 16 0x7a03f0121e0840d4060668f02d0b414a3c0a0490461081d02a0c81b0584902a00c1201a048fc01401800) (jP 35 (jP 52 (kP 20 17 0x690780606802066a805ab4052098462a0320582e3602c0982a840262b81e2b012180083f8064900406000) (jP 66 (kP 18 15 0x5084a816ad052100b8d82c80099f82404080301e16048a80e1802028060a0101800) (jP 50 (kP 12 3 0x868864824) (kP 16 16 0x108480785864e05af0523846482c382a20269020501e4812380e200838040800)))) (kP 22 18 0xac1a84e06628816b5a0520a0118270420180f01583a0680c93202c0a00a85002609e0802881e21c0586b0121a002827000)))))) (jP 41 (kP 13 6 0x20f085240a2039014808) (jP 45 (kP 12 2 0x87e85a) (jP 45 (kP 19 14 0x1403f0b0782c0d548168b0290b03a2c05c360b29c12088142601c98029680101800) (jP 35 (kP 20 16 0xc807e4206af205ae60503c8462103a030340d82c3c82a018240301e100120a80e7e00a2d00201800) (jP 35 (jP 47 (kP 16 16 0x8878f05ee05ab05238463832082e482c382a0824381e3812280a480838040800) (jP 47 (kP 19 18 0xb03f4f878580d4cc179902d4c851640a032118b01d538320205c240b0641501024a801432010f00101000) (kP 17 17 0x14878582f38168708c08320417120b0705408241c0f2c068f028a80e10040e011e0040800))) (kP 19 17 0xe07e380d588169a02940851c40a062118701d3d0320605c6c0b0c41503024ce014ec022d00103000))))))))))) (jP 57 (jP 61 (jP 45 (kP 19 13 0xc07a820e414168142100836030680e0b8a016050201002c0e039b00102800) (jP 45 (kP 22 14 0x1881eb3a0720c4168218420160d83402e3fa0b02f8240d00806a0160a00380600aaa400820000) (jP 51 (kP 20 15 0xf87a83872088660a05a05042010360882e2802c0182608820100160a0100700e6c00205000) (jP 59 (kP 13 3 0x21e20ec80e) (jP 37 (kP 18 15 0x2787204198605a061281842020b8a82c1c098082012058501218040300e840081800) (jP 38 (jP 46 (kP 22 15 0x5d87a0681da5c87205e1981005c0521301004a058108050362800b01782602e0804701676800816000) (kP 21 16 0x2083d4901c8220cc0285c07426028128140840203623016044098060402001604807014011b00040a000)) (jP 46 (kP 20 13 0x13076fc0720985c0984a0b04203040010364882c130202801610012d80020b000) (kP 21 14 0xa0ed780720142e0281301e084048363c01601e0806302c1f81204807014012820040f000)))))))) (jP 59 (kP 13 3 0x21e20ec80e) (jP 72 (kP 20 14 0x78901e07a23076f88720a03c04836078303982c2281622012078100180ed800207800) (jP 49 (jP 68 (kP 19 14 0x38443207a9c0e45c18820210383803060b409190110c0160201c28021d00103000) (kP 17 14 0x2111407a283b2c1c910c40842041d340c2304818163c090803b40041000)) (jP 62 (kP 19 16 0x1120081f0103d558720a0c410108081c1682c1404c300584c09098100901c08022480103800) (kP 17 13 0x107c203d541c82084083c041d1e0b0902c401208070e02ac0041000)))))) (jP 59 (kP 13 3 0x21e20ec80e) (jP 53 (jP 54 (kP 13 6 0x10d882040e405a00d004) (jP 40 (kP 12 3 0x872850804) (jP 40 (jP 58 (kP 17 15 0x581d020d8206a0828841081078103804171e0b01040281614041201890081000) (jP 63 (kP 17 15 0x701f880f0706a38288e0e31060102e48160409020412008700338013c0041000) (jP 69 (kP 18 15 0x2a08a101f81074081b0a06a081005038020b0082426050800c5802170065c0100800) (jP 45 (kP 12 2 0x87e85a) (jP 45 (jP 43 (kP 12 2 0x874856) (jP 43 (kP 14 6 0x21b106a8158838406a008) (jP 43 (jP 79 (jP 81 (jP 36 (jP 48 (kP 15 11 0xa28884f707420c0412041c10284040802a0035004) (kP 21 18 0xe51442109e8a03a0d01b03e0c06d85100c240d0100210703982c00c1403a09006040080141f00842201a140080e800)) (kP 15 10 0x1051207e80e881684240828404880828036004)) (jP 67 (kP 14 9 0x8a2421905120e101480220068011002) (jP 35 (kP 19 15 0x5a288084f0808a380b42c14440230083812058200a0e812060082800c70012480101000) (jP 35 (jP 38 (kP 18 15 0x108a208219c05a1c144584c0a118103a240b028287409048204c0198004fc0081000) (kP 18 16 0xa288c08a1c219c05a34145004c0e0e8902c74091002080040a00a1001840048c0081000)) (kP 17 16 0x14510c279410ca072e02d201187074902c4014740920040100c500520013a0041000))))) (kP 18 14 0x38278408a061c8e05a2a15858511c0e8402e120b0e82410081a00aac0080800)) (jP 43 (jP 55 (kP 12 2 0x86e856) (jP 79 (jP 67 (kP 14 8 0x421886e414483840520084019004) (jP 38 (jP 35 (kP 17 15 0xc278410dd072b43770168e0a28046041c240b10051d02430042001300041000) (jP 35 (kP 17 15 0x8219c0e5086ee02d1c144b0982846081d240b05051d024241014013c0041000) (kP 17 16 0x3843601c970ddc05a10288c130a08c383a4816140a3a0487020500514013c0041000))) (kP 18 15 0x309e2821870720a1b9c05a1c145004c0e0e8902c74091002080040a00a600081000))) (kP 18 14 0x1c278808a0c1c8a86e70168b0510e0e8802e240b1d02420080a00ab00081000))) (kP 12 4 0x87e85a856824))))) (jP 64 (kP 18 16 0x2022840806a1f8906a5a168b051120e0902c6a09810245a0416008a201a8804780081000) (jP 48 (jP 82 (kP 21 16 0x44c5201a202280b448051160171200b10804c080241601004005228020200088a003450011e000408000) (jP 36 (jP 62 (jP 43 (kP 12 2 0x874856) (jP 43 (kP 14 6 0x21b106a8158838406a008) (jP 43 (jP 55 (kP 15 7 0x8291437086020ac809b0054008) (jP 42 (kP 12 2 0x874854) (jP 42 (kP 16 15 _h0) (kP 16 16 _h1)))) (jP 43 (jP 55 (kP 12 2 0x86e856) (jP 42 (kP 12 2 0x874854) (jP 42 (kP 16 15 _h0) (kP 16 16 _h1)))) (kP 14 4 0x41a88608158838))))) (kP 17 16 0x40451c1f380b4b05138240e0e8905c902c3815040925041c010e00548023c0041000)) (jP 42 (kP 12 2 0x874854) (jP 42 (kP 14 8 _h2) (jP 39 (jP 46 (kP 19 18 0xb0450f06a0c0b95016a4c2a1a0510709c541203c1c1b02c2a0540c091d0082a008ba00dc8012d00103000) (kP 18 18 0x18228706a04171c05a6615080510213870480e0e0902c1c0a810244804120088401aa004780081000)) (jP 46 (kP 16 16 0x408a385ce05ab0542051284f3848482c382a0824081e2008a806e004f0020800) (kP 18 18 0x18228706a06171c05a6615070510413c70480e0e0902c1c0a810243804120088001aa004780081000))))))) (jP 34 (kP 12 2 0x87e844) (jP 37 (kP 19 15 0x7422930390706a310c05614534250504407070040b80812010206202140028f00101000) (jP 42 (kP 12 2 0x874854) (jP 42 (kP 20 15 0x6e08a2a0720706a19860500543e0512784a05044038380102e01024820105400a1e00201000) (jP 51 (kP 19 16 0x4c114a81981c302a05a7d0a8a0144c4250d82e0c0580c09310080200aa400d48012d00103000) (jP 47 (kP 12 2 0x87485e) (jP 47 (kP 17 16 0x10450819890bc905424289c128508820260412020798020200894034a011e0040800) (jP 35 (kP 20 17 0x8008a300720c0661f0601405e6a05a668510a04a1d8460a0403282c1d82a05824bc0106600a5500205800) (jP 35 (jP 39 (kP 20 19 0x2006a0e0660405e560541c0510604e2f04a038460f04402040100380382a040244601050008988069c0046800204000) (jP 46 (kP 17 17 0x80662c2f2417300a0b84f4425020f81058802604120c060701818087c033e01340041000) (kP 19 18 0x30392506a240cd621783c2e0d0512009ee0128a022128382404c10092c40c14010b40103c013c00104000))) (kP 19 18 0x270450406c1f0cc0e181482f4285ab10a252118c4202c82c29054280924c081a0085600cac01340010a000))))))))))))))))) (jP 78 (jP 48 (jP 43 (kP 12 3 0x89c872856) (jP 43 (kP 14 6 0x21b106a8158838406a008) (jP 43 (jP 63 (kP 16 14 0xe07e40763856082e482c0824b020a81c180e200838063804f0020800) (jP 42 (kP 12 3 0x89c872854) (jP 42 (jP 36 (jP 55 (kP 14 9 0x107221b8860215905421208288028804) (jP 45 (kP 12 2 0x87e85a) (jP 45 (kP 17 15 0x81f880eca87258374016920a848482416120a21048180e100412011e0040800) (kP 17 17 0x207e203b1a1c960dd005a482a401409090482c2015020a01048180e100402011e0040800)))) (kP 14 8 _h2)) (jP 37 (jP 55 (kP 13 5 0x86e42a207200d004) (jP 56 (jP 45 (kP 12 2 0x87e85a) (jP 45 (jP 35 (kP 16 15 0xa8721070a06ec05a10542846102e382c2828c824380e20082804f0020800) (jP 35 (kP 17 15 0x81c0f0dd805a742a0a118905c702c141464090e01c4008200324013c0041000) (kP 17 15 0x381c8e0e0b86e04303816940a850461016140a1e048200e100414013c0041000))) (jP 35 (kP 16 16 0x40768072b06ee05a0856e0504046482c382a08280824180e20080804f0020800) (jP 35 (kP 17 18 0x20e0306a602d0215990a8c0501823060e0105c382c181502090701c80087c034a011e0040800) (kP 17 17 0xb0723038341b9c0b49054702804128908c202c1c15040a02048280e200404013c0041000))))) (kP 13 6 0x20ec870428a12a00d004))) (jP 45 (kP 12 2 0x87e85a) (jP 45 (kP 21 16 0x2483b1541682c0acc885455028154128010841e82e2f0120060583701c240088ec034760123200409800) (jP 35 (kP 18 17 0x807628168485658151c050241282846040b8282a04090301c0c03840088201a0804780081000) (jP 35 (jP 47 (kP 12 3 0x89c87285e) (jP 47 (kP 18 16 0x201d8705e28169605470140904a0a118102e0a0a810240c03840088201a3004780081000) (jP 73 (kP 16 19 0x18926072206ac05e605aa050404a18461038082e082c182a0824101ec018380e6008f0020800) (jP 51 (kP 18 17 _h3) (jP 39 (kP 18 18 0x14248c06a28169c05450140204e241282846180e0102e0a0a810241c039c008b201b4004780081000) (jP 46 (kP 19 19 _h4) (kP 20 18 _h5))))))) (kP 16 17 0xc076805ab0544851e050304a2846182c202a0828082408142008d806e004f0020800))))))))) (jP 43 (jP 55 (kP 12 2 0x86e856) (jP 42 (kP 12 3 0x89c872854) (jP 42 (jP 37 (jP 35 (jP 45 (kP 17 14 0x80ed2872583738168108c482c0414020908024180e100402011e0040800) (jP 45 (kP 16 14 0x4076b872b06ee05a4046482c4028e8240812180e20084004f0020800) (kP 16 16 0x40768072b06ee05ae0504046482c382a082808240812180e20080804f0020800))) (jP 35 (kP 14 8 (_x0 _h2 57 0x7)) (kP 19 17 0x6e076850e4281a90030430549f0a2441290c23010420a070860a0081203016d001486011a00102000))) (kP 18 17 0xa076801b8a06a8e1522050441281042140e0182e0409030161003980081c0187004d00082000)) (jP 45 (kP 17 13 0x40768c392a1b9c0b408540417120b0104838120c0708021e0040800) (jP 45 (jP 37 (jP 35 (kP 17 15 0x201dae0e5686e083570169008c08384816200a3a048300e300420013c0041000) (jP 35 (kP 17 15 0x2e1ba80b4a854202506118905c502c0c1454090e01c4008100314013c0041000) (kP 20 16 0x20076100724b86e0706a3805a260542a04a13046038380302c130283d02422008130049600205000))) (kP 17 16 0x403b061b840d4a05aac2a48141209410381c172c090601c8008e80374013c0041000)) (jP 35 (kP 16 15 (_x2 _h0 129 0x7e78000c00000038005c008007 49 0x7c0f)) (jP 35 (jP 47 (kP 12 3 0x89c87285e) (jP 47 (kP 17 16 0x203b0e179c0b4b05470280e118105c482c1c1502090301c2008700346011e0040800) (jP 73 (kP 16 19 0x18928072206ac05ee05aa05038461038082e482c382a0824101ec018380e60082004f0020800) (jP 51 (kP 18 17 (_x0 _h3 109 0x1d0d0040b010042004030745807)) (jP 39 (kP 17 18 0x1124506a103338169b0a8a0500827101185070482c201502090701cc0089c0360011e0040800) (jP 46 (kP 19 19 _h4) (kP 18 18 0x14248d06a08198285c70169c8541013c78461a0e0902c1e0a8102408039e0089201b6004780081000))))))) (kP 16 16 0x6076306ee05a8054e0504046482c382a082808243814200878068004f0020800)))))))) (kP 14 4 0x41a88608158838))))) (jP 34 (kP 18 14 0xb81dbc8722c1813851501424044020b8f82c02090081e0e04aa00a3c0080800) (jP 37 (kP 19 15 0x741d930390706a310c01e14588282684a0a0880e0e00817010240204140028f00101000) (jP 42 (kP 12 3 0x89c872854) (jP 42 (kP 20 15 0x6e0762a0720706a198605005430051820502784a05044038380102e010245400a1e00201000) (jP 45 (kP 19 15 0x1601d8a83510060e80b4f2150b828a005015070180d15816030246d0382802ad00103000) (jP 45 (kP 19 16 0x200ec1c1a8702d2f854540a0541281822038380b05c400903007160088c00d18011e00102000) (jP 47 (kP 12 3 0x89c87285e) (jP 47 (kP 17 14 0x80ec385e582a38140e0942844041702090301c20088c0346011e0040800) (jP 73 (kP 17 16 0xc49081a980a8a05038250a1102070082e041204078701c60089c0348011e0040800) (jP 51 (kP 18 17 _h3) (jP 35 (kP 18 18 0x5a24840765c1a8206638169685410118b838120b0402a02090e0100603b00089601bc0043c0080800) (jP 35 (jP 39 (kP 17 18 0x5124606a702d3815140a0104e1c230c0e0105c482c1c1502090701ce008a00368011e0040800) (jP 46 (kP 19 19 _h4) (kP 20 18 _h5))) (kP 18 18 (_x0 _h3 65 0x161242c7c16018001e0301c5c090000004010100c0000050005c020500000000d))))))))))))))) (jP 38 (kP 17 15 0x5827030d8206a042604108107810383c1602070302c100e14046601b30081000) (kP 17 16 0xb04e081d810d8206a1028041302084083c081c1e0b02040381614046e01b70081000)))))) (jP 45 (kP 18 14 0x101db9872541a8e05a2a0e8082e120b008240208188120603a800a3c0080800) (jP 45 (kP 17 14 0x80edd872703538168e074402e24163a0908040a8120c0768029e0040800) (jP 35 (kP 18 17 0x4076c81c9606a3816840462c0e8482c0e0a8082802091681238040180ea802808043c0080800) (jP 35 (jP 44 (kP 18 18 0x101dbd072581a8e05a3a16038462c0e8082e120b0382a02090b01238040180ea8028b0063c0080800) (jP 51 (kP 17 16 0x203b761c9c0d4e066702d1c0e8805c482c0412100815024e0100c0768029e0040800) (jP 47 (jP 76 (kP 19 16 0xc1302019ac02f0184608084080f0f0160182a0404c4805830090400e2001428020240304000) (jP 86 (jP 40 (kP 12 3 0x872850804) (jP 40 (jP 46 (kP 19 17 0x10ac0a1300419a102f0705c380a00c1080c1e1682c030400e0786c0b0400c0901418018580203000) (kP 17 16 0xc561026030cd605e1c2e701402084083c3c1602080902c600c0c0508019a0081000)) (jP 77 (jP 85 (jP 50 (kP 12 2 0x864850) (kP 13 3 0x22aa0c9050)) (jP 75 (jP 39 (kP 24 18 0xc0aa02009680405e05405a00f04e00384607e04201f02e31802c00382a06602617a0160e201205400e06000a02c806030004066000) (jP 46 (kP 19 17 0x200760b0e5a0178a02e4405a240a23813c1c2302042440580e0a9b013020240c02c200201c0204000) (jP 71 (jP 74 (jP 84 (kP 15 10 0xc54308e80ec2171828a04e3040c05a8036004) (kP 17 17 0x40a8504a441c9e0bce05a38278e1189058382a04121c0810034381244070802070080800)) (kP 15 11 0xc26a04a608e10b8c1450271838304180228036004)) (kP 19 16 0x2a11c101d82c395a05e100b95016850278484636058120aa1013030240601c30020a40203000)))) (kP 19 16 0x2a15438258603b2d05e540b4140b86c161c02657048140801c090480e0c011c201b840201800))) (kP 17 12 0x84d041cac0bc1042041e020e8f058481620090403870141000)))) (kP 20 16 0x20ac02898c605e00846090420483c4382c0082a04820288161d8120900e0d80a138061680409000))) (jP 47 (kP 12 3 0x85e858804) (jP 40 (kP 12 3 0x872850804) (jP 40 (jP 73 (kP 15 18 0x1449106a20cce17a82d3851308c410041d282c3054209080d0818a020401b8010800) (jP 39 (jP 38 (kP 19 18 _h6) (kP 19 18 (_x0 _h6 222 0x80003))) (jP 46 (kP 14 7 0x89221c885c814084f2030804) (kP 19 18 (_x2 _h6 336 0x9 51 0x208035780b0d03e10070c0048486a0900c42038801f360022d010000019))))) (jP 65 (kP 16 18 0x4882207680722066b05ee05ac0504046482c402a0824081eb018280e20080806f0020800) (jP 38 (jP 39 (kP 16 18 0x8828072b05ee05aa050104e084c3846482c382a0824401a7018380e20084004f0020800) (kP 16 18 0x8828072b05ee05aa050204f184c3846482c382a0824401a7018380e20084004f0020800)) (jP 39 (kP 16 18 0x8828072b05ee05aa050184e104c3846482c382a0824401a7018380e20084004f0020800) (jP 46 (jP 83 (kP 18 18 0x429900768e1ca185e2a172605a20144884f2a1180838360b0a82a06092181820020a804b40081800) (kP 17 16 0x8532a1c950bc385c902d1613c708c083a1017120b070540824540c0e011e0040800)) (jP 77 (jP 70 (jP 80 (jP 87 (kP 21 18 0x5a15c3008c2203b4581c9350bc1785c5402d09c144140982a0460b41c0d80b054054060246540c1c8020b200806000) (kP 19 18 0x48570a0a0080e472178142e2a05a1609e2a118241d0d82c1505406090e40d0a80e180143e012d80101800)) (kP 20 18 0x3c0a02b09a4808c4a0724185e0c85c3805a290511604c0e046158381202c0e02a02024898185e0082700402000)) (kP 18 17 0xa88c081da007284178405ca8168504f2a118d82c2a0a818245a060180e180212804b40081800)) (kP 17 18 0x21356072ac2f0a17380b4404f3823020e92058702a0812240699030200e100430013c0041000)))))))))))) (kP 17 16 0x103c761c9c0d4e05a1c231c0e8105c482c1c15020908040381e540968029e0040800))))))))) (_6 (_4 hc n p (_2 x r)) (_4 L (_2 d2 w) P (_2 Q b1)) (_4 a0 a9 b5 (_2 c8 a7)) (_4 M (_2 f3 h) a8 (_2 V A)) (_4 j F f1 (_2 c3 f2)) (_4 c9 (_2 D U) c0 (_2 f4 c4)) (_4 a2 b0 f (_2 a3 K)) (_4 O (_2 E q) b2 (_2 u N)) (_4 d8 c B (_2 y a1)) (_4 d3 (_2 c5 I) d9 (_2 z b7)) (_4 J c7 v (_2 b3 G)) (_4 a6 (_2 b8 c1) S (_2 e0 d0)) (_4 e1 b4 e2 (_2 a5 d4)) (_4 d5 (_2 e3 a4) e4 (_2 e5 d1)) (_4 c6 b9 b6 (_2 e6 c2)) (_4 e7 (_2 e8 e9) d6 (_2 d7 f0))) (by decide +kernel)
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
  exact IntSum67.sumFalse (bR 9 (bR 4 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (lR a))) (bR 6 (bR 5 (lR d) (lR o)) (bR 7 (lR Z) (bR 8 (lR i) (lR b))))) (bR 14 (bR 11 (bR 10 (lR t) (lR R)) (bR 12 (lR H) (bR 13 (lR T) (lR v)))) (bR 16 (bR 15 (lR g) (lR e)) (bR 17 (lR m) (bR 18 (lR C) (lR W)))))) (bR 37 (bR 18 (bR 9 (bR 4 (bR 2 (bR 1 (lR (.le (aE (aE (sE (aE (aE (sE (aE (aE (sE (sE (cE 41 0) (cE 8 1)) (cE 39 2)) (cE 8 3)) (cE 19 4)) (cE 5 5)) (cE 6 6)) (cE 137 7)) (cE 14 8)) (cE 6 9)) (cE 3 13)) (kE (-1)))) (hF xV7)) (bR 3 (hF xV8) (hF (sE xV7 xV8)))) (bR 6 (bR 5 (hF (aE (dE 7) xV15)) (hF (sE (kE 1) xV15))) (bR 7 (hF xV11) (bR 8 (hF (sE (sE (kE 1) xV7) xV11)) (hF (aE (cE (-2) 4) xV5)))))) (bR 13 (bR 11 (bR 10 (hF (sE (aE (kE 1) (cE 2 4)) xV5)) (hF xV14)) (bR 12 (hF xV3) (hF (aE (aE (sE (dE 3) (cE 2 4)) (cE 3 5)) xV7)))) (bR 15 (bR 14 (hF xV6) (hF xV16)) (bR 16 (hF (sE (aE (cE 2 5) (cE 4 14)) xV16)) (bR 17 (hF (sE (aE xV0 (cE 2 7)) xV16)) (hF xV9)))))) (bR 27 (bR 22 (bR 20 (bR 19 (hF (aE (aE xV0 (cE 3 7)) xV12)) (hF (aE (sE (aE (kE 1) (cE 4 10)) xV15) xV17))) (bR 21 (hF (aE (aE (kE 1) (cE 4 12)) xV17)) (hF (sE (aE (dE 1) (cE 2 2)) xV5)))) (bR 24 (bR 23 (hF (aE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV16)) (hF (aE xV0 (cE 2 7)))) (bR 25 (hF (aE (aE (kE 1) (cE 2 4)) xV7)) (bR 26 (hF (sE (aE (sE (aE (aE (aE (sE (cE 15 0) (cE 20 2)) (cE 3 3)) (cE 6 4)) (cE 2 5)) xV6) (cE 50 7)) (cE 2 8))) (hF (aE (sE (aE (dE 0) (cE 2 3)) (cE 4 11)) (cE 2 18))))))) (bR 32 (bR 29 (bR 28 (hF (sE (aE (sE xV0 (cE 2 3)) (cE 4 11)) (cE 2 18))) (hF (aE (aE (sE (aE (sE (aE (aE (sE xV0 (cE 2 2)) xV3) (cE 2 4)) xV6) (cE 6 7)) (cE 2 8)) (cE 4 9)) (cE 2 13)))) (bR 30 (hF (aE (aE (sE (aE (sE (aE (aE (sE (sE (cE 7 0) (cE 4 1)) (cE 2 2)) (cE 2 3)) (cE 4 4)) (cE 3 5)) (cE 25 7)) (cE 3 8)) (cE 4 9)) (cE 2 13))) (bR 31 (hF (sE (aE (aE (kE 1) xV9) xV13) xV14)) (lR (oF (gF (dE 2)) (gF (aE (sE xV1 (cE 2 2)) xV5))))))) (bR 34 (bR 33 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV17)) (oF (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17)) (gF (sE (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 3 5)) (cE 2 7)) (cE 2 16)) xV17))))) (lR (oF (gF (sE (aE (aE xV3 (cE 3 7)) (cE 2 16)) xV17)) (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17))))) (bR 35 (lR (oF (gF (aE (dE 1) (cE 2 7))) (gF (aE (sE (aE (sE (dE 1) xV5) (cE 2 7)) (cE 2 14)) (cE 2 16))))) (bR 36 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 14)) (cE 3 16))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 14)) xV16)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 14)) xV16))))) (lR (oF (gF (dE 15)) (oF (pF (gF (dE 14)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (kE (-1)) xV14)) (gF (aE (sE (kE (-1)) (cE 2 4)) xV5)))))))))))) (bR 55 (bR 46 (bR 41 (bR 39 (bR 38 (lR (oF (gF (dE 8)) (oF (gF (aE (kE (-1)) xV3)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV16))))) (lR (oF (gF (dE 8)) (oF (gF (dE 16)) (gF (sE (aE (aE (kE (-1)) xV0) (cE 2 7)) xV16)))))) (bR 40 (lR (oF (gF (dE 8)) (oF (gF (dE 3)) (oF (gF (aE (kE (-2)) xV3)) (oF (gF (aE (kE 1) xV0)) (gF xV10)))))) (lR (oF (gF (sE (aE (sE xV3 xV7) xV15) xV16)) (gF (aE (sE (aE (sE (kE (-2)) xV3) xV7) xV15) xV16)))))) (bR 43 (bR 42 (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV9) xV10)) (gF (sE (sE (dE 2) xV12) xV14))))) (lR (oF (gF (dE 2)) (oF (gF (aE (sE (cE (-4) 2) (cE 4 9)) xV17)) (gF (sE (sE (aE (cE (-4) 2) (cE 2 4)) xV5) (cE 4 12))))))) (bR 44 (lR (oF (gF (aE (aE (sE (aE (cE 2 3) (cE 2 4)) (cE 2 5)) (cE 2 10)) (cE 2 14))) (gF (sE (sE (aE (aE (aE (sE (aE (aE (kE 2) (cE 2 3)) (cE 4 4)) (cE 2 5)) (cE 2 7)) (cE 4 10)) (cE 8 14)) (cE 2 15)) xV16)))) (bR 45 (lR (oF (gF (aE (aE (aE xV1 xV5) (cE 2 12)) (cE 2 14))) (gF (aE (aE (sE (cE (-2) 9) (cE 2 10)) (cE 2 12)) (cE 2 14))))) (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 14))))))))) (bR 50 (bR 48 (bR 47 (lR (oF (gF (dE 14)) (gF (dE 9)))) (lR (oF (gF (sE (kE (-2)) xV13)) (gF xV13)))) (bR 49 (lR (oF (gF (dE 2)) (gF (aE (kE (-1)) xV2)))) (lR (oF (gF (sE (aE (kE (-1)) xV9) xV14)) (oF (gF (aE (sE (kE (-1)) xV9) xV14)) (gF (sE (aE xV9 xV13) xV14))))))) (bR 52 (bR 51 (lR (oF (gF (sE (kE (-1)) xV4)) (gF xV4))) (lR (oF (gF (dE 5)) (gF (aE (kE (-1)) xV5))))) (bR 53 (lR (oF (gF (aE (dE 2) xV4)) (gF (sE (aE (kE (-1)) xV2) xV4)))) (bR 54 (lR (oF (gF (aE (dE 10) xV12)) (gF (sE (aE (kE (-4)) xV10) xV12)))) (lR (oF (gF (aE (dE 3) xV6)) (gF (sE (aE (kE (-2)) xV3) xV6))))))))) (bR 64 (bR 59 (bR 57 (bR 56 (lR (oF (gF (sE (kE (-2)) xV0)) (gF xV0))) (lR (oF (gF (dE 14)) (gF (aE (kE (-1)) xV14))))) (bR 58 (lR (oF (gF (dE 0)) (gF (aE (kE (-2)) xV0)))) (lR (oF (gF (dE 4)) (gF (aE (kE (-1)) xV4)))))) (bR 61 (bR 60 (lR (oF (gF (dE 7)) (gF (aE (kE (-1)) xV7)))) (lR (oF (gF (dE 16)) (gF (aE (kE (-1)) xV16))))) (bR 62 (lR (oF (gF (dE 8)) (gF (aE (kE (-1)) xV8)))) (bR 63 (lR (oF (gF (sE (aE (kE (-2)) xV0) (cE 2 7))) (gF (aE (dE 0) (cE 2 7))))) (lR (oF (gF (sE (dE 0) (cE 2 7))) (gF (aE (aE (kE (-2)) xV0) (cE 2 7))))))))) (bR 69 (bR 66 (bR 65 (lR (oF (gF (sE (sE (kE (-2)) xV0) (cE 2 12))) (gF (aE xV0 (cE 2 12))))) (lR (oF (gF (dE 13)) (gF (aE (kE (-2)) xV13))))) (bR 67 (lR (oF (gF (cE (-2) 4)) (gF (aE (kE (-2)) (cE 2 4))))) (bR 68 (lR (oF (gF (aE (aE (dE 3) (cE 2 5)) xV6)) (gF (sE (sE (aE (kE (-2)) xV3) (cE 2 5)) xV6)))) (lR (oF (gF (sE (aE (cE (-2) 2) xV3) xV6)) (gF (aE (sE (aE (kE (-2)) (cE 2 2)) xV3) xV6))))))) (bR 71 (bR 70 (lR (oF (gF (dE 18)) (gF (aE (kE (-1)) xV18)))) (lR (oF (gF (sE (kE (-1)) xV10)) (gF xV10)))) (bR 72 (lR (oF (gF (sE (aE (sE (aE (kE 2) xV3) xV7) xV15) xV16)) (gF (aE (sE (aE (sE (kE (-4)) xV3) xV7) xV15) xV16)))) (bR 73 (lR (oF (gF (sE (aE (kE (-2)) (cE 2 3)) xV13)) (gF (aE (cE (-2) 3) xV13)))) (lR (oF (gF (sE (sE (aE (kE (-4)) xV10) xV12) (cE 4 14))) (gF (aE (aE (dE 10) xV12) (cE 4 14)))))))))))) (jP 48 (jP 50 (kP 18 12 0xac1928060060e9c830080a9e8207a070601a020605816260181000) (kP 18 12 0x381928060060e8202a7a081e81c180680818160589806720081000)) (jP 41 (kP 12 2 0x860852) (jP 41 (jP 42 (kP 12 2 0x860854) (jP 42 (jP 33 (jP 50 (kP 20 15 0xd0064520607a0520183a1e82c0202a7a0221e8200601a38018a68125800a580080980601000) (jP 49 (kP 19 17 0x4064e80c43e15180291b8420c0786c0b880150c0266e040300685c0c7a0143902430020e00302000) (jP 49 (jP 34 (jP 31 (kP 12 2 0x86083e) (jP 60 (jP 36 (jP 52 (kP 17 15 0x201e130d01862083010150308840420c1e520b850553022180d1c018b0040800) (kP 13 6 0x20d104842220f9025008)) (jP 36 (kP 12 3 0x862848822) (jP 59 (jP 52 (kP 17 15 0x201e190d01060202a06124309040420c1e520b880551822180d1c01910040800) (kP 13 5 0x1076834211107c812)) (jP 61 (kP 18 17 0xe07a401d820640c18a00522e11080420e0f8303c2009a6022a4081901c180688812200201000) (jP 39 (kP 12 2 0x87a84e) (jP 39 (kP 14 8 0x21e2060814904e20b20224029008) (jP 39 (jP 45 (kP 21 18 0x1b60f14787619032148168370a84684e03024818120db0840603c08015148098e80440c01aa40071480203800c02000) (kP 19 18 0x903c7d076720c87a1692029120497a0908211048210183a1204c90088300d04018f401c240204c0301000)) (jP 39 (kP 19 17 0x10078a80ec081901831200525209c2e11040210383e060782009930110601a1102420020700301000) (kP 12 4 0x86085284e822))))))))) (kP 18 17 0x190780819030620815180522e11080420e0f8303c1809a6022a4080601a220486008380181000))) (kP 21 16 0x4b8323c81886a0a8780441a8210080f02b07010832e40115680810003404018400052000210c00c0f000)) (jP 57 (jP 59 (jP 52 (kP 17 15 0x321a030c41060202a10109905c402a8c1120080603418140c081c01910040800) (kP 15 9 0x407620e481a042a08424044408040c1812)) (jP 54 (kP 18 16 0x181d8d86c44193205218108303a060c8682c100a86026c808a6820500706008400182000) (jP 51 (kP 13 7 0x21b30cd06440d2061014808) (jP 36 (kP 12 3 0x876848808) (jP 36 (jP 45 (kP 19 18 0x1e43b140660c0c42416b70291584949084400a92413740229204030068140c060144801c92020e00302000) (kP 21 18 0x1310ec1f0660603106c16a240a44a849224210ec0a88904d1e022448100600684903042014360071120207000c04000)) (jP 45 (jP 38 (kP 19 18 0x1e83b280640c0c424168dc2a1c04c0c09092108801509026e804524080600d028180302490038480402000) (jP 38 (kP 21 18 0x28f0ec4686c19032018188a40b41b8546d8260181240c0906d84208015148098e80445281aa40071480203800c02000) (kP 19 18 0x1083b280640c0c424168dc2a4904c0c09092108801509026e804430068140c018124801c24020e00302000))) (kP 21 16 0x2a03b0f8190180c41b05a2242a108120890843b02a8f011224080300342481815c091b00387000c04000))))))) (kP 19 15 0x6c1c8203206062370a86e1088015740226e040300685c0c060143902470019500102000))))) (jP 47 (kP 19 17 0x7405e320a878148d8216603c10074140e02c1602026ce0402a078e80d3c0142202474020b00304000) (jP 68 (jP 50 (kP 19 15 0x9222100322d0600c0bc52150a4211002abc04548081840d148186f02452020e00302000) (kP 19 15 0x482215032080600c0bc52150a4211002abc04548080f00d020182901070018940102000)) (jP 50 (kP 20 15 0x6088b8064460607a0520183a1e82c0202a7a0221e82032018948125200a520080980601000) (kP 21 16 0x94441c41902a0bc3c8545a0290f21085a0583802ae801147c0802f0340f8180cc090f2020c400c07000))))) (jP 61 (kP 17 16 0x4c3d10180d0a920520c1d120b04055a024901112080c034401820090202810101000) (jP 51 (jP 54 (kP 21 16 0x61036408180110a9800520f01c0b00c8c0058a002a11012600088c004013812810054080210800c14000) (jP 34 (kP 20 13 0x2186c030660e0602785420044060389e0243f81a078184d80a4d8082c00604000) (jP 36 (kP 12 4 0x87a848808806) (jP 36 (kP 13 7 0x21b20cc84940d2061014808) (kP 20 17 0x1d86c1e8547005272048300441203c1c02c7a024820227c0204181a25818400124180a418085400606000))))) (kP 20 17 0x38066380546a0521203c1a82c3002ae00247c022160200481e2401a05018060122400a240085400606000))))) (jP 65 (jP 42 (kP 12 2 0x860854) (jP 42 (jP 33 (jP 50 (kP 20 16 0xd0064520607a0521e8420183a0202a1e8281e8201e81e0601a19818880125800a580080980601000) (jP 38 (kP 17 16 0x90320a180f0a9885258261e1083070802ac41278089e040781a080c6205020041000) (jP 38 (jP 36 (kP 18 17 0x120644618078549e148f04c641207842060e0802a9e091e0221e06810189e05190082c0181000) (jP 36 (jP 54 (kP 17 15 0x220860d86864143014150a084103a9811360807038081014050a020800c0800) (kP 20 17 0x2386c0c8549e0521904c360490c842060382002a9e024320224181a160189e0144180a418082c00604000)) (kP 18 17 0x160643618068549e148d04c0c12678481a1081838200aa782468088781a5402950082c0181000))) (kP 17 17 0xa864242a26149609848420c1e100a930493822100e0c0681030b01418050c020e00c0800)))) (jP 31 (kP 12 2 0x86083e) (jP 40 (jP 36 (jP 57 (kP 15 8 0x40e4818042a5848108480890106008) (jP 49 (kP 18 16 0xe0188d8541e140084836108203c020e0802aa2080601e1a06a2014240486808340181000) (jP 49 (kP 20 17 0xe0062d805236050428480d8420803c020382002a0d828a2024e80221a01a180183c0121a0083400604000) (jP 50 (kP 21 15 0xd0208b90e5ac0640d02a1a01409c0901a0420f41c0600a8610346e818a140904c010eb00403000) (jP 53 (jP 67 (kP 19 18 0x1843008724c0d4981903031120544c0a4481084c161002a9c04546080480d2c0142401070018500102000) (kP 12 6 0x88684881a818812808)) (jP 35 (kP 19 16 0x58104661c990311b854200a032118dc211002a90044e2080600d130121701070019940102000) (jP 43 (kP 19 18 0x380410206aec0c444158dc2a1204737084400a8101204022a004030078600d0201237010700187c0102000) (kP 19 18 0x260412206aa40c410158dc2a21050130906411cdc211002a44048a008980100c01a1602430020e00302000)))))))) (jP 36 (jP 49 (kP 18 17 0x3406232150705022124c842080f0083a180aa582016078601a80050080e020305808320181000) (jP 49 (kP 12 3 0x862848822) (kP 21 17 0x18062010301ba150800a04c049580241ba10880055d2022a40100c8078600340380e01c060ba020e000c08000))) (kP 20 18 0xd805236050e00480d8420803c020382002a0d828a2024080221a01a180183c0121a00e1a00c2880a3400604000))) (jP 53 (kP 20 16 0xce06a32060ce05253850048383382c1802a768201081e1681a8c0141801253808210060b00203000) (jP 64 (jP 35 (jP 36 (kP 18 17 0x1a08206200d05468149904812118d042400e1002a7409268207006880140c04a6008100102000) (jP 36 (kP 18 16 _h7) (kP 20 16 _h8))) (jP 34 (kP 19 18 0x983516854260a42611cbc221684209070020a930125a022a10405a068e80b180123a014ce021080303000) (jP 43 (jP 38 (jP 67 (kP 18 16 _h9) (kP 18 16 (_x2 _h9 282 0x9 22 0xb0002c000001))) (jP 38 (kP 12 4 0x85084c816808) (kP 18 18 0x4208106a221597052a41309047401106042200f8403c180a0202218078601a040486008380181000))) (jP 38 (jP 46 (kP 20 18 0x1006ada05c178562d0543704c37047280442d0420783810024b4022b58202581a28816070105c0084500205000) (kP 20 17 0x190820d06a3205c178562e84c35847938447183e0583a118380d024da0203b81a22016090102f00807000)) (jP 38 (kP 12 4 0x85084c816808) (kP 19 17 0x40820d0ac0815268260d0475c08808108f01f050380703c44068580b010121a01470020900302000)))))) (kP 22 17 0x160825622011f06002c152b105202c108188381200a82c01e13a0682f8168040503d01202c0204d006f4000809000)))))) (jP 33 (jP 38 (jP 49 (kP 17 16 0x18311a18100a9385268261a1086078083240151a0a330488020280f1a068b0281000) (jP 49 (kP 19 17 0x2082a60c43418298291004c1d084100e87414190249e04474080600d068182302424028480402000) (kP 19 16 0x1810460188d03025854700a4d0130d0210203240054680a33012200202803c680682c0804000))) (jP 38 (jP 49 (jP 37 (kP 18 17 0x1206228180f05426133804a18109203c380cb002a180a240240a07b201a68050400a100206000) (jP 37 (jP 36 (kP 19 17 0x6062ac0c07e15230293904cc409072108301e1002a3905148090600d0c818a402988020e00302000) (jP 36 (jP 58 (jP 54 (kP 19 12 0x820e9e21b050306804a4d0925a0e8f4191e02ae4015c80228c030f000) (kP 14 7 0x207421b184920688182028808)) (kP 18 17 0x190740c18b70521c130484a0e108303c200a83828a4090601af405030102a028a808380181000)) (kP 20 17 _ha))) (kP 19 17 0x6062370a948128dc210603c200546e0a0080f1c01c180342e060400a030121801430020e00302000))) (jP 49 (kP 19 17 0x57862470c15e148c0260c04203070200a8601427824af0441e0682c0c0d81256014ac020580301000) (jP 37 (kP 20 16 0x3c082780621e0605c8541e04ccc04a1e04226032a002a1e028fa0241e01e9e01a100161081014000) (jP 37 (jP 59 (kP 19 16 0xc105881d8603156060620a8e4130e4211002a3905148090600d0c8181802846040e00302000) (jP 36 (kP 12 3 0x876848808) (jP 36 (jP 54 (kP 18 17 0xc082881b1806250148304c8a128804906108a032800a8182838092c0148a02a2808900184000) (kP 19 17 0x60822b0d83018b70290e04c3f0921c108801507028a404886068640c7a0144301486020e00302000)) (kP 20 17 (_x0 _ha 201 0x702d001490197e80f74802664050d43f))))) (kP 19 17 0x6082180c46e15290251b842200546e0a0080f1c01c180342e060400a030121801430020e00302000))))) (kP 17 15 0x28153509890420c1d080a920504024440e1806880300812300518021300c1000))) (jP 40 (jP 31 (kP 12 2 0x86083e) (jP 58 (jP 36 (jP 51 (kP 20 12 0x4a8660a060a204816838278327802a9801a1501816812a2008560060f000) (jP 34 (kP 22 13 0x390742c81809a054734120b804408a0e0138329a0090c001a16c059cd00835801817000) (jP 49 (kP 19 16 _hb) (jP 49 (kP 19 16 0x80e9a018a7829190505009032110181c0382a9e049a0088780d0c0183c0243c020b00302000) (kP 19 16 (_x0 _hb 153 0x70e40e0087a0d814020c0181c018401e82001)))))) (jP 36 (jP 63 (jP 72 (jP 54 (jP 37 (kP 17 12 0x3048021f8a0e8c86c8825141258078583280151406980282000) (jP 37 (kP 18 14 0x3c1d2786c2814a404a2e124783a260c8a02a28090a0149003a400c720185000) (kP 12 3 0x87e84a81c))) (kP 14 7 0x207421b18492068818203880c)) (kP 19 13 0x689007105001f9683a55060160921c0c84015060221a0355402aa80401000)) (kP 20 17 0x2787ea0074340520685058049820480d042018380802a0d0282d81e0781a0100e0100c068080b00601000)) (kP 18 17 0x3605236143804836108203c020e0802a360a02022a2080681a18060f0121a038680c340181000))) (jP 35 (kP 20 17 (_x2 _h8 253 0x1c03a6a003680013100c0f 41 0x450011f00e1ac0322c01)) (jP 43 (jP 34 (kP 17 18 0x130e84056c4291011c308830420c1e0a0a86050c8240c11200806034a01420080c020e00c0800) (jP 49 (jP 38 (kP 17 16 0x43a0618880ac085494291c130808e38440c1e020aa9048301e180d0205080040800) (jP 38 (kP 17 18 0x190e81862202b6e148609840471821060f0805430287c12140806034e8142c080c020e00c0800) (kP 18 18 0x41d030623815810545014a904c3811cf84418108783e0c0f06028180686018040506008380181000))) (jP 49 (kP 19 18 0x103a74062dc0a470140dc210603c200546e0a3d011520201803430060f0090c00e1801802028e00302000) (jP 38 (kP 17 16 0x841021d050c44056042a4a148e09840471c22020aa90480822180f0c06880040800) (jP 38 (kP 17 18 0x190e81862202b6e148609840471821100a86050f8240c11140806034d0142c080c020e00c0800) (kP 18 18 0x8208107414188e056041514052a4130e0473e11060421e0f8602804088601a180606008380181000)))))) (kP 20 18 0x3807408056d00521a050100470c842060382002a0c8289e0241e01a700140c0101b80e1b80c028082c00604000))))) (jP 44 (jP 70 (jP 69 (jP 38 (jP 43 (jP 35 (kP 19 17 0x3008c1e0ada0148d0281604c2508c3c108181c0482c200543c0a16012230201e03404049480402000) (jP 49 (kP 20 18 0xc0621f056b4052050503404c1f0470b8420c03c020322002a0b828860241401e1a01a01012108082a80204000) (jP 49 (jP 46 (kP 12 3 0x86285c822) (jP 58 (kP 20 18 0x1788226874268620885c200580e056f68522404c0e047090421703a09028928241601e2d01a1e8120900807800) (jP 34 (kP 18 16 0x6823028744a160d056ea14a805054131e844120f158241208a802024069a016a00201800) (jP 67 (kP 19 16 0x610c10188042c11056980a46413088238c84408078040ea5812080221003c24068800102000) (kP 18 15 0x8886041d2905202140e04c1c110303c040aa90240c088e81e3a0689012020201000))))) (kP 20 18 0xc082180621f056b4052050503404c470470b842020321402c2002a0b828860241a01a01012108082a80204000)))) (jP 35 (kP 20 18 0x7008c10856dc052180503804c19046170420c03c0b82c2002a17028800240c022240201801a050125000804000) (kP 24 19 0xf808c0d908a0e005698805207605040684c14404706b8420d683a06c8340a403211e02a06b8287da0243fe01a00a8101b200c2a180808f000))) (jP 38 (kP 12 4 0x85084c816808) (jP 35 (kP 18 16 (_x2 _h7 218 0xa80048008c019c601 74 0x3900a800e8d00c2801)) (jP 43 (kP 21 18 0x411831856a502900a141ec09830847294210480f060054528280901109807848034078122a8041500185e00406000) (kP 18 18 0x18230208a0c15a80527e130304728108183a040d0202a280a0281e180680812100310008260181000))))) (jP 34 (kP 19 17 0x5608c4211430160f02a1805258088180e0841b1582cf004856080f00d100160402508039600304000) (jP 38 (jP 56 (jP 35 (kP 21 18 0xe41181308a14038270160980a808052380260c8119b80881803c04c1b0720b0300453e8201800d0680584c01c08000) (jP 43 (kP 14 7 0x20702158850211c8102020802) (kP 19 16 0x54119881c0802b240521d0a02c13058238804403070900901c100781a30020ba020400101000))) (jP 46 (kP 12 2 0x87085c) (jP 66 (kP 19 17 0xd08a131089c20888384e05c210b08414844220603a210701a0d888101c81a0102c68038b80202000) (jP 73 (jP 35 (kP 20 17 0x130921308cd0070058589c0523804c19046258440c03ca40240c0221801a20016260121300a1300804000) (jP 43 (kP 19 20 0x641246022a082b4e052380996811c80220e8420c078300d87414460240c04430068300a2e0106001c3a023f40102000) (kP 20 17 0x1b8924c88c290822c05c06058218568d0522904c2a847260442603c078389c8241f81a248104300804000))) (kP 19 18 0x110490108a2610880208d02e4e0523809840111301e0083611058b00912c100301e1803408038a00102000))))) (jP 38 (kP 12 4 0x85084c816808) (jP 71 (kP 20 19 (_x0 _h8 54 0x80238082301c22b380182000b8a010d8008a2000000008e07030012e803020010d003088000960113)) (jP 58 (kP 18 17 0x88e781d240529e1308044241081838240a0d01e1e06870165c048500e1403098082c0181000) (jP 62 (jP 35 (kP 19 17 0x1608c0d0f85a15090297004c2108c60110d821048380b0586c0a0b40d08816030246c021080303000) (jP 43 (kP 18 18 0x223880569814a884c2011c804426108203c020e0982808088601e1a06810122802108060e0101000) (kP 22 17 0x2608c1501d0468567e014a6784c1e811c980441f81081c8380240c87e02825e0684d8160e80410b0082fc01813000))) (kP 14 7 0x88e21f084c205a00e8030808)))))))) (jP 35 (jP 37 (kP 20 16 0x1e05458052100502c04a160460c842060382002a0c8289e0241e01a2a016020121c8080080204000) (jP 37 (kP 20 16 (_x0 _h8 93 0x67003240013400c1e0060d4020543d1300916401494064001f1a00611)) (kP 18 16 (_x2 _h7 217 0x150009001180338c01 74 0x3900a800e8d00c2801)))) (jP 53 (kP 12 5 0x88c86a860852814) (jP 43 (kP 23 17 0x1b488c1570d439815afc02921604710b0840ea0e00c81913802a10b0512360909ec0d0fc81600e024216020bd803027000) (jP 34 (kP 20 16 (_x2 _h8 164 0xc3038128086601c0e014050120f87f0286e0a81 52 0x7000220006a00003)) (jP 37 (kP 19 16 0x13118121a83c2b480522c0945811c802203038990480a080780d14016020243c0205c0102000) (jP 37 (kP 17 17 0x1008c0c2b1215240a4e84a5823a011060841838181460091f040781a040918021600c1000) (kP 18 17 0x1008c0615848544814a784a2c11c8044241081838240a0781a3a058081230020b006180081000)))))))) (kP 18 16 0x2c20870606016300525814070380e0c0c02c200a9a02288080d01a04060180a5e0201000)))))) (jP 42 (kP 12 2 0x860854) (jP 42 (jP 58 (jP 36 (kP 16 13 0x208250748848083a2832602a4022881a08184012880878061000) (jP 36 (jP 32 (kP 19 17 (_x0 _hb 60 0x608222064a00c00c0e9401818010081b9600d4a01edc008120f9e401000001903)) (jP 32 (kP 21 16 0x30416181d0370a8d6049dc02406e100a405c1002a3d0111b80781803410016004050700203800c02000) (kP 19 17 (_x0 _hb 60 0x608212065200c0cc0e9401828010081ba600d2a01e9c008720f82401000001903)))) (jP 32 (kP 20 16 (_x0 _ha 141 0x303128071490197e80f0a000000010b00b06401274062f003)) (jP 32 (jP 38 (kP 19 17 0x18082700e8a014af026028400c074700ca4015028283c048c0088500f6401a5c0240e02830040c000) (jP 38 (kP 14 8 0x818205281320482100828602a008) (kP 18 16 0x581d280527a130204828100183a080a8a02826078601a14059181204028b008260181000))) (kP 18 17 0x3082dc1486049dc12070403a0c0802a1c0a1b02418088e020180686018520294808380181000))))) (jP 32 (kP 17 17 0x1882643a1015170a4404020152e09260449020480e0c0697028181018050c020e00c0800) (jP 32 (jP 35 (kP 20 17 0x120822607436854700521c046368403002a70024fe022860202401a30016260121d80a540085400606000) (jP 38 (jP 43 (kP 18 18 0x820810742015b70523813080470e100103c200a83828a4090502218078601a0404838082e0081000) (kP 17 18 0x41041074102b60149409840470c20020e03064802a0c14480908044801a180b1602090041000)) (jP 38 (kP 19 15 0x18209903a1b854380986e10080157a022a404030068800b060100101470020e00302000) (jP 43 (kP 19 18 0x20410f856dc0a5481307c239b84004078400a8dc140a0221903c30068040b038123701070018780102000) (kP 18 18 0x82083856c814a584c1c11cc840020e8602a320a0402208078601a1c05818124e020c8061a0081000))))) (kP 17 17 0x1882743a0e151b0a4384020153609220447020180d0c061b028301018050c020e00c0800)))) (jP 55 (jP 37 (kP 17 14 0xc104306e142a48128a065002a50123008a203410160c0918028c0102000) (jP 37 (kP 20 14 0x60822c06e100601f8541c84a1002a7e0240c0220c01a0c8189080a908081c00602000) (kP 13 5 0x86e4252072015008))) (jP 32 (kP 20 14 0x120826206ea00607a854558403002a5582894024240222401a258181c0105400606000) (jP 32 (jP 35 (kP 22 17 0x4e0821e41b8c0854a00148a00461e0100010323400a878028e880909c022274068cd0160ce048780085a80181a000) (jP 44 (jP 34 (kP 22 13 0x5a0822ec1b80806027e150f004406c0ca7e0242d0088cf01a27c0582c8125b80181e000) (jP 38 (jP 43 (kP 19 15 0x10208042c0e056980a46413070238c844020752c09040110b01e180340c048680102000) (kP 18 17 0xa0821e158a052bc130f047a01102838240c8a0245008b9820a6068a8160c048f008280085000)) (jP 38 (kP 22 17 0x120823d81ba3c0603261538604c0c0110c98403260a02402209006825818156058600141ac040c980815001806000) (jP 43 (kP 18 17 0x208218160d8569814a884c3611ce0441a10008381a0a040221a0686018060486808340181000) (kP 18 18 0x820850581215a6052a21309047341107040020e010301c0a040221a0681018220590008340181000))))) (kP 22 16 0x1982087206e3ac16070854eb0148eb0470600c8eb02c4400ab98024a88088e401a08c060ad8126b001822000))) (kP 21 15 0x138208ca0dc7f8543ac200b80c9a00547582814012270089d6040ca01a5280c07404a2000c1a000)))))))))) (_6 (_4 hc a1 d9 n) (_4 f J b8 (_2 a4 a8)) (_4 y V Q G) (_4 c b9 U (_2 E u)) (_4 z c0 F p) (_4 b0 d4 e0 (_2 a3 e1)) (_4 d3 L a5 (_2 N a7)) (_4 a0 q D (_2 x w)) (_4 S h c3 P) (_4 j r B (_2 b2 b4)) (_4 b5 c8 K A) (_4 O b3 b6 (_2 a9 a2)) (_4 c1 c7 c2 M) (_4 a6 c5 c6 (_2 d5 c9)) (_4 d6 I d7 (_2 b7 d0)) (_4 c4 b1 d1 (_2 d8 d2))) (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs

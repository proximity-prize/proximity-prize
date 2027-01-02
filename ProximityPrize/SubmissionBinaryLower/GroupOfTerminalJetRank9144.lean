import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
set_option linter.all false
private def _sL(a k:Nat):Nat:=Nat.shiftLeft a k
private def X3(a k:Nat):Nat:=Nat.shiftRight a k
private def G9(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def T4(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def XJ:=0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100
private def _h1:=0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000
private def TP:=0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f00000000
private def _h3:=0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff0000000000000000
private def T3:=0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000
private def E6:=0xffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def _h6:=0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
private def _h7:=0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
private def _h8:=0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
private def _h9:=0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
section UnitGroupOfLocatorSpectrum6422
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower
namespace Ts
open Polynomial BinaryField BF64
private abbrev E7:Nat:=0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private abbrev P6:Nat:=XJ
private abbrev P7:Nat:=(X3 XJ 8)
private abbrev P8:Nat:=_h1
private abbrev P9:Nat:=TP
private abbrev Z0:Nat:=(X3 _h1 16)
private abbrev Z1:Nat:=_h3
private abbrev Z2:Nat:=(X3 TP 32)
private abbrev Z3:Nat:=T3
private abbrev Z4:Nat:=(X3 _h3 64)
private abbrev C9:Nat:=(G9 (G9 (G9 (T4 T3 112 768 0xffff) 528 0xffff) 256 0xffff) 16 0xffff)
private abbrev M0:Nat:=(X3 T3 128)
private abbrev M1:Nat:=E6
private abbrev M2:Nat:=(kS E6 544 0xffffffff 0 0xffffffff)
private abbrev M3:Nat:=_h6
private abbrev M4:Nat:=(X3 _h6 1)
private abbrev M5:Nat:=_h7
private abbrev M6:Nat:=(_sL _h7 2)
private abbrev M7:Nat:=_h8
private abbrev M8:Nat:=(X3 _h8 4)
private abbrev M9:Nat:=(G9 (G9 (G9 (T4 E6 176 336 0xffffffffffffff) 264 0xff) 136 0xff) 8 0xff)
private abbrev N0:Nat:=(G9 (G9 (G9 (T4 E6 184 328 0xffffffffffffff) 256 0xff) 128 0xff) 0 0xff)
private abbrev N1:Nat:=_h9
private abbrev N2:Nat:=(X3 _h9 16)
def bdi(x:Nat):Nat :=
 let x:=(x &&& 0xFFFFFFFF) ||| ((x >>> 32) <<< 256)
 let x:=(x &&& N2) ||| ((x &&& N1) <<< 112)
 let x:=(x &&& N0) ||| ((x &&& M9) <<< 56)
 let x:=(x &&& M8) ||| ((x &&& M7) <<< 28)
 let x:=(x &&& M5) ||| ((x &&& M6) <<< 14)
 (x &&& M4) ||| ((x &&& M3) <<< 7)
def cbU(x:Nat):Nat :=
 let x:=x &&& E7
 let x:=(x &&& P7) ||| ((x &&& P6) >>> 7)
 let x:=(x &&& Z0) ||| ((x &&& P8) >>> 14)
 let x:=(x &&& Z2) ||| ((x &&& P9) >>> 28)
 let x:=(x &&& Z4) ||| ((x &&& Z1) >>> 56)
 let x:=(x &&& M0) ||| ((x &&& Z3) >>> 112)
 let x:=(x &&& M2) ||| ((x &&& C9) >>> 224)
 (x &&& 0xffffffffffffffff) ||| ((x &&& M1) >>> 448)
def bHa(p:Nat):Nat :=
 let h:=p >>> 64
 let l:=p &&& 0xFFFFFFFFFFFFFFFF
 l ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)
def fQu(a b:Nat):Nat :=
 let p:=cbU (bdi a*bdi b)
 bHa (bHa p)
def apU(a b:BF64):BF64 :=
 BF64.ofBitVec (BitVec.ofNat 64 (fQu a.toBitVec.toNat b.toBitVec.toNat))
private def y7(m:Nat)(p:Nat->Bool):Nat->Bool
 | 0=>true
 | n+1=>(m.testBit n == p n) && y7 m p n
private theorem y4(m:Nat)(p:Nat->Bool) :
  ∀ n,y7 m p n=true -> ∀ i < n,m.testBit i=p i
 | 0,_,_,hi=>absurd hi (Nat.not_lt_zero _)
 | n+1,h,i,hi=>by
  simp only[y7,Bool.and_eq_true,beq_iff_eq] at h
  by_cases a:i=n
  ·exact a ▸ h.1
  ·exact y4 m p n h.2 i (by omega)
private theorem aLg(m N:Nat)(p:Nat->Bool)
    (b:m < 2^N)(c:y7 m p N=true)
    (a : ∀ i,N<=i->p i=false)(i:Nat) :
    m.testBit i=p i:=by
  by_cases d:i < N
  ·exact y4 m p N c i d
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b (Nat.pow_le_pow_right (by omega) (by omega))),
        a i (by omega)]
private theorem y6(n k:Nat)(h : ∀ j,k<=j->n.testBit j=false) :
  n < 2^k:=by
 have b:n/2^k=0:=by
  apply Nat.eq_of_testBit_eq;intro j
  have a:n/2^k=n >>> k:=(Nat.shiftRight_eq_div_pow n k).symm
  rw [a,Nat.testBit_shiftRight,Nat.zero_testBit]
  exact h (k+j) (by omega)
 exact(Nat.div_eq_zero_iff_lt (by positivity)).mp b
private theorem Q2(i:Nat):(N2).testBit i=(decide (i < 512) && decide (i % 256 < 16)) :=
 aLg N2 512 (fun j=>decide (j < 512) && decide (j % 256 < 16)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem Q1(i:Nat):(N1).testBit i=(decide (i < 512) && decide (16<=i % 256/\i % 256 < 32)) :=
 aLg N1 512 (fun j=>decide (j < 512) && decide (16<=j % 256/\j % 256 < 32)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem F0(i:Nat):(N0).testBit i=(decide (i < 512) && decide (i % 128 < 8)) :=
 aLg N0 512 (fun j=>decide (j < 512) && decide (j % 128 < 8)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N9(i:Nat):(M9).testBit i=(decide (i < 512) && decide (8<=i % 128/\i % 128 < 16)) :=
 aLg M9 512 (fun j=>decide (j < 512) && decide (8<=j % 128/\j % 128 < 16)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N8(i:Nat):(M8).testBit i=(decide (i < 512) && decide (i % 64 < 4)) :=
 aLg M8 512 (fun j=>decide (j < 512) && decide (j % 64 < 4)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N7(i:Nat):(M7).testBit i=(decide (i < 512) && decide (4<=i % 64/\i % 64 < 8)) :=
 aLg M7 512 (fun j=>decide (j < 512) && decide (4<=j % 64/\j % 64 < 8)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N6(i:Nat):(M5).testBit i=(decide (i < 512) && decide (i % 32 < 2)) :=
 aLg M5 512 (fun j=>decide (j < 512) && decide (j % 32 < 2)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N5(i:Nat):(M6).testBit i=(decide (i < 512) && decide (2<=i % 32/\i % 32 < 4)) :=
 aLg M6 512 (fun j=>decide (j < 512) && decide (2<=j % 32/\j % 32 < 4)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N4(i:Nat):(M4).testBit i=(decide (i < 512) && decide (i % 16 < 1)) :=
 aLg M4 512 (fun j=>decide (j < 512) && decide (j % 16 < 1)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem N3(i:Nat):(M3).testBit i=(decide (i < 512) && decide (1<=i % 16/\i % 16 < 2)) :=
 aLg M3 512 (fun j=>decide (j < 512) && decide (1<=j % 16/\j % 16 < 2)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 512 by omega]) i
private theorem I3(i:Nat):(0xFFFFFFFF:Nat).testBit i=decide (i < 32) :=
 aLg 0xFFFFFFFF 32 (fun j=>decide (j < 32)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 32 by omega]) i
private theorem I4(i:Nat):(E7).testBit i=(decide (i < 1024) && decide (i % 8 < 1)) :=
 aLg E7 1024 (fun j=>decide (j < 1024) && decide (j % 8 < 1)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F2(i:Nat):(P7).testBit i=(decide (i < 1024) && decide (i % 16 < 1)) :=
 aLg P7 1024 (fun j=>decide (j < 1024) && decide (j % 16 < 1)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F1(i:Nat):(P6).testBit i=(decide (i < 1024) && decide (8<=i % 16/\i % 16 < 9)) :=
 aLg P6 1024 (fun j=>decide (j < 1024) && decide (8<=j % 16/\j % 16 < 9)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F4(i:Nat):(Z0).testBit i=(decide (i < 1024) && decide (i % 32 < 2)) :=
 aLg Z0 1024 (fun j=>decide (j < 1024) && decide (j % 32 < 2)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F3(i:Nat):(P8).testBit i=(decide (i < 1024) && decide (16<=i % 32/\i % 32 < 18)) :=
 aLg P8 1024 (fun j=>decide (j < 1024) && decide (16<=j % 32/\j % 32 < 18)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F6(i:Nat):(Z2).testBit i=(decide (i < 1024) && decide (i % 64 < 4)) :=
 aLg Z2 1024 (fun j=>decide (j < 1024) && decide (j % 64 < 4)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F5(i:Nat):(P9).testBit i=(decide (i < 1024) && decide (32<=i % 64/\i % 64 < 36)) :=
 aLg P9 1024 (fun j=>decide (j < 1024) && decide (32<=j % 64/\j % 64 < 36)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F8(i:Nat):(Z4).testBit i=(decide (i < 1024) && decide (i % 128 < 8)) :=
 aLg Z4 1024 (fun j=>decide (j < 1024) && decide (j % 128 < 8)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem F7(i:Nat):(Z1).testBit i=(decide (i < 1024) && decide (64<=i % 128/\i % 128 < 72)) :=
 aLg Z1 1024 (fun j=>decide (j < 1024) && decide (64<=j % 128/\j % 128 < 72)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q4(i:Nat):(M0).testBit i=(decide (i < 1024) && decide (i % 256 < 16)) :=
 aLg M0 1024 (fun j=>decide (j < 1024) && decide (j % 256 < 16)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q3(i:Nat):(Z3).testBit i=(decide (i < 1024) && decide (128<=i % 256/\i % 256 < 144)) :=
 aLg Z3 1024 (fun j=>decide (j < 1024) && decide (128<=j % 256/\j % 256 < 144)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q6(i:Nat):(M2).testBit i=(decide (i < 1024) && decide (i % 512 < 32)) :=
 aLg M2 1024 (fun j=>decide (j < 1024) && decide (j % 512 < 32)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q5(i:Nat):(C9).testBit i=(decide (i < 1024) && decide (256<=i % 512/\i % 512 < 288)) :=
 aLg C9 1024 (fun j=>decide (j < 1024) && decide (256<=j % 512/\j % 512 < 288)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q8(i:Nat):(0xffffffffffffffff).testBit i=(decide (i < 1024) && decide (i % 1024 < 64)) :=
 aLg 0xffffffffffffffff 1024 (fun j=>decide (j < 1024) && decide (j % 1024 < 64)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem Q7(i:Nat):(M1).testBit i=(decide (i < 1024) && decide (512<=i % 1024/\i % 1024 < 576)) :=
 aLg M1 1024 (fun j=>decide (j < 1024) && decide (512<=j % 1024/\j % 1024 < 576)) (by decide+kernel) (by decide+kernel) (by intro j a;simp [show ¬ j < 1024 by omega]) i
private theorem sp0(x i:Nat)(g:x < 2^64) :
    (((x &&& 0xFFFFFFFF) ||| ((x >>> 32) <<< 256))).testBit i =
      (decide (i < 512/\i % 256 < 32) && x.testBit (i % 256+32*(i/256))):=by
  simp only[Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,I3]
  by_cases b:i < 32
  · have c : ¬ 256<=i:=by omega
    have d:i < 512/\i % 256 < 32:=by omega
    have a:i=i % 256+32*(i/256):=by omega
    simp [b,c,d, <- a]
  · by_cases c:256<=i/\i < 288
    · have d:i < 512/\i % 256 < 32:=by omega
      have a:32+(i-256)=i % 256+32*(i/256):=by omega
      simp [b,c.1,d,a]
    · have e : ¬ (i < 512/\i % 256 < 32):=by omega
      simp [b,e]
      intro f
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le g (Nat.pow_le_pow_right (by omega) (by omega)))
private theorem j9(i W:Nat)(b:0 < W) :
  i/(8*W)=2*(i/(16*W))+(i % (16*W))/(8*W):=by
 have a:i=(8*W)*(2*(i/(16*W)))+i % (16*W):=by
  have:=Nat.div_add_mod i (16*W);linarith
 conv_lhs=>rw [a]
 rw [Nat.mul_add_div (by omega:0 < 8*W)]
private theorem z0(i W:Nat)(j:0 < W)(e:7*W<=i)(f:i % (16*W) < 7*W) :
  (i-7*W) % (16*W)=i % (16*W)+9*W:=by
 have d:=Nat.div_add_mod i (16*W)
 have c:16*W<=i:=by
  by_contra a;push Not at a
  rw [Nat.mod_eq_of_lt a] at f;omega
 have b:1<=i/(16*W):=Nat.div_pos c (by omega)
 have g:i-7*W=16*W*(i/(16*W)-1)+(i % (16*W)+9*W):=by
  have h:16*W*(i/(16*W)-1)+16*W=16*W*(i/(16*W)):=by
   rw [<- Nat.mul_add_one,Nat.sub_add_cancel b]
  omega
 rw [g,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
private theorem y9(i W:Nat)(e:0 < W)(d:7*W<=i % (16*W)) :
  (i-7*W) % (16*W)=i % (16*W)-7*W:=by
 have a:=Nat.div_add_mod i (16*W)
 have c:=Nat.mod_lt i (show 0 < 16*W by omega)
 have b:i-7*W=16*W*(i/(16*W))+(i % (16*W)-7*W):=by omega
 rw [b,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
private theorem j7(i W:Nat)(f:0 < W)(e:7*W<=i % (16*W)) :
  (i-7*W)/(16*W)=i/(16*W):=by
 have a:=Nat.div_add_mod i (16*W)
 have d:=Nat.mod_lt i (show 0 < 16*W by omega)
 have c:i-7*W=16*W*(i/(16*W))+(i % (16*W)-7*W):=by omega
 conv_lhs=>rw [c]
 have b:(i % (16*W)-7*W)/(16*W)=0:=Nat.div_eq_of_lt (by omega)
 rw [Nat.mul_add_div (by omega:0 < 16*W),b,Nat.add_zero]
private theorem z2(f:Nat->Bool)(x m l:Nat)(P W v:Nat)
    (H:P=16*W)(t:v=7*W)(D:512 % P=0)(g:0 < W)
    (k : ∀ i,m.testBit i=(decide (i < 512) && decide (i % P < W)))
    (j : ∀ i,l.testBit i=(decide (i < 512) && decide (W<=i % P/\i % P < 2*W)))
    (J : ∀ i,x.testBit i=(decide (i < 512/\i % P < 2*W) && f (i % P+2*W*(i/P)))) :
    ∀ i,((x &&& m) ||| ((x &&& l) <<< v)).testBit i =
      (decide (i < 512/\i % (8*W) < W) && f (i % (8*W)+W*(i/(8*W)))):=by
  subst H;subst t
  intro i
  simp only[Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,k,j,J]
  by_cases c:i < 512
  · have y:=j9 i W g
    have q:i % (8*W)=(i % (16*W)) % (8*W):=by
      rw [show 16*W=8*W*2 by ring,Nat.mod_mul_right_mod]
    by_cases n:i % (16*W) < W
    · have E:i % (16*W) < 2*W:=by omega
      have o:i % (8*W)=i % (16*W):=by rw [q,Nat.mod_eq_of_lt (by omega)]
      have s:(i % (16*W))/(8*W)=0:=Nat.div_eq_of_lt (by omega)
      have p:i % (16*W)+2*W*(i/(16*W))=i % (8*W)+W*(i/(8*W)):=by
        rw [o,y,s];ring
      have B:(decide (7*W<=i) && ((decide (i-7*W < 512/\(i-7*W) % (16*W) < 2*W) &&
          f ((i-7*W) % (16*W)+2*W*((i-7*W)/(16*W)))) &&
          (decide (i-7*W < 512) && decide (W<=(i-7*W) % (16*W)/\(i-7*W) % (16*W) < 2*W))))=false:=by
        by_cases a:7*W<=i
        · have u:=z0 i W g a (by omega)
          simp [a,u,show ¬ (i % (16*W)+9*W < 2*W) by omega]
        ·simp [a]
      rw [B,Bool.or_false]
      simp [c,n,E,o,p]
    · by_cases S:8*W<=i % (16*W)/\i % (16*W) < 9*W
      · have o:i % (8*W)=i % (16*W)-8*W:=by
          rw [q]
          have:i % (16*W)=8*W*1+(i % (16*W)-8*W):=by omega
          conv_lhs=>rw [this]
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have s:(i % (16*W))/(8*W)=1:=by
          have:i % (16*W)=8*W*1+(i % (16*W)-8*W):=by omega
          conv_lhs=>rw [this]
          rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
        have a:7*W<=i:=by have:=Nat.div_add_mod i (16*W);omega
        have e:i-7*W < 512:=by omega
        have u:=y9 i W g (by omega)
        have I:=j7 i W g (by omega)
        have p:(i % (16*W)-7*W)+2*W*(i/(16*W))=i % (8*W)+W*(i/(8*W)):=by
          rw [o,y,s]
          have Q:2*W*(i/(16*W))=W*(2*(i/(16*W))):=by ring
          have L:W*(2*(i/(16*W))+1)=W*(2*(i/(16*W)))+W:=by ring
          omega
        simp [c,n,a,e,u,I,p,show W<=i % (16*W)-7*W/\i % (16*W)-7*W < 2*W by omega,
              show i % (8*W) < W by omega]
      · have w : ¬ (i % (8*W) < W):=by
          rw [q]
          have O:=Nat.mod_lt i (show 0 < 16*W by omega)
          by_cases A:i % (16*W) < 8*W
          ·rw [Nat.mod_eq_of_lt A];omega
          · have:i % (16*W)=8*W*1+(i % (16*W)-8*W):=by omega
            rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)];omega
        have r : ∀ a:7*W<=i, ¬ (W<=(i-7*W) % (16*W)/\(i-7*W) % (16*W) < 2*W):=by
          intro a ⟨d,b⟩
          by_cases G:7*W<=i % (16*W)
          ·rw [y9 i W g G] at d b;omega
          ·rw [z0 i W g a (by omega)] at d b;omega
        by_cases a:7*W<=i
        ·simp [c,n,w,a,r a]
        ·simp [c,n,w,a]
  · have r : ∀ a:7*W<=i,i-7*W < 512 -> ¬ (W<=(i-7*W) % (16*W)/\(i-7*W) % (16*W) < 2*W):=by
      intro a e ⟨d,b⟩
      have M:512=16*W*(512/(16*W)):=by have:=Nat.div_add_mod 512 (16*W);omega
      have z:16*W<=512:=by
        by_contra h;push Not at h
        rw [Nat.mod_eq_of_lt h] at D;omega
      have C:1<=512/(16*W):=Nat.div_pos z (by omega)
      have N:i-7*W=16*W*(512/(16*W)-1)+(9*W+(i-512)):=by
        have R:16*W*(512/(16*W)-1)+16*W=16*W*(512/(16*W)):=by
          rw [<- Nat.mul_add_one,Nat.sub_add_cancel C]
        omega
      rw [N,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at b
      omega
    by_cases a:7*W<=i
    · by_cases e:i-7*W < 512
      ·simp [c,a,e,r a e]
      ·simp [c,a,e]
    ·simp [c,a]
theorem icJ(x:Nat)(m:x < 2^64)(i:Nat) :
    (bdi x).testBit i=(decide (i < 512/\i % 8=0) && x.testBit (i/8)):=by
  unfold bdi
  have d:=fun j=>sp0 x j m
  have e:=z2 (fun k=>x.testBit k) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) Q2 Q1 d
  have f:=z2 (fun k=>x.testBit k) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) F0 N9 e
  have g:=z2 (fun k=>x.testBit k) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) N8 N7 f
  have h:=z2 (fun k=>x.testBit k) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) N6 N5 g
  have l:=z2 (fun k=>x.testBit k) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) N4 N3 h i
  rw [l]
  by_cases b:i < 512/\i % 8=0
  · have a:i < 512/\i % 8 < 1:=⟨b.1,by omega⟩
    have c:i % 8+1*(i/8)=i/8:=by omega
    simp [b,a,c]
  · have a : ¬ (i < 512/\i % 8 < 1):=by omega
    simp [b,a]
private theorem y0(f:Nat->Bool)(x g e:Nat)(P W n:Nat)
    (A:P=16*W)(l:n=7*W)(J:1024 % P=0)(D:0 < W)
    (d : ∀ i,g.testBit i=(decide (i < 1024) && decide (i % P < W)))
    (c : ∀ i,e.testBit i=(decide (i < 1024) && decide (8*W<=i % P/\i % P < 9*W)))
    (E : ∀ i,x.testBit i=(decide (i < 1024/\i % (8*W) < W) && f (i % (8*W)+W*(i/(8*W))))) :
    ∀ i,((x &&& g) ||| ((x &&& e) >>> n)).testBit i =
      (decide (i < 1024/\i % P < 2*W) && f (i % P+2*W*(i/P))):=by
  subst A;subst l
  intro i
  simp only[Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,d,c,E]
  by_cases h:i < 1024
  · have C:=j9 i W D
    have u:i % (8*W)=(i % (16*W)) % (8*W):=by
      rw [show 16*W=8*W*2 by ring,Nat.mod_mul_right_mod]
    by_cases k:i % (16*W) < W
    · have z:i % (8*W)=i % (16*W):=by rw [u,Nat.mod_eq_of_lt (by omega)]
      have y:(i % (16*W))/(8*W)=0:=Nat.div_eq_of_lt (by omega)
      have j:(7*W+i) % (16*W)=i % (16*W)+7*W:=by
        have a:=Nat.div_add_mod i (16*W)
        have b:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
        rw [b,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
      simp [h,k,z,C,y,j,show i % (16*W) < 2*W by omega,
            show ¬ (8*W<=i % (16*W)+7*W) by omega,
            show i % (16*W)+W*(2*(i/(16*W)))=i % (16*W)+2*W*(i/(16*W)) by ring]
    · by_cases p:i % (16*W) < 2*W
      · have t:7*W+i < 1024:=by
          have a:=Nat.div_add_mod i (16*W)
          have I:1024=16*W*(1024/(16*W)):=by have:=Nat.div_add_mod 1024 (16*W);omega
          have v:i/(16*W) < 1024/(16*W):=Nat.div_lt_of_lt_mul (by omega)
          have m:=Nat.mul_le_mul_left (16*W) (Nat.succ_le_of_lt v)
          rw [Nat.mul_add_one] at m;omega
        have a:=Nat.div_add_mod i (16*W)
        have j:(7*W+i) % (16*W)=i % (16*W)+7*W:=by
          have b:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
          rw [b,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have o:7*W+i=8*W*(2*(i/(16*W))+1)+(i % (16*W)-W):=by
          have N:16*W*(i/(16*W))=8*W*(2*(i/(16*W))):=by ring
          have O:8*W*(2*(i/(16*W))+1)=8*W*(2*(i/(16*W)))+8*W:=by ring
          omega
        have r:(7*W+i) % (8*W)=i % (16*W)-W:=by
          rw [o,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have q:(7*W+i)/(8*W)=2*(i/(16*W))+1:=by
          conv_lhs=>rw [o]
          have G:(i % (16*W)-W)/(8*W)=0:=Nat.div_eq_of_lt (by omega)
          rw [Nat.mul_add_div (by omega:0 < 8*W),G,Nat.add_zero]
        have s:(i % (16*W)-W)+W*(2*(i/(16*W))+1)=i % (16*W)+2*W*(i/(16*W)):=by
          have L:W*(2*(i/(16*W))+1)=2*W*(i/(16*W))+W:=by ring
          omega
        simp [h,k,p,t,j,r,q,s,
              show i % (16*W)-W < W by omega,
              show 8*W<=i % (16*W)+7*W/\i % (16*W)+7*W < 9*W by omega]
      · have w : ¬ (8*W<=(7*W+i) % (16*W)/\(7*W+i) % (16*W) < 9*W):=by
          rintro⟨hlo,hhi⟩
          have a:=Nat.div_add_mod i (16*W)
          have H:=Nat.mod_lt i (show 0 < 16*W by omega)
          by_cases Q:i % (16*W) < 9*W
          · have b:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
            have B:(7*W+i) % (16*W)=i % (16*W)+7*W:=by rw [b,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
            omega
          · have b:7*W+i=16*W*(i/(16*W)+1)+(i % (16*W)-9*W):=by
              have M:16*W*(i/(16*W)+1)=16*W*(i/(16*W))+16*W:=by ring
              omega
            have B:(7*W+i) % (16*W)=i % (16*W)-9*W:=by rw [b,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
            omega
        simp [h,k,p,w]
  ·simp [h,show ¬ (7*W+i < 1024) by omega]
theorem fAk(x:Nat)(i:Nat) :
    (cbU x).testBit i=(decide (i < 128) && x.testBit (8*i)):=by
  unfold cbU
  have h : ∀ j,(x &&& E7).testBit j =
      (decide (j < 1024/\j % 8 < 1) && (fun k=>x.testBit (8*k)) (j % 8+1*(j/8))):=by
    intro j
    simp only[Nat.testBit_and,I4]
    by_cases f:j < 1024/\j % 8 < 1
    · have q:j % 8=0:=by omega
      have d:8*(j/8)=j:=by omega
      simp [f.1,f.2,q,d]
    · by_cases a:j < 1024
      · have c : ¬ j % 8 < 1:=by omega
        simp [a,c]
      ·simp [a]
  have a:=y0 (fun k=>x.testBit (8*k)) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) F2 F1 h
  have c:=y0 (fun k=>x.testBit (8*k)) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) F4 F3 a
  have l:=y0 (fun k=>x.testBit (8*k)) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) F6 F5 c
  have m:=y0 (fun k=>x.testBit (8*k)) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) F8 F7 l
  have n:=y0 (fun k=>x.testBit (8*k)) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) Q4 Q3 m
  have o:=y0 (fun k=>x.testBit (8*k)) _ _ _ 512 32 224 rfl rfl (by decide) (by omega) Q6 Q5 n
  have p:=y0 (fun k=>x.testBit (8*k)) _ _ _ 1024 64 448 rfl rfl (by decide) (by omega) Q8 Q7 o i
  rw [p]
  by_cases e:i < 128
  · have b:i < 1024/\i % 1024 < 128:=⟨by omega,by omega⟩
    have g:i % 1024+128*(i/1024)=i:=by omega
    simp [e,b,g]
  · have b : ¬ (i < 1024/\i % 1024 < 128):=by omega
    simp [e,b]
private theorem z4(m:Nat)(c:Nat->Nat)(a : ∀ i < m,c i < 256) :
    (∑ i∈Finset.range m,c i*256^i) < 256^m:=by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have b:=ih (fun i e=>a i (by omega))
    have d:c m<=255:=Nat.lt_succ_iff.mp (a m (by omega))
    calc (∑ i∈Finset.range m,c i*256^i)+c m*256^m
        < 256^m+c m*256^m:=Nat.add_lt_add_right b _
      _<=256^m+255*256^m:=Nat.add_le_add_left (Nat.mul_le_mul_right _ d) _
      _=256^(m+1):=by ring
private theorem fAg(m:Nat)(c:Nat->Nat)(b : ∀ i < m,c i < 256)(k:Nat) :
    (∑ i∈Finset.range m,c i*256^i).testBit k =
      (decide (k/8 < m) && (c (k/8)).testBit (k % 8)):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have a:=z4 m c (fun i n=>b i (by omega))
    have j:(256:Nat)^m=2^(8*m):=by rw [show (256:Nat)=2^8 by rfl, <- pow_mul]
    rw [j] at a ⊢
    rw [Nat.add_comm,Nat.mul_comm (c m),Nat.testBit_two_pow_mul_add _ a]
    by_cases o:k/8 < m
    · have h:k < 8*m:=by omega
      simp [o,h,show k/8 < m+1 by omega,ih (fun i n=>b i (by omega))]
    · have g : ¬ k < 8*m:=by omega
      by_cases e:k/8=m
      · have l:k-8*m=k % 8:=by omega
        simp [g,e,l]
      · have f:8<=k-8*m:=by omega
        have d:c m < 2^8:=b m (by omega)
        simp [g,show ¬ (k/8 < m+1) by omega]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le d (Nat.pow_le_pow_right (by omega) f))
private theorem y5(x:Nat)(d:x < 2^64) :
    bdi x = ∑ i∈Finset.range 64,(if x.testBit i then 1 else 0)*256^i:=by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [icJ x d k,
      fAg 64 (fun i=>if x.testBit i then 1 else 0) (fun i _=>by split_ifs<;>omega) k]
  by_cases b:k < 512
  · have a:k/8 < 64:=by omega
    by_cases c:k % 8=0
    · simp [b,a,c]
      cases x.testBit (k/8)<;>decide
    · simp [b,a,c]
      split_ifs
      ·exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 1 < 2^1 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
      ·simp
  · have a : ¬ (k/8 < 64):=by omega
    simp [b,a]
private def y1(a b:Nat)(k:Nat):Nat :=
 ∑ i∈Finset.range 64,if i<=k/\k-i < 64/\a.testBit i/\b.testBit (k-i) then 1 else 0
private theorem S5(a b k:Nat):y1 a b k < 256:=by
  unfold y1
  calc (∑ i∈Finset.range 64,if i<=k/\k-i < 64/\a.testBit i/\b.testBit (k-i) then 1 else 0)
      <= ∑ _i∈Finset.range 64,1:=Finset.sum_le_sum (fun _ _=>by split_ifs<;>omega)
    _=64:=by simp
    _ < 256:=by omega
private theorem H3(a b:Nat)(f:a < 2^64)(g:b < 2^64) :
    bdi a*bdi b = ∑ k∈Finset.range 128,y1 a b k*256^k:=by
  rw [y5 a f,y5 b g,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have c : ∀ i j,((if a.testBit i then 1 else 0)*256^i)*((if b.testBit j then 1 else 0)*256^j) =
      (if a.testBit i/\b.testBit j then 1 else 0)*256^(i+j):=by
    intro i j
    cases ha1:a.testBit i<;>cases hb1:b.testBit j<;>simp [pow_add]<;>ring
  simp_rw [c]
  symm
  unfold y1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i l => ?_
  rw [Finset.mem_range] at l
  have d : ∀ k,(if i<=k/\k-i < 64/\a.testBit i/\b.testBit (k-i) then 1 else 0)*256^k =
      if i<=k/\k-i < 64/\a.testBit i/\b.testBit (k-i) then 256^k else 0:=fun k=>by split_ifs<;>simp
  simp_rw [d]
  rw [<- Finset.sum_filter]
  have e:(Finset.range 128).filter (fun k=>i<=k/\k-i < 64/\a.testBit i/\b.testBit (k-i)) =
      ((Finset.range 64).filter (fun j=>a.testBit i/\b.testBit j)).map (addLeftEmbedding i):=by
    ext k
    simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_map,addLeftEmbedding_apply]
    constructor
    · rintro⟨_,hle,hlt,ha1,hb1⟩
      exact⟨k-i,⟨hlt,ha1,hb1⟩,by omega⟩
    · rintro⟨j,⟨hj,ha1,hb1⟩,hkj⟩
      subst hkj
      exact⟨by omega,by omega,by omega,ha1,by simpa [Nat.add_sub_cancel_left] using hb1⟩
  rw [e,Finset.sum_map]
  simp only[addLeftEmbedding_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h:a.testBit i=true/\b.testBit j=true<;>simp [h]
private theorem j8(n:Nat) :
    (n:ZMod 2)=if n % 2=1 then 1 else 0:=by
  rcases Nat.mod_two_eq_zero_or_one n with a | c
  · simp only[a,show ¬ (0=1) by omega,ite_false]
    exact(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero a)
  · have b:(n:ZMod 2)=((n % 2:Nat):ZMod 2):=by
      conv_lhs=>rw [<- Nat.div_add_mod n 2]
      push_cast;simp [show (2:ZMod 2)=0 by decide]
    simp only[c,ite_true,b,Nat.cast_one]
private theorem H0(a b:BitVec 64)(k:Nat)(o:k < 128) :
    ((y1 a.toNat b.toNat k:Nat):ZMod 2)=(toPoly a*toPoly b).coeff k:=by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(toPoly a).coeff i*(toPoly b).coeff j) k]
  unfold y1
  rw [Nat.cast_sum]
  have l : ∀ i,(toPoly a).coeff i*(toPoly b).coeff (k-i) =
      if i < 64/\k-i < 64/\a.toNat.testBit i/\b.toNat.testBit (k-i) then (1:ZMod 2) else 0:=by
    intro i
    rw [toPoly_coeff,toPoly_coeff]
    by_cases f:i < 64<;>by_cases g:k-i < 64
    · simp only[f,g,dite_true,true_and,BitVec.getLsb_eq_getElem,Fin.getElem_fin,BitVec.getElem_eq_testBit_toNat]
      by_cases d:a.toNat.testBit i=true<;>by_cases e:b.toNat.testBit (k-i)=true<;>simp [d,e]
    ·simp [f,g]
    ·simp [f,g]
    ·simp [f,g]
  simp_rw [l]
  trans (∑ i∈Finset.range 128,if i<=k/\i < 64/\k-i < 64/\a.toNat.testBit i/\b.toNat.testBit (k-i) then (1:ZMod 2) else 0)
  · rw [<- Finset.sum_subset (Finset.range_mono (show 64<=128 by omega))]
    · refine Finset.sum_congr rfl fun i h => ?_
      rw [Finset.mem_range] at h
      by_cases m:i<=k<;>by_cases n:k-i < 64<;>by_cases d:a.toNat.testBit i<;>by_cases e:b.toNat.testBit (k-i)<;>
        simp [h,m,n,d,e]
    · intro i _ c
      rw [Finset.mem_range] at c
      simp [c]
  · symm
    rw [<- Finset.sum_subset (Finset.range_mono (show k+1<=128 by omega))]
    · refine Finset.sum_congr rfl fun i h => ?_
      rw [Finset.mem_range] at h
      simp [show i<=k by omega]
    · intro i _ c
      rw [Finset.mem_range] at c
      simp [show ¬ i<=k by omega]
private theorem h8(a b:BitVec 64) :
    BitVec.ofNat 128 (cbU (bdi a.toNat*bdi b.toNat))=carryLessMul (w:=128) a b:=by
  apply BitVec.eq_of_getElem_eq
  intro k f
  have m:(BitVec.ofNat 128 (cbU (bdi a.toNat*bdi b.toNat)))[k] =
      (cbU (bdi a.toNat*bdi b.toNat)).testBit k:=by
    rw [BitVec.getElem_eq_testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow]
    simp only[f,decide_true,Bool.true_and]
  rw [m,fAk,H3 a.toNat b.toNat a.isLt b.isLt,
      fAg 128 (y1 a.toNat b.toNat) (fun i _=>S5 _ _ i) (8*k)]
  have j:8*k/8=k:=by omega
  have l:8*k % 8=0:=by omega
  simp only[f,decide_true,Bool.true_and,j,l,Nat.testBit_zero]
  have g:=congrArg (fun P=>P.coeff k) (toPoly_carryLessMul (w:=128) a b (by omega))
  rw [toPoly_coeff, <- H0 a b k f,j8] at g
  simp only[f,dite_true,BitVec.getLsb_eq_getElem] at g
  have e:(if (carryLessMul (w:=128) a b)[k]=true then (1:ZMod 2) else 0) =
      (if y1 a.toNat b.toNat k % 2=1 then 1 else 0):=g
  by_cases c:(carryLessMul (w:=128) a b)[k]=true
  · rw [if_pos c] at e
    rcases Nat.mod_two_eq_zero_or_one (y1 a.toNat b.toNat k) with d | d
    ·rw [d,if_neg (by omega)] at e;exact absurd e (by decide)
    ·rw [c,d];decide
  · have h:(carryLessMul (w:=128) a b)[k]=false:=Bool.eq_false_iff.mpr c
    rw [if_neg c] at e
    rcases Nat.mod_two_eq_zero_or_one (y1 a.toNat b.toNat k) with d | d
    ·rw [h,d];decide
    ·rw [d,if_pos rfl] at e;exact absurd e (by decide)
private theorem J1(h:BitVec 64) :
    carryLessMul (w:=128) h reductionConstant =
      zeroExtendTo h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4):=by
  have f:toPoly (carryLessMul (w:=128) h reductionConstant) =
      toPoly (zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4)):=by
    rw [toPoly_carryLessMul h reductionConstant (by omega),toPoly_reductionConstant,baseTail_eq]
    have b:(zeroExtendTo (w:=128) h).toNat < 2^64:=by rw [toNat_zeroExtendTo h (by omega)];exact h.isLt
    simp only[toPoly_xor]
    rw [toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) b (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) b (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) b (by omega),
        toPoly_zeroExtendTo h (by omega)]
    ring
  apply BitVec.eq_of_getElem_eq
  intro k g
  have e:=congrArg (fun P=>P.coeff k) f
  rw [toPoly_coeff,toPoly_coeff] at e
  simp only[g,dite_true,BitVec.getLsb_eq_getElem] at e
  have a:(if (carryLessMul (w:=128) h reductionConstant)[k]=true then (1:ZMod 2) else 0) =
      (if (zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4))[k]=true then 1 else 0):=e
  by_cases c:(carryLessMul (w:=128) h reductionConstant)[k]=true<;>
    by_cases d:(zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4))[k]=true
  ·rw [c,d]
  ·rw [if_pos c,if_neg d] at a;exact absurd a (by decide)
  ·rw [if_neg c,if_pos d] at a;exact absurd a (by decide)
  ·rw [Bool.eq_false_iff.mpr c,Bool.eq_false_iff.mpr d]
private theorem z5(x:BitVec 128) :
    BitVec.ofNat 128 (bHa x.toNat)=foldStep x:=by
  unfold bHa foldStep
  rw [J1]
  have h:x.toNat >>> 64=(highHalf x).toNat:=by
    unfold highHalf
    rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight]
    symm;apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by simpa using x.isLt)
  have j:x.toNat &&& 0xFFFFFFFFFFFFFFFF=(lowHalf x).toNat:=by
    unfold lowHalf
    rw [BitVec.toNat_setWidth,show (0xFFFFFFFFFFFFFFFF:Nat)=2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have g : ∀ (v:BitVec 64),(zeroExtendTo (w:=128) v).toNat=v.toNat:=fun v=>toNat_zeroExtendTo v (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only[BitVec.toNat_ofNat,BitVec.toNat_xor,BitVec.toNat_shiftLeft,g, <- h, <- j]
  have k:x.toNat >>> 64 < 2^64:=by rw [h];exact(highHalf x).isLt
  have m:x.toNat &&& 0xFFFFFFFFFFFFFFFF < 2^64:=by rw [j];exact(lowHalf x).isLt
  have f : ∀ s ≤ 4,((x.toNat >>> 64) <<< s) < 2^128:=by
    intro s o;rw [Nat.shiftLeft_eq]
    calc (x.toNat >>> 64)*2^s < 2^64*2^s:=Nat.mul_lt_mul_of_pos_right k (by positivity)
      _<=2^64*2^4:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) o)
      _ < 2^128:=by decide
  rw [Nat.mod_eq_of_lt (f 1 (by omega)),Nat.mod_eq_of_lt (f 3 (by omega)),Nat.mod_eq_of_lt (f 4 (by omega))]
  have l:((x.toNat &&& 0xFFFFFFFFFFFFFFFF) ^^^ (x.toNat >>> 64) ^^^ ((x.toNat >>> 64) <<< 1) ^^^
      ((x.toNat >>> 64) <<< 3) ^^^ ((x.toNat >>> 64) <<< 4)) < 2^128:=by
    repeat' apply Nat.xor_lt_two_pow
    ·exact lt_trans m (by decide)
    ·exact lt_trans k (by decide)
    ·exact f 1 (by omega)
    ·exact f 3 (by omega)
    ·exact f 4 (by omega)
  rw [Nat.mod_eq_of_lt l]
  have n : ∀ a b c d e:Nat,a ^^^ b ^^^ c ^^^ d ^^^ e=(b ^^^ c ^^^ d ^^^ e) ^^^ a:=by
    intro a b c d e
    calc a ^^^ b ^^^ c ^^^ d ^^^ e
        = a ^^^ (b ^^^ c ^^^ d ^^^ e):=by simp only[Nat.xor_assoc]
      _=(b ^^^ c ^^^ d ^^^ e) ^^^ a:=Nat.xor_comm _ _
  exact n _ _ _ _ _
theorem aqJ(a b:BF64):apU a b=a*b:=by
 unfold apU fQu
 apply BF64.toBitVec_injective
 rw [BF64.toBitVec_ofBitVec,BF64.toBitVec_mul,BF64.reduce]
 set p:=cbU (bdi a.toBitVec.toNat*bdi b.toBitVec.toNat)
 have d:p < 2^128:=by
  apply y6
  intro k l;rw [fAk];simp [show ¬ k < 128 by omega]
 have g:BitVec.ofNat 128 p=carryLessMul (w:=128) a.toBitVec b.toBitVec:=h8 a.toBitVec b.toBitVec
 have h:BitVec.ofNat 128 (bHa p)=foldStep (carryLessMul (w:=128) a.toBitVec b.toBitVec):=by
  have:=z5 (BitVec.ofNat 128 p)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt d,g] at this
  exact this
 have e:bHa p < 2^128:=by
  unfold bHa
  have c:p >>> 64 < 2^64:=by
   rw [Nat.shiftRight_eq_div_pow];exact Nat.div_lt_of_lt_mul (by simpa using d)
  have f:p &&& 0xFFFFFFFFFFFFFFFF < 2^64:=by
   rw [show (0xFFFFFFFFFFFFFFFF:Nat)=2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_lt _ (by positivity)
  repeat' apply Nat.xor_lt_two_pow
  ·exact lt_trans f (by decide)
  ·exact lt_trans c (by decide)
  ·rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right c (by decide)) (by decide)
  ·rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right c (by decide)) (by decide)
  ·rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right c (by decide)) (by decide)
 have j:BitVec.ofNat 128 (bHa (bHa p))=foldStep (foldStep (carryLessMul (w:=128) a.toBitVec b.toBitVec)):=by
  have:=z5 (BitVec.ofNat 128 (bHa p))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e,h] at this
  exact this
 apply BitVec.eq_of_toNat_eq
 unfold lowHalf
 rw [<- j,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide)]
def aNs(a:BF64):BF64:=apU a a
theorem bGb(a:BF64):aNs a=a^2:=by
 rw [sq,aNs,aqJ]
def a2i:BF64->Nat->BF64
 | a,0=>a
 | a,k+1=>a2i (apU a a) k
theorem ctf(a:BF64)(k:Nat):a2i a k=a^(2^k):=by
 induction k generalizing a with
 | zero=>simp [a2i]
 | succ k ih=>rw [a2i,ih,aqJ, <- _root_.sq, <- pow_mul,pow_succ']
theorem aAU(a:BF64):a^2=aNs a:=(bGb a).symm
theorem aM6(a:BF64):a^3=apU a (aNs a):=by
 rw [aqJ,bGb];ring
theorem aM7(a:BF64):a^4=aNs (aNs a):=by
 rw [bGb,bGb];ring
end Ts
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial
section
abbrev iU(n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
variable {R:Type*} [CommRing R] [CharP R 2]
def leval(ι:BF64 →+* R):List BF64->R->R
 | [],_=>0
 | c::cs,x=>ι c*x+leval ι cs (x^2)
def plus:List BF64->List BF64->List BF64
 | [],ys=>ys
 | xs,[]=>xs
 | x::xs,y::ys=>(x+y)::plus xs ys
def scale(a:BF64)(xs:List BF64):List BF64:=xs.map (Ts.apU a ·)
def dyI:List BF64->BF64->BF64
 | [],_=>0
 | c::cs,x=>Ts.apU c x+dyI cs (Ts.aNs x)
theorem fIi : ∀ (xs:List BF64)(x:BF64),dyI xs x=leval (RingHom.id _) xs x
 | [],_=>rfl
 | c::cs,x=>by
  simp only[dyI,leval,RingHom.id_apply,Ts.aqJ,Ts.bGb,fIi cs]
def sq(xs:List BF64):List BF64:=0::xs.map Ts.aNs
def succ(xs:List BF64)(a:BF64):=plus (sq xs) (scale (dyI xs a) xs)
variable (ι:BF64 →+* R)
theorem afO(a b:List BF64)(x:R) :
  leval ι (plus a b) x=leval ι a x+leval ι b x:=by
 induction a generalizing b x with
 | nil=>simp[plus,leval]
 | cons u us ih =>
  cases b with
  | nil=>simp[plus,leval]
  | cons v vs =>
   simp only[plus,leval,map_add,ih]
   ring
theorem amJ(a:BF64)(b:List BF64)(x:R) :
  leval ι (scale a b) x=ι a*leval ι b x:=by
 induction b generalizing x with
 | nil=>simp[scale,leval]
 | cons u us ih =>
  change ι (Ts.apU a u)*x+leval ι (scale a us) (x^2)=ι a*(ι u*x+leval ι us (x^2))
  rw [Ts.aqJ]
  rw[map_mul,ih]
  ring
theorem lmap(a:List BF64)(z:BF64) :
  ι (leval (RingHom.id _) a z)=leval ι a (ι z):=by
 induction a generalizing z with
 | nil=>simp[leval]
 | cons u us ih=>simp only[leval,RingHom.id_apply,map_add,map_mul,ih,map_pow]
theorem iWH(a:List BF64)(x:R) :
  leval ι (a.map (fun c=>c*c)) (x^2)=(leval ι a x)^2:=by
 induction a generalizing x with
 | nil=>simp[leval]
 | cons u us ih =>
  rw[List.map_cons,leval,leval,map_mul,ih,add_pow_char _ _ 2,mul_pow,pow_two (ι u)]
theorem lsq(a:List BF64)(x:R) :
  leval ι (sq a) x=(leval ι a x)^2:=by
 have b:a.map Ts.aNs=a.map (fun c=>c*c):=List.map_congr_left (fun c _=>by rw [Ts.bGb,_root_.sq])
 rw[sq,b,leval,map_zero,zero_mul,zero_add,iWH]
theorem ead(a:List BF64)(x y:R) :
  leval ι a (x+y)=leval ι a x+leval ι a y:=by
 induction a generalizing x y with
 | nil=>simp[leval]
 | cons u us ih =>
  simp only[leval,add_pow_char _ _ 2,ih]
  ring
theorem jRt(a:List BF64)(u:BF64)(x:R) :
  leval ι (succ a u) x=leval ι a x*leval ι a (x+ι u):=by
 rw[succ,fIi,afO,lsq,amJ,lmap,ead]
 ring
def apX:ℕ->List BF64
 | 0=>[1]
 | k+1=>succ (apX k) (iU (2^k))
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
variable {E:Type*} [CommRing E] [CharP E 2](φ:Fld →+* E)
local notation "emb" => (φ.comp (algebraMap BF64 Fld))
theorem bzq(k:ℕ)(a:k<=21)(x:E) :
  leval emb (apX k) x=(aM4 k a).eval₂ φ x:=by
 induction k generalizing x with
 | zero =>
  have d:aM4 0 a=(Polynomial.X:Fld[X]):=by
   unfold aM4
   have e:(∏ i:Fin (2^0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) a)⟩))) =
     (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
    change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) a)⟩)))=_
    rw[Fin.prod_univ_one]
    rfl
   rw[e]
   have c:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
    change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
    have b:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
    rw[b]
    exact(CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
   rw[c,map_zero,sub_zero]
  rw[d,eval₂_X]
  simp[apX,leval]
 | succ k ih =>
  have f:2^k<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:emb (iU (2^k))=φ (BinaryIRSProfile.domain ⟨2^k,f⟩):=rfl
  rw[apX,jRt,h,ih (by omega),ih (by omega),hTf k a]
  simp only[eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
end
section
variable {R:Type*} [CommRing R] [CharP R 2]
def shift:ℕ->List BF64->List BF64
 | 0,xs=>xs
 | n+1,xs=>sq (shift n xs)
def combine(n:ℕ)(u v:BF64)(xs a:List BF64):List BF64 :=
 plus (scale u xs) (scale v (shift n a))
variable (ι:BF64 →+* R)
theorem avk(n:ℕ)(xs:List BF64)(z:R) :
  leval ι (shift n xs) z=(leval ι xs z)^(2^n):=by
 induction n with
 | zero=>simp[shift]
 | succ n ih=>rw[shift,lsq,ih,pow_succ (2:ℕ) n,pow_mul]
theorem iWE(xs:List BF64)(k:ℕ)(z:R) :
  leval ι (xs ++ List.replicate k 0) z=leval ι xs z:=by
 induction xs generalizing z with
 | nil =>
  simp only[List.nil_append,leval]
  induction k generalizing z with
  | zero=>rfl
  | succ k ih =>
   rw[List.replicate_succ,leval,map_zero,zero_mul,zero_add]
   exact ih _
 | cons u us ih=>rw[List.cons_append,leval,ih,leval]
theorem ag6{xs a:List BF64}{z:R}(n k:ℕ)(u v:BF64)(zs:List BF64)
  (b:combine n u v xs a=zs ++ List.replicate k 0)
  (x:leval ι xs z=0)(y:leval ι a z=0):leval ι zs z=0:=by
 have h:leval ι (combine n u v xs a) z=0:=by
  rw[combine,afO,amJ,amJ,avk,x,y,zero_pow (by positivity)]
  ring
 rwa [b,iWE] at h
noncomputable def linear {F:Type*} [CommRing F](η:BF64 →+* F)(xs:List BF64):F[X] :=
 leval (C.comp η) xs Polynomial.X
theorem bsz{S:Type*} [CommRing S](φ:R →+* S)(xs:List BF64)(z:R) :
  φ (leval ι xs z)=leval (φ.comp ι) xs (φ z):=by
 induction xs generalizing z with
 | nil=>simp[leval]
 | cons u us ih=>simp only[leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply]
theorem u0T{S:Type*} [CommRing S](φ:R →+* S)(xs:List BF64)(z:S) :
  (linear ι xs).eval₂ φ z=leval (φ.comp ι) xs z:=by
 have a:(eval₂RingHom φ z).comp (C.comp ι)=φ.comp ι:=by
  ext y
  simp
 unfold linear
 change (eval₂RingHom φ z) _=_
 rw[bsz,a]
 simp
end
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
theorem vanish(M:ι->F[X][X])(c r:ℕ)(f:∀ i,(M i).natDegree<=c)
  (g:(c+1)*r<Fintype.card ι) :
  ∃ w:ι->F,w≠0/\∀ j k:ℕ,k< r ->
   (((∑ i,C (C (w i))*M i:F[X][X]).coeff j).coeff k)=0:=by
 let T:(ι->F)→ₗ[F] (Fin (c+1)×Fin r->F) :=
  {toFun:=fun w u => ∑ i,w i*((M i).coeff u.1.val).coeff u.2.val
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum]}
 have q:∃ w:ι->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have d:Function.Injective T:=by
   rw[<- LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w p
   by_contra b
   exact h w b p
  have m:=LinearMap.finrank_le_finrank_of_injective d
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at m
  omega
 obtain⟨w,b,h⟩:=q
 refine⟨w,b,?_⟩
 intro j k o
 by_cases n:j< c+1
 ·have l:=congrFun h (⟨j,n⟩,⟨k,o⟩)
  simp only[finsetSum_coeff,coeff_C_mul]
  exact l
 have e:(∑ i,C (C (w i))*M i:F[X][X]).natDegree<=c :=
  natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le _ _).trans (f i)
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt e (show c<j by omega)),coeff_zero]
theorem f4l(P:ι->F[X])(f:∀ i,P i≠0)
  (a:Function.Injective (fun i=>(P i).natDegree))(w:ι->F)(g:w≠0) :
  (∑ i,C (w i)*P i:F[X])≠0:=by
 classical
 have some:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=by
  by_contra h
  apply g
  ext i
  by_contra l
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩⟩
 obtain⟨i,ii,imax⟩:=Finset.exists_max_image _ (fun j=>(P j).natDegree) some
 have n:=(Finset.mem_filter.mp ii).2
 intro d
 have h:=congrArg (fun p:F[X]=>p.coeff (P i).natDegree) d
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at h
 ·rw[coeff_C_mul] at h
  exact mul_ne_zero n (leadingCoeff_ne_zero.mpr (f i)) h
 ·intro j _ m
  rw[coeff_C_mul]
  by_cases c:w j=0
  ·rw[c,zero_mul]
  have b:=imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩)
  have k:(P j).natDegree<(P i).natDegree:=lt_of_le_of_ne b (fun e=>m (a e))
  rw[coeff_eq_zero_of_natDegree_lt k,mul_zero]
 ·simp
def see(σ:F →+* R)(x y:R):F[X][X] →+* R :=
 eval₂RingHom (eval₂RingHom σ y) x
theorem fTY(σ:F →+* R)(x y:R)(r:ℕ)(z:y^r=0)(p:F[X][X])
  (h:∀ i j:ℕ,j< r->(p.coeff i).coeff j=0):see σ x y p=0:=by
 have zero (i:ℕ):(eval₂RingHom σ y) (p.coeff i)=0:=by
  obtain⟨v,hv⟩:=X_pow_dvd_iff.mpr (h i)
  rw[hv,map_mul,map_pow]
  simp[z]
 unfold see
 change p.eval₂ (eval₂RingHom σ y) x=0
 rw[eval₂_eq_sum]
 exact Finset.sum_eq_zero (fun i _=>by dsimp only;rw[zero,zero_mul])
theorem bY4(σ:F →+* R)(x y:R)(c:F) :
 see σ x y (C (C c))=σ c:=by simp[see]
theorem ats(σ:F →+* R)(x y:R)(p:F[X]) :
 see σ x y (C p)=p.eval₂ σ y:=by simp[see]
theorem c0O(σ:F →+* R)(x y:R):see σ x y Polynomial.X=x:=by simp[see]
end
section
structure Source (F:Type) [Field F] where
 e:F[X]
 J:F[X]
 U:F[X]
 ℓ:ℕ
variable (S:Source F)
def GQ(a b c:ℕ)(p:F[X]):Prop :=
 ∃ W:F[X][X],W.natDegree<=c /\
 ∀ (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R),
  y^S.ℓ=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) ->
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) p =
  (S.e.eval₂ σ x)^b*see σ x y W
variable {S}{a b c a' b' c':ℕ}{p q:F[X]}
theorem GQ.mul(h:GQ S a b c p)(g:GQ S a' b' c' q) :
  GQ S (a+a') (b+b') (c+c') (p*q):=by
 obtain⟨W,dW,hW⟩:=h
 obtain⟨V,dV,hV⟩:=g
 refine⟨W*V,natDegree_mul_le.trans (Nat.add_le_add dW dV),?_⟩
 intro R _ _ σ x y nil d e f
 rw[map_mul,map_mul,pow_add,pow_add,mul_mul_mul_comm,
  hW R σ x y nil d e f,hV R σ x y nil d e f]
 exact mul_mul_mul_comm _ _ _ _
theorem GQ.add(h:GQ S a b c p)(g:GQ S a b c q) :
  GQ S a b c (p+q):=by
 obtain⟨W,dW,hW⟩:=h
 obtain⟨V,dV,hV⟩:=g
 refine⟨W+V,(natDegree_add_le _ _).trans (max_le dW dV),?_⟩
 intro R _ _ σ x y nil d e f
 rw[map_add,map_add,mul_add,mul_add,hW R σ x y nil d e f,hV R σ x y nil d e f]
theorem GQ.const(S:Source F)(z:F):GQ S 0 0 0 (C z):=by
 refine⟨C (C z),(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil a b c
 simp[bY4]
theorem GQ.pow(h:GQ S a b c p)(n:ℕ) :
  GQ S (n*a) (n*b) (n*c) (p^n):=by
 obtain⟨W,dW,hW⟩:=h
 refine⟨W^n,by rw[natDegree_pow];exact Nat.mul_le_mul_left n dW,?_⟩
 intro R _ _ σ x y nil d e f
 rw[map_pow,map_pow,Nat.mul_comm n a,Nat.mul_comm n b,pow_mul,pow_mul,
  <- mul_pow,<- mul_pow,hW R σ x y nil d e f]
theorem GQ.scale(h:GQ S a b c p)(z:F) :
 GQ S a b c (C z*p):=by simpa using (GQ.const S z).mul h
theorem GQ.raise(h:GQ S a b c p)(d:c<=c') :
  GQ S a b c' p:=by
 obtain⟨W,dW,hW⟩:=h
 exact⟨W,dW.trans d,hW⟩
theorem GQ.X(S:Source F):GQ S 0 0 1 Polynomial.X:=by
 refine⟨Polynomial.X+C Polynomial.X,(natDegree_add_le _ _).trans (max_le
  natDegree_X.le (by rw[natDegree_C];decide)),?_⟩
 intro R _ _ σ x y nil a b c
 simp[c0O,ats]
theorem GQ.shift(h:GQ S a b c p)(m:ℕ) :
 GQ S a b (c+m) (p*Polynomial.X^m):=by simpa using h.mul ((GQ.X S).pow m)
end
section
variable (S:Source F)
def a5o(r:ℕ)(p:F[X]):Prop :=
 ∀ (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R),
  y^r=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) ->
  (eval₂RingHom σ (x+y)) p=0
theorem atq(P:ι->F[X])(a b c r M:ℕ)
  (d:∀ i,GQ S a b c (P i))
  (deg:∀ i,(P i).natDegree<=M)
  (h:∀ (w:ι->F),w≠0->(∑ i,C (w i)*P i:F[X])≠0)
  (m:r<=S.ℓ)(f:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0/\p.natDegree<=M/\a5o S r p:=by
 classical
 unfold GQ at d
 choose W hd hv using d
 obtain⟨w,hn,hw⟩:=vanish W c r hd f
 refine⟨_,h w hn,natDegree_sum_le_of_forall_le _ _
  (fun i _=>(natDegree_C_mul_le _ _).trans (deg i)),?_⟩
 intro R _ _ σ x y nil k l j
 have n:=fTY σ x y r nil _ hw
 have g:y^S.ℓ=0:=pow_eq_zero_of_le m nil
 apply(j.pow a).mul_right_inj.mp
 rw[mul_zero,map_sum,Finset.mul_sum]
 trans (S.e.eval₂ σ x)^b*see σ x y (∑ i,C (C (w i))*W i)
 ·rw[map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_mul,bY4,show (eval₂RingHom σ (x+y)) (C (w i))=σ (w i) by simp,mul_left_comm,
   mul_left_comm ((S.e.eval₂ σ x)^b),hv i R σ x y g k l j]
 rw[n,mul_zero]
theorem interpolate(P:ι->F[X])(a b c r M:ℕ)
  (e:∀ i,GQ S a b c (P i))
  (g:∀ i,P i≠0)(deg:∀ i,(P i).natDegree<=M)
  (f:Function.Injective (fun i=>(P i).natDegree))
  (h:r<=S.ℓ)(d:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0/\p.natDegree<=M/\a5o S r p:=by
 exact atq S P a b c r M e deg (f4l P g f) h d
theorem a5o.mul[CharP F 2](r:ℕ)(p:F[X])
  (a:a5o S r p){L:Type} [Field L](φ:F →+* L)
  (x:L)(f:(S.J.map φ).eval x=0)(g:(S.U.map φ).eval x=0)
  (c:(S.e.map φ).eval x≠0):((Polynomial.X:L[X])-C x)^r∣(p.map φ):=by
 let I:=Ideal.span ({((Polynomial.X:L[X])-C x)^r}:Set L[X])
 let A:=L[X] ⧸ I
 let q:L[X] →+* A:=Ideal.Quotient.mk I
 change _∣_
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q (p.map φ)=0
 rcases subsingleton_or_nontrivial A with j|d
 ·exact Subsingleton.elim _ _
 let:Nontrivial A:=d
 let z:L →+* A:=q.comp C
 let σ:F →+* A:=z.comp φ
 have:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:(q ((Polynomial.X:L[X])-C x))^r=0:=by
  rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (p:F[X]):p.eval₂ σ (z x)=z ((p.map φ).eval x):=by
  have e:eval₂RingHom σ (z x)=z.comp ((evalRingHom x).comp (mapRingHom φ)):=by
   ext<;>simp[σ]
  exact DFunLike.congr_fun e p
 have e:eval₂RingHom σ (z x+q ((Polynomial.X:L[X])-C x))=q.comp (mapRingHom φ):=by
  ext<;>simp[σ,z]
 have h:=a A σ (z x) (q ((Polynomial.X:L[X])-C x)) nil
  (by rw[b,f,map_zero]) (by rw[b,g,map_zero]) (by rw[b];exact(isUnit_iff_ne_zero.mpr c).map z)
 rw[e] at h
 exact h
end
section
def OX(p:F[X]):F[X][X]:=p.map C
def step(p:F[X]):F[X][X]:=(OX p).comp (Polynomial.X+C Polynomial.X)
theorem aev(p:F[X]):(OX p).natDegree<=p.natDegree:=natDegree_map_le
theorem bGx(p:F[X]):(step p).natDegree<=p.natDegree:=by
 apply natDegree_comp_le.trans
 simpa using Nat.mul_le_mul (aev p) (show (Polynomial.X+C Polynomial.X:F[X][X]).natDegree<=1 from
  (natDegree_add_le _ _).trans (max_le natDegree_X.le (by rw[natDegree_C];decide)))
theorem ajZ(σ:F →+* R)(x y:R)(p:F[X]) :
  see σ x y (OX p)=p.eval₂ σ x:=by
 have a:(see σ x y).comp (mapRingHom C)=eval₂RingHom σ x:=by
  ext<;>simp[see]
 exact DFunLike.congr_fun a p
theorem bO4(σ:F →+* R)(x y:R)(p:F[X]) :
  see σ x y (step p)=p.eval₂ σ (x+y):=by
 have a:(see σ x y).comp ((eval₂RingHom C (Polynomial.X+C Polynomial.X)).comp
   (mapRingHom C))=eval₂RingHom σ (x+y):=by
  ext<;>simp[see]
 exact DFunLike.congr_fun a p
def agF(f:F[X]):Prop :=
 ∀ (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R),
  f.eval₂ σ (x+y)=f.eval₂ σ x+f.eval₂ σ y
open Fq in
theorem add_linear[CharP F 2](ι:BF64 →+* F)(xs:List BF64):agF (linear ι xs):=by
 intro R _ _ σ x y
 rw[u0T,u0T,u0T,ead]
variable (S:Source F)
theorem jak(h p:F[X])(c:agF h)(d:S.J=h*S.e+p) :
  GQ S 1 0 (S.e.natDegree+max S.e.natDegree p.natDegree) S.J:=by
 let W:=(OX S.e*step S.e)*C h+OX S.e*step p-OX p*step S.e
 refine⟨W,?_,?_⟩
 ·have a:=natDegree_mul_le.trans (Nat.add_le_add (aev S.e) (bGx S.e))
  have b:((OX S.e*step S.e)*C h).natDegree<=S.e.natDegree+S.e.natDegree:=by
   apply natDegree_mul_le.trans
   simpa using Nat.add_le_add a (natDegree_C h).le
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (b.trans (Nat.add_le_add_left (le_max_left _ _) _))
   (natDegree_mul_le.trans (Nat.add_le_add (aev S.e) ((bGx p).trans (le_max_right _ _))))))
   (natDegree_mul_le.trans (by rw[Nat.add_comm];exact Nat.add_le_add (bGx S.e) ((aev p).trans (le_max_right _ _)))))
 intro R _ _ σ x y nil f g j
 rw[d,eval₂_add,eval₂_mul] at f
 unfold W
 simp only[d,pow_one,pow_zero,one_mul,map_sub,map_add,map_mul,ajZ,bO4,ats]
 change S.e.eval₂ σ x*(h.eval₂ σ (x+y)*S.e.eval₂ σ (x+y)+p.eval₂ σ (x+y))=_
 rw[c R σ x y]
 linear_combination S.e.eval₂ σ (x+y)*f
theorem jam:GQ S 1 0 (S.e.natDegree+S.e.natDegree) S.e:=by
 refine⟨OX S.e*step S.e,natDegree_mul_le.trans (Nat.add_le_add (aev _) (bGx _)),?_⟩
 intro R _ _ σ x y nil a b c
 rw[map_mul,ajZ,bO4,pow_one,pow_zero,one_mul]
 rfl
theorem axz[CharP R 2](σ:F →+* R)(x y:R)(j:ℕ)
  (nil:y^(2^j)=0)(p:F[X]) :
  (p.eval₂ σ (x+y))^(2^j)=(p.eval₂ σ x)^(2^j):=by
 have a:(frobenius R 2^j).comp (eval₂RingHom σ (x+y)) =
   (frobenius R 2^j).comp (eval₂RingHom σ x):=by
  ext<;>simp[iterate_frobenius,nil]
 simpa [iterate_frobenius] using DFunLike.congr_fun a p
theorem jal(l p:F[X])(j:ℕ)(a:S.ℓ=2^j)(b:agF l)
  (c:S.U=l*S.e^S.ℓ+p^S.ℓ):GQ S 0 S.ℓ 0 S.U:=by
 refine⟨C l,(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil f d g
 rw[a] at nil
 rw[c,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,a] at d
 rw[pow_zero,one_mul,ats,c]
 change (l*S.e^S.ℓ+p^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,a,axz σ x y j nil,axz σ x y j nil,
  b R σ x y]
 linear_combination d
theorem iXA(j:ℕ)(a:S.ℓ=2^j):GQ S 0 S.ℓ 0 (S.e^S.ℓ):=by
 refine⟨1,natDegree_one.le,?_⟩
 intro R _ _ σ x y nil b c d
 rw[a] at nil
 rw[pow_zero,one_mul,map_one,mul_one]
 change (S.e^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_pow,a,axz σ x y j nil]
end
section
def ahm(S:Source F)(a b c d:ℕ):Prop :=
 ∃ p:F[X],p≠0/\p.natDegree=d/\GQ S a b c p
def Pb(S:Source F)(B:ℕ):Prop :=
 ∃ r:ℕ,0< r/\∃ p:F[X],p≠0/\p.natDegree<(B+1)*r/\a5o S r p
variable {S:Source F}{a b c d a' b' c' d':ℕ}
theorem ahm.mul(h:ahm S a b c d)(g:ahm S a' b' c' d') :
  ahm S (a+a') (b+b') (c+c') (d+d'):=by
 obtain⟨p,hp,dp,cp⟩:=h
 obtain⟨q,hq,dq,cq⟩:=g
 exact⟨_,mul_ne_zero hp hq,by rw[natDegree_mul hp hq,dp,dq],cp.mul cq⟩
theorem ahm.pow(h:ahm S a b c d)(i:ℕ) :
  ahm S (i*a) (i*b) (i*c) (i*d):=by
 obtain⟨p,hp,dp,cp⟩:=h
 exact⟨_,pow_ne_zero i hp,by rw[natDegree_pow,dp],cp.pow i⟩
theorem ahm.mix(h:ahm S a b c d)(g:ahm S a b c (d+d'))
  (m i:ℕ)(e:i<=m) :
  ahm S (m*a) (m*b) (m*c) (m*d+i*d'):=by
 have t:=(h.pow (m-i)).mul (g.pow i)
 rw[Nat.mul_add i d d',<- Nat.add_assoc,<- Nat.add_mul,<- Nat.add_mul,<- Nat.add_mul,
  <- Nat.add_mul,Nat.sub_add_cancel e] at t
 exact t
theorem ahm.shift(h:ahm S a b c d)(i:ℕ) :
  ahm S a b (c+i) (d+i):=by
 obtain⟨p,hp,dp,cp⟩:=h
 exact⟨_,mul_ne_zero hp (pow_ne_zero i X_ne_zero),
  by rw[natDegree_mul hp (pow_ne_zero _ X_ne_zero),dp,natDegree_X_pow],cp.shift i⟩
theorem ahm.raise(h:ahm S a b c d)(e:c<=c') :
  ahm S a b c' d:=by
 obtain⟨p,hp,dp,cp⟩:=h
 exact⟨p,hp,dp,cp.raise e⟩
theorem b0t(T:ι->ℕ)(h:∀ i,ahm S a b c (T i))
  (r B:ℕ)(l:0< r)(k:r<=S.ℓ)
  (d:Function.Injective T)(f:∀ i,T i<(B+1)*r)
  (e:(c+1)*r<Fintype.card ι):Pb S B:=by
 unfold ahm at h
 choose P nz eq ok using h
 have g:Function.Injective (fun i=>(P i).natDegree):=by
  intro i j n
  apply d
  exact(eq i).symm.trans (n.trans (eq j))
 have m (i:ι):(P i).natDegree<=(B+1)*r-1:=by rw[eq];exact Nat.le_sub_one_of_lt (f i)
 obtain⟨p,hp,dp,z⟩:=interpolate S P a b c r _ ok nz m g k e
 have o:0<(B+1)*r:=by positivity
 exact⟨r,l,p,hp,by omega,z⟩
def abG(S:Source F)(a b c d t:ℕ):Prop :=
 ahm S a b c d/\ahm S a b c (d+t)
theorem abG.mix{t:ℕ}(u:abG S a b c d t)(m:ℕ)(i:Fin (m+1)) :
 ahm S (m*a) (m*b) (m*c) (m*d+i.val*t):=u.1.mix u.2 m i.val (by omega)
theorem flat(S:Source F):abG S 0 0 0 0 0:=by
 have o:ahm S 0 0 0 0:=⟨1,one_ne_zero,natDegree_one,by simpa using GQ.const S 1⟩
 exact⟨o,o⟩
theorem FU{t h A B C D T:ℕ}(u:abG S a b c d t)(v:abG S a' b' c' d' h)
  (w:abG S A B C D T)(m n l k r M:ℕ)(p:0< r)(o:r<=S.ℓ)
  (e:Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin (l+1)×Fin (k+1) =>
   z.1.val*t+z.2.1.val*h+z.2.2.1.val*T+z.2.2.2.val))
  (g:m*(d+t)+n*(d'+h)+l*(D+T)+k<(M+1)*r)
  (f:(m*c+n*c'+l*C+k+1)*r<(m+1)*(n+1)*(l+1)*(k+1)):Pb S M:=by
 let j (z:Fin (m+1)×Fin (n+1)×Fin (l+1)×Fin (k+1)) :=
  (m*d+z.1.val*t)+(n*d'+z.2.1.val*h)+(l*D+z.2.2.1.val*T)+z.2.2.2.val
 have q (z):ahm S (m*a+n*a'+l*A) (m*b+n*b'+l*B) (m*c+n*c'+l*C+k) (j z) :=
  (((u.mix m z.1).mul (v.mix n z.2.1)).mul (w.mix l z.2.2.1) |>.shift z.2.2.2.val).raise (by omega)
 apply b0t j q r M p o
 ·intro x y s
  unfold j at s
  apply e
  dsimp only
  omega
 ·intro z
  unfold j
  rw[Nat.mul_add,Nat.mul_add,Nat.mul_add] at g
  have:=Nat.mul_le_mul_right t (show z.1.val<=m by omega)
  have:=Nat.mul_le_mul_right h (show z.2.1.val<=n by omega)
  have:=Nat.mul_le_mul_right T (show z.2.2.1.val<=l by omega)
  omega
 ·simp only[Fintype.card_prod,Fintype.card_fin]
  simpa only [Nat.mul_assoc] using f
end
section
def pick(p q:F[X])(i:Bool):F[X]:=if i then p else q
theorem pair_zero{p q:F[X]}(g:p≠0)(a:IsCoprime p q)
  (f:Bool->F[X])(c:(f false).natDegree<p.natDegree)
  (zero:(∑ i,pick p q i*f i)=0):∀ i,f i=0:=by
 simp only[Fintype.sum_bool,pick,if_true,Bool.false_eq_true,if_false] at zero
 have d:p∣f false:=a.dvd_of_dvd_mul_left
  ⟨-f true,by linear_combination zero⟩
 have b:f false=0:=by
  by_contra e
  exact(not_le_of_gt c) (natDegree_le_of_dvd d e)
 rw[b,mul_zero,add_zero] at zero
 rintro(_|_)
 ·exact b
 ·exact(mul_eq_zero.mp zero).resolve_left g
def aIM(p q u v:F[X])(k:ℕ)(i:Bool×Bool×Fin (k+1)):F[X] :=
 pick p q i.1*pick u v i.2.1*Polynomial.X^i.2.2.val
def row{k:ℕ}(w:Fin (k+1)->F):F[X] := ∑ i,C (w i)*Polynomial.X^i.val
theorem arF{k:ℕ}(w:Fin (k+1)->F):(row w).natDegree<=k:=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact(natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
theorem row_zero{k:ℕ}(w:Fin (k+1)->F)(z:row w=0)(i:Fin (k+1)):w i=0:=by
 by_contra h
 have b:w≠0:=fun a=>h (congrFun a i)
 apply f4l (fun j:Fin (k+1)=>(Polynomial.X:F[X])^j.val)
  (fun j=>pow_ne_zero _ X_ne_zero) _ w b z
 intro l m a
 simpa only [natDegree_X_pow,Fin.val_inj] using a
theorem mHm{p q u v:F[X]}(k:ℕ)(l:p≠0)(o:u≠0)
  (h:IsCoprime p q)(n:IsCoprime u v)(c:v.natDegree<=u.natDegree)
  (b:k<u.natDegree)(du:u.natDegree+k<p.natDegree)
  (w:Bool×Bool×Fin (k+1)->F)(g:w≠0) :
  (∑ i,C (w i)*aIM p q u v k i)≠0:=by
 let r (i j:Bool):=row (fun t=>w (i,j,t))
 let f (i:Bool) := ∑ j,pick u v j*r i j
 have a:(f false).natDegree<=u.natDegree+k:=by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact c) (arF _)
 have d:(∑ i,C (w i)*aIM p q u v k i)=∑ i,pick p q i*f i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold aIM
  ring
 rw[d]
 intro z
 have e:=pair_zero l h f (a.trans_lt du) z
 apply g
 funext ⟨i,j,t⟩
 have m:=pair_zero o n (r i) ((arF _).trans_lt b) (e i)
 exact row_zero _ (m j) t
theorem iBN(S:Source F)(c k M:ℕ)
  (o:IsCoprime S.J S.e)(w:IsCoprime S.U (S.e^S.ℓ))
  (t:S.J≠0)(x:S.U≠0)
  (r:GQ S 1 0 c S.J)(q:GQ S 1 0 c S.e)
  (u:GQ S 0 S.ℓ 0 S.U)(v:GQ S 0 S.ℓ 0 (S.e^S.ℓ))
  (m:S.e.natDegree<=S.J.natDegree)(l:(S.e^S.ℓ).natDegree<=S.U.natDegree)
  (n:k<S.U.natDegree)(du:S.U.natDegree+k<S.J.natDegree)
  (h:3<=S.ℓ)(f:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (g:(c+k+1)*3<4*(k+1)):Pb S M:=by
 let P:=aIM S.J S.e S.U (S.e^S.ℓ) k
 have s (z):GQ S 1 S.ℓ (c+k) (P z):=by
  have a:GQ S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact r;exact q
  have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact u;exact v
  simpa [P,aIM] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val<=c+k by omega)
 have j (z):(P z).natDegree<=S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact m)
    (by unfold pick;split;exact le_rfl;exact l)
  ·rw[natDegree_X_pow];omega
 have d:(c+k+1)*3<Fintype.card (Bool×Bool×Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain⟨p,hp,dp,jS⟩:=atq S P 1 S.ℓ (c+k) 3 _ s j
  (mHm k t x o w l n du) h d
 exact⟨3,by decide,p,hp,dp.trans_lt f,jS⟩
end
section
structure Frame (S:Source F)(P D:ℕ)(h l p:F[X]):Prop where
 len:S.ℓ=P
 pow:∃ j,P=2^j
 jn:S.J≠0
 en:S.e≠0
 un:S.U≠0
 red:IsCoprime S.J S.e
 redU:IsCoprime S.U (S.e^S.ℓ)
 high:agF h
 low:agF l
 ej:S.J=h*S.e+p
 eu:S.U=l*S.e^S.ℓ+p^S.ℓ
 jd:S.J.natDegree=S.e.natDegree+D
 top:S.U.natDegree=max (P*S.e.natDegree+P/2) (P*p.natDegree)
variable {S:Source F}{P D:ℕ}{h l p:F[X]}
theorem Frame.pack(f:Frame S P D h l p){c:ℕ}
  (a:S.e.natDegree+max S.e.natDegree p.natDegree<=c) :
  GQ S 1 0 c S.J/\GQ S 1 0 c S.e /\
  GQ S 0 S.ℓ 0 S.U/\GQ S 0 S.ℓ 0 (S.e^S.ℓ):=by
 obtain⟨j,hj⟩:=f.pow
 exact⟨(jak S h p f.high f.ej).raise a,(jam S).raise
  ((Nat.add_le_add_left (le_max_left S.e.natDegree p.natDegree) _).trans a),
  jal S l p j (f.len.trans hj) f.low f.eu,iXA S j (f.len.trans hj)⟩
theorem Frame.ae1(f:Frame S P D h l p){d c T:ℕ}
  (g:S.e.natDegree=d)(yd:S.U.natDegree=P*d+T)
  (k:d+max d p.natDegree<=c) :
  abG S 1 0 c d D/\abG S 0 P 0 (P*d) T:=by
 obtain⟨a,b,c0,e⟩:=f.pack (c:=c) (by rwa [g])
 have j:=f.len
 rw[j] at c0 e
 exact⟨⟨⟨S.e,f.en,g,b⟩,⟨S.J,f.jn,by rw[f.jd,g],a⟩⟩,
  ⟨⟨_,pow_ne_zero P f.en,by rw[natDegree_pow,g],e⟩,⟨S.U,f.un,yd,c0⟩⟩⟩
theorem Frame.cPN(f:Frame S P D h l p)(c k M:ℕ)
  (n:S.e.natDegree+max S.e.natDegree p.natDegree<=c)
  (j:k<S.U.natDegree)(du:S.U.natDegree+k<S.J.natDegree)
  (m:3<=P)(g:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (d:(c+k+1)*3<4*(k+1)):Pb S M:=by
 obtain⟨a,b,c0,e⟩:=f.pack n
 exact iBN S c k M f.red f.redU f.jn f.un a b c0 e
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len,f.top];omega) j du
  (by rwa [f.len]) g d
theorem Frame.direct(f:Frame S P D h l p)(M:ℕ)(b:S.U.natDegree<=M) :
  Pb S M:=by
 refine⟨1,by decide,S.U,f.un,by omega,?_⟩
 intro R _ _ σ x y nil c a d
 rw[pow_one] at nil
 rw[nil,add_zero]
 exact a
theorem Frame.glc(f:Frame S 128 16384 h l p)(y:S.U.natDegree<=15104) :
  Pb S ((17408+S.U.natDegree)/3):=by
 by_cases a:S.U.natDegree<=8704
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.cPN 236 768 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
theorem Frame.gld(f:Frame S 256 8192 h l p)(y:S.U.natDegree<=7808) :
  Pb S ((8448+S.U.natDegree)/3):=by
 by_cases a:S.U.natDegree<=4224
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.cPN 60 192 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
end
end
end ProximityPrize.SubmissionBinaryLower.DE
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
variable [CharP F 2](η:BF64 →+* F)
def Gg(xs:List BF64)(n:ℕ):BF64:=xs[n]?.getD 0
theorem cK8(u:BF64)(xs:List BF64) :
  linear η (u::xs)=C (η u)*Polynomial.X+expand F 2 (linear η xs):=by
 have t:=u0T η C xs ((Polynomial.X:F[X])^2)
 exact congrArg (fun p=>C (η u)*Polynomial.X+p) t.symm
theorem uek(xs:List BF64)(n:ℕ) :
  (linear η xs).coeff (2^n)=η (Gg xs n):=by
 induction xs generalizing n with
 | nil=>simp[linear,leval,Gg]
 | cons u xs ih =>
  rw[cK8,coeff_add,coeff_C_mul,coeff_X]
  cases n with
  | zero =>
   rw[pow_zero,coeff_expand (by decide:0<(2:ℕ)),ite_eq_right (by decide:¬ (2:ℕ)∣1)]
   simp[Gg]
  | succ n =>
   have a:2^(n+1)≠(1:ℕ):=ne_of_gt (one_lt_pow₀ (by decide) (by omega))
   rw[ite_eq_right (by omega),mul_zero,zero_add,pow_succ,
    coeff_expand_mul (by decide:0<(2:ℕ)),ih]
   simp[Gg]
theorem ujC(xs:List BF64)(i:ℕ)(a:xs.length<=i+1) :
  (linear η xs).natDegree<=2^i:=by
 induction xs generalizing i with
 | nil=>simp[linear,leval]
 | cons u xs ih =>
  rw[cK8]
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·exact(natDegree_C_mul_le _ _).trans (by rw[natDegree_X];exact Nat.one_le_pow _ _ (by decide))
  rw[natDegree_expand]
  cases i with
  | zero =>
   have:xs=[]:=List.eq_nil_of_length_eq_zero (by simp only[List.length_cons] at a;omega)
   simp[this,linear,leval]
  | succ i =>
   rw[pow_succ]
   exact Nat.mul_le_mul_right _ (ih _ (by simp only[List.length_cons] at a;omega))
theorem Kt(xs:List BF64)(i:ℕ)(a:xs.length<=i+1)
  (b:Gg xs i≠0):(linear η xs).natDegree=2^i:=by
 refine le_antisymm (ujC η xs i a) (le_natDegree_of_ne_zero ?_)
 rw[uek]
 exact(map_ne_zero η).mpr b
theorem usv(xs:List BF64)(n:ℕ)(a:(linear η xs).coeff n≠0) :
  ∃ j,n=2^j:=by
 induction xs generalizing n with
 | nil=>simp[linear,leval] at a
 | cons u xs ih =>
  by_cases h:n=1
  ·exact⟨0,h⟩
  rw[cK8,coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega),
   mul_zero,zero_add,coeff_expand (by decide:0<(2:ℕ))] at a
  split at a
  ·obtain⟨j,hj⟩:=ih _ a
   exact⟨j+1,by rw[pow_succ,<-hj];omega⟩
  contradiction
end
section
def dot(i:ℕ)(w xs:List BF64):BF64 :=
 match w with
 | []=>0
 | a::w=>Ts.apU a (Gg xs i)+dot (i+1) w xs
variable (η:BF64 →+* F)
def acv(i:ℕ)(w:List BF64)(p:F[X]):F :=
 match w with
 | []=>0
 | a::w=>η a*p.coeff (2^i)+acv (i+1) w p
theorem aJP(i:ℕ)(w:List BF64):acv η i w 0=0:=by
 induction w generalizing i<;>simp_all [acv]
theorem awk(i:ℕ)(w:List BF64)(p q:F[X]) :
  acv η i w (p+q)=acv η i w p+acv η i w q:=by
 induction w generalizing i with
 | nil=>simp[acv]
 | cons a w ih=>rw[acv,acv,acv,ih,coeff_add];ring
theorem auM(i:ℕ)(w:List BF64)(z:F)(p:F[X]) :
  acv η i w (C z*p)=z*acv η i w p:=by
 induction w generalizing i with
 | nil=>simp[acv]
 | cons a w ih=>rw[acv,acv,ih,coeff_C_mul];ring
omit [Fintype ι] in
theorem esD(i:ℕ)(w:List BF64)(p:ι->F[X])(s:Finset ι) :
  acv η i w (∑ j∈s,p j) = ∑ j∈s,acv η i w (p j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[aJP]
 | @insert a s ne ih=>rw[Finset.sum_insert ne,Finset.sum_insert ne,awk,ih]
theorem aLq(i:ℕ)(w:List BF64)(p q:F[X])
  (b:∀ j,i<=j->j < i+w.length->p.coeff (2^j)=q.coeff (2^j)) :
  acv η i w p=acv η i w q:=by
 induction w generalizing i with
 | nil=>rfl
 | cons a w ih =>
  rw[List.length_cons] at b
  rw[acv,acv,b i le_rfl (by omega),ih (i+1)
   (fun j d c=>b j (by omega) (by omega))]
variable [CharP F 2]
theorem ui0(i:ℕ)(w xs:List BF64) :
  acv η i w (linear η xs)=η (dot i w xs):=by
 induction w generalizing i with
 | nil=>simp[dot,acv]
 | cons a w ih=>rw[dot,Ts.aqJ,acv,map_add,map_mul,uek,ih]
theorem ujc(n:ℕ)(xs:List BF64) :
  (linear η xs)^(2^n)=linear η (shift n xs):=by
 unfold linear
 rw[avk]
theorem recover[DecidableEq ι](n:ℕ)(w rows:ι->List BF64)(P:ι->F[X])
  (b:∀ i j,dot n (w i) (rows j)=if i=j then 1 else 0)
  (a:∀ i j k,n<=k->k< n+(w i).length->(P j).coeff (2^k) =
   (linear η (rows j)).coeff (2^k))
  (v:ι->F)(d:v≠0):(∑ j,C (v j)*P j)≠0:=by
 classical
 intro c
 apply d
 funext i
 have t:=congrArg (acv η n (w i)) c
 rw[aJP,esD,Finset.sum_eq_single i] at t
 ·rw[auM,aLq η n (w i) _ _ (a i i),ui0,b,
   ite_eq_left rfl,map_one,mul_one] at t
  exact t
 ·intro j _ e
  rw[auM,aLq η n (w i) _ _ (a i j),ui0,b,
   ite_eq_right (Ne.symm e),map_zero,mul_zero]
 simp
end
end
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open Fq
section
def aa5(p:F[X]):Prop := ∀ n:ℕ,0< n->p.coeff n≠0 -> ∃ j,n=2^j
variable [CharP F 2]
theorem ueW(η:BF64 →+* F)(xs:List BF64):aa5 (linear η xs) :=
 fun i _ a=>usv η xs i a
omit [CharP F 2] in
theorem u1C{p:F[X]}(d:p.natDegree<=2):aa5 p:=by
 intro i b a
 have:=le_natDegree_of_ne_zero a
 by_cases z:i=1
 ·exact⟨0,z⟩
 exact⟨1,by omega⟩
omit [CharP F 2] in
theorem aa5.add{p q:F[X]}(a:aa5 p)(b:aa5 q):aa5 (p+q):=by
 intro i c e
 rw[coeff_add] at e
 by_cases d:p.coeff i=0
 ·exact b i c (by simpa [d] using e)
 exact a i c d
theorem uiL(p:F[X])(j i:ℕ)(e:(p^(2^j)).coeff i≠0) :
  ∃ r:ℕ,i=r*2^j/\p.coeff r≠0:=by
 by_contra c
 apply e
 have b:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[b,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n a
 have d:n*2^j≠i:=fun u=>c ⟨n,u.symm,mem_support_iff.mp a⟩
 rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm d)]
theorem aa5.ad4{p:F[X]}(a:aa5 p)(j:ℕ):aa5 (p^(2^j)):=by
 intro i b c
 obtain⟨r,rfl,hr⟩:=uiL _ _ _ c
 obtain⟨s,hs⟩:=a r (Nat.pos_of_mul_pos_right b) hr
 exact⟨s+j,by rw[hs,pow_add]⟩
omit [CharP F 2] in
theorem iBI(P:ι->F[X])(v:ι->F)(sp:∀ i,aa5 (P i)) :
  aa5 (∑ i,C (v i)*P i):=by
 intro k b a
 rw[finsetSum_coeff] at a
 obtain⟨i,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
 rw[coeff_C_mul] at nz
 exact sp i k b (right_ne_zero_of_mul nz)
omit [CharP F 2] in
theorem cQh(S:Source F)(P:ι->F[X])(k m:ℕ)
  (sp:∀ i,aa5 (P i))
  (top:∀ i,(P i).natDegree<=2^(k+m))
  (c:∀ i,a5o S 1 (P i))
  (e:∀ v:ι->F,v≠0->(∑ i,C (v i)*P i)≠0)
  (o:m<Fintype.card ι):Pb S (2^k):=by
 let T:(ι->F)→ₗ[F] (Fin m->F) :=
  {toFun:=fun w j => ∑ i,w i*(P i).coeff (2^(k+j.val+1))
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum]}
 have A:∃ w:ι->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have f:Function.Injective T:=by
   rw[<- LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w z
   by_contra d
   exact h w d z
  have t:=LinearMap.finrank_le_finrank_of_injective f
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at t
  omega
 obtain⟨w,d,h⟩:=A
 let p := ∑ i,C (w i)*P i
 have n:p≠0:=e _ d
 have E:p.natDegree<=2^k:=by
  have b:p.natDegree<=2^(k+m) :=
   natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le _ _).trans (top i)
  by_contra! g
  have l:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr n
  obtain⟨j,hj⟩:=iBI P w sp p.natDegree (lt_of_le_of_lt (Nat.zero_le _) g) l
  rw[hj] at g b l
  have B:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp g
  have D:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp b
  apply l
  rw[show j=k+(j-k-1)+1 by omega]
  unfold p
  simp only[finsetSum_coeff,coeff_C_mul]
  exact congrFun h ⟨j-k-1,by omega⟩
 refine⟨1,by decide,p,n,by omega,?_⟩
 intro R _ _ σ x y nil q r s
 unfold p
 rw[map_sum]
 exact Finset.sum_eq_zero fun i _=>by rw[map_mul,c i R σ x y nil q r s,mul_zero]
end
section
variable {S:Source F}{P D:ℕ}{h l p:F[X]} [CharP F 2]
omit [CharP F 2] in
theorem normalize(f:Frame S P D h l p)(o:S.e.natDegree=0) :
  ∃ q:F[X],q.natDegree<=p.natDegree /\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree /\
   a5o S 1 (h+q)/\a5o S 1 (l+q^P):=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp o
 have c:z≠0:=by intro r;apply f.en;rw[<-hz,r,map_zero]
 let q:=C z⁻¹*p
 have n:C z*q=p:=by
  unfold q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ c,map_one,one_mul]
 have k:C z*(h+q)=S.J:=by rw[mul_add,n,hz,mul_comm,f.ej]
 have m:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,n,hz,mul_comm,f.eu,f.len]
 have zero {t:F}{a b:F[X]}(tn:t≠0)(eq:C t*a=b)
   (univ:a5o S 1 b):a5o S 1 a:=by
  intro R _ _ σ x y nil d g j
  have z:=univ R σ x y nil d g j
  rw[<-eq,map_mul] at z
  apply((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine⟨q,natDegree_C_mul_le _ _,by rw[<-k,natDegree_C_mul c],
  by rw[<-m,natDegree_C_mul (pow_ne_zero _ c)],zero c k ?_,zero (pow_ne_zero _ c) m ?_⟩
 ·intro R _ _ σ x y nil d g j
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact d
 ·intro R _ _ σ x y nil d g j
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact g
def orbit(a b:ℕ)(u v:F[X]):Fin (a+1) ⊕ Fin (b+1)->F[X]
 | .inl i=>u^(2^i.val)
 | .inr j=>v^(2^j.val)
def KT(a b:ℕ)(d c:List BF64):Fin (a+1) ⊕ Fin (b+1)->List BF64
 | .inl i=>shift i.val d
 | .inr j=>shift j.val c
theorem u1d(η:BF64 →+* F)(h g:List BF64)
  (a b k m s j:ℕ)(f:Frame S (2^j) D (linear η g) (linear η h) p)
  (C:S.e.natDegree=0)(A:p.natDegree<=2)
  (I:2^b*p.natDegree<2^s)
  (c:2^a*S.U.natDegree<=2^(k+m))(d:2^b*S.J.natDegree<=2^(k+m))
  (l:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1)->List BF64)
  (z:∀ i,s+(w i).length<=j)
  (o:∀ i t,dot s (w i) (KT a b h g t)=if i=t then 1 else 0) :
  Pb S (2^k):=by
 obtain⟨q,dq,dv,du,zv,zu⟩:=normalize f C
 let u:=linear η h+q^(2^j)
 let v:=linear η g+q
 apply cQh S (orbit a b u v) k m
 ·rintro(i|i)
  ·exact((ueW η h).add ((u1C (dq.trans A)).ad4 j)).ad4 _
  ·exact((ueW η g).add (u1C (dq.trans A))).ad4 _
 ·rintro(i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=a by omega))).trans c
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=b by omega))).trans d
 ·rintro(i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ o
  rintro i (t|t) n low high
  ·have E:n< j:=high.trans_le (z i)
   rw[orbit,KT,<-ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra B
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at B
   obtain⟨r,hr,_⟩:=uiL _ _ _ B
   have G:r≠0:=by intro H;rw[H,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^n).ne' hr
   have L:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero G)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) E
   omega
  ·rw[orbit,KT,<-ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<=b by omega)) dq) (I.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using l
end
end
end ProximityPrize.SubmissionBinaryLower.DE
end
section
namespace ProximityPrize.SubmissionBinaryLower.hDM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl Hv
open scoped BigOperators
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private def word(i:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 (2^i))
private theorem w6(i:ℕ)(b:i<64) :
  BF64.toQuot (word i)=AdjoinRoot.mk BF64.basePoly (X^i):=by
 have a:=BinaryField.toPoly_one_shiftLeft (w:=64) i b
 rw[Nat.shiftLeft_eq,one_mul] at a
 unfold BF64.toQuot BF64.toPolyBF64 word
 rw[BF64.toBitVec_ofBitVec]
 exact congrArg (AdjoinRoot.mk BF64.basePoly) a
private theorem S3(i:ℕ)(a:i<64):word 1^i=word i:=by
 apply BF64.toQuot_injective
 rw[BF64.toQuot_npow,w6 _ a,w6 1 (by decide),pow_one,map_pow]
private theorem y0e(k:ℕ)(h:0<k)(w:k<=21) :
  word 1^(2^k)≠word 1:=by
 intro t
 let ι:=AdjoinRoot.mk BF64.basePoly
 have g:ι X^(2^k)=ι X:=by
  have b:=congrArg BF64.toQuot t
  rw[BF64.toQuot_npow,w6 1 (by decide),pow_one] at b
  exact b
 have r (p:(ZMod 2)[X]):ι p^(2^k)=ι p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
   rw[map_add,add_pow_char_pow _ _ 2 k,hp,hq]
  | monomial n c =>
   have o:c=0\/c=1:=by
    have x:=c.val_lt
    have u:c.val=0\/c.val=1:=by omega
    have e:=ZMod.natCast_zmod_val c
    rcases u with j|j
    ·left;simpa [j] using e.symm
    ·right;simpa [j] using e.symm
   rw[<- C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_pow,pow_right_comm (ι X),g]
   rcases o with rfl|rfl<;>simp
 have m (a:BF64):a^(2^k)=a:=by
  apply BF64.toQuot_injective
  rw[BF64.toQuot_npow]
  exact r (BF64.toPolyBF64 a)
 let p:BF64[X]:=X^(2^k)-X
 have f:1<2^k:=one_lt_pow₀ (by decide) h.ne'
 have v:p≠0:=X_pow_sub_X_ne_zero f
 have l:(Finset.univ:Finset BF64)⊆p.roots.toFinset:=by
  intro a _
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots v]
  simp[IsRoot,p,m]
 have d:=(Finset.card_le_card l).trans
  (p.roots.toFinset_card_le.trans (card_roots' p))
 rw[Finset.card_univ,BF64.card_bf64] at d
 have s:p.natDegree=2^k:=natDegree_X_pow_sub_X f
 rw[s] at d
 exact(Nat.not_lt_of_ge d) (Nat.pow_lt_pow_right (by decide) (by omega))
private noncomputable def y8:K:=algebraMap BF64 K (word 1)
private theorem J0(i:ℕ)(b:i<=20):jF.eval (y8^i)=0:=by
 have h:2^i<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
 have a:y8^i=BinaryIRSProfile.domain ⟨2^i,h⟩:=by
  unfold y8
  rw[<- map_pow,S3 i (by omega)]
  rfl
 rw[a]
 exact ujw _
private theorem S4(i:ℕ)(h:i<21):y8^(2^21)≠y8^(2^i):=by
 intro b
 have a (j:ℕ)(u v:K)(e:u^(2^j)=v^(2^j)):u=v:=by
  induction j with
  | zero=>simpa using e
  | succ j ih =>
   rw[pow_succ,pow_mul,pow_mul] at e
   exact ih (frobenius_inj K 2 e)
 have r:(y8^(2^(21-i)))^(2^i)=y8^(2^i):=by
  rw[<- pow_mul,<- pow_add,Nat.sub_add_cancel h.le,b]
 have u:=a i _ _ r
 unfold y8 at u
 rw[<- map_pow] at u
 exact y0e (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)
private theorem y1b(p:K[X])(z:K)(n i:ℕ)
  (d:aSD p)(b:p.natDegree=2^n)(a:p.eval (z^i)=0) :
  ∑ j∈Finset.range (n+1),p.coeff (2^j)*(z^(2^j))^i=0:=by
 classical
 have f:StrictMono (fun j:ℕ=>(2:ℕ)^j) :=
  fun _ _ h=>Nat.pow_lt_pow_right (by decide) h
 have g:p.support⊆(Finset.range (n+1)).image (fun j:ℕ=>(2:ℕ)^j):=by
  intro u l
  have e:=mem_support_iff.mp l
  obtain⟨j,rfl⟩:=d u e
  have c:=le_natDegree_of_ne_zero e
  rw[b] at c
  have k:j<n+1:=Nat.lt_succ_of_le (f.le_iff_le.mp c)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr k,rfl⟩
 rw[eval_eq_sum] at a
 unfold Polynomial.sum at a
 rw[Finset.sum_subset g,Finset.sum_image f.injective.injOn] at a
 ·simpa only [pow_right_comm z i] using a
 ·intro n _ m
  simp only[notMem_support_iff.mp m,zero_mul]
private theorem y1c(f:K[X])(z:K)(b:aSD f)
  (deg:f.natDegree=2^21)(a:∀ i:ℕ,i<=20->f.eval (z^i)=0)(p:K[X])(g:p.natDegree<=20) :
  ∑ j∈Finset.range (21+1),f.coeff (2^j)*p.eval (z^(2^j))=0:=by
 simp only[eval_eq_sum_range,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro i c
 have d:i<=20:=by have:=Finset.mem_range.mp c;omega
 have e:=congrArg (fun z=>p.coeff i*z) (y1b f z 21 i b deg (a i d))
 simp only[Finset.mul_sum,mul_zero] at e
 rw[<- e]
 apply Finset.sum_congr rfl
 intro j _
 ring
private theorem spectrum(f:K[X])(z:K)(g:aSD f)
  (deg:f.natDegree=2^21)(b:∀ i:ℕ,i<=20->f.eval (z^i)=0)
  (c:∀ i:ℕ,i<21->z^(2^21)≠z^(2^i))(j:ℕ)(x:j<=21):f.coeff (2^j)≠0:=by
 classical
 have d:f.coeff (2^21)≠0:=by
  have n:f≠0:=by
   intro u
   have:=deg
   rw[u,natDegree_zero] at this
   omega
  rw[show (2:ℕ)^21=f.natDegree from deg.symm]
  exact leadingCoeff_ne_zero.mpr n
 by_cases t:j=21
 ·exact t ▸ d
 have h:j∈Finset.range 21:=Finset.mem_range.mpr (by omega)
 intro a
 let s:=(Finset.range 21).erase j
 let q (k:ℕ):K[X]:=X-C (z^(2^k))
 let p := ∏ k∈s,q k
 have v:p.natDegree<=20:=by
  refine(natDegree_prod_le s q).trans ?_
  simp only[q,natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,s,
   Finset.card_erase_of_mem h,Finset.card_range]
  decide
 have r:=y1c f z g deg b p v
 rw[Finset.sum_eq_single_of_mem 21 (by decide)] at r
 ·apply(mul_ne_zero d _) r
  unfold p
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k e
  have w:=Finset.mem_range.mp (Finset.mem_erase.mp e).2
  simpa [q] using sub_ne_zero.mpr (c k w)
 ·intro k e y
  by_cases o:k=j
  ·rw[o,a,zero_mul]
  have m:k∈s:=Finset.mem_erase.mpr ⟨o,Finset.mem_range.mpr (by
   have:=Finset.mem_range.mp e
   omega)⟩
  have l:p.eval (z^(2^k))=0:=by
   unfold p
   rw[eval_prod]
   exact Finset.prod_eq_zero m (by simp[q])
  rw[l,mul_zero]
def allCoeffs(f:K[X]):Prop := ∀ j:ℕ,j<=21->f.coeff (2^j)≠0
private theorem ioJ(f:K[X])(a:aSD f)(d:f.natDegree=2^21)
  (r:∀ i:ℕ,i<=20->f.eval (y8^i)=0):allCoeffs f :=
 spectrum f y8 a d r S4
theorem l1k:allCoeffs jF :=
 ioJ jF (Eq.mp (congrArg aSD upX)
  (uzT 21 le_rfl).1) UZ J0
end ProximityPrize.SubmissionBinaryLower.hDM
end
end UnitGroupOfLocatorSpectrum6422
section UnitGroupOfTerminalJetRank9144
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open Fq
section
variable {P:ℕ}{E p q f g:F[X]}
structure Pattern (P:ℕ)(E p f:F[X]):Prop where
 sparse:aa5 f
 at_off: ∀ i,¬ P∣i->p.coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
theorem Pattern.add(a:Pattern P E p f)(b:Pattern P E q g):
  Pattern P E (p+q) (f+g):=by
 refine⟨a.sparse.add b.sparse,?_⟩
 intro i c
 rw[coeff_add,coeff_add,a.at_off i c,b.at_off i c,mul_add]
theorem Pattern.scale(a:Pattern P E p f)(z:F):
  Pattern P E (C z*p) (C z*f):=by
 constructor
 ·intro i b c
  rw[coeff_C_mul] at c
  exact a.sparse i b (right_ne_zero_of_mul c)
 intro i b
 rw[coeff_C_mul,coeff_C_mul,a.at_off i b,mul_left_comm]
theorem Pattern.degree(a:Pattern P E p f)(i:ℕ)(b:p.natDegree=E.natDegree+i)
  (d:0 < i)(e: ¬ P∣i): ∃ t,i=2^t:=by
 have g:p≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 have c:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr g
 rw[b,a.at_off i e] at c
 exact a.sparse i d (right_ne_zero_of_mul c)
theorem Pattern.skip(a:Pattern P E p f)(u v:ℕ)
  (cap:p.natDegree<E.natDegree+v)
  (b: ∀ i:ℕ,u < i->i<v -> ¬P∣i/\¬∃ j,i=2^j):
  p.natDegree<=E.natDegree+u:=by
 by_contra! h
 obtain⟨np,nj⟩:=b (p.natDegree-E.natDegree) (by omega) (by omega)
 exact nj (a.degree _ (by omega) (by omega) np)
theorem Pattern.cancel(a:Pattern P E p f)(b:Pattern P E q g)
  (u v:ℕ)(cap:p.natDegree<=E.natDegree+v)(c:q.natDegree=E.natDegree+v)
  (m:0< v)(d: ∀ i:ℕ,u < i->i<v -> ¬P∣i/\¬∃ j,i=2^j):
  ∃ z,(p+C z*q).natDegree<=E.natDegree+u:=by
 let z:= -p.coeff (E.natDegree+v)/q.leadingCoeff
 refine⟨z,(a.add (b.scale z)).skip u v ?_ d⟩
 have le:(p+C z*q).natDegree<=E.natDegree+v:=
  (natDegree_add_le _ _).trans (max_le cap ((natDegree_C_mul_le _ _).trans c.le))
 by_contra! h
 have e:(p+C z*q).natDegree=E.natDegree+v:=by omega
 have n:p+C z*q≠0:=by intro k;rw[k,natDegree_zero] at e;omega
 have l:(p+C z*q).coeff (p+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply l
 have o:q≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 rw[e,coeff_add,coeff_C_mul,show q.coeff (E.natDegree+v)=q.leadingCoeff by rw[<-c];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr o),add_neg_cancel]
variable [CharP F 2]
theorem a5k(E:F[X])(j i:ℕ)(b: ¬ 2^j∣i):(E^(2^j)).coeff i=0:=by
 by_contra a
 obtain⟨r,h,_⟩:=uiL _ _ _ a
 exact b ⟨r,by rwa [Nat.mul_comm]⟩
theorem fuA(e f:F[X])(j:ℕ)(g:aa5 f):
  Pattern (2^j) (e^(2^j)) (e^(2^j)*f) f:=by
 let E:=e^(2^j)
 have b:2^j∣E.natDegree:=by rw[show E.natDegree=2^j*e.natDegree from natDegree_pow _ _];exact dvd_mul_right _ _
 refine⟨g,?_⟩
 intro i q
 change (E*f).coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
 rw[coeff_mul,Finset.sum_eq_single (E.natDegree,i)]
 ·rfl
 ·rintro⟨u,v⟩ mem ne
  have o:u+v=E.natDegree+i:=Finset.mem_antidiagonal.mp mem
  change E.coeff u*f.coeff v=0
  by_cases c:E.coeff u=0
  ·rw[c,zero_mul]
  by_cases d:f.coeff v=0
  ·rw[d,mul_zero]
  have w:u<E.natDegree:=by
   have:=le_natDegree_of_ne_zero c
   by_contra! h
   apply ne
   exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  obtain⟨r,hr,_⟩:=uiL _ _ _ c
  have l:2^j∣u:=⟨r,by rwa [Nat.mul_comm]⟩
  have n:2^j∣E.natDegree-u:=Nat.dvd_sub b l
  have t:=Nat.le_of_dvd (show 0< E.natDegree-u by omega) n
  obtain⟨k,hk⟩:=g v (by omega) d
  have p:j<=k:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (by omega)
  have s:2^j∣v:=by rw[hk];exact pow_dvd_pow _ p
  have m:=dvd_add l s
  rw[o] at m
  exact False.elim (q ((Nat.dvd_add_right b).mp m))
 ·intro a
  exact False.elim (a (Finset.mem_antidiagonal.mpr rfl))
end
section
variable {S:Source F}{P D r:ℕ}{h l p:F[X]} [CharP F 2]
def denom(S:Source F)(r:ℕ):=(S.e^S.ℓ)^r
def LS(S:Source F)(r i:ℕ):=(S.e^S.ℓ)^(r-i)*S.U^i
omit [CharP F 2] in
theorem bhP(S:Source F)(r:ℕ):
  (denom S r).natDegree=r*(S.ℓ*S.e.natDegree):=by
 rw[denom,natDegree_pow,natDegree_pow]
omit [CharP F 2] in
theorem bOT(S:Source F)(r:ℕ)(a:S.e≠0):denom S r≠0:=
 pow_ne_zero _ (pow_ne_zero _ a)
omit [CharP F 2] in
theorem Frame.cTF(f:Frame S P D h l p){T i r:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T)(a:i<=r):
  (LS S r i).natDegree=(denom S r).natDegree+i*T:=by
 rw[LS,natDegree_mul (pow_ne_zero _ (pow_ne_zero _ f.en)) (pow_ne_zero _ f.un),natDegree_pow,
  natDegree_pow,natDegree_pow,dt,bhP,f.len,Nat.mul_add,<- Nat.add_assoc,<- Nat.add_mul,
  Nat.sub_add_cancel a]
omit [CharP F 2] in
theorem Frame.cuM(f:Frame S P D h l p){i r:ℕ}(a:i<=r):
  GQ S 0 (r*S.ℓ) 0 (LS S r i):=by
 obtain⟨_,_,u,e⟩:=f.pack le_rfl
 have t:=(e.pow (r-i)).mul (u.pow i)
 rw[Nat.mul_zero,Nat.mul_zero,zero_add,<-Nat.add_mul,Nat.sub_add_cancel a] at t
 exact t
omit [CharP F 2] in
theorem Frame.bF1(f:Frame S P D h l p)(r:ℕ):
  GQ S 0 (r*S.ℓ) 0 (denom S r):=by
 obtain⟨_,_,_,e⟩:=f.pack le_rfl
 simpa [denom] using e.pow r
theorem Frame.pattern(f:Frame S P D h l p){q:F[X]}(a:aa5 q)(r:ℕ):
  Pattern P (denom S r) (denom S r*q) q:=by
 obtain⟨j,hj⟩:=f.pow
 unfold denom
 rw[f.len,hj,<-pow_mul,Nat.mul_comm,pow_mul]
 exact fuA _ _ _ a
theorem Frame.bYU(f:Frame S P D h l p)(m:aa5 l)(i r:ℕ)(c:2^i<=r):
  Pattern P (denom S r) (LS S r (2^i)) (l^(2^i)):=by
 let V:=(S.e^(r-2^i))*p^(2^i)
 have b:LS S r (2^i)=denom S r*l^(2^i)+V^S.ℓ:=by
  unfold LS denom V
  rw[f.eu,add_pow_char_pow _ _ 2,mul_pow,mul_add,mul_pow]
  congr 1
  ·rw[mul_left_comm _ (l^(2^i)),<-pow_add,Nat.sub_add_cancel c,mul_comm]
  ·rw[<-pow_mul S.e,<-pow_mul p,<-pow_mul S.e,<-pow_mul p,Nat.mul_comm S.ℓ,
    Nat.mul_comm S.ℓ]
 rw[b]
 have zero:Pattern P (denom S r) (V^S.ℓ) 0:=by
  refine⟨fun i _ d=>False.elim (d (coeff_zero _)),?_⟩
  intro k g
  rw[coeff_zero,mul_zero]
  obtain⟨j,hj⟩:=f.pow
  rw[f.len,hj]
  apply a5k
  rw[bhP,f.len,<-hj]
  have a:P∣r*(P*S.e.natDegree):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact fun z=>g ((Nat.dvd_add_right a).mp z)
 simpa only [add_zero] using (f.pattern (m.ad4 i) r).add zero
def Offset(S:Source F)(P r:ℕ)(h:F[X])(η:BF64 →+* F)
  (w:List BF64)(v:ℕ):Prop:=
 ∃ q g:F[X],GQ S 0 (r*S.ℓ) 0 q /\
  Pattern P (denom S r) (denom S r*h+q) g/\acv η 6 w g=1 /\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F}{w:List BF64}
theorem Frame.start(f:Frame S P D h l p)(sh:aa5 h)
  (a:h.natDegree<=D)(b:acv η 6 w h=1)(r:ℕ):Offset S P r h η w D:=by
 have z:GQ S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.bF1 r).scale 0
 refine⟨0,h,z,by simpa using f.pattern sh r,b,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left a _)
theorem Frame.reduce(f:Frame S P D h l p)(s:aa5 l){T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T)(i:ℕ)(c:2^i<=r)
  (b:acv η 6 w (l^(2^i))=0)
  (u:ℕ)(n:Offset S P r h η w v)(t:v=2^i*T)(o:0< v)
  (k: ∀ m:ℕ,u < m->m<v -> ¬P∣m/\¬∃ j,m=2^j):
  Offset S P r h η w u:=by
 obtain⟨q,g,z,pt,rd,d⟩:=n
 obtain⟨a,da⟩:=pt.cancel (f.bYU s i r c) u v d (by rw[t,f.cTF dt c]) o k
 let Q:=LS S r (2^i)
 refine⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.cuM c).scale a),?_,?_,?_⟩
 ·rw[<-add_assoc]
  exact pt.add ((f.bYU s i r c).scale a)
 ·rw[awk,rd,auM,b,mul_zero,add_zero]
 rw[<-add_assoc]
 exact da
end
section
variable {S:Source F}{P D r:ℕ}{h l p:F[X]}{η:BF64 →+* F}{w:List BF64}
theorem Frame.finish(f:Frame S P D h l p){d c v:ℕ}
  (n:S.e.natDegree=d)(W:d+max d p.natDegree<=c)(pd:p.natDegree<64)
  (len:2^(6+w.length)<=P)(t:Offset S P r h η w v):
  ∃ T:ℕ,64<=T/\T<=v/\Offset S P r h η w T/\abG S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=t
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=bOT S r f.en
 have o:E.natDegree=r*(P*d):=by unfold E;rw[bhP,f.len,n]
 have s:E.natDegree+64<=H.natDegree:=by
  by_contra! sm
  have B:acv η 6 w g=acv η 6 w 0:=by
   apply aLq
   intro i Q L
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) L).trans_le len
   have U: ¬P∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have F:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) Q
   have j:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have I:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ U).symm.trans j
   rw[coeff_zero]
   exact(mul_eq_zero.mp I).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,aJP] at B
  exact one_ne_zero B
 let T:=H.natDegree-E.natDegree
 have C:H.natDegree=E.natDegree+T:=by unfold T;omega
 have y:64<=T:=by omega
 have x:T<=v:=by change H.natDegree<=E.natDegree+v at dg;omega
 have M:H≠0:=by intro z;rw[z,natDegree_zero] at s;omega
 obtain⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [n])
 have k:GQ S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.bF1 r)
 have G:GQ S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.bF1 r)).add (b.mul z)
 have j:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have O:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have A:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en M,C,n,o,add_assoc]
  have R:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[A,o];omega)
  rw[O,natDegree_add_eq_left_of_natDegree_lt R,A]
 have V:S.J*E+S.e*q≠0:=by intro N;rw[N,natDegree_zero] at j;omega
 exact⟨T,y,x,⟨q,g,z,pt,rd,C.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,n,o],k⟩,⟨_,V,j,G⟩⟩
theorem Offset.skip{u v:ℕ}(a:Offset S P r h η w u)(k:ℕ)(c:u<v)
  (b: ∀ i:ℕ,k < i->i<v -> ¬P∣i/\¬∃ j,i=2^j):
  Offset S P r h η w k:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=a
 exact⟨q,g,z,pt,rd,pt.skip k v (by omega) b⟩
theorem axy(j n:ℕ)(b:2^j< n)(a:n<2^(j+1)): ¬∃ k,n=2^k:=by
 rintro⟨k,rfl⟩
 have c:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp b
 have d:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp a
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.DE
namespace ProximityPrize.SubmissionBinaryLower.Fq
section
def aWn:List BF64:=[1]
def aFW:List BF64:=[1,1]
def aML:List BF64:=[iU 6,iU 7,1]
def aFX:List BF64:=[iU 1904,iU 1548,iU 381,1]
def aJz:List BF64:=[iU 30419859456,iU 27809084160,iU 6135330512,iU 18316753,1]
def aCo:List BF64:=[iU 1533272304770073351,iU 103305291311649679,iU 7687011337457426497,iU 9192572503742112210,iU 78557346251526426,1]
def aK1:List BF64:=[iU 8082901515824908461,iU 8411361461811078654,iU 4147841926976322668,iU 16905172120623725193,iU 12735358925425854934,iU 7431262616447541857,1]
def bbV:List BF64:=[iU 4494045605308662029,iU 11520393538212395580,iU 7908486897267085457,iU 2695522778342234391,iU 3421031671028312427,iU 7409353084257561769,iU 11582385761670690676,1]
def bgD:List BF64:=[iU 11413142841845810823,iU 214351762891557437,iU 17873194558131495888,iU 11158350403482137945,iU 14162885527222807266,iU 3267973499480805527,iU 16203697497785486886,iU 17817230379496386145,1]
def bls:List BF64:=[iU 10598090699975332290,iU 18105347969565202227,iU 17509450374764392125,iU 12578146936490840567,iU 10557364173708827712,iU 12715224032380860866,iU 10797328473612551284,iU 18141671682616421138,iU 8702438362868904798,1]
def baq:List BF64:=[iU 14400603660733779718,iU 15362146307057933256,iU 15960362633929844119,iU 16040228642061596701,iU 15071195108749372719,iU 12677146134169291425,iU 1919572140671328393,iU 8508850989760165611,iU 315557079813518740,iU 509610092054269245,1]
def bi7:List BF64:=[iU 6369053641622060632,iU 12076952632995482150,iU 10024098003928391112,iU 9198098855339669744,iU 17881693255521803399,iU 13752391425422827994,iU 1856388926644683209,iU 9893039230869353376,iU 5343337307371983018,iU 13752591161681557222,iU 3010341583130146879,1]
def bi8:List BF64:=[iU 13958970840958324506,iU 14452343411207679282,iU 1959204006823611103,iU 10494381554299002972,iU 12806483002541497230,iU 1879742994708261775,iU 12957556927362029739,iU 7000665234330452377,iU 17189441355550034267,iU 11737275356417023374,iU 1773068058204240883,iU 12543973014194065087,1]
def bor:List BF64:=[iU 2029616277824431285,iU 15689643881225539146,iU 5693517096329992207,iU 7443701055863270305,iU 2792350792995479463,iU 17212515186669583766,iU 18100193324887785935,iU 9150440186579064160,iU 16718203955466287220,iU 5322065399352068668,iU 18165438092400619020,iU 514332157307040168,iU 18080212903196492322,1]
def beG:List BF64:=[iU 14733230185044346327,iU 9655801833055180817,iU 10793861410544600966,iU 563004673113409588,iU 3541184719603316663,iU 6958121944987110674,iU 11115506028018300973,iU 12103947439220740029,iU 17437339266421696411,iU 3868916483673396240,iU 8651298458226624720,iU 5085166910206715989,iU 3963993546129209055,iU 8768890974736005777,1]
def beH:List BF64:=[iU 3981269906402950602,iU 6410053944490618341,iU 3756163618189535549,iU 8238331442153114707,iU 6426672194077314177,iU 15859843038896686420,iU 8575714203647768437,iU 8812780527708696277,iU 11040849165795259729,iU 9558539547652589955,iU 3309819776168868271,iU 9697636618487748998,iU 5473749555007124937,iU 14659743886123414967,iU 10936374010307246512,1]
def beI:List BF64:=[iU 16749715753108944004,iU 7125617587801640351,iU 10470140405725275376,iU 2429411310876277489,iU 13669941536187947646,iU 17381671625218640244,iU 3428628984698970299,iU 3687534137466113599,iU 10669170766275314514,iU 2272687231056014473,iU 2704617401529973092,iU 4579221471341015441,iU 5743121476547604,iU 3702636453839885914,iU 13275620472104040542,iU 8109391362595514283,1]
def bi9:List BF64:=[iU 15656144350545587789,iU 13941439539260576331,iU 5002638415470945780,iU 1294058187733085994,iU 16726191700189487371,iU 1986420089198067905,iU 12414231945004860043,iU 14315113135104106232,iU 10297777631026187899,iU 3253808007357470316,iU 15303560412598935730,iU 2461910510120803523,iU 9140042731886671008,iU 6479340233378305162,iU 7132315237002585199,iU 8801369605752617435,iU 13811537341064712856,1]
def beJ:List BF64:=[iU 5963063623333559788,iU 16419245744866615015,iU 2313013035241500951,iU 13277580284254558291,iU 18434572360764374093,iU 4851981926986019926,iU 6119772294421630772,iU 3578271973692083124,iU 11614196720392925942,iU 8070376711067890422,iU 10529706033013838029,iU 6806336315821699219,iU 2562144756806975405,iU 5038068030390307200,iU 4164367719846564780,iU 14022333298062655364,iU 601331450684500834,iU 7452311602180708332,1]
def beK:List BF64:=[iU 9188627696992468290,iU 15340223814845320457,iU 10834927838459367259,iU 17277953761293497953,iU 16529592719993706977,iU 9700299658588138421,iU 5565388708702808298,iU 10236433117890301738,iU 3869960354251434154,iU 1307621175569103373,iU 1408716655646801786,iU 5560503858298184282,iU 2392824774371622432,iU 10321889436833259699,iU 6961008085346700738,iU 6948250732538126480,iU 13069798061295336177,iU 8990707661381971966,iU 7807835037182997933,1]
def bBX:List BF64:=[iU 10185376044976570752,iU 9160941323006294454,iU 16547543400843088402,iU 106602000497913879,iU 14493706663989274147,iU 4102896597711767804,iU 9300223575920129591,iU 10819353238405902985,iU 13281543955164690844,iU 7975515722424030256,iU 17140831321725677954,iU 16279958584788430071,iU 132799513927117985,iU 8930460950034584093,iU 2427268304193400751,iU 18120898058865972733,iU 4317989963520185477,iU 12864693086808891101,iU 8730925590927394557,iU 8796516582619760833,1]
def aou:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859,iU 92055202510182831,iU 14619036158785730155,iU 8715049325907750616,iU 16336333877416100037,iU 10046333881028348734,iU 15908475332331498620,iU 1673245721951494787,iU 8665242945492413732,iU 931014807260493374,iU 12405523380544489564,1]
theorem jUB:succ aWn (iU (2^0))=aFW:=by decide+kernel
theorem jUC:succ aFW (iU (2^1))=aML:=by decide+kernel
theorem jUD:succ aML (iU (2^2))=aFX:=by decide+kernel
theorem jUE:succ aFX (iU (2^3))=aJz:=by decide+kernel
theorem jUF:succ aJz (iU (2^4))=aCo:=by decide+kernel
theorem jUG:succ aCo (iU (2^5))=aK1:=by decide+kernel
theorem dN0:succ aK1 (iU (2^6))=bbV:=by decide+kernel
theorem jUH:succ bbV (iU (2^7))=bgD:=by decide+kernel
theorem jUI:succ bgD (iU (2^8))=bls:=by decide+kernel
theorem jUJ:succ bls (iU (2^9))=baq:=by decide+kernel
theorem jcy:succ baq (iU (2^10))=bi7:=by decide+kernel
theorem jcz:succ bi7 (iU (2^11))=bi8:=by decide+kernel
theorem jcA:succ bi8 (iU (2^12))=bor:=by decide+kernel
theorem jcB:succ bor (iU (2^13))=beG:=by decide+kernel
theorem jcC:succ beG (iU (2^14))=beH:=by decide+kernel
theorem jcD:succ beH (iU (2^15))=beI:=by decide+kernel
theorem jcE:succ beI (iU (2^16))=bi9:=by decide+kernel
theorem jcF:succ bi9 (iU (2^17))=beJ:=by decide+kernel
theorem jcG:succ beJ (iU (2^18))=beK:=by decide+kernel
theorem jcH:succ beK (iU (2^19))=bBX:=by decide+kernel
theorem jcI:succ bBX (iU (2^20))=aou:=by decide+kernel
theorem by2:apX 21=aou:=by
 have zero:apX 0=aWn:=rfl
 have m:apX 1=aFW:=by rw[apX,zero,jUB]
 have n:apX 2=aML:=by rw[apX,m,jUC]
 have o:apX 3=aFX:=by rw[apX,n,jUD]
 have p:apX 4=aJz:=by rw[apX,o,jUE]
 have q:apX 5=aCo:=by rw[apX,p,jUF]
 have r:apX 6=aK1:=by rw[apX,q,jUG]
 have s:apX 7=bbV:=by rw[apX,r,dN0]
 have t:apX 8=bgD:=by rw[apX,s,jUH]
 have u:apX 9=bls:=by rw[apX,t,jUI]
 have v:apX 10=baq:=by rw[apX,u,jUJ]
 have a:apX 11=bi7:=by rw[apX,v,jcy]
 have b:apX 12=bi8:=by rw[apX,a,jcz]
 have c:apX 13=bor:=by rw[apX,b,jcA]
 have d:apX 14=beG:=by rw[apX,c,jcB]
 have e:apX 15=beH:=by rw[apX,d,jcC]
 have f:apX 16=beI:=by rw[apX,e,jcD]
 have g:apX 17=bi9:=by rw[apX,f,jcE]
 have h:apX 18=beJ:=by rw[apX,g,jcF]
 have j:apX 19=beK:=by rw[apX,h,jcG]
 have k:apX 20=bBX:=by rw[apX,j,jcH]
 have l:apX 21=aou:=by rw[apX,k,jcI]
 exact l
end
section
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def Qm:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983]
theorem uqC:Qm.length<=8+1/\Gg Qm 8≠0:=by decide+kernel
def Os:List BF64:=[iU 7749400760350612682,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
theorem aUk:Os.length<=12+1/\Gg Os 12≠0:=by decide+kernel
private theorem y1t:aou=plus Qm (shift 9 Os):=by decide+kernel
theorem aRl:jF=linear emb Qm+(linear emb Os)^(2^9):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,y1t,afO,avk,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Lo" => (linear η Qm)
local notation "Hi" => (linear η Os)
section
private def w7:List BF64:=[iU 3749696054181710260,iU 7573532065838105382,iU 12873321131225831073]
private theorem wH7:acv η 6 w7 Hi=1:=by
 rw[ui0,show dot 6 w7 Os=1 by decide+kernel,map_one]
private theorem X9:acv η 6 w7 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 0 Qm)=0 by decide+kernel,map_zero]
private theorem E4:acv η 6 w7 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 1 Qm)=0 by decide+kernel,map_zero]
theorem lN7(f:Frame S 512 4096 Hi Lo p){d c:ℕ}
  (n:S.e.natDegree=d)(k:d+max d p.natDegree<=c)(o:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\(V<=1984\/2112<=V/\V<=3584)/\abG S 1 (2*512) c (d+2*(512*d)) V:=by
 have s:(Hi).natDegree<=4096:=ujC η Os 12 (by decide)
 have t:=f.start (ueW η Os) s (wH7 η) 2
 have j:=f.reduce (ueW η Qm) dt 1 (by decide)
  (E4 η) 3584 t (by decide) (by decide) (by
   intro m g b
   exact⟨by omega,axy 11 m (by omega) b⟩)
 by_cases q:Offset S 512 2 Hi η w7 2048
 ·have h:=f.reduce (ueW η Qm) dt 0 (by decide)
    (X9 η) 1984 q (by decide) (by decide) (by
     intro m g b
     exact⟨by omega,axy 10 m (by omega) b⟩)
  obtain⟨V,l,u,_,a⟩:=f.finish n k o (by decide) h
  exact⟨V,l,Or.inl u,a⟩
 obtain⟨V,l,u,off,a⟩:=f.finish n k o (by decide) j
 refine⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! r
 exact q (off.skip 2048 r (by
  intro m g b
  exact⟨by omega,axy 11 m g (by omega)⟩))
theorem lN8(f:Frame S 512 4096 Hi Lo p){d c:ℕ}
  (h:S.e.natDegree=d)(g:d+max d p.natDegree<=c)(n:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64<=V/\V<=4032/\abG S 1 (1*512) c (d+1*(512*d)) V:=by
 have j:(Hi).natDegree<=4096:=ujC η Os 12 (by decide)
 have o:=f.start (ueW η Os) j (wH7 η) 1
 have b:=f.reduce (ueW η Qm) dt 0 (by decide)
  (X9 η) 4032 o (by decide) (by decide) (by
   intro m q k
   exact⟨by omega,axy 11 m (by omega) k⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish h g n (by decide) b
 exact⟨V,l,by omega,a⟩
end
section
private theorem y0j(f:Frame S 512 4096 Hi Lo p)
  (c:2<=S.e.natDegree)(b:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+256):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 255 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0o(f:Frame S 512 4096 Hi Lo p)
  (c:2<=S.e.natDegree)(b:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+512):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=15:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0f(f:Frame S 512 4096 Hi Lo p)
  (c:1<=S.e.natDegree)(b:S.e.natDegree<=6)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0g(f:Frame S 512 4096 Hi Lo p)
  (c:0<=S.e.natDegree)(b:S.e.natDegree<=5)
  (dt:S.U.natDegree=512*S.e.natDegree+1536):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=13:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0h(f:Frame S 512 4096 Hi Lo p)
  (g:0<=S.e.natDegree)(d:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=6:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 obtain⟨V,lV,uV,w⟩:=lN7 η f rfl c (by omega) dt
 apply FU u v w 1 1 1 63 6 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0i(f:Frame S 512 4096 Hi Lo p)
  (c:2<=S.e.natDegree)(b:S.e.natDegree<=4)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=12:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 8 1 0 2047 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0k(f:Frame S 512 4096 Hi Lo p)
  (c:0<=S.e.natDegree)(b:S.e.natDegree<=3)
  (dt:S.U.natDegree=512*S.e.natDegree+2560):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=11:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0l(f:Frame S 512 4096 Hi Lo p)
  (c:0<=S.e.natDegree)(b:S.e.natDegree<=2)
  (dt:S.U.natDegree=512*S.e.natDegree+3072):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 1023 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0m(f:Frame S 512 4096 Hi Lo p)
  (c:0<=S.e.natDegree)(b:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+3584):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=9:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 2 0 511 5 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0n(f:Frame S 512 4096 Hi Lo p)
  (g:0<=S.e.natDegree)(d:S.e.natDegree<=0)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 obtain⟨V,lV,uV,w⟩:=lN8 η f rfl c (by omega) dt
 apply FU u v w 1 0 1 63 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem f8C(f:Frame S 512 4096 Hi Lo p)(c:S.U.natDegree<=4096):
  Pb S (430+59*S.U.natDegree/100):=by
 by_cases d:S.U.natDegree<=1024
 ·exact f.direct _ (by omega)
 have:=f.top
 have b:S.U.natDegree=512*S.e.natDegree+256 \/
   S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024 \/
   S.U.natDegree=512*S.e.natDegree+1536\/S.U.natDegree=512*S.e.natDegree+2048 \/
   S.U.natDegree=512*S.e.natDegree+2560\/S.U.natDegree=512*S.e.natDegree+3072 \/
   S.U.natDegree=512*S.e.natDegree+3584\/S.U.natDegree=512*S.e.natDegree+4096:=by omega
 rcases b with a|a|a|a|a|a|a|a|a
 ·exact y0j η f (by omega) (by omega) a
 ·exact y0o η f (by omega) (by omega) a
 ·exact y0f η f (by omega) (by omega) a
 ·exact y0g η f (by omega) (by omega) a
 ·by_cases s:S.e.natDegree<=1
  ·exact y0h η f (by omega) s a
  exact y0i η f (by omega) (by omega) a
 ·exact y0k η f (by omega) (by omega) a
 ·exact y0l η f (by omega) (by omega) a
 ·exact y0m η f (by omega) (by omega) a
 ·exact y0n η f (by omega) (by omega) a
end
end ProximityPrize.SubmissionBinaryLower.DE
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def aeN:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
theorem u4D:aeN.length<=9+1/\Gg aeN 9≠0:=by decide+kernel
def aeK:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
theorem b9Y:aeK.length<=11+1/\Gg aeK 11≠0:=by decide+kernel
private theorem y1u:aou=plus aeN (shift 10 aeK):=by decide+kernel
theorem cxY:jF=linear emb aeN+(linear emb aeK)^(2^10):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,y1u,afO,avk,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def J2:List BF64:=[iU 8023611419828257198,iU 15496331426493277230,iU 3983138598748324736,iU 6486432394599536975,iU 7871826886595794322,iU 11434050849481393488,iU 5218785821797915994,iU 2019656138857911864,iU 17792075274585515218,iU 13793397697191645284,iU 10992138083848580492]
private theorem y0A:combine 2 (iU 7964994287021530980) (iU 1) aeK aeN=J2 ++ List.replicate 1 0:=by decide+kernel
private def J3:List BF64:=[iU 12022342012464679240,iU 3765246438564583022,iU 15352514495927204067,iU 15018607495016361476,iU 4316056968003480980,iU 2105357866329667394,iU 11821592617826972818,iU 8763763656291616426,iU 12753455511853641064,iU 13760659346073318837]
private theorem y0B:combine 1 (iU 3017810787958839846) (iU 10992138083848580492) J2 aeN=J3 ++ List.replicate 1 0:=by decide+kernel
private def z6:List BF64:=[iU 4128696554269270443,iU 7590052013624395203,iU 10537631445549204516,iU 2941609828623046377,iU 10815574849598603700,iU 18169927409145729356,iU 912085976713925288,iU 12953070672295962556,iU 10744884571575548174]
private theorem y0L:combine 0 (iU 2605943247650469149) (iU 13760659346073318837) J3 aeN=z6 ++ List.replicate 1 0:=by decide+kernel
private def J4:List BF64:=[iU 17188647120124396688,iU 10632282489427851250,iU 3248011118576074147,iU 4888932437793952061,iU 16743595707430102205,iU 17658036678046689017,iU 17647075755575459071,iU 16285932498608020570,iU 3319523978784946515]
private theorem y0M:combine 1 (iU 10009827946220542674) (iU 2605943247650469149) aeN z6=J4 ++ List.replicate 1 0:=by decide+kernel
private def z7:List BF64:=[iU 15949665301812910135,iU 3000432471987933627,iU 11356663966671391539,iU 1582465423655504592,iU 6791359157839722048,iU 7705343393460247240,iU 12051245869137022003,iU 11359217903074289047]
private theorem y0N:combine 0 (iU 10744884571575548174) (iU 3319523978784946515) J4 z6=z7 ++ List.replicate 1 0:=by decide+kernel
private def J5:List BF64:=[iU 6819491549716131069,iU 10070703300913367536,iU 4368468906798146702,iU 4065998207801442327,iU 18275720375105606639,iU 2845992665956616826,iU 17127114482230487234,iU 1876056464561394485]
private theorem y0O:combine 1 (iU 10122031133997695304) (iU 10744884571575548174) z6 z7=J5 ++ List.replicate 1 0:=by decide+kernel
private def z8:List BF64:=[iU 12839056104356600760,iU 10908093657149906051,iU 10376032488864909961,iU 2620809327457983611,iU 18233920251225247949,iU 8739544849991279248,iU 9786595720063876742]
private theorem y0P:combine 0 (iU 11359217903074289047) (iU 1876056464561394485) J5 z7=z8 ++ List.replicate 1 0:=by decide+kernel
private def J6:List BF64:=[iU 12432809054596804780,iU 9100057764649046225,iU 8256805808307213229,iU 13061864346856846895,iU 14099143315886345087,iU 914588275760052478,iU 9669685854822903759]
private theorem y0Q:combine 1 (iU 9625383184792504062) (iU 11359217903074289047) z7 z8=J6 ++ List.replicate 1 0:=by decide+kernel
private def z9:List BF64:=[iU 13801748990720369364,iU 4297119631513168677,iU 10545769709227160125,iU 12563064620466569479,iU 15752863082982948277,iU 8632100778682765713]
private theorem y0R:combine 0 (iU 9786595720063876742) (iU 9669685854822903759) J6 z8=z9 ++ List.replicate 1 0:=by decide+kernel
private def J7:List BF64:=[iU 10910479524536393740,iU 4793459548516920288,iU 13354401497797163743,iU 5241498871830019035,iU 6897897169987336301,iU 14787020356446964386]
private theorem y0S:combine 1 (iU 15187306392787442282) (iU 9786595720063876742) z8 z9=J7 ++ List.replicate 1 0:=by decide+kernel
private def D5:List BF64:=[iU 2501028789570862034,iU 2674003982718167412,iU 3208227921456640273,iU 13088710692950899953,iU 14549935952594245169]
private theorem y0C:combine 0 (iU 8632100778682765713) (iU 14787020356446964386) J7 z9=D5 ++ List.replicate 1 0:=by decide+kernel
private def U7:List BF64:=[iU 13144800102089331637,iU 18233810364363002892,iU 15654731496920630250,iU 7557724841963083830,iU 4559679653912166718]
private theorem y0D:combine 1 (iU 2578622705197232000) (iU 8632100778682765713) z9 D5=U7 ++ List.replicate 1 0:=by decide+kernel
private def D6:List BF64:=[iU 888100081691402230,iU 2813316249346879487,iU 8647242299855350832,iU 8815311992271809434]
private theorem y0E:combine 0 (iU 14549935952594245169) (iU 4559679653912166718) U7 D5=D6 ++ List.replicate 1 0:=by decide+kernel
private def U8:List BF64:=[iU 17639392443120136301,iU 7224237615377642936,iU 806393936271093262,iU 1004256705034496717]
private theorem y0F:combine 1 (iU 14260907265476560436) (iU 14549935952594245169) D5 D6=U8 ++ List.replicate 1 0:=by decide+kernel
private def D7:List BF64:=[iU 5626162222149090274,iU 9540581887635332402,iU 18041708073999792425]
private theorem y0G:combine 0 (iU 8815311992271809434) (iU 1004256705034496717) U8 D6=D7 ++ List.replicate 1 0:=by decide+kernel
private def U9:List BF64:=[iU 12272960722946890389,iU 13569568603755116699,iU 7099362576155548104]
private theorem y0H:combine 1 (iU 1512607261676870087) (iU 8815311992271809434) D6 D7=U9 ++ List.replicate 1 0:=by decide+kernel
private def K0:List BF64:=[iU 16828226572472113083,iU 15132544855476990307]
private theorem y0I:combine 0 (iU 18041708073999792425) (iU 7099362576155548104) U9 D7=K0 ++ List.replicate 1 0:=by decide+kernel
private def V0:List BF64:=[iU 953252214942775579,iU 13653576612002085950]
private theorem y0J:combine 1 (iU 4208632859304114264) (iU 18041708073999792425) D7 K0=V0 ++ List.replicate 1 0:=by decide+kernel
private def I5:List BF64:=[iU 1822571376588062092]
private theorem y0K:combine 0 (iU 15132544855476990307) (iU 13653576612002085950) V0 K0=I5 ++ List.replicate 1 0:=by decide+kernel
theorem hyF{E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)
  (x:E)(a:leval ι aeN x=0)(b:leval ι aeK x=0):x=0:=by
 have q:=ag6 ι 2 1 (iU 7964994287021530980) (iU 1) J2 y0A b a
 have r:=ag6 ι 1 1 (iU 3017810787958839846) (iU 10992138083848580492) J3 y0B q a
 have c:=ag6 ι 0 1 (iU 2605943247650469149) (iU 13760659346073318837) z6 y0L r a
 have s:=ag6 ι 1 1 (iU 10009827946220542674) (iU 2605943247650469149) J4 y0M a c
 have d:=ag6 ι 0 1 (iU 10744884571575548174) (iU 3319523978784946515) z7 y0N s c
 have t:=ag6 ι 1 1 (iU 10122031133997695304) (iU 10744884571575548174) J5 y0O c d
 have e:=ag6 ι 0 1 (iU 11359217903074289047) (iU 1876056464561394485) z8 y0P t d
 have u:=ag6 ι 1 1 (iU 9625383184792504062) (iU 11359217903074289047) J6 y0Q d e
 have f:=ag6 ι 0 1 (iU 9786595720063876742) (iU 9669685854822903759) z9 y0R u e
 have v:=ag6 ι 1 1 (iU 15187306392787442282) (iU 9786595720063876742) J7 y0S e f
 have j:=ag6 ι 0 1 (iU 8632100778682765713) (iU 14787020356446964386) D5 y0C v f
 have m:=ag6 ι 1 1 (iU 2578622705197232000) (iU 8632100778682765713) U7 y0D f j
 have g:=ag6 ι 0 1 (iU 14549935952594245169) (iU 4559679653912166718) D6 y0E m j
 have n:=ag6 ι 1 1 (iU 14260907265476560436) (iU 14549935952594245169) U8 y0F j g
 have h:=ag6 ι 0 1 (iU 8815311992271809434) (iU 1004256705034496717) D7 y0G n g
 have o:=ag6 ι 1 1 (iU 1512607261676870087) (iU 8815311992271809434) U9 y0H g h
 have k:=ag6 ι 0 1 (iU 18041708073999792425) (iU 7099362576155548104) K0 y0I o h
 have p:=ag6 ι 1 1 (iU 4208632859304114264) (iU 18041708073999792425) V0 y0J h k
 have l:=ag6 ι 0 1 (iU 15132544855476990307) (iU 13653576612002085950) I5 y0K p k
 have w:ι (iU 1822571376588062092)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (iU 1822571376588062092)*x+0=0 at l
 exact(mul_eq_zero.mp (by simpa using l:ι (iU 1822571376588062092)*x=0)).resolve_left w
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Lo" => (linear η aeN)
local notation "Hi" => (linear η aeK)
private def w8:List BF64:=[iU 8579163616932992086,iU 14201539980197455030,iU 380895073862046077,iU 15005724791827166294]
private theorem wH8:acv η 6 w8 Hi=1:=by
 rw[ui0,show dot 6 w8 aeK=1 by decide+kernel,map_one]
private theorem C0:acv η 6 w8 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 0 aeN)=0 by decide+kernel,map_zero]
private theorem C1:acv η 6 w8 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 1 aeN)=0 by decide+kernel,map_zero]
private theorem E5:acv η 6 w8 (Lo^(2^2))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 2 aeN)=0 by decide+kernel,map_zero]
theorem hJX(f:Frame S 1024 2048 Hi Lo p){d c:ℕ}
  (o:S.e.natDegree=d)(n:d+max d p.natDegree<=c)(r:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):
  ∃ V:ℕ,64<=V/\V<=448/\abG S 1 (4*1024) c (d+4*(1024*d)) V:=by
 have q:(Hi).natDegree<=2048:=ujC η aeK 11 (by decide)
 have s:=f.start (ueW η aeK) q (wH8 η) 4
 have j:=f.reduce (ueW η aeN) dt 2 (by decide)
  (E5 η) 1024 s (by decide) (by decide) (by
   intro m k b
   exact⟨by omega,axy 10 m (by omega) b⟩)
 have h:=f.reduce (ueW η aeN) dt 1 (by decide)
  (C1 η) 512 j (by decide) (by decide) (by
   intro m k b
   exact⟨by omega,axy 9 m (by omega) b⟩)
 have g:=f.reduce (ueW η aeN) dt 0 (by decide)
  (C0 η) 256 h (by decide) (by decide) (by
   intro m k b
   exact⟨by omega,axy 8 m (by omega) b⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish o n r (by decide) g
 exact⟨V,l,by omega,a⟩
theorem lN9(f:Frame S 1024 2048 Hi Lo p){d c:ℕ}
  (k:S.e.natDegree=d)(j:d+max d p.natDegree<=c)(q:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=960/\abG S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have n:(Hi).natDegree<=2048:=ujC η aeK 11 (by decide)
 have r:=f.start (ueW η aeK) n (wH8 η) 2
 have h:=f.reduce (ueW η aeN) dt 1 (by decide)
  (C1 η) 1024 r (by decide) (by decide) (by
   intro m o b
   exact⟨by omega,axy 10 m (by omega) b⟩)
 have g:=f.reduce (ueW η aeN) dt 0 (by decide)
  (C0 η) 512 h (by decide) (by decide) (by
   intro m o b
   exact⟨by omega,axy 9 m (by omega) b⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish k j q (by decide) g
 exact⟨V,l,by omega,a⟩
end
section
local notation "Ix" => Fin 4 ⊕ Fin 3
private def X8:Ix->List BF64:=
 Sum.elim ![[iU 3588624828873588184,iU 5169134972333140334,iU 16971389588830080728,iU 11792631485743486955,iU 10386046512210650852,iU 14995553081382800438,iU 17800498664020636800],[iU 13767561714091501299,iU 14768566523668399931,iU 2893516192924277633,iU 6311834781500111559,iU 15623191972071181581,iU 17971181085661819073,iU 11520655424634289050],[iU 14872057499024389787,iU 1024833062310412998,iU 3140663442048161407,iU 10160225335214557839,iU 4734591189661903525,iU 5352982608075774690,iU 15020282345682843249],[iU 14218218244273931882,iU 14052713436980921650,iU 6817704813838100578,iU 17894702517007483437,iU 4119777309342711676,iU 9879751955386482975,iU 15704366526159270244]] ![[iU 7267308637626284011,iU 13260422829945667220,iU 8710237627475597,iU 5538646643823027305,iU 5305620909273797320,iU 16525301714034602818,iU 17362734454545539582],[iU 6449247061280614815,iU 5656250260250526002,iU 2728594588782144646,iU 6462756218582892302,iU 16559308753804588182,iU 1107523507961879035,iU 17352033092534914529],[iU 5468574900411099338,iU 8972921183576353376,iU 13778192495888343646,iU 10115447652774329872,iU 7962445016656765021,iU 17672100388916833072,iU 10032844236630593256]]
private def y04:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
private theorem U0:KT 3 2 aeN aeK (Sum.inl 0)=y04:=by
 decide+kernel
private def y05:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846]
private theorem U1:KT 3 2 aeN aeK (Sum.inl 1)=y05:=by
 decide+kernel
private def y06:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235,iU 7964994287021530980]
private theorem U2:KT 3 2 aeN aeK (Sum.inl 2)=y06:=by
 decide+kernel
private def y07:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329,iU 6907510793186970840,iU 11195828344439769511]
private theorem U3:KT 3 2 aeN aeK (Sum.inl 3)=y07:=by
 decide+kernel
private def y08:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
private theorem U4:KT 3 2 aeN aeK (Sum.inr 0)=y08:=by
 decide+kernel
private def y09:List BF64:=[0,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private theorem U5:KT 3 2 aeN aeK (Sum.inr 1)=y09:=by
 decide+kernel
private def y1a:List BF64:=[0,0,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
private theorem U6:KT 3 2 aeN aeK (Sum.inr 2)=y1a:=by
 decide+kernel
private theorem y1d: ∀ t:Ix,
  dot 3 (X8 (Sum.inl 0)) (KT 3 2 aeN aeK t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1e: ∀ t:Ix,
  dot 3 (X8 (Sum.inl 1)) (KT 3 2 aeN aeK t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1f: ∀ t:Ix,
  dot 3 (X8 (Sum.inl 2)) (KT 3 2 aeN aeK t)=if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1g: ∀ t:Ix,
  dot 3 (X8 (Sum.inl 3)) (KT 3 2 aeN aeK t)=if (Sum.inl 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1h: ∀ t:Ix,
  dot 3 (X8 (Sum.inr 0)) (KT 3 2 aeN aeK t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1i: ∀ t:Ix,
  dot 3 (X8 (Sum.inr 1)) (KT 3 2 aeN aeK t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
private theorem y1j: ∀ t:Ix,
  dot 3 (X8 (Sum.inr 2)) (KT 3 2 aeN aeK t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[U0];decide+kernel
 ·erw[U1];decide+kernel
 ·erw[U2];decide+kernel
 ·erw[U3];decide+kernel
 ·erw[U4];decide+kernel
 ·erw[U5];decide+kernel
 ·erw[U6];decide+kernel
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}
theorem jbv(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=1):Pb S 128:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η aeN aeK 3 2 7 6 3 10 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) X8
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact y1d
 ·exact y1e
 ·exact y1f
 ·exact y1g
 ·exact y1h
 ·exact y1i
 ·exact y1j
end
section
local notation "Ix" => Fin 2 ⊕ Fin 2
private def E3:Ix->List BF64:=
 Sum.elim ![[iU 17667960874858998651,iU 10222163192008529290,iU 566900593965011653,iU 12335971137544215713],[iU 7595817283527586272,iU 5305454126669465531,iU 14476824895346066785,iU 17300480422021242606]] ![[iU 8827010858862947841,iU 14673720135696365510,iU 221557620987993063,iU 17666297574205994482],[iU 4004104384764102944,iU 447037324403372686,iU 15623481589688944599,iU 11798349003050982099]]
private def Z5:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
private theorem T1:KT 1 1 aeN aeK (Sum.inl 0)=Z5:=by
 decide+kernel
private def Z6:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846]
private theorem T2:KT 1 1 aeN aeK (Sum.inl 1)=Z6:=by
 decide+kernel
private def Z7:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
private theorem E8:KT 1 1 aeN aeK (Sum.inr 0)=Z7:=by
 decide+kernel
private def Z8:List BF64:=[0,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private theorem E9:KT 1 1 aeN aeK (Sum.inr 1)=Z8:=by
 decide+kernel
private theorem y1k: ∀ t:Ix,
  dot 3 (E3 (Sum.inl 0)) (KT 1 1 aeN aeK t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[T1];decide+kernel
 ·erw[T2];decide+kernel
 ·erw[E8];decide+kernel
 ·erw[E9];decide+kernel
private theorem y1l: ∀ t:Ix,
  dot 3 (E3 (Sum.inl 1)) (KT 1 1 aeN aeK t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[T1];decide+kernel
 ·erw[T2];decide+kernel
 ·erw[E8];decide+kernel
 ·erw[E9];decide+kernel
private theorem y1m: ∀ t:Ix,
  dot 3 (E3 (Sum.inr 0)) (KT 1 1 aeN aeK t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[T1];decide+kernel
 ·erw[T2];decide+kernel
 ·erw[E8];decide+kernel
 ·erw[E9];decide+kernel
private theorem y1n: ∀ t:Ix,
  dot 3 (E3 (Sum.inr 1)) (KT 1 1 aeN aeK t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[T1];decide+kernel
 ·erw[T2];decide+kernel
 ·erw[E8];decide+kernel
 ·erw[E9];decide+kernel
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}
theorem dHI(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=2):Pb S 512:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η aeN aeK 1 1 9 3 3 10 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) E3
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact y1k
 ·exact y1l
 ·exact y1m
 ·exact y1n
end
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Lo" => (linear η aeN)
local notation "Hi" => (linear η aeK)
private theorem y0q(f:Frame S 1024 2048 Hi Lo p)
  (g:1<=S.e.natDegree)(d:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Pb S 480:=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 obtain⟨V,lV,uV,w⟩:=hJX η f rfl c (by omega) dt
 apply FU u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0p(f:Frame S 1024 2048 Hi Lo p)
  (g:1<=S.e.natDegree)(d:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):Pb S 880:=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 obtain⟨V,lV,uV,w⟩:=lN9 η f rfl c (by omega) dt
 apply FU u v w 6 1 1 63 21 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem y0r(f:Frame S 1024 2048 Hi Lo p)
  (c:2<=S.e.natDegree)(b:S.e.natDegree<=2)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Pb S 1600:=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl dt a
 apply FU u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem ljt(f:Frame S 1024 2048 Hi Lo p)(u:S.U.natDegree=1536):
  S.e.natDegree=1/\Pb S 480:=by
 have:=f.top
 exact⟨by omega,y0q η f (by omega) (by omega) (by omega)⟩
theorem lju(f:Frame S 1024 2048 Hi Lo p)(u:S.U.natDegree=2048):
  Pb S 880:=by
 have:=f.top
 by_cases a:S.e.natDegree=0
 ·obtain⟨r,hr,q,hq,dq,uq⟩:=dHI η f a (by omega)
  exact⟨r,hr,q,hq,by omega,uq⟩
 exact y0p η f (by omega) (by omega) (by omega)
theorem ljv(f:Frame S 1024 2048 Hi Lo p)(u:S.U.natDegree=2560):
  S.e.natDegree=2/\Pb S 1600:=by
 have:=f.top
 exact⟨by omega,y0r η f (by omega) (by omega) (by omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.DE
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def apf:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859]
theorem u4E:apf.length<=10+1/\Gg apf 10≠0:=by decide+kernel
def aoc:List BF64:=[iU 12238678262416052052,iU 4434217453538490520,iU 14863800344385871798,iU 831718630394178969,iU 15588305590881227224,iU 14402229958428825785,iU 6916148002011163310,iU 13931752214822562026,iU 868989363384747198,iU 6105703808822424813,1]
theorem ejc:aoc.length<=10+1/\Gg aoc 10≠0:=by decide+kernel
private theorem y1v:aou=plus apf (shift 11 aoc):=by decide+kernel
theorem cxZ:jF=linear emb apf+(linear emb aoc)^(2^11):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,y1v,afO,avk,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def w0:List BF64:=[iU 2965773271857134808,iU 14830113658102449335,iU 12606144044349538219,iU 2712140143000951831,iU 2108085534447500666,iU 1630042510800448314,iU 14607096675300502726,iU 13275755839452550174,iU 9674186458234542773,iU 691425109751840650]
private theorem y0T:combine 0 (iU 1) (iU 6281003321732852859) apf aoc=w0 ++ List.replicate 1 0:=by decide+kernel
private def J8:List BF64:=[iU 7307143293663004981,iU 7105805389691805290,iU 6514088910426802306,iU 7197470772878239397,iU 861634525883846288,iU 15916180157988488735,iU 6905726152392137968,iU 11267931178360231890,iU 13521812639405465738,iU 220147927177851869]
private theorem y0U:combine 1 (iU 1713792852205732255) (iU 1) aoc w0=J8 ++ List.replicate 1 0:=by decide+kernel
private def w1:List BF64:=[iU 1785617501181738903,iU 13676263059114838872,iU 6865434754346576542,iU 2389757986099227857,iU 1752844305918105884,iU 16056616114052474204,iU 11585142686349236821,iU 8610402902070441427,iU 7890738044964678128]
private theorem y0s:combine 0 (iU 691425109751840650) (iU 220147927177851869) J8 w0=w1 ++ List.replicate 1 0:=by decide+kernel
private def J9:List BF64:=[iU 12226903896416323452,iU 1474860960539756038,iU 5768251947934443385,iU 12434189975423793023,iU 14227917651694626521,iU 8470220325428030318,iU 4338818468214176329,iU 11745472029752806788,iU 1219850321375011152]
private theorem y0t:combine 1 (iU 10316779212622565888) (iU 691425109751840650) w0 w1=J9 ++ List.replicate 1 0:=by decide+kernel
private def w2:List BF64:=[iU 9418010224409656415,iU 6404399481846976596,iU 564500628036442211,iU 743193162620424934,iU 1497707363749635803,iU 9460154631327207693,iU 13513560034197502630,iU 1960824430895488031]
private theorem y0u:combine 0 (iU 7890738044964678128) (iU 1219850321375011152) J9 w1=w2 ++ List.replicate 1 0:=by decide+kernel
private def S0:List BF64:=[iU 7497270058157863169,iU 11044471928887824433,iU 17611631469186519766,iU 12066954745656925518,iU 7649765125415404295,iU 7539467041866300452,iU 8035592701853088110,iU 6265438011573304803]
private theorem y0v:combine 1 (iU 910679886473386569) (iU 7890738044964678128) w1 w2=S0 ++ List.replicate 1 0:=by decide+kernel
private def w3:List BF64:=[iU 14805272353900408291,iU 18076587587216356645,iU 6212690559099778231,iU 18165413866649673988,iU 12465904285986308230,iU 6488676879232731657,iU 8240350888729775909]
private theorem y0w:combine 0 (iU 1960824430895488031) (iU 6265438011573304803) S0 w2=w3 ++ List.replicate 1 0:=by decide+kernel
private def S1:List BF64:=[iU 16561938817300853980,iU 17681459531857374416,iU 1508554312156633966,iU 12403820142883875173,iU 4634560048902495972,iU 569965304544568229,iU 1409171011294041334]
private theorem y0x:combine 1 (iU 15431791595302929873) (iU 1960824430895488031) w2 w3=S1 ++ List.replicate 1 0:=by decide+kernel
private def w4:List BF64:=[iU 6249536208465074482,iU 2574930715770534891,iU 2905060640112949032,iU 12355839393655241265,iU 7120077787431099554,iU 14552022480054234689]
private theorem y0y:combine 0 (iU 8240350888729775909) (iU 1409171011294041334) S1 w3=w4 ++ List.replicate 1 0:=by decide+kernel
private def S2:List BF64:=[iU 18445903206925522242,iU 6234328089313907708,iU 13892435383972697731,iU 12861548722630080912,iU 5358378000069767068,iU 15836903093216871350]
private theorem y0z:combine 1 (iU 7172267687691861376) (iU 8240350888729775909) w3 w4=S2 ++ List.replicate 1 0:=by decide+kernel
private def D8:List BF64:=[iU 12251189478430828110,iU 15426796557816416838,iU 17480541990261011346,iU 13986333792522895866,iU 16906520933885926697]
private theorem y0V:combine 0 (iU 14552022480054234689) (iU 15836903093216871350) S2 w4=D8 ++ List.replicate 1 0:=by decide+kernel
private def V1:List BF64:=[iU 8535318232991447808,iU 16945944345490180330,iU 11658309189397244684,iU 12784318005623762449,iU 18045020719206333081]
private theorem y0W:combine 1 (iU 5760096507350381276) (iU 14552022480054234689) w4 D8=V1 ++ List.replicate 1 0:=by decide+kernel
private def D9:List BF64:=[iU 4577298388677180461,iU 2343700539160288886,iU 16250426868668838426,iU 784415428903883654]
private theorem y0X:combine 0 (iU 16906520933885926697) (iU 18045020719206333081) V1 D8=D9 ++ List.replicate 1 0:=by decide+kernel
private def V2:List BF64:=[iU 1692451486753775515,iU 789812220999699654,iU 1999733221244657085,iU 2978791575670816178]
private theorem y0Y:combine 1 (iU 268835537142999935) (iU 16906520933885926697) D8 D9=V2 ++ List.replicate 1 0:=by decide+kernel
private def G0:List BF64:=[iU 16714354959114734705,iU 16086910534340012868,iU 18348015003172011475]
private theorem y0Z:combine 0 (iU 784415428903883654) (iU 2978791575670816178) V2 D9=G0 ++ List.replicate 1 0:=by decide+kernel
private def V3:List BF64:=[iU 7831862427628910605,iU 5829546871537053190,iU 12040540191351600240]
private theorem y00:combine 1 (iU 6128252710871140952) (iU 784415428903883654) D9 G0=V3 ++ List.replicate 1 0:=by decide+kernel
private def K1:List BF64:=[iU 1163599402546677471,iU 13228325527750462454]
private theorem y01:combine 0 (iU 18348015003172011475) (iU 12040540191351600240) V3 G0=K1 ++ List.replicate 1 0:=by decide+kernel
private def V4:List BF64:=[iU 2570078555882365100,iU 15666807891620373542]
private theorem y02:combine 1 (iU 13246646581563053305) (iU 18348015003172011475) G0 K1=V4 ++ List.replicate 1 0:=by decide+kernel
private def I6:List BF64:=[iU 1764378676776814964]
private theorem y03:combine 0 (iU 13228325527750462454) (iU 15666807891620373542) V4 K1=I6 ++ List.replicate 1 0:=by decide+kernel
theorem hyG{E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)
  (x:E)(b:leval ι apf x=0)(a:leval ι aoc x=0):x=0:=by
 have c:=ag6 ι 0 1 (iU 1) (iU 6281003321732852859) w0 y0T b a
 have r:=ag6 ι 1 1 (iU 1713792852205732255) (iU 1) J8 y0U a c
 have d:=ag6 ι 0 1 (iU 691425109751840650) (iU 220147927177851869) w1 y0s r c
 have s:=ag6 ι 1 1 (iU 10316779212622565888) (iU 691425109751840650) J9 y0t c d
 have e:=ag6 ι 0 1 (iU 7890738044964678128) (iU 1219850321375011152) w2 y0u s d
 have t:=ag6 ι 1 1 (iU 910679886473386569) (iU 7890738044964678128) S0 y0v d e
 have f:=ag6 ι 0 1 (iU 1960824430895488031) (iU 6265438011573304803) w3 y0w t e
 have u:=ag6 ι 1 1 (iU 15431791595302929873) (iU 1960824430895488031) S1 y0x e f
 have g:=ag6 ι 0 1 (iU 8240350888729775909) (iU 1409171011294041334) w4 y0y u f
 have v:=ag6 ι 1 1 (iU 7172267687691861376) (iU 8240350888729775909) S2 y0z f g
 have h:=ag6 ι 0 1 (iU 14552022480054234689) (iU 15836903093216871350) D8 y0V v g
 have n:=ag6 ι 1 1 (iU 5760096507350381276) (iU 14552022480054234689) V1 y0W g h
 have j:=ag6 ι 0 1 (iU 16906520933885926697) (iU 18045020719206333081) D9 y0X n h
 have o:=ag6 ι 1 1 (iU 268835537142999935) (iU 16906520933885926697) V2 y0Y h j
 have k:=ag6 ι 0 1 (iU 784415428903883654) (iU 2978791575670816178) G0 y0Z o j
 have p:=ag6 ι 1 1 (iU 6128252710871140952) (iU 784415428903883654) V3 y00 j k
 have l:=ag6 ι 0 1 (iU 18348015003172011475) (iU 12040540191351600240) K1 y01 p k
 have q:=ag6 ι 1 1 (iU 13246646581563053305) (iU 18348015003172011475) V4 y02 k l
 have m:=ag6 ι 0 1 (iU 13228325527750462454) (iU 15666807891620373542) I6 y03 q l
 have w:ι (iU 1764378676776814964)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (iU 1764378676776814964)*x+0=0 at m
 exact(mul_eq_zero.mp (by simpa using m:ι (iU 1764378676776814964)*x=0)).resolve_left w
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
local notation "Ix" => Fin 2 ⊕ Fin 3
private def V5:Ix->List BF64:=
 Sum.elim ![[iU 14943414790241983043,iU 9678200114328713996,iU 12165346537347089041,iU 13517365985709969938,iU 7594455597225043027],[iU 8078993282897727215,iU 10304786536638588792,iU 4714285595706218962,iU 9281303366966958590,iU 12388728238473782000]] ![[iU 14925935544483551346,iU 17416631816040880364,iU 16526701197067976076,iU 298331657196516569,iU 11144918135274077190],[iU 14086827018131592007,iU 16607943474620175258,iU 13396899446897285682,iU 15871985637246531712,iU 1255416619765575848],[iU 15192246823412035097,iU 1517506637905838187,iU 3625338510154865795,iU 8633734311472575656,iU 18313121798313150136]]
private def Z9:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859]
private theorem I8:KT 1 2 apf aoc (Sum.inl 0)=Z9:=by
 decide+kernel
private def y0a:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846,iU 12666161745327777090]
private theorem I9:KT 1 2 apf aoc (Sum.inl 1)=y0a:=by
 decide+kernel
private def y0b:List BF64:=[iU 12238678262416052052,iU 4434217453538490520,iU 14863800344385871798,iU 831718630394178969,iU 15588305590881227224,iU 14402229958428825785,iU 6916148002011163310,iU 13931752214822562026,iU 868989363384747198,iU 6105703808822424813,1]
private theorem E0:KT 1 2 apf aoc (Sum.inr 0)=y0b:=by
 decide+kernel
private def y0c:List BF64:=[0,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
private theorem E1:KT 1 2 apf aoc (Sum.inr 1)=y0c:=by
 decide+kernel
private def y0d:List BF64:=[0,0,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private theorem E2:KT 1 2 apf aoc (Sum.inr 2)=y0d:=by
 decide+kernel
private theorem y1o: ∀ t:Ix,
  dot 3 (V5 (Sum.inl 0)) (KT 1 2 apf aoc t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[I8];decide+kernel
 ·erw[I9];decide+kernel
 ·erw[E0];decide+kernel
 ·erw[E1];decide+kernel
 ·erw[E2];decide+kernel
private theorem y1p: ∀ t:Ix,
  dot 3 (V5 (Sum.inl 1)) (KT 1 2 apf aoc t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[I8];decide+kernel
 ·erw[I9];decide+kernel
 ·erw[E0];decide+kernel
 ·erw[E1];decide+kernel
 ·erw[E2];decide+kernel
private theorem y1q: ∀ t:Ix,
  dot 3 (V5 (Sum.inr 0)) (KT 1 2 apf aoc t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[I8];decide+kernel
 ·erw[I9];decide+kernel
 ·erw[E0];decide+kernel
 ·erw[E1];decide+kernel
 ·erw[E2];decide+kernel
private theorem y1r: ∀ t:Ix,
  dot 3 (V5 (Sum.inr 1)) (KT 1 2 apf aoc t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[I8];decide+kernel
 ·erw[I9];decide+kernel
 ·erw[E0];decide+kernel
 ·erw[E1];decide+kernel
 ·erw[E2];decide+kernel
private theorem y1s: ∀ t:Ix,
  dot 3 (V5 (Sum.inr 2)) (KT 1 2 apf aoc t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[I8];decide+kernel
 ·erw[I9];decide+kernel
 ·erw[E0];decide+kernel
 ·erw[E1];decide+kernel
 ·erw[E2];decide+kernel
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}
theorem dHJ(η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=1):Pb S 256:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η apf aoc 1 2 8 4 3 11 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) V5
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact y1o
 ·exact y1p
 ·exact y1q
 ·exact y1r
 ·exact y1s
